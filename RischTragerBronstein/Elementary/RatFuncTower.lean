import RischTragerBronstein.Elementary.ConstDescent
import RischTragerBronstein.Differential.Monomial

/-!
# The canonical tower inside a realization

`liftT φ t`: the extension of a morphism `φ : K → L` to `K(X) → L`, `X ↦ t`, for `t`
transcendental over the image; it commutes with the derivations when `t′ = w(t)` and `K(X)`
carries `X′ = w` (`liftT_deriv`).

`TowerReal R w₂ w₃ L`: a realization in `L` of the canonical tower `R(x)(t₁)(t₂)`
(`x′ = 1`, `t₁′ = w₂(t₁)`, `t₂′ = w₃(t₂)`): elements `x, t₁, t₂` of `L` with these derivatives,
each transcendental over the previous level, generating `L` together with the constants.
**`TowerReal.hasElementaryIntegral_iff`**: an element of the canonical tower has an elementary
integral there if and only if its image has one in `L` — by the descent of constants. So a
decision proved in the canonical tower holds in every realization, whatever its constants.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Differential

section Lift

variable {K L : Type*} [Field K] [Differential K] [Field L] [Differential L]

/-- `P(t)′ = (P′)(t)` for the derivation of `K[X]` with `X′ = w`, when `t′ = w(t)`. -/
lemma deriv_eval₂ (φ : K →+* L) (hφ : ∀ a, (φ a)′ = φ a′) (t : L) (w : K[X])
    (ht : t′ = eval₂ φ t w) (P : K[X]) :
    (eval₂ φ t P)′ = eval₂ φ t (implicitDeriv w P) := by
  induction P using Polynomial.induction_on with
  | C a => rw [eval₂_C, hφ, implicitDeriv_C, eval₂_C]
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, map_add, eval₂_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = Q at ih ⊢
    have hL : implicitDeriv w (Q * X) = Q * w + X * implicitDeriv w Q := by
      rw [Derivation.leibniz, implicitDeriv_X, smul_eq_mul, smul_eq_mul]
    rw [hL, eval₂_mul, eval₂_X, Derivation.leibniz, ih, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X,
      ht, smul_eq_mul, smul_eq_mul]

/-- **The extension of `φ` to `K(X)`**, `X ↦ t`. -/
noncomputable def liftT (φ : K →+* L) (t : L) (hinj : ∀ P : K[X], eval₂ φ t P = 0 → P = 0) :
    RatFunc K →+* L :=
  RatFunc.liftRingHom (eval₂RingHom φ t) (fun P hP ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h ↦ nonZeroDivisors.ne_zero hP (hinj P h))

variable (φ : K →+* L) (t : L) (hinj : ∀ P : K[X], eval₂ φ t P = 0 → P = 0)

lemma liftT_algebraMap (P : K[X]) :
    liftT φ t hinj (algebraMap K[X] (RatFunc K) P) = eval₂ φ t P := by
  unfold liftT
  rw [RatFunc.liftRingHom_algebraMap]
  rfl

lemma liftT_C (a : K) : liftT φ t hinj (algebraMap K (RatFunc K) a) = φ a := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, liftT_algebraMap, eval₂_C]

lemma liftT_X : liftT φ t hinj RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, liftT_algebraMap, eval₂_X]

/-- **`liftT` commutes with the derivations.** -/
theorem liftT_deriv (hφ : ∀ a, (φ a)′ = φ a′) (w : K[X]) (ht : t′ = eval₂ φ t w) :
    letI := ratFuncOfDeriv w
    ∀ z : RatFunc K, (liftT φ t hinj z)′ = liftT φ t hinj z′ := by
  letI := ratFuncOfDeriv w
  intro z
  have hq : eval₂ φ t z.denom ≠ 0 := fun h ↦ RatFunc.denom_ne_zero z (hinj _ h)
  have hq' : algebraMap K[X] (RatFunc K) z.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z)
  -- `z · q = p`
  have hzq : z * algebraMap K[X] (RatFunc K) z.denom = algebraMap K[X] (RatFunc K) z.num := by
    have := RatFunc.num_div_denom z
    rw [div_eq_iff hq'] at this
    exact this.symm
  -- differentiate in `K(X)` and map to `L`
  have h1 := congrArg (fun y : RatFunc K ↦ liftT φ t hinj y′) hzq
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ratFuncOfDeriv_algebraMap,
    liftT_algebraMap] at h1
  -- map to `L` and differentiate
  have h2 := congrArg (fun y : RatFunc K ↦ (liftT φ t hinj y)′) hzq
  simp only [map_mul, liftT_algebraMap, Derivation.leibniz, smul_eq_mul,
    deriv_eval₂ φ hφ t w ht] at h2
  apply mul_right_cancel₀ hq
  linear_combination h2 - h1

end Lift

section Tower

universe u v

variable (R : Type u) [Field R] (w₂ : (RatFunc R)[X]) (w₃ : (RatFunc (RatFunc R))[X])
variable (L : Type v) [Field L] [Differential L]

/-- **A realization of the canonical tower** `R(x)(t₁)(t₂)`, `x′ = 1`, `t₁′ = w₂(t₁)`,
`t₂′ = w₃(t₂)`, in a differential field `L`: the constants `ι r`, the elements `x`, `t₁`, `t₂`
with these derivatives, each transcendental over the previous level, generating `L` together
with the constants of `L`. -/
structure TowerReal where
  ι : R →+* L
  x : L
  t₁ : L
  t₂ : L
  hι : ∀ r, (ι r)′ = 0
  hx : x′ = 1
  inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0
  inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0
  ht₁ : t₁′ = eval₂ (liftT ι x inj₁) t₁ w₂
  inj₃ : ∀ P : (RatFunc (RatFunc R))[X],
    eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂ P = 0 → P = 0
  ht₂ : t₂′ = eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂ w₃
  gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0})

namespace TowerReal

variable {R w₂ w₃ L} (T : TowerReal R w₂ w₃ L)

/-- `R(x) → L`. -/
noncomputable def j₁ : RatFunc R →+* L := liftT T.ι T.x T.inj₁

/-- `R(x)(t₁) → L`. -/
noncomputable def j₂ : RatFunc (RatFunc R) →+* L := liftT T.j₁ T.t₁ T.inj₂

/-- **The embedding of the canonical tower.** -/
noncomputable def j : RatFunc (RatFunc (RatFunc R)) →+* L := liftT T.j₂ T.t₂ T.inj₃

variable [Differential R] [CharZero R]

set_option maxHeartbeats 800000 in
/-- **Integrability in the canonical tower and in a realization agree.** -/
theorem hasElementaryIntegral_iff (h0 : ∀ r : R, r′ = 0) :
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    letI : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv w₂
    letI : Differential (RatFunc (RatFunc (RatFunc R))) := ratFuncOfDeriv w₃
    ∀ z : RatFunc (RatFunc (RatFunc R)),
      HasElementaryIntegral (T.j z) ↔ HasElementaryIntegral z := by
  letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  letI : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv w₂
  letI : Differential (RatFunc (RatFunc (RatFunc R))) := ratFuncOfDeriv w₃
  have hd₁ : ∀ z : RatFunc R, (T.j₁ z)′ = T.j₁ z′ :=
    liftT_deriv T.ι T.x T.inj₁ (fun a ↦ by rw [T.hι, h0, map_zero]) 1
      (by rw [T.hx, eval₂_one])
  have hd₂ : ∀ z : RatFunc (RatFunc R), (T.j₂ z)′ = T.j₂ z′ :=
    liftT_deriv T.j₁ T.t₁ T.inj₂ hd₁ w₂ T.ht₁
  have hd₃ : ∀ z : RatFunc (RatFunc (RatFunc R)), (T.j z)′ = T.j z′ :=
    liftT_deriv T.j₂ T.t₂ T.inj₃ hd₂ w₃ T.ht₂
  haveI : CharZero (RatFunc R) :=
    charZero_of_injective_algebraMap (algebraMap R (RatFunc R)).injective
  haveI : CharZero (RatFunc (RatFunc R)) :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc R) (RatFunc (RatFunc R))).injective
  haveI : CharZero (RatFunc (RatFunc (RatFunc R))) :=
    charZero_of_injective_algebraMap
      (algebraMap (RatFunc (RatFunc R)) (RatFunc (RatFunc (RatFunc R)))).injective
  intro z
  refine hasElementaryIntegral_map_iff T.j hd₃ (fun y ↦ ?_) z
  have ht₂m : T.t₂ ∈ Set.range T.j := ⟨RatFunc.X, liftT_X _ _ _⟩
  have ht₁m : T.t₁ ∈ Set.range T.j :=
    ⟨algebraMap (RatFunc (RatFunc R)) _ RatFunc.X,
      (liftT_C T.j₂ T.t₂ T.inj₃ RatFunc.X).trans (liftT_X _ _ _)⟩
  have hxm : T.x ∈ Set.range T.j :=
    ⟨algebraMap (RatFunc (RatFunc R)) _ (algebraMap (RatFunc R) _ RatFunc.X),
      (liftT_C T.j₂ T.t₂ T.inj₃ _).trans
        ((liftT_C T.j₁ T.t₁ T.inj₂ RatFunc.X).trans (liftT_X _ _ _))⟩
  have hle : Subfield.closure (({T.x, T.t₁, T.t₂} : Set L) ∪ {c : L | c′ = 0}) ≤
      Subfield.closure (Set.range T.j ∪ {c : L | c′ = 0}) := by
    rw [Subfield.closure_le]
    rintro w (hw | hw)
    · apply Subfield.subset_closure
      left
      rcases hw with rfl | rfl | rfl
      · exact hxm
      · exact ht₁m
      · exact ht₂m
    · exact Subfield.subset_closure (Or.inr hw)
  exact hle (T.gen y)

end TowerReal

end Tower

section Tower2

universe u v

variable (R : Type u) [Field R] (w₁ : R[X]) (w₂ : (RatFunc R)[X])
variable (L : Type v) [Field L] [Differential L]

/-- **A realization of the canonical tower** `R(x)(t₁)`, `x′ = w₁(x)`, `t₁′ = w₂(t₁)`, in a
differential field `L`. -/
structure TowerReal2 where
  ι : R →+* L
  x : L
  t₁ : L
  hι : ∀ r, (ι r)′ = 0
  inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0
  hx : x′ = eval₂ ι x w₁
  inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0
  ht₁ : t₁′ = eval₂ (liftT ι x inj₁) t₁ w₂
  gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁} : Set L) ∪ {c : L | c′ = 0})

namespace TowerReal2

variable {R w₁ w₂ L} (T : TowerReal2 R w₁ w₂ L)

/-- `R(x) → L`. -/
noncomputable def j₁ : RatFunc R →+* L := liftT T.ι T.x T.inj₁

/-- **The embedding of the canonical tower.** -/
noncomputable def j : RatFunc (RatFunc R) →+* L := liftT T.j₁ T.t₁ T.inj₂

variable [Differential R] [CharZero R]

/-- **Integrability in the canonical tower and in a realization agree.** -/
theorem hasElementaryIntegral_iff (h0 : ∀ r : R, r′ = 0) :
    letI : Differential (RatFunc R) := ratFuncOfDeriv w₁
    letI : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv w₂
    ∀ z : RatFunc (RatFunc R), HasElementaryIntegral (T.j z) ↔ HasElementaryIntegral z := by
  letI : Differential (RatFunc R) := ratFuncOfDeriv w₁
  letI : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv w₂
  have hd₁ : ∀ z : RatFunc R, (T.j₁ z)′ = T.j₁ z′ :=
    liftT_deriv T.ι T.x T.inj₁ (fun a ↦ by rw [T.hι, h0, map_zero]) w₁ T.hx
  have hd₂ : ∀ z : RatFunc (RatFunc R), (T.j z)′ = T.j z′ :=
    liftT_deriv T.j₁ T.t₁ T.inj₂ hd₁ w₂ T.ht₁
  haveI : CharZero (RatFunc R) :=
    charZero_of_injective_algebraMap (algebraMap R (RatFunc R)).injective
  haveI : CharZero (RatFunc (RatFunc R)) :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc R) (RatFunc (RatFunc R))).injective
  intro z
  refine hasElementaryIntegral_map_iff T.j hd₂ (fun y ↦ ?_) z
  have ht₁m : T.t₁ ∈ Set.range T.j := ⟨RatFunc.X, liftT_X _ _ _⟩
  have hxm : T.x ∈ Set.range T.j :=
    ⟨algebraMap (RatFunc R) _ RatFunc.X,
      (liftT_C T.j₁ T.t₁ T.inj₂ RatFunc.X).trans (liftT_X _ _ _)⟩
  have hle : Subfield.closure (({T.x, T.t₁} : Set L) ∪ {c : L | c′ = 0}) ≤
      Subfield.closure (Set.range T.j ∪ {c : L | c′ = 0}) := by
    rw [Subfield.closure_le]
    rintro w (hw | hw)
    · apply Subfield.subset_closure
      left
      rcases hw with rfl | rfl
      · exact hxm
      · exact ht₁m
    · exact Subfield.subset_closure (Or.inr hw)
  exact hle (T.gen y)

end TowerReal2

end Tower2

end Differential
