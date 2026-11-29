import RischTragerBronstein.Computable.PrimTree
import RischTragerBronstein.Computable.Integrate3Real

/-!
# Height-three towers: the decision on the tree, in any differential field

* `tree3_spec`: from a decision on the codes of a three-level canonical tower to a decision on
  the value of an expression tree (atoms `x`, `t₁`, `t₂`, constants) in a realization.
* `decide3 s cs e` and `decide3_spec_real`: for every shape `s : Tower3Spec R` with its
  certificates, in every realization `T : TowerReal R s.w₂ s.w₃ L`.
* `exists_towerReal`: a realization from the equations of `t₁`, `t₂` and two facts about the
  canonical tower (no primitive of `η`, or no solution of `u′ = n η u`, in the previous level):
  the transcendence of the generators is proved, not assumed.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Tower

open Differential CPoly GenAnti

universe u v

variable {R : Type u} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable {L : Type v} [Field L] [Differential L]

/-- The codes of the atoms of a three-level tower: `x`, `t₁`, `t₂`, then the constants. -/
def atom3 (O₂ : COps (GFrac (GFrac R))) (cs : ℕ → R) : ℕ → GFrac (GFrac (GFrac R))
  | 0 => liftC O₂ (liftC (ops₁g R) ([0, 1], [1]))
  | 1 => liftC O₂ (tC (ops₁g R))
  | 2 => tC O₂
  | n + 3 => liftC O₂ (liftC (ops₁g R) ([cs n], [1]))

set_option maxHeartbeats 3200000 in
/-- **From codes to trees, three levels.** -/
theorem tree3_spec (h0 : ∀ r : R, r′ = 0) (w₂c : GPoly (GFrac R))
    (w₃c : GPoly (GFrac (GFrac R)))
    (dec : GPoly (GFrac (GFrac R)) → GPoly (GFrac (GFrac R)) → Bool)
    (ι : R →+* L) (x t₁ t₂ : L) (cs : ℕ → R)
    (W₂ : (RatFunc R)[X]) (W₃ : (RatFunc (RatFunc R))[X]) (T : TowerReal R W₂ W₃ L)
    (e1 : T.ι = ι) (e2 : T.x = x) (e3 : T.t₁ = t₁) (e4 : T.t₂ = t₂)
    (hdec : ∀ A D : GPoly (GFrac (GFrac R)),
      GPoly.isZero ((ops₁g R).monomial w₂c) D = false →
        (HasElementaryIntegral (T.j (val₃ (RatFunc R) (RatFunc (RatFunc R))
          (RatFunc (RatFunc (RatFunc R))) A D)) ↔ dec A D = true)) (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      (if GPoly.isZero ((ops₁g R).monomial w₂c)
          (e.comp (((ops₁g R).monomial w₂c).monomial w₃c)
            (atom3 ((ops₁g R).monomial w₂c) cs)).2 then true
        else dec (e.comp (((ops₁g R).monomial w₂c).monomial w₃c)
            (atom3 ((ops₁g R).monomial w₂c) cs)).1
          (e.comp (((ops₁g R).monomial w₂c).monomial w₃c)
            (atom3 ((ops₁g R).monomial w₂c) cs)).2) = true := by
  classical
  letI : Differential (RatFunc R) := ratFuncOfDeriv (GPoly.toPoly (M₀g h0) [1])
  letI : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv (GPoly.toPoly (M₁g h0) w₂c)
  set O₂ := (ops₁g R).monomial w₂c with hO₂
  let M₂ : CField (GFrac (GFrac R)) (RatFunc (RatFunc R)) O₂ := (M₁g h0).monomial w₂c
  have hs₁ : ∀ q : GFrac R, (M₁g h0).sem q = val₁ (RatFunc R) q := fun q ↦ by
    rw [sem_M₁g, val₁, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
  have hp₁ : ∀ p : GPoly (GFrac R), GPoly.toPoly (M₁g h0) p = polyVal (val₁ (RatFunc R)) p :=
    toPoly_eq_polyVal _ _ hs₁
  have hs₂ : ∀ q : GFrac (GFrac R), M₂.sem q = val₂ (RatFunc R) (RatFunc (RatFunc R)) q :=
    fun q ↦ by
      change GFrac.sem (M₁g h0) q = _
      rw [GFrac.sem, hp₁, hp₁, val₂]
  have hp₂ : ∀ p : GPoly (GFrac (GFrac R)),
      GPoly.toPoly M₂ p = polyVal (val₂ (RatFunc R) (RatFunc (RatFunc R))) p :=
    toPoly_eq_polyVal _ _ hs₂
  let g₀ : ℕ → RatFunc (RatFunc (RatFunc R)) := fun i ↦
    match i with
    | 0 => algebraMap (RatFunc (RatFunc R)) _ (algebraMap (RatFunc R) _ RatFunc.X)
    | 1 => algebraMap (RatFunc (RatFunc R)) _ RatFunc.X
    | 2 => RatFunc.X
    | n + 3 => algebraMap (RatFunc (RatFunc R)) _
        (algebraMap (RatFunc R) _ (algebraMap R (RatFunc R) (cs n)))
  have hlift₂ : ∀ c : GFrac (GFrac R), GFrac.sem M₂ (liftC O₂ c) =
      algebraMap (RatFunc (RatFunc R)) _ (M₂.sem c) := fun c ↦ by
    simp only [GFrac.sem, liftC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₂.sem_one, mul_zero,
      add_zero, map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hlift₁ : ∀ c : GFrac R, M₂.sem (liftC (ops₁g R) c) =
      algebraMap (RatFunc R) _ ((M₁g h0).sem c) := fun c ↦ by
    change GFrac.sem (M₁g h0) _ = _
    simp only [GFrac.sem, liftC, GPoly.toPoly_cons, GPoly.toPoly_nil, (M₁g h0).sem_one, mul_zero,
      add_zero, map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hatom : ∀ i, GFrac.sem M₂ (atom3 O₂ cs i) = g₀ i := by
    intro i
    match i with
    | 0 =>
      change GFrac.sem M₂ (liftC _ (liftC _ _)) = _
      rw [hlift₂, hlift₁, sem_M₁g]
      simp [g₀, CPoly.toPoly]
    | 1 =>
      change GFrac.sem M₂ (liftC _ (tC _)) = _
      rw [hlift₂]
      change algebraMap _ _ (GFrac.sem (M₁g h0) _) = _
      simp [g₀, GFrac.sem, tC, GPoly.toPoly_cons, (M₁g h0).sem_one, (M₁g h0).sem_zero]
    | 2 =>
      change GFrac.sem M₂ (tC _) = _
      simp [g₀, GFrac.sem, tC, GPoly.toPoly_cons, M₂.sem_one, M₂.sem_zero]
    | n + 3 =>
      change GFrac.sem M₂ (liftC _ (liftC _ _)) = _
      rw [hlift₂, hlift₁, sem_M₁g]
      simp [g₀, CPoly.toPoly, RatFunc.algebraMap_eq_C]
  set q := e.comp (O₂.monomial w₃c) (atom3 O₂ cs) with hq
  have hsem : GFrac.sem M₂ q = e.ev g₀ :=
    @sem_comp _ _ _ (ratFuncOfDeriv (GPoly.toPoly M₂ w₃c))
      (charZero_of_injective_algebraMap
        (algebraMap R (RatFunc (RatFunc (RatFunc R)))).injective) _
      (M₂.monomial w₃c) (atom3 O₂ cs) g₀ hatom e
  have henv : (fun i ↦ T.j (g₀ i)) = envEE ι x t₁ t₂ cs := by
    funext i
    match i with
    | 0 =>
      exact ((liftT_C T.j₂ T.t₂ T.inj₃ _).trans
        ((liftT_C T.j₁ T.t₁ T.inj₂ RatFunc.X).trans (liftT_X _ _ _))).trans e2
    | 1 => exact ((liftT_C T.j₂ T.t₂ T.inj₃ RatFunc.X).trans (liftT_X _ _ _)).trans e3
    | 2 => exact (liftT_X _ _ _).trans e4
    | n + 3 =>
      refine ((liftT_C T.j₂ T.t₂ T.inj₃ _).trans
        ((liftT_C T.j₁ T.t₁ T.inj₂ _).trans (liftT_C T.ι T.x T.inj₁ (cs n)))).trans ?_
      rw [e1]; rfl
  have hval : e.ev (envEE ι x t₁ t₂ cs) = T.j (GFrac.sem M₂ q) := by
    rw [hsem, ME.map_ev, henv]
  rw [hval]
  by_cases hz : GPoly.isZero O₂ q.2 = true
  · have h0' : GPoly.toPoly M₂ q.2 = 0 := (GPoly.isZero_iff M₂ q.2).mp hz
    simp only [hz, ite_true, iff_true]
    rw [GFrac.sem, h0', map_zero, div_zero, map_zero]
    simpa using hasElementaryIntegral_of_deriv (0 : L)
  · have hz' : GPoly.isZero O₂ q.2 = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ite_false]
    have := hdec q.1 q.2 hz'
    rw [val₃, ← hp₂, ← hp₂] at this
    exact this

/-! ### Every shape, in a realization -/

namespace Tower3Spec

/-- The code of `t₁′`. -/
def w₂c : Tower3Spec R → GPoly (GFrac R)
  | prim2 En₁ Ed₁ _ _ _ _ => [(En₁, Ed₁)]
  | nestedLog En₁ Ed₁ _ _ _ => [(En₁, Ed₁)]
  | li En₁ Ed₁ _ _ => [(En₁, Ed₁)]
  | expPrim En₁ Ed₁ _ _ => [(En₁, Ed₁)]
  | expExp a₁ _ => expW a₁
  | primExp a₁ _ _ => expW a₁
  | liExp a₁ _ => expW a₁
  | expArgPrim En₁ Ed₁ _ _ => [(En₁, Ed₁)]
  | expArgExp a₁ _ => expW a₁
  | hexpPrim En₁ Ed₁ _ _ _ _ => [(En₁, Ed₁)]
  | primHexp Hn Hd _ _ _ => hexpW Hn Hd
  | liHexp Hn Hd _ _ => hexpW Hn Hd
  | expHexp Hn Hd _ _ => hexpW Hn Hd
  | hexpHexp Hn Hd _ _ _ _ => hexpW Hn Hd
  | expArgHexp Hn Hd _ _ => hexpW Hn Hd

lemma ops₂_eq (s : Tower3Spec R) : s.ops₂ = (ops₁g R).monomial s.w₂c := by
  cases s <;> rfl

end Tower3Spec

section Decide3

variable [HasNatTest R] [HasRatRoots R]

/-- **The decision on the expression tree**, for a shape `s` of height three. -/
def decide3 (s : Tower3Spec R) (cs : ℕ → R) (e : ME) : Bool :=
  if GPoly.isZero ((ops₁g R).monomial s.w₂c)
      (e.comp (((ops₁g R).monomial s.w₂c).monomial []) (atom3 ((ops₁g R).monomial s.w₂c) cs)).2
  then true
  else s.integrate3
    (e.comp (((ops₁g R).monomial s.w₂c).monomial []) (atom3 ((ops₁g R).monomial s.w₂c) cs)).1
    (e.comp (((ops₁g R).monomial s.w₂c).monomial []) (atom3 ((ops₁g R).monomial s.w₂c) cs)).2

/-- **Correctness of `decide3` in every realization**, for every shape with its certificates. -/
theorem decide3_spec_real (h0 : ∀ r : R, r′ = 0) (s : Tower3Spec R) (hc : s.certs = true)
    (T : TowerReal R s.w₂ s.w₃ L) (cs : ℕ → R) (e : ME) :
    HasElementaryIntegral (e.ev (envEE T.ι T.x T.t₁ T.t₂ cs)) ↔ decide3 s cs e = true :=
  tree3_spec h0 s.w₂c [] s.integrate3 T.ι T.x T.t₁ T.t₂ cs _ _ T rfl rfl rfl rfl
    (fun A D hD ↦ integrate3_decides_real h0 s hc A D (by rw [s.ops₂_eq]; exact hD) T) e

end Decide3

/-! ### A realization from the equations -/

set_option maxHeartbeats 1600000 in
/-- **A realization of a height-three tower from the equations of its generators.** Each of
`t₁′`, `t₂′` is either `η` (a primitive; hypothesis: `η` is not a derivative in the previous
level of the canonical tower) or `η t` (an exponential, `t ≠ 0`; hypothesis: `u′ = n η u` has no
solution `u ≠ 0` there for `n ≥ 1`). -/
theorem exists_towerReal (h0 : ∀ r : R, r′ = 0) (w₂ : (RatFunc R)[X])
    (w₃ : (RatFunc (RatFunc R))[X]) (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0)
    (hx : x′ = 1)
    (ht₁ : ∀ inj₁, t₁′ = eval₂ (liftT ι x inj₁) t₁ w₂)
    (ht₂ : ∀ inj₁ inj₂, t₂′ = eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂ w₃)
    (tr₂ : letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      (∃ η : RatFunc R, w₂ = C η ∧ ∀ v : RatFunc R, v′ ≠ η) ∨
      (∃ η : RatFunc R, w₂ = C η * X ∧ t₁ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc R, u′ = n * η * u → u = 0))
    (tr₃ : letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      letI : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv w₂
      (∃ η : RatFunc (RatFunc R), w₃ = C η ∧ ∀ v : RatFunc (RatFunc R), v′ ≠ η) ∨
      (∃ η : RatFunc (RatFunc R), w₃ = C η * X ∧ t₂ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc (RatFunc R), u′ = n * η * u → u = 0))
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0})) :
    ∃ T : TowerReal R w₂ w₃ L, T.ι = ι ∧ T.x = x ∧ T.t₁ = t₁ ∧ T.t₂ = t₂ := by
  classical
  letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  letI : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv w₂
  haveI : CharZero (RatFunc R) :=
    charZero_of_injective_algebraMap (algebraMap R (RatFunc R)).injective
  haveI : CharZero (RatFunc (RatFunc R)) :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc R) (RatFunc (RatFunc R))).injective
  have inj₁ := transc_x h0 ι hι x hx
  have hd₁ : ∀ z : RatFunc R, (liftT ι x inj₁ z)′ = liftT ι x inj₁ z′ :=
    liftT_deriv ι x inj₁ (fun a ↦ by rw [hι, h0, map_zero]) 1 (by rw [hx, eval₂_one])
  have inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0 := by
    intro P hP
    by_contra hne
    have ht := ht₁ inj₁
    rcases tr₂ with ⟨η, hw, hnd⟩ | ⟨η, hw, h₁, hu⟩
    · rw [hw, eval₂_C] at ht
      obtain ⟨v, hv⟩ := exists_primitive_of_algebraic _ hd₁ t₁ η ht P hne hP
      exact hnd v hv
    · rw [hw, eval₂_mul, eval₂_C, eval₂_X] at ht
      obtain ⟨n, u, hn, hu0, hu'⟩ := exists_unit_of_algebraic_exp _ hd₁ t₁ h₁ η ht P hne hP
      exact hu0 (hu n hn u hu')
  have hd₂ : ∀ z : RatFunc (RatFunc R),
      (liftT (liftT ι x inj₁) t₁ inj₂ z)′ = liftT (liftT ι x inj₁) t₁ inj₂ z′ :=
    liftT_deriv _ t₁ inj₂ hd₁ w₂ (ht₁ inj₁)
  have inj₃ : ∀ P : (RatFunc (RatFunc R))[X],
      eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂ P = 0 → P = 0 := by
    intro P hP
    by_contra hne
    have ht := ht₂ inj₁ inj₂
    rcases tr₃ with ⟨η, hw, hnd⟩ | ⟨η, hw, h₂, hu⟩
    · rw [hw, eval₂_C] at ht
      obtain ⟨v, hv⟩ := exists_primitive_of_algebraic _ hd₂ t₂ η ht P hne hP
      exact hnd v hv
    · rw [hw, eval₂_mul, eval₂_C, eval₂_X] at ht
      obtain ⟨n, u, hn, hu0, hu'⟩ := exists_unit_of_algebraic_exp _ hd₂ t₂ h₂ η ht P hne hP
      exact hu0 (hu n hn u hu')
  exact ⟨⟨ι, x, t₁, t₂, hι, hx, inj₁, inj₂, ht₁ inj₁, inj₃, ht₂ inj₁ inj₂, gen⟩,
    rfl, rfl, rfl, rfl⟩

end Tower
