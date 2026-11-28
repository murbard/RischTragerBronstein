import RischTragerBronstein.Mixed.KumPoles
import RischTragerBronstein.Mixed.KumRootSum
import RischTragerBronstein.Elementary.Rescale
import RischTragerBronstein.Elementary.Closed
import RischTragerBronstein.Elementary.Algebraic
import RischTragerBronstein.Elementary.CommonExt
import RischTragerBronstein.Liouville.Strong
import RischTragerBronstein.Rational.IntegrableIn

/-!
# A verified change of variables on a radical curve

On `yⁿ = p(x)` let `U`, `V`, `C` be expressions in `x`, `y` (the new variable `u`, the new radical
`v` and `c = dx/du`), and `RX`, `RY` expressions in two variables with `x = RX(u, v)`,
`y = RY(u, v)`. `substCheck` verifies, by the zero test of the curve (`zeroE`):

* `c · u′ = 1`,
* `v^{n'} = p'(u)` (the new curve),
* `c · e = ∑_{j<n'} A_j(u)/D(u) · vʲ` (the integrand times `dx/du`, in canonical form on the new
  curve),
* `x = RX(u, v)`, `y = RY(u, v)` (the two function fields are the same).

**`kum_subst`**: then a decision that is correct for `∑ A_j/D · vʲ` on every realization of the
new curve (over constants containing a number field) is correct for `⟦e⟧` on every realization
of the old one. The proof rescales the derivation by `c` (`hasElementaryIntegral_rescale_iff`):
for `c · ∂`, `u` has derivative `1` and `(u, v)` is a realization of the new curve in the same
field. So the substitutions of the tool (parametrised conics inside a root, Möbius maps) are
checked inside the theorem, on the input tree.

`kumSupPtsSub_spec`, `kumSupMobSub_spec`: the number-field front ends after such a change of
variables.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

universe u

variable {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- `x ↦ U`, `y ↦ V` in an expression without `exp`, `log`. -/
def subst2 (U V : EE) : EE → EE
  | EE.x => U
  | EE.y => V
  | EE.cst c => EE.cst c
  | EE.add a b => EE.add (subst2 U V a) (subst2 U V b)
  | EE.mul a b => EE.mul (subst2 U V a) (subst2 U V b)
  | EE.neg a => EE.neg (subst2 U V a)
  | EE.inv a => EE.inv (subst2 U V a)
  | EE.exp _ => EE.cst 0
  | EE.log _ => EE.cst 0

/-- `∑_{j<k} A_j(U)/D(U) · Vʲ`. -/
def substSum (U V : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ) : ℕ → EE
  | 0 => EE.cst 0
  | k + 1 => EE.add (substSum U V A D k)
      (EE.mul (EE.mul (polyAt U (A.getD k [])) (EE.inv (polyAt U D))) (EE.pow V k))

/-- **The check of a change of variables** `(x, y) ↦ (u, v) = (U, V)`, `dx = C du`, onto
`v^{n'} = p'(u)`, with the canonical form `(A, D)` of `C · e` there. -/
def substCheck (n : ℕ) (p : CPoly ℚ) (ks : (m : ℕ) → KindC m) (e U V C RX RY : EE) (n' : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) : Bool :=
  !isZero p && U.nf && V.nf && C.nf && RX.nf && RY.nf &&
    zeroE n p ks (EE.sub (EE.mul C (dE n p U)) (EE.cst 1)) &&
    zeroE n p ks (EE.sub (EE.pow V n') (polyAt U p')) &&
    zeroE n p ks (EE.sub (EE.mul C e) (substSum U V A D n')) &&
    zeroE n p ks (EE.sub EE.x (subst2 U V RX)) &&
    zeroE n p ks (EE.sub EE.y (subst2 U V RY))

section Lemmas

variable {n : ℕ} {p : CPoly ℚ} (T : MTower (kumC n p) ks Cc L) (nodes : List EE)

lemma evE_pow (a : EE) : ∀ k : ℕ,
    evE (kumC n p) T nodes (EE.pow a k) = evE (kumC n p) T nodes a ^ k
  | 0 => by simp [EE.pow, evE]
  | k + 1 => by simp only [EE.pow, evE, evE_pow a k, pow_succ]

lemma evE_substSum (U V : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ) : ∀ k : ℕ,
    evE (kumC n p) T nodes (substSum U V A D k) = ∑ j ∈ Finset.range k,
      aeval (evE (kumC n p) T nodes U) (toPoly (A.getD j [])) /
        aeval (evE (kumC n p) T nodes U) (toPoly D) * evE (kumC n p) T nodes V ^ j
  | 0 => by simp [substSum, evE]
  | k + 1 => by
    simp only [substSum, evE, evE_substSum U V A D k, evE_polyAt, evE_pow, Finset.sum_range_succ,
      div_eq_mul_inv]

/-- The value of a substituted expression lies in `Cc(u, v)`. -/
lemma evE_subst2_mem (U V : EE) : ∀ r : EE, r.nf = true →
    evE (kumC n p) T nodes (subst2 U V r) ∈
      adjoin Cc ({evE (kumC n p) T nodes U} ∪ {evE (kumC n p) T nodes V} : Set L)
  | EE.x, _ => by
    simp only [subst2]
    exact subset_adjoin Cc _ (Or.inl rfl)
  | EE.y, _ => by
    simp only [subst2]
    exact subset_adjoin Cc _ (Or.inr rfl)
  | EE.cst c, _ => by
    simp only [subst2, evE]
    have := (adjoin Cc ({evE (kumC n p) T nodes U} ∪ {evE (kumC n p) T nodes V} : Set L)).algebraMap_mem
      ((c : ℚ) : Cc)
    rwa [map_ratCast] at this
  | EE.add a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp only [subst2, evE]
    exact add_mem (evE_subst2_mem U V a h.1) (evE_subst2_mem U V b h.2)
  | EE.mul a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp only [subst2, evE]
    exact mul_mem (evE_subst2_mem U V a h.1) (evE_subst2_mem U V b h.2)
  | EE.neg a, h => by
    simp only [EE.nf] at h
    simp only [subst2, evE]
    exact neg_mem (evE_subst2_mem U V a h)
  | EE.inv a, h => by
    simp only [EE.nf] at h
    simp only [subst2, evE]
    exact inv_mem (evE_subst2_mem U V a h)
  | EE.exp a, h => by simp [EE.nf] at h
  | EE.log a, h => by simp [EE.nf] at h

end Lemmas

/-- The step with the rescaled derivation `c ∂`, for an abstract field: `(u, v)` is a realization
of the new curve for `c ∂`, and `c f` is the canonical sum there. -/
theorem kum_subst_aux {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE' : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (M : CPoly ℚ) (ans : Bool)
    (hspec : ∀ (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
      [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
      (∀ c : Kc, c′ = 0) → ∀ (x y : E), x′ = 1 →
      y ^ n' = aeval x ((toPoly p').map (algebraMap ℚ Kc)) → (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) →
      (∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) →
      (ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n',
        aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j)))
    (hC : ∀ c : Kc, c′ = 0) (uu vv cc ff : E) (hcu : cc * uu′ = 1) (hcc0 : cc ≠ 0)
    (hy' : vv ^ n' = aeval uu ((toPoly p').map (algebraMap ℚ Kc)))
    (hsum : (∑ j ∈ Finset.range n',
      aeval uu ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval uu ((toPoly D).map (algebraMap ℚ Kc)) * vv ^ j) = cc * ff)
    (hgen2 : ∀ z : E, z ∈ Kc⟮uu⟯⟮vv⟯)
    (hCk : ∀ k : Kc, (algebraMap Kc E k)′ = 0)
    (ι : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) :
    ans = true ↔ HasElementaryIntegral ff := by
  have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE' cc) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE' cc) fun k ↦ by
      change cc * dE'.deriv (algebraMap Kc E k) = algebraMap Kc E k′
      rw [hC k, map_zero]
      have h0 : dE'.deriv (algebraMap Kc E k) = 0 := hCk k
      rw [h0, mul_zero]
  have key := @hspec Kc E _ _ _ _ (rescale dE' cc) hDA' _ _ hC uu vv
    (show (rescale dE' cc).deriv uu = 1 from hcu) hy' hgen2 (@ι)
  rw [hsum] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE' cc ff hcc0)

set_option maxHeartbeats 1600000 in
-- a long proof with two differential structures on the same field
/-- **A decision after a verified change of variables on the curve.** -/
theorem kum_subst (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (n' : ℕ) (p' : CPoly ℚ)
    (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hchk : substCheck n p (ksOf (kumC n p) e) e U V C RX RY n' p' A D = true)
    (hd : (kumRaw n p e).isSome = true)
    (M : CPoly ℚ) (hM : Irreducible (toPoly M)) (ans : Bool)
    (hspec : ∀ (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
      [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
      (∀ c : Kc, c′ = 0) → ∀ (x y : E), x′ = 1 →
      y ^ n' = aeval x ((toPoly p').map (algebraMap ℚ Kc)) → (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) →
      (∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) →
      (ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n',
        aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j)))
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  haveI : Fact (Irreducible (toPoly M)) := ⟨hM⟩
  -- the code of `e`, and the realization over constants containing the number field
  obtain ⟨AD0, hraw⟩ := Option.isSome_iff_exists.mp hd
  unfold kumRaw at hraw
  split_ifs at hraw with hn0
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hraw
  obtain ⟨L', _, _, _, T', ι, hn', hgen', hiff⟩ := T.exists_nf hn hgen M
  rw [← comp_spec (kumC n p) T e.nodesOf 0 T.mixHyp_zero.tr e c hc, hiff c,
    comp_spec (kumC n p) T' e.nodesOf 0 T'.mixHyp_zero.tr e c hc]
  -- the checks, in `L'`
  simp only [substCheck, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpz, hU⟩, hV⟩, hC⟩, hRX⟩, hRY⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hchk
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  set nodes := e.nodesOf with hnodes
  set uu := evE (kumC n p) T' nodes U with huu
  set vv := evE (kumC n p) T' nodes V with hvv
  set cc := evE (kumC n p) T' nodes C with hcc
  set ff := evE (kumC n p) T' nodes e with hff
  -- `c u′ = 1`
  have e1 := zeroE_spec n p _ h1 T' nodes
  simp only [EE.sub, evE] at e1
  rw [evE_dE n hn0 p hp T' nodes U hU] at e1
  have hcu : cc * uu′ = 1 := by
    have : cc * uu′ + -((1 : ℚ) : L') = 0 := e1
    rw [Rat.cast_one] at this
    linear_combination this
  have hcc0 : cc ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hcu; exact zero_ne_one hcu
  -- the new curve
  have e2 := zeroE_spec n p _ h2 T' nodes
  simp only [EE.sub, evE, evE_pow, evE_polyAt] at e2
  have hy' : vv ^ n' = aeval uu ((toPoly p').map (algebraMap ℚ (constants L'))) := by
    rw [aeval_map_algebraMap]
    linear_combination e2
  -- the integrand
  have e3 := zeroE_spec n p _ h3 T' nodes
  simp only [EE.sub, evE, evE_substSum] at e3
  have hsum : (∑ j ∈ Finset.range n',
      aeval uu ((toPoly (A.getD j [])).map (algebraMap ℚ (constants L'))) /
        aeval uu ((toPoly D).map (algebraMap ℚ (constants L'))) * vv ^ j) = cc * ff := by
    have : cc * ff = ∑ j ∈ Finset.range n',
        aeval uu (toPoly (A.getD j [])) / aeval uu (toPoly D) * vv ^ j := by
      linear_combination e3
    rw [this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
  -- the field is generated by `u`, `v`
  have e4 := zeroE_spec n p _ h4 T' nodes
  have e5 := zeroE_spec n p _ h5 T' nodes
  simp only [EE.sub, evE] at e4 e5
  have hxm : T'.S.x ∈ adjoin (constants L') ({uu} ∪ {vv} : Set L') := by
    have : T'.S.x = evE (kumC n p) T' nodes (subst2 U V RX) := by linear_combination e4
    rw [this]
    exact evE_subst2_mem T' nodes U V RX hRX
  have hym : T'.S.y ∈ adjoin (constants L') ({uu} ∪ {vv} : Set L') := by
    have : T'.S.y = evE (kumC n p) T' nodes (subst2 U V RY) := by linear_combination e5
    rw [this]
    exact evE_subst2_mem T' nodes U V RY hRY
  have hgen2 : ∀ z : L', z ∈ (constants L')⟮uu⟯⟮vv⟯ := by
    intro z
    have hz : z ∈ (constants L')⟮T'.S.x⟯⟮T'.S.y⟯ := hgen' z
    have hz' : z ∈ (adjoin ((constants L')⟮T'.S.x⟯) {T'.S.y}).restrictScalars (constants L') :=
      hz
    rw [adjoin_adjoin_left] at hz'
    have hle : adjoin (constants L') ({T'.S.x} ∪ {T'.S.y} : Set L') ≤
        adjoin (constants L') ({uu} ∪ {vv} : Set L') := by
      rw [adjoin_le_iff]
      rintro w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw]; exact hxm
      · rw [Set.mem_singleton_iff.mp hw]; exact hym
    have hz2 := hle hz'
    rw [← adjoin_adjoin_left] at hz2
    exact hz2
  -- the rescaled derivation `c ∂`
  have hCk : ∀ k : constants L', (algebraMap (constants L') L' k)′ = 0 := fun k ↦ by
    rw [deriv_algebraMap, T'.hC, map_zero]
  exact kum_subst_aux n' p' A D M ans hspec T'.hC uu vv cc ff hcu hcc0 hy' hsum hgen2 hCk ι

/-! ### The number-field front ends after a change of variables -/

/-- The checks of a change of variables, with the existence of the code of `e`. -/
def substOK (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (n' : ℕ) (p' : CPoly ℚ)
    (A : List (CPoly ℚ)) (D : CPoly ℚ) : Bool :=
  substCheck n p (ksOf (kumC n p) e) e U V C RX RY n' p' A D && (kumRaw n p e).isSome

/-- Poles at points with coordinates in the number field, on the new curve `v² = p'(u)`. -/
def kumHypPtsSub (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (p' : CPoly ℚ)
    (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if substOK n p e U V C RX RY 2 p' A D then hypPtsFront M p' A D B else none

/-- The same after a Möbius change of variable at `e₀` on the new curve. -/
def kumHypMobSub (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (p' : CPoly ℚ)
    (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if substOK n p e U V C RX RY 2 p' A D then hypMobFront M e₀ p' A D B else none

/-- Poles at points with coordinates in the number field, on the new curve `v^{n'} = p'(u)`. -/
def kumSupPtsSub (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (n' : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if substOK n p e U V C RX RY n' p' A D then supPtsFrontC M p' n' A D B else none

/-- The same after a Möbius change of variable at `e₀` on the new curve. -/
def kumSupMobSub (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (n' : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if substOK n p e U V C RX RY n' p' A D then supMobFrontA M e₀ p' n' A D B else none

theorem kumHypPtsSub_spec (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumHypPtsSub M n p e U V C RX RY p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumHypPtsSub at h
  split_ifs at h with hok
  rw [substOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold hypPtsFront at h; exact irred_of_dite h
  exact kum_subst n p e U V C RX RY 2 p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      hypPtsFront_specI hC x y hx M p' hy hg A D B (@ι0) ans h) T hn hgen

theorem kumHypMobSub_spec (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumHypMobSub M e₀ n p e U V C RX RY p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumHypMobSub at h
  split_ifs at h with hok
  rw [substOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold hypMobFront at h; exact irred_of_dite h
  exact kum_subst n p e U V C RX RY 2 p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      hypMobFront_specI hC x y hx M e₀ p' hy hg A D B (@ι0) ans h) T hn hgen

theorem kumSupPtsSub_spec (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (n' : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumSupPtsSub M n p e U V C RX RY n' p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumSupPtsSub at h
  split_ifs at h with hok
  rw [substOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold supPtsFrontC at h; exact irred_of_dite h
  exact kum_subst n p e U V C RX RY n' p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsFrontC_specI hC x y hx M p' n' hy hg A D B (@ι0) ans h) T hn hgen

theorem kumSupMobSub_spec (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RX RY : EE) (n' : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumSupMobSub M e₀ n p e U V C RX RY n' p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumSupMobSub at h
  split_ifs at h with hok
  rw [substOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold supMobFrontA at h; exact irred_of_dite h
  exact kum_subst n p e U V C RX RY n' p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supMobFrontA_specI hC x y hx M e₀ p' n' hy hg A D B (@ι0) ans h) T hn hgen

/-! ### A change of variables onto a quotient curve

The same when `x`, `y` are only algebraic over `Cc(u, v)` (`x^{kx}`, `y^{ky}` are rational in
`u`, `v`): the integrand `c · e` lives on the curve `v^{n'} = p'(u)`, of which the given curve is
a finite cover (the binomial substitution `u = y/x` on `yⁿ = a + b xⁿ`). The decision is made in
the differential subfield `Cc(u, v)` and transferred to the whole field, a finite extension
(`hasElementaryIntegral_elementary_iff`). -/

/-- Generation inside an intermediate field. -/
lemma mem_adjoin_sub {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E]
    (N : IntermediateField Kc E) (u v : E) (hu : u ∈ N) (hv : v ∈ N) (z : N)
    (hz : (z : E) ∈ adjoin Kc ({u} ∪ {v} : Set E)) :
    z ∈ adjoin Kc ({⟨u, hu⟩} ∪ {⟨v, hv⟩} : Set N) := by
  have hle : adjoin Kc ({u} ∪ {v} : Set E) ≤
      (adjoin Kc ({⟨u, hu⟩} ∪ {⟨v, hv⟩} : Set N)).map N.val := by
    rw [adjoin_le_iff]
    rintro w (hw | hw)
    · rw [Set.mem_singleton_iff.mp hw]
      exact ⟨⟨u, hu⟩, subset_adjoin Kc _ (Or.inl rfl), rfl⟩
    · rw [Set.mem_singleton_iff.mp hw]
      exact ⟨⟨v, hv⟩, subset_adjoin Kc _ (Or.inr rfl), rfl⟩
  obtain ⟨w, hw, hwz⟩ := hle hz
  have hwz' : w = z := Subtype.ext hwz
  rw [← hwz']
  exact hw

set_option maxHeartbeats 1600000 in
-- instances on a subfield
/-- The decision in the differential subfield `Kc(u, v)`, transferred to a finite extension. -/
theorem kum_quot_aux {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (M : CPoly ℚ) (ans : Bool)
    (hspec : ∀ (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
      [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
      (∀ c : Kc, c′ = 0) → ∀ (x y : E), x′ = 1 →
      y ^ n' = aeval x ((toPoly p').map (algebraMap ℚ Kc)) → (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) →
      (∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) →
      (ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n',
        aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j)))
    (hC : ∀ c : Kc, c′ = 0) (uu vv xx yy gg : E) (kx ky : ℕ) (hkx : 0 < kx) (hky : 0 < ky)
    (hu : uu′ = 1) (hv : vv′ ∈ adjoin Kc ({uu} ∪ {vv} : Set E))
    (hy' : vv ^ n' = aeval uu ((toPoly p').map (algebraMap ℚ Kc)))
    (hsum : (∑ j ∈ Finset.range n',
      aeval uu ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval uu ((toPoly D).map (algebraMap ℚ Kc)) * vv ^ j) = gg)
    (hx : xx ^ kx ∈ adjoin Kc ({uu} ∪ {vv} : Set E))
    (hyy : yy ^ ky ∈ adjoin Kc ({uu} ∪ {vv} : Set E))
    (hgen : ∀ z : E, z ∈ adjoin Kc ({xx} ∪ {yy} : Set E))
    (ι : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) :
    ans = true ↔ HasElementaryIntegral gg := by
  classical
  set N : IntermediateField Kc E := adjoin Kc ({uu} ∪ {vv} : Set E) with hN
  have huN : uu ∈ N := subset_adjoin Kc _ (Or.inl rfl)
  have hvN : vv ∈ N := subset_adjoin Kc _ (Or.inr rfl)
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set ({uu} ∪ {vv}) (by
      rintro w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw, hu]; exact one_mem _
      · rw [Set.mem_singleton_iff.mp hw]
        exact (le_sup_right : adjoin Kc ({uu} ∪ {vv} : Set E) ≤
          ⊥ ⊔ adjoin Kc ({uu} ∪ {vv} : Set E)) hv)
    rwa [bot_sup_eq] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  set u' : N := ⟨uu, huN⟩ with hu'def
  set v' : N := ⟨vv, hvN⟩ with hv'def
  have hu' : u'′ = 1 := Subtype.ext hu
  have hy'N : v' ^ n' = aeval u' ((toPoly p').map (algebraMap ℚ Kc)) := by
    apply (algebraMap N E).injective
    rw [map_pow, ← aeval_algebraMap_apply]
    exact hy'
  have hgenN : ∀ z : N, z ∈ Kc⟮u'⟯⟮v'⟯ := fun z ↦ by
    have hz := mem_adjoin_sub N uu vv huN hvN z z.2
    rw [← adjoin_adjoin_left] at hz
    exact hz
  have key := hspec Kc N hC u' v' hu' hy'N hgenN (@ι)
  set gN : N := ∑ j ∈ Finset.range n',
    aeval u' ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
      aeval u' ((toPoly D).map (algebraMap ℚ Kc)) * v' ^ j with hgN
  have hgNE : algebraMap N E gN = gg := by
    rw [hgN, map_sum, ← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_div₀, map_pow, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    rfl
  -- `E` is finite over `N`
  have hxi : IsIntegral N xx := IsIntegral.of_pow hkx (by
    have h1 : xx ^ kx = algebraMap N E ⟨xx ^ kx, hx⟩ := rfl
    rw [h1]; exact isIntegral_algebraMap)
  have hyi : IsIntegral N yy := IsIntegral.of_pow hky (by
    have h1 : yy ^ ky = algebraMap N E ⟨yy ^ ky, hyy⟩ := rfl
    rw [h1]; exact isIntegral_algebraMap)
  have htop : adjoin N ({xx} ∪ {yy} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : adjoin Kc ({xx} ∪ {yy} : Set E) ≤
        (adjoin N ({xx} ∪ {yy} : Set E)).restrictScalars Kc := by
      rw [adjoin_le_iff]
      exact fun w hw ↦ subset_adjoin N _ hw
    exact hle (hgen z)
  haveI : FiniteDimensional N E := by
    have h1 : FiniteDimensional N (adjoin N ({xx} ∪ {yy} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (fun w hw ↦ by
        rcases hw with hw | hw
        · rw [Set.mem_singleton_iff.mp hw]; exact hxi
        · rw [Set.mem_singleton_iff.mp hw]; exact hyi)
    rw [htop] at h1
    exact (IntermediateField.topEquiv (F := N) (E := E)).toLinearEquiv.finiteDimensional
  rw [key, ← hgNE]
  exact (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional gN).symm

/-- The step with the rescaled derivation, for a quotient curve. -/
theorem kum_quot_aux' {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE' : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (M : CPoly ℚ) (ans : Bool)
    (hspec : ∀ (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
      [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
      (∀ c : Kc, c′ = 0) → ∀ (x y : E), x′ = 1 →
      y ^ n' = aeval x ((toPoly p').map (algebraMap ℚ Kc)) → (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) →
      (∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) →
      (ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n',
        aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j)))
    (hC : ∀ c : Kc, c′ = 0) (uu vv xx yy cc ff : E) (kx ky : ℕ) (hkx : 0 < kx) (hky : 0 < ky)
    (hcu : cc * uu′ = 1) (hcc0 : cc ≠ 0)
    (hv : cc * vv′ ∈ adjoin Kc ({uu} ∪ {vv} : Set E))
    (hy' : vv ^ n' = aeval uu ((toPoly p').map (algebraMap ℚ Kc)))
    (hsum : (∑ j ∈ Finset.range n',
      aeval uu ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval uu ((toPoly D).map (algebraMap ℚ Kc)) * vv ^ j) = cc * ff)
    (hx : xx ^ kx ∈ adjoin Kc ({uu} ∪ {vv} : Set E))
    (hyy : yy ^ ky ∈ adjoin Kc ({uu} ∪ {vv} : Set E))
    (hgen : ∀ z : E, z ∈ adjoin Kc ({xx} ∪ {yy} : Set E))
    (hCk : ∀ k : Kc, (algebraMap Kc E k)′ = 0)
    (ι : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) :
    ans = true ↔ HasElementaryIntegral ff := by
  have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE' cc) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE' cc) fun k ↦ by
      change cc * dE'.deriv (algebraMap Kc E k) = algebraMap Kc E k′
      rw [hC k, map_zero]
      have h0 : dE'.deriv (algebraMap Kc E k) = 0 := hCk k
      rw [h0, mul_zero]
  have key := @kum_quot_aux Kc E _ _ _ _ (rescale dE' cc) hDA' _ _ n' p' A D M ans hspec hC
    uu vv xx yy (cc * ff) kx ky hkx hky (show (rescale dE' cc).deriv uu = 1 from hcu)
    (show (rescale dE' cc).deriv vv ∈ adjoin Kc ({uu} ∪ {vv} : Set E) from hv) hy' hsum hx hyy
    hgen (@ι)
  exact key.trans (hasElementaryIntegral_rescale_iff dE' cc ff hcc0)

/-- **The check of a change of variables onto a quotient curve**: as `substCheck`, with
`c · v′ = RV(u, v)` and `x^{kx} = RX(u, v)`, `y^{ky} = RY(u, v)` in place of the inverse
relations. -/
def quotCheck (n : ℕ) (p : CPoly ℚ) (ks : (m : ℕ) → KindC m) (e U V C RV RX RY : EE)
    (kx ky n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) : Bool :=
  !isZero p && U.nf && V.nf && C.nf && RV.nf && RX.nf && RY.nf && decide (0 < kx) &&
    decide (0 < ky) &&
    zeroE n p ks (EE.sub (EE.mul C (dE n p U)) (EE.cst 1)) &&
    zeroE n p ks (EE.sub (EE.pow V n') (polyAt U p')) &&
    zeroE n p ks (EE.sub (EE.mul C e) (substSum U V A D n')) &&
    zeroE n p ks (EE.sub (EE.mul C (dE n p V)) (subst2 U V RV)) &&
    zeroE n p ks (EE.sub (EE.pow EE.x kx) (subst2 U V RX)) &&
    zeroE n p ks (EE.sub (EE.pow EE.y ky) (subst2 U V RY))

set_option maxHeartbeats 1600000 in
-- a long proof with two differential structures on the same field
/-- **A decision after a verified change of variables onto a quotient curve.** -/
theorem kum_quot (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE) (kx ky n' : ℕ) (p' : CPoly ℚ)
    (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hchk : quotCheck n p (ksOf (kumC n p) e) e U V C RV RX RY kx ky n' p' A D = true)
    (hd : (kumRaw n p e).isSome = true)
    (M : CPoly ℚ) (hM : Irreducible (toPoly M)) (ans : Bool)
    (hspec : ∀ (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
      [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
      (∀ c : Kc, c′ = 0) → ∀ (x y : E), x′ = 1 →
      y ^ n' = aeval x ((toPoly p').map (algebraMap ℚ Kc)) → (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) →
      (∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) →
      (ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n',
        aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j)))
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  haveI : Fact (Irreducible (toPoly M)) := ⟨hM⟩
  obtain ⟨AD0, hraw⟩ := Option.isSome_iff_exists.mp hd
  unfold kumRaw at hraw
  split_ifs at hraw with hn0
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hraw
  obtain ⟨L', _, _, _, T', ι, hn', hgen', hiff⟩ := T.exists_nf hn hgen M
  rw [← comp_spec (kumC n p) T e.nodesOf 0 T.mixHyp_zero.tr e c hc, hiff c,
    comp_spec (kumC n p) T' e.nodesOf 0 T'.mixHyp_zero.tr e c hc]
  simp only [quotCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpz, hU⟩, hV⟩, hC⟩, hRV⟩, hRX⟩, hRY⟩, hkx⟩, hky⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩,
    h6⟩ := hchk
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  set nodes := e.nodesOf with hnodes
  set uu := evE (kumC n p) T' nodes U with huu
  set vv := evE (kumC n p) T' nodes V with hvv
  set cc := evE (kumC n p) T' nodes C with hcc
  set ff := evE (kumC n p) T' nodes e with hff
  have e1 := zeroE_spec n p _ h1 T' nodes
  simp only [EE.sub, evE] at e1
  rw [evE_dE n hn0 p hp T' nodes U hU] at e1
  have hcu : cc * uu′ = 1 := by
    have : cc * uu′ + -((1 : ℚ) : L') = 0 := e1
    rw [Rat.cast_one] at this
    linear_combination this
  have hcc0 : cc ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hcu; exact zero_ne_one hcu
  have e2 := zeroE_spec n p _ h2 T' nodes
  simp only [EE.sub, evE, evE_pow, evE_polyAt] at e2
  have hy' : vv ^ n' = aeval uu ((toPoly p').map (algebraMap ℚ (constants L'))) := by
    rw [aeval_map_algebraMap]
    linear_combination e2
  have e3 := zeroE_spec n p _ h3 T' nodes
  simp only [EE.sub, evE, evE_substSum] at e3
  have hsum : (∑ j ∈ Finset.range n',
      aeval uu ((toPoly (A.getD j [])).map (algebraMap ℚ (constants L'))) /
        aeval uu ((toPoly D).map (algebraMap ℚ (constants L'))) * vv ^ j) = cc * ff := by
    have : cc * ff = ∑ j ∈ Finset.range n',
        aeval uu (toPoly (A.getD j [])) / aeval uu (toPoly D) * vv ^ j := by
      linear_combination e3
    rw [this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
  -- `c v′`, `x^{kx}`, `y^{ky}` are rational in `u`, `v`
  have e4 := zeroE_spec n p _ h4 T' nodes
  simp only [EE.sub, evE] at e4
  rw [evE_dE n hn0 p hp T' nodes V hV] at e4
  have hv : cc * vv′ ∈ adjoin (constants L') ({uu} ∪ {vv} : Set L') := by
    have : cc * vv′ = evE (kumC n p) T' nodes (subst2 U V RV) := by linear_combination e4
    rw [this]
    exact evE_subst2_mem T' nodes U V RV hRV
  have e5 := zeroE_spec n p _ h5 T' nodes
  have e6 := zeroE_spec n p _ h6 T' nodes
  simp only [EE.sub, evE, evE_pow] at e5 e6
  have hx : T'.S.x ^ kx ∈ adjoin (constants L') ({uu} ∪ {vv} : Set L') := by
    have : T'.S.x ^ kx = evE (kumC n p) T' nodes (subst2 U V RX) := by linear_combination e5
    rw [this]
    exact evE_subst2_mem T' nodes U V RX hRX
  have hyy : T'.S.y ^ ky ∈ adjoin (constants L') ({uu} ∪ {vv} : Set L') := by
    have : T'.S.y ^ ky = evE (kumC n p) T' nodes (subst2 U V RY) := by linear_combination e6
    rw [this]
    exact evE_subst2_mem T' nodes U V RY hRY
  have hgenxy : ∀ z : L', z ∈ adjoin (constants L') ({T'.S.x} ∪ {T'.S.y} : Set L') := by
    intro z
    have hz : z ∈ (constants L')⟮T'.S.x⟯⟮T'.S.y⟯ := hgen' z
    have hz' : z ∈ (adjoin ((constants L')⟮T'.S.x⟯) {T'.S.y}).restrictScalars (constants L') :=
      hz
    rw [adjoin_adjoin_left] at hz'
    exact hz'
  have hCk : ∀ k : constants L', (algebraMap (constants L') L' k)′ = 0 := fun k ↦ by
    rw [deriv_algebraMap, T'.hC, map_zero]
  exact kum_quot_aux' n' p' A D M ans hspec T'.hC uu vv T'.S.x T'.S.y cc ff kx ky hkx hky hcu hcc0
    hv hy' hsum hx hyy hgenxy hCk ι

/-- The checks of a change of variables onto a quotient curve, with the code of `e`. -/
def quotOK (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE) (kx ky n' : ℕ) (p' : CPoly ℚ)
    (A : List (CPoly ℚ)) (D : CPoly ℚ) : Bool :=
  quotCheck n p (ksOf (kumC n p) e) e U V C RV RX RY kx ky n' p' A D && (kumRaw n p e).isSome

/-- Poles at points with coordinates in the number field, on the quotient curve. -/
def kumSupPtsQuot (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE) (kx ky n' : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if quotOK n p e U V C RV RX RY kx ky n' p' A D then supPtsFrontC M p' n' A D B else none

/-- The same after a Möbius change of variable at `e₀` on the quotient curve. -/
def kumSupMobQuot (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE)
    (kx ky n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if quotOK n p e U V C RV RX RY kx ky n' p' A D then supMobFrontA M e₀ p' n' A D B else none

theorem kumSupPtsQuot_spec (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE)
    (kx ky n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumSupPtsQuot M n p e U V C RV RX RY kx ky n' p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumSupPtsQuot at h
  split_ifs at h with hok
  rw [quotOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold supPtsFrontC at h; exact irred_of_dite h
  exact kum_quot n p e U V C RV RX RY kx ky n' p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsFrontC_specI hC x y hx M p' n' hy hg A D B (@ι0) ans h) T hn hgen

theorem kumSupMobQuot_spec (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE)
    (kx ky n' : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumSupMobQuot M e₀ n p e U V C RV RX RY kx ky n' p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumSupMobQuot at h
  split_ifs at h with hok
  rw [quotOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold supMobFrontA at h; exact irred_of_dite h
  exact kum_quot n p e U V C RV RX RY kx ky n' p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supMobFrontA_specI hC x y hx M e₀ p' n' hy hg A D B (@ι0) ans h) T hn hgen

/-- Poles at points with coordinates in the number field, `v² = p'(u)` of odd degree. -/
def kumHypPtsQuot (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE) (kx ky : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if quotOK n p e U V C RV RX RY kx ky 2 p' A D then hypPtsFront M p' A D B else none

/-- The same after a Möbius change of variable at `e₀`, `v² = p'(u)` of even degree. -/
def kumHypMobQuot (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE) (kx ky : ℕ)
    (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) : Option Bool :=
  if quotOK n p e U V C RV RX RY kx ky 2 p' A D then hypMobFront M e₀ p' A D B else none

theorem kumHypPtsQuot_spec (M : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE)
    (kx ky : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumHypPtsQuot M n p e U V C RV RX RY kx ky p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumHypPtsQuot at h
  split_ifs at h with hok
  rw [quotOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold hypPtsFront at h; exact irred_of_dite h
  exact kum_quot n p e U V C RV RX RY kx ky 2 p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      hypPtsFront_specI hC x y hx M p' hy hg A D B (@ι0) ans h) T hn hgen

theorem kumHypMobQuot_spec (M e₀ : CPoly ℚ) (n : ℕ) (p : CPoly ℚ) (e U V C RV RX RY : EE)
    (kx ky : ℕ) (p' : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) (ans : Bool)
    (h : kumHypMobQuot M e₀ n p e U V C RV RX RY kx ky p' A D B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumHypMobQuot at h
  split_ifs at h with hok
  rw [quotOK, Bool.and_eq_true] at hok
  have hM : Irreducible (toPoly M) := by unfold hypMobFront at h; exact irred_of_dite h
  exact kum_quot n p e U V C RV RX RY kx ky 2 p' A D hok.1 hok.2 M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      hypMobFront_specI hC x y hx M e₀ p' hy hg A D B (@ι0) ans h) T hn hgen

/-! ### A change of variables to a rational integrand

When `c · e` is a rational function `A(u)/D(u)` of the new variable alone (the binomial
substitution with an integral exponent, a rationalising substitution on a curve of genus `0`),
`e` has an elementary integral: no decision is left. -/

/-- A rational function of `u`, `u′ = 1`, in any differential field. -/
theorem kum_rat_aux {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (A D : CPoly ℚ) (hD : toPoly D ≠ 0) (hC : ∀ c : Kc, c′ = 0) (uu gg : E) (hu : uu′ = 1)
    (hsum : gg * aeval uu (toPoly D) = aeval uu (toPoly A)) : HasElementaryIntegral gg := by
  have htr : Transcendental Kc uu :=
    transcendental_of_deriv_ne_zero hC (by rw [hu]; exact one_ne_zero)
  have hD' : (toPoly D).map (algebraMap ℚ Kc) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD
  have hDu : aeval uu ((toPoly D).map (algebraMap ℚ Kc)) ≠ 0 := fun h ↦ htr ⟨_, hD', h⟩
  have h := hasElementaryIntegral_rational_in hC uu hu ((toPoly A).map (algebraMap ℚ Kc))
    ((toPoly D).map (algebraMap ℚ Kc)) hD' 0
  rw [map_zero, zero_add] at h
  have e : gg = aeval uu ((toPoly A).map (algebraMap ℚ Kc)) /
      aeval uu ((toPoly D).map (algebraMap ℚ Kc)) := by
    rw [eq_div_iff hDu, aeval_map_algebraMap, aeval_map_algebraMap]
    exact hsum
  rw [e]
  exact h

/-- The same for the derivation rescaled by `c`. -/
theorem kum_rat_aux' {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE' : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (A D : CPoly ℚ) (hD : toPoly D ≠ 0) (hC : ∀ c : Kc, c′ = 0) (uu cc ff : E)
    (hcu : cc * uu′ = 1) (hcc0 : cc ≠ 0)
    (hsum : cc * ff * aeval uu (toPoly D) = aeval uu (toPoly A))
    (hCk : ∀ k : Kc, (algebraMap Kc E k)′ = 0) : HasElementaryIntegral ff := by
  have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE' cc) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE' cc) fun k ↦ by
      change cc * dE'.deriv (algebraMap Kc E k) = algebraMap Kc E k′
      rw [hC k, map_zero]
      have h0 : dE'.deriv (algebraMap Kc E k) = 0 := hCk k
      rw [h0, mul_zero]
  have key := @kum_rat_aux Kc E _ _ _ _ (rescale dE' cc) hDA' _ _ A D hD hC uu (cc * ff)
    (show (rescale dE' cc).deriv uu = 1 from hcu) hsum
  exact (hasElementaryIntegral_rescale_iff dE' cc ff hcc0).mp key

/-- **The check of a change of variables to a rational integrand**: `c u′ = 1` and
`c · e · D(u) = A(u)`, by the zero test of the curve. -/
def ratSubCheck (n : ℕ) (p : CPoly ℚ) (ks : (m : ℕ) → KindC m) (e U C : EE)
    (A D : CPoly ℚ) : Bool :=
  decide (0 < n) && !isZero p && !isZero D && U.nf && C.nf &&
    zeroE n p ks (EE.sub (EE.mul C (dE n p U)) (EE.cst 1)) &&
    zeroE n p ks (EE.sub (EE.mul (EE.mul C e) (polyAt U D)) (polyAt U A))

/-- **An integrand that a verified change of variables makes rational is elementary**, on every
realization of the curve. -/
theorem kum_ratSub (n : ℕ) (p : CPoly ℚ) (e U C : EE) (A D : CPoly ℚ)
    (hchk : ratSubCheck n p ks e U C A D = true)
    (T : MTower (kumC n p) ks Cc L) (nodes : List EE) :
    HasElementaryIntegral (evE (kumC n p) T nodes e) := by
  simp only [ratSubCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hn0, hpz⟩, hDz⟩, hU⟩, -⟩, h1⟩, h2⟩ := hchk
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  set uu := evE (kumC n p) T nodes U with huu
  set cc := evE (kumC n p) T nodes C with hcc
  set ff := evE (kumC n p) T nodes e with hff
  have e1 := zeroE_spec n p _ h1 T nodes
  simp only [EE.sub, evE] at e1
  rw [evE_dE n hn0 p hp T nodes U hU] at e1
  have hcu : cc * uu′ = 1 := by
    have : cc * uu′ + -((1 : ℚ) : L) = 0 := e1
    rw [Rat.cast_one] at this
    linear_combination this
  have hcc0 : cc ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hcu; exact zero_ne_one hcu
  have e2 := zeroE_spec n p _ h2 T nodes
  simp only [EE.sub, evE, evE_polyAt] at e2
  have hsum : cc * ff * aeval uu (toPoly D) = aeval uu (toPoly A) := by
    linear_combination e2
  have hCk : ∀ k : Cc, (algebraMap Cc L k)′ = 0 := fun k ↦ by
    rw [deriv_algebraMap, T.hC, map_zero]
  exact kum_rat_aux' A D hD T.hC uu cc ff hcu hcc0 hsum hCk

/-- The decision "elementary" after a change of variables to a rational integrand. -/
def kumRatSub (n : ℕ) (p : CPoly ℚ) (e U C : EE) (A D : CPoly ℚ) : Option Bool :=
  if ratSubCheck n p (ksOf (kumC n p) e) e U C A D then some true else none

theorem kumRatSub_spec (n : ℕ) (p : CPoly ℚ) (e U C : EE) (A D : CPoly ℚ) (ans : Bool)
    (h : kumRatSub n p e U C A D = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumRatSub at h
  split_ifs at h with hok
  obtain rfl := Option.some.inj h
  exact ⟨fun _ ↦ kum_ratSub n p e U C A D hok T e.nodesOf, fun _ ↦ rfl⟩

end Curves.MT.Front
