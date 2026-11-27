import RischTragerBronstein.Mixed.KumPoles
import RischTragerBronstein.Mixed.KumRootSum
import RischTragerBronstein.Elementary.Rescale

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

end Curves.MT.Front
