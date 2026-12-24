import RischTragerBronstein.Mixed.KRed212

/-!
# (a221) The reading on the radical of lower order has the value of the input

a212's `Uni.KR212.kredRead` rewrites a sum `∑ Rⱼ(x) yʲ`, `y = root(n, G)`, on the radical of
lower order `v = y^d/ρ(x)`, `v^{n′} = G₁(x)`, as an expression with the one node
`root(n′, G₁)`; `kredD_ok` proves that a correct decider is correct on the reading. Its proof
contains, without stating it, that the reading is realized in every model of the input with the
value of the input. That statement is what an antiderivative printed for the reading needs:

* **`kredRead_real`**: in every model `(x, ρ)` of `e`, with `v := ρ(root(n, g))^d/ρ₀(x)`, the
  reading `e′` is realized by `fun _ ↦ v` and `val e′ = val e`. So a function whose derivative is
  the value of the reading (a certified antiderivative of the reading, `v` its radical) has
  derivative the value of the input.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad EigU

namespace KR221

open KR212

universe u

set_option maxHeartbeats 1600000 in
-- the first half of the proof of `KR212.kredD_ok`, stated
/-- **The reading of `kredRead` is realized in every model of the input, with its value.** -/
theorem kredRead_real {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    {e e' : UE} (he' : kredRead e = some e') (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ∃ v : E, Realizes x (fun _ ↦ v) e' ∧ UE.val x (fun _ ↦ v) e' = UE.val x ρ e := by
  classical
  unfold kredRead at he'
  split at he'
  · next n g hhead =>
    split_ifs at he' with hN
    obtain ⟨p, hp, he'⟩ := Option.bind_eq_some_iff.mp he'
    split_ifs at he' with hc
    obtain ⟨ts0, hts0, he'⟩ := Option.bind_eq_some_iff.mp he'
    obtain ⟨⟨d, n', ρ₀, G₁⟩, hdat, rfl⟩ := Option.map_eq_some_iff.mp he'
    obtain ⟨hGe, hρ0, hd, hdn, hn2, hdiv⟩ := kredData_spec hdat
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
    obtain ⟨hp0, hn⟩ := hc
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦
      Curves.MT.Front.P_ne_zero hC x hx q hq
    have hy : ρ (.root n g) ^ n = P x p :=
      (hR.1 _ _ (hmem _ (List.mem_singleton.mpr rfl))).trans (polyOf_val x ρ _ p hp)
    have hy0 : ρ (.root n g) ≠ 0 := fun h0 ↦ hP p hp0 (by rw [← hy, h0, zero_pow hn])
    have hPρ : P x ρ₀ ≠ 0 := hP ρ₀ hρ0
    have hpc : ∀ k : ℕ, P x (EigU.powC ρ₀ k) = P x ρ₀ ^ k := fun k ↦ by simp [P]
    have hGe' : P x p = P x ρ₀ ^ n' * P x G₁ := by
      have h1 := (beq_iff _ _).mp hGe
      rw [← hpc, ← P_mul]
      simp only [P]
      rw [h1]
    obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.root n g) ^ d / P x ρ₀ := ⟨_, rfl⟩
    have hv : v ^ n' = P x G₁ := by
      rw [hvdef, div_pow, ← pow_mul, hdn, hy, hGe']
      field_simp
    dsimp only
    obtain ⟨w, hwdef⟩ : ∃ w : UE, w = UE.root n' (hornU G₁) := ⟨_, rfl⟩
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ v := ⟨_, rfl⟩
    have hwn : ∀ s ∈ w.nodes, s = w := by
      intro s hs
      rw [hwdef] at hs ⊢
      simpa [UE.nodes, hornU_nodes] using hs
    have hnodes : ∀ s ∈ (UE.add (sumU (((ts0.map (normT n p)).map (redT d ρ₀)).map (termU w)))
        (.mul (.cst 0) w)).nodes, s = w := by
      intro s hs
      simp only [UE.nodes, List.mem_append, List.nil_append] at hs
      rcases hs with hs | hs
      · obtain ⟨t, ht, hst⟩ := sumU_nodes _ s hs
        obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
        exact hwn s (termU_nodes w t' s hst)
      · exact hwn s hs
    rw [← hwdef]
    refine ⟨v, ?_⟩
    rw [← hρ']
    set e' := UE.add (sumU (((ts0.map (normT n p)).map (redT d ρ₀)).map (termU w)))
      (.mul (.cst 0) w) with he'def
    have hR' : Realizes x ρ' e' := by
      refine ⟨fun k b hk ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun q hq ↦ ?_⟩
      · have h1 := hnodes _ hk
        rw [hwdef] at h1
        injection h1 with h2 h3
        subst h2 h3
        rw [hornU_val, hρ']
        exact hv
      · have h1 := hnodes _ hb
        rw [hwdef] at h1
        cases h1
      · have h1 := hnodes _ hb
        rw [hwdef] at h1
        cases h1
      · have h1 := hnodes _ hb
        rw [hwdef] at h1
        cases h1
      · have h1 := hnodes _ hq
        rw [hwdef] at h1
        cases h1
    have hw : UE.val x ρ' w = v := by rw [hwdef, hρ']; rfl
    have hsum : ∀ ts : List (ℕ × CPoly ℚ × CPoly ℚ), (∀ t ∈ ts, d ∣ t.1) →
        (ts.map fun t ↦ fr x t.2 * ρ (.root n g) ^ t.1).sum =
        ((ts.map (redT d ρ₀)).map fun t ↦ fr x t.2 * v ^ t.1).sum := by
      intro ts hts
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
      obtain ⟨k, hk⟩ := hts t ht
      simp only [Function.comp, redT, fr, hk, Nat.mul_div_cancel_left k hd, P_mul, hpc]
      rw [hvdef, div_pow, ← pow_mul]
      field_simp
    have hL : ∀ L : List (ℕ × CPoly ℚ × CPoly ℚ),
        ((L.map (termU w)).map (UE.val x ρ')).sum = (L.map fun t ↦ fr x t.2 * v ^ t.1).sum := by
      intro L
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
      change UE.val x ρ' (termU w t) = _
      rw [termU_val, hw]
    have hval : UE.val x ρ' e' = UE.val x ρ e := by
      rw [he'def]
      simp only [UE.val, Rat.cast_zero, zero_mul, add_zero]
      rw [sumU_val, hL, summands_val x ρ e, readAll_val x ρ hP (n, g) hy0 _ ts0 hts0,
        ← norm_sum x (ρ (.root n g)) n hn p hy hy0 ts0, hsum _ hdiv]
    exact ⟨hR', hval⟩
  · cases he'

/-! ### The readings used by a decision of `uDecideKRT` (for the text; not trusted) -/

/-- The data `(d, n′, ρ, G₁)` of the reading of `kredRead e`, with `n` and the radicand
(not trusted). -/
def kredInfo (e : UE) : Option (ℕ × CPoly ℚ × ℕ × ℕ × CPoly ℚ × CPoly ℚ) :=
  match e.nodes.head? with
  | some (.root n g) =>
    (polyOf g).bind fun p ↦
      (readAll (n, g) (summands e)).bind fun ts0 ↦
        (kredData n p (ts0.map (normT n p))).map fun D ↦ (n, p, D)
  | _ => none

/-- The expression that `radPolyNorm D e` hands to `D` (a rational radicand normalized), with
`(n, a, r₀, sn, sd)`: `root(n, a) = root(n, r₀) sn/sd` (not trusted). -/
def normRead (e : UE) : Option (UE × ℕ × UE × CPoly ℚ × CPoly ℚ × CPoly ℚ) :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    match ratOf a with
    | some ND =>
      let F := trim (CPoly.mul ND.1 (cpowN ND.2 (n - 1)))
      let sr := Curves.MT.Front.KS.rootSplit n F
      if (polyOf a).isNone || (trim sr.2).length > 1 || (trim sr.2).headD 1 ≠ 1 then
        (rnSig (.root n a) (rnT n (trim sr.1) (trim sr.2) (trim ND.2)) e).map fun e' ↦
          (e', n, a, trim sr.1, trim sr.2, trim ND.2)
      else none
    | none => none
  | _ => none

/-- A reading used by the decision: the part `src` of the input, the normalization of its
rational radicand if one was made, the reading on the radical of lower order if one was made,
and the expression `leaf` handed to the inner decider. Not trusted. -/
structure Leaf where
  /-- the part of the input -/
  src : UE
  /-- the normalization `root(n, a) = root(n, r₀) sn/sd` -/
  norm : Option (ℕ × UE × CPoly ℚ × CPoly ℚ × CPoly ℚ)
  /-- the data of `kredRead`: `(n, G, d, n′, ρ, G₁)` -/
  red : Option (ℕ × CPoly ℚ × ℕ × ℕ × CPoly ℚ × CPoly ℚ)
  /-- the expression decided -/
  leaf : UE

/-- The reading that `uDecideKR D` decides `e` on (the order of `uDecideKR`). Not trusted. -/
def krLeaf (D : UE → Option Bool) (e : UE) : Option Leaf :=
  if (kredD D e).isSome then (kredRead e).map fun u ↦ ⟨e, none, kredInfo e, u⟩
  else if (radPolyNorm (fun u ↦ (kredD D u).orElse fun _ ↦ D u) e).isSome then
    (normRead e).bind fun r ↦
      if (kredD D r.1).isSome then (kredRead r.1).map fun u ↦ ⟨e, some r.2, kredInfo r.1, u⟩
      else some ⟨e, some r.2, none, r.1⟩
  else some ⟨e, none, none, e⟩

/-- The readings of the classes that `uDecideKMix D k` splits off, and of the class left (the
order of `uDecideKMix`). Not trusted. -/
def kmixLeaves (D : UE → Option Bool) : ℕ → UE → Option (List Leaf)
  | 0, e => (krLeaf D e).map fun l ↦ [l]
  | k + 1, e =>
    if (uDecideKR D e).isSome then (krLeaf D e).map fun l ↦ [l]
    else
      match (eigMasks e).find? fun m ↦
          (ES.exactSplit (uDecideKR D) (uDecideKMix D k) m e).isSome with
      | some m =>
        (krLeaf D (ES.ovU (ES.splitM e m).1)).bind fun a ↦
          (kmixLeaves D k (ES.ovU (ES.splitM e m).2.1)).map fun r ↦ a :: r
      | none => none

end KR221

end Uni
