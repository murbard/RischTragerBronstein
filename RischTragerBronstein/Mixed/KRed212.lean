import RischTragerBronstein.Mixed.EigRed193
import RischTragerBronstein.Mixed.UnifiedSub
import RischTragerBronstein.Mixed.LinRadMob
import RischTragerBronstein.Mixed.UnifiedRadMobQ
import RischTragerBronstein.Mixed.Where202

/-!
# (a212) Eigen-terms on `yⁿ = G` read on the radical of lower order, decided by any decider

a193's `uDecideEigRed` reads a sum `∑ Rⱼ(x) yʲ` on `yⁿ = G(x)` on the radical of lower order
`v = y^d/ρ(x)`, `v^{n'} = G₁(x)` (`d = gcd(n, j, …)`, `n' = n/d`, `G = ρ^{n'} G₁` checked), and
decides it there by a189's eigenfunction theorem, which needs `EigCurve.HJ` on the reduced curve:
no pole outside the zeros of `G₁`, `n' ∤ deg G₁`. Here the reading is an expression of `Uni.UE`
with the one node `root(n', G₁)`, handed to **any** correct decider `D` (`UOK D`):

  `root(x²(x + 1)³, 6)³/(x + 2) = x (x + 1) √(x + 1)/(x + 2)` (a Möbius radical, rational
  after `w = √(x + 1)`), `root(x²(x + 1)³(x + 2), 6)³ = x (x + 1) √((x + 1)(x + 2))` (Euler).

* `hornU`, `powU`, `fracU`, `termU`, `sumU`: the reading, built as an expression;
* `kredRead e`: the reading (`none` unless `e` is a sum of terms `R(x) root(n, g)^e`, `g` a
  nonzero polynomial, and the reduction changes something: `d > 1` or `ρ ≠ 1`);
* **`kredD_ok : UOK D → UOK (kredD D)`**: `ρ′ := (· ↦ v)` realizes the reading in every model
  of the input, its value is the input's, and the field `Kc(x, y)` of the input is generated over
  the field `Kc(x, v)` of the reading by `y`, a root of `y^d = ρ v` (`subG_spec`, the root case:
  a finite extension, `hasElementaryIntegral_elementary_iff`);
* `uDecideKR D` (**`uDecideKR_ok`**): `kredD D`, else a rational radicand normalized first
  (`radPolyNorm`, `root((x + 1)³/x², 6)³`), else `D` itself;
* `uDecideKMix D k` (**`uDecideKMix_ok`**): a sum over several classes of exponents (several
  radicals of lower order): a class decided elementary is split off (a183's `ES.exactSplitL`),
  as a193's `uDecideEigMix`, with `uDecideKR D` for each class;
* `krInner search cert` (**`krInner_ok`**): the decider used by the tool: a189/a193's eigen
  deciders (`eigD`), then the Möbius/Chebyshev/Kummer front end `mobInnerD`, then `uDecideRQM`
  (a radical of `c ∏ qᵢ^{eᵢ}` with a Möbius normal form computed by the library);
* `uDecideKRT search cert` (**`uDecideKRT_ok`**): `uDecideKMix (krInner search cert) 6`;
* `expOf`, `powGate`: not trusted, the gate of the tool's route (some summand a power
  `root(n, g)^j` with `n ∤ j`, `gcd(j, n) > 1`);
* `uDecideKRT_correct`, `uDecideEigSum_correct`: the shape `UCorrect` of the curve front end
  (`radDecideD_spec`: the `where` form `y^3/(x + 2) where y^6 = x^2 (x + 1)^3`).

No root of unity and no branch is chosen: `v` is defined from `y`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad EigU

namespace KR212

/-! ### The reading as an expression -/

/-- A polynomial as an expression (Horner; zero coefficients skipped). -/
def hornU : CPoly ℚ → UE
  | [] => .cst 0
  | [a] => .cst a
  | a :: b :: l =>
    if a = 0 then .mul .x (hornU (b :: l)) else .add (.cst a) (.mul .x (hornU (b :: l)))

/-- `wᵏ` (`w` itself for `k = 1`). -/
def powU (w : UE) : ℕ → UE
  | 0 => .cst 1
  | 1 => w
  | k + 2 => .mul (powU w (k + 1)) w

/-- A fraction `R.1/R.2` (`R.1` when `R.2 = 1`). -/
def fracU (R : CPoly ℚ × CPoly ℚ) : UE :=
  if R.2 = [1] then hornU R.1 else .mul (hornU R.1) (.inv (hornU R.2))

/-- `R(x) · wᵏ`. -/
def termU (w : UE) (t : ℕ × CPoly ℚ × CPoly ℚ) : UE :=
  if t.1 = 0 then fracU t.2 else .mul (fracU t.2) (powU w t.1)

/-- A sum. -/
def sumU : List UE → UE
  | [] => .cst 0
  | [a] => a
  | a :: b :: l => .add a (sumU (b :: l))

lemma hornU_nodes : ∀ l : CPoly ℚ, (hornU l).nodes = []
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    unfold hornU
    split_ifs <;> simp [UE.nodes, hornU_nodes (b :: l)]

lemma powU_nodes (w : UE) : ∀ (k : ℕ), ∀ s ∈ (powU w k).nodes, s ∈ w.nodes
  | 0 => by simp [powU, UE.nodes]
  | 1 => fun s hs ↦ by simpa [powU] using hs
  | k + 2 => by
    intro s hs
    simp only [powU, UE.nodes, List.mem_append] at hs
    rcases hs with hs | hs
    · exact powU_nodes w (k + 1) s hs
    · exact hs

lemma fracU_nodes (R : CPoly ℚ × CPoly ℚ) : (fracU R).nodes = [] := by
  unfold fracU
  split_ifs <;> simp [UE.nodes, hornU_nodes]

lemma termU_nodes (w : UE) (t : ℕ × CPoly ℚ × CPoly ℚ) : ∀ s ∈ (termU w t).nodes, s ∈ w.nodes := by
  intro s hs
  unfold termU at hs
  split_ifs at hs
  · rw [fracU_nodes] at hs
    cases hs
  · simp only [UE.nodes, fracU_nodes, List.nil_append] at hs
    exact powU_nodes w t.1 s hs

lemma sumU_nodes : ∀ (l : List UE), ∀ s ∈ (sumU l).nodes, ∃ t ∈ l, s ∈ t.nodes
  | [] => by simp [sumU, UE.nodes]
  | [a] => fun s hs ↦ ⟨a, List.mem_singleton_self a, by simpa [sumU] using hs⟩
  | a :: b :: l => by
    intro s hs
    simp only [sumU, UE.nodes, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ⟨a, List.mem_cons_self, hs⟩
    · obtain ⟨t, ht, hst⟩ := sumU_nodes (b :: l) s hs
      exact ⟨t, List.mem_cons_of_mem _ ht, hst⟩

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma hornU_val : ∀ l : CPoly ℚ, UE.val x ρ (hornU l) = P x l
  | [] => by simp [hornU, UE.val, P_nil]
  | [a] => by simp [hornU, UE.val, P_cst]
  | a :: b :: l => by
    rw [cheb_P_cons_C]
    unfold hornU
    split_ifs with ha
    · simp only [UE.val, hornU_val (b :: l), ha, Rat.cast_zero, zero_add]
    · simp only [UE.val, hornU_val (b :: l)]

lemma powU_val (w : UE) : ∀ k : ℕ, UE.val x ρ (powU w k) = UE.val x ρ w ^ k
  | 0 => by simp [powU, UE.val]
  | 1 => by simp [powU]
  | k + 2 => by
    simp only [powU, UE.val]
    rw [powU_val w (k + 1), ← pow_succ]

lemma fracU_val (R : CPoly ℚ × CPoly ℚ) : UE.val x ρ (fracU R) = fr x R := by
  unfold fracU fr
  split_ifs with h
  · rw [hornU_val, h, P_one, div_one]
  · simp only [UE.val, hornU_val, div_eq_mul_inv]

lemma termU_val (w : UE) (t : ℕ × CPoly ℚ × CPoly ℚ) :
    UE.val x ρ (termU w t) = fr x t.2 * UE.val x ρ w ^ t.1 := by
  unfold termU
  split_ifs with h
  · rw [fracU_val, h, pow_zero, mul_one]
  · simp only [UE.val, fracU_val, powU_val]

lemma sumU_val : ∀ l : List UE, UE.val x ρ (sumU l) = (l.map (UE.val x ρ)).sum
  | [] => by simp [sumU, UE.val]
  | [a] => by simp [sumU]
  | a :: b :: l => by
    simp only [sumU, UE.val]
    rw [sumU_val (b :: l)]
    rfl

end Val

/-! ### The reading -/

/-- The data of the reduction of `∑ (Rⱼ) yʲ` on `yⁿ = G` (checked): `(d, n', ρ, G₁)`. -/
def kredData (n : ℕ) (p : CPoly ℚ) (ts : List (ℕ × CPoly ℚ × CPoly ℚ)) :
    Option (ℕ × ℕ × CPoly ℚ × CPoly ℚ) :=
  if beq p (mul (EigU.powC (redProp (n / redD n ts) p).1 (n / redD n ts))
        (redProp (n / redD n ts) p).2) &&
      !isZero (redProp (n / redD n ts) p).1 && decide (0 < redD n ts) &&
      decide (redD n ts * (n / redD n ts) = n) && decide (2 ≤ n / redD n ts) &&
      ts.all (fun t ↦ decide (redD n ts ∣ t.1)) &&
      (decide (1 < redD n ts) || !beq (trim (redProp (n / redD n ts) p).1) [1]) then
    some (redD n ts, n / redD n ts, (redProp (n / redD n ts) p).1, (redProp (n / redD n ts) p).2)
  else none

lemma kredData_spec {n : ℕ} {p : CPoly ℚ} {ts : List (ℕ × CPoly ℚ × CPoly ℚ)}
    {d n' : ℕ} {ρ₀ G₁ : CPoly ℚ} (h : kredData n p ts = some (d, n', ρ₀, G₁)) :
    beq p (mul (EigU.powC ρ₀ n') G₁) = true ∧ isZero ρ₀ = false ∧ 0 < d ∧ d * n' = n ∧ 2 ≤ n' ∧
      ∀ t ∈ ts, d ∣ t.1 := by
  unfold kredData at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hGe, hρ0⟩, hd⟩, hdn⟩, hn2⟩, hdiv⟩, -⟩ := hc
  exact ⟨hGe, hρ0, hd, hdn, hn2, hdiv⟩

/-- **The reading on the radical of lower order**: `e = ∑ Rⱼ(x) yʲ`, `y = root(n, g)` its only
node, becomes `∑ Rⱼ ρ^{j/d} v^{j/d} + 0 · v`, `v = root(n', G₁)` its only node. -/
def kredRead (e : UE) : Option UE :=
  match e.nodes.head? with
  | some (.root n g) =>
    if nodesIn e [.root n g] = true then
      (polyOf g).bind fun p ↦
        if isZero p || n == 0 then none
        else (readAll (n, g) (summands e)).bind fun ts0 ↦
          (kredData n p (ts0.map (normT n p))).map fun D ↦
            .add (sumU (((ts0.map (normT n p)).map (redT D.1 D.2.2.1)).map
                (termU (.root D.2.1 (hornU D.2.2.2)))))
              (.mul (.cst 0) (.root D.2.1 (hornU D.2.2.2)))
    else none
  | _ => none

/-- **A decider on the reading.** -/
def kredD (D : UE → Option Bool) (e : UE) : Option Bool := (kredRead e).bind D

set_option maxHeartbeats 3200000 in
-- the reading, its realization, the transfer by `subG_spec`
/-- **A correct decider is correct on the reading.** -/
theorem kredD_ok {D : UE → Option Bool} (hD : UOK D) : UOK (kredD D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  classical
  obtain ⟨e', he', hD'⟩ := Option.bind_eq_some_iff.mp h
  unfold kredRead at he'
  split at he'
  · next n g hhead =>
    split_ifs at he' with hN
    obtain ⟨p, hp, he'⟩ := Option.bind_eq_some_iff.mp he'
    split_ifs at he' with hc
    obtain ⟨ts0, hts0, he'⟩ := Option.bind_eq_some_iff.mp he'
    obtain ⟨⟨d, n', ρ₀, G₁⟩, hdat, rfl⟩ := Option.map_eq_some_iff.mp he'
    dsimp only at hD'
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
    have hyd : ρ (.root n g) ^ d = P x ρ₀ * v := by
      rw [hvdef]
      field_simp
    -- the node of the reading and its value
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
    have hwmem : w ∈ (UE.add (sumU (((ts0.map (normT n p)).map (redT d ρ₀)).map (termU w)))
        (.mul (.cst 0) w)).nodes := by
      rw [hwdef]
      simp [UE.nodes, hornU_nodes]
    rw [← hwdef] at hD'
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
    have hk : rootsPos e' = true := by
      unfold rootsPos
      rw [List.all_eq_true]
      intro s hs
      rw [hnodes s hs, hwdef]
      change (n' != 0) = true
      simp only [bne_iff_ne, ne_eq]
      omega
    -- the value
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
    -- the field of the input over the field of the reading: `y^d = ρ₀ v`
    obtain ⟨S, hS⟩ : ∃ S : Set E, S = insert x (ρ' '' {s | s ∈ e'.nodes}) := ⟨_, rfl⟩
    have hxS : x ∈ adjoin Kc S := subset_adjoin Kc _ (by rw [hS]; exact Set.mem_insert _ _)
    have hvS : v ∈ adjoin Kc S := subset_adjoin Kc _ (by
      rw [hS]
      exact Set.mem_insert_of_mem _ ⟨w, hwmem, by rw [hρ']⟩)
    have hPS : P x ρ₀ ∈ adjoin Kc S := by
      rw [← hornU_val x ρ' ρ₀]
      exact val_mem_of_nodes x ρ' _ hxS (hornU ρ₀) (by rw [hornU_nodes]; intro s hs; cases hs)
    have ha : P x ρ₀ * v ∈ adjoin Kc (insert x (ρ' '' {s | s ∈ e'.nodes})) := by
      rw [← hS]
      exact mul_mem hPS hvS
    have hgen : ∀ z : E,
        z ∈ adjoin Kc (insert (ρ (.root n g)) (insert x (ρ' '' {s | s ∈ e'.nodes}))) := by
      intro z
      exact gen_mono hG [.root n g] hsub _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (fun s hs ↦ by rw [List.mem_singleton.mp hs]; exact Set.mem_insert _ _) z
    rw [← hval]
    exact subG_spec e' ans (hD e' ans hD') hk hC hconst x ρ' hx hR' (ρ (.root n g)) (P x ρ₀ * v) ha
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, hyd⟩)))) hgen
  · cases he'

/-! ### Deciders -/

/-- **The reading, else a rational radicand normalized first** (`radPolyNorm`), then the
reading or `D` itself; else `D` on `e` (a class that needs no reduction: `root(x²(x + 1)³, 6)`). -/
def uDecideKR (D : UE → Option Bool) (e : UE) : Option Bool :=
  ((kredD D e).orElse fun _ ↦ radPolyNorm (fun u ↦ (kredD D u).orElse fun _ ↦ D u) e).orElse
    fun _ ↦ D e

theorem uDecideKR_ok {D : UE → Option Bool} (hD : UOK D) : UOK (uDecideKR D) :=
  ((kredD_ok hD).orElse (radPolyNorm_ok ((kredD_ok hD).orElse hD))).orElse hD

/-- **Sums over several classes of exponents**: `uDecideKR D`, else a class decided elementary
is split off and the rest decided in the same way, up to `k` times. -/
def uDecideKMix (D : UE → Option Bool) : ℕ → UE → Option Bool
  | 0 => uDecideKR D
  | k + 1 => orD193 (uDecideKR D) fun e ↦
      ES.exactSplitL (uDecideKR D) (uDecideKMix D k) (eigMasks e) e

theorem uDecideKMix_ok {D : UE → Option Bool} (hD : UOK D) : ∀ k : ℕ, UOK (uDecideKMix D k)
  | 0 => uDecideKR_ok hD
  | k + 1 => orD193_ok (uDecideKR_ok hD) fun e ans h ↦
      ES.exactSplitL_ok (uDecideKR_ok hD) (uDecideKMix_ok hD k) (eigMasks e) e ans h

/-- **The decider of the tool on the reading**: a189/a193's eigen deciders, then the
Möbius/Chebyshev/Kummer front end (`mobInnerD`), then a radical of `c ∏ qᵢ^{eᵢ}` with a Möbius
normal form computed by the library (`uDecideRQM`: no certificate needed, `(x + 1) ∛(x²)/(x + 3)`
without proposals). -/
def krInner (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ((eigD e).orElse fun _ ↦ mobInnerD search cert e).orElse fun _ ↦ uDecideRQM search cert e

theorem krInner_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (krInner search cert) :=
  (eigD_ok.orElse (mobInnerD_ok search cert)).orElse
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideRQM_spec search cert e ans h hC hc x ρ hx hR hG

/-- **The decision of the tool** (`k = 6` classes). -/
def uDecideKRT (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uDecideKMix (krInner search cert) 6

theorem uDecideKRT_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (uDecideKRT search cert) :=
  uDecideKMix_ok (krInner_ok search cert) 6

/-- The exponent of the node `r` in a product (`none`: not a product of powers of `r` and of
factors without nodes). Not trusted: it only chooses the route. -/
def expOf (r : UE) : UE → Option ℤ
  | .mul a b => (expOf r a).bind fun i ↦ (expOf r b).map fun j ↦ i + j
  | .inv a => (expOf r a).map fun i ↦ -i
  | .neg a => expOf r a
  | s => if s = r then some 1 else if s.nodes.isEmpty then some 0 else none

/-- Some summand is `R(x) root(n, g)^j` with `n ∤ j` and `gcd(j, n) > 1`: a power of the radical
that lies on a radical of lower order (`root(G, 6)^3`). Not trusted: it only chooses the route. -/
def powGate (e : UE) : Bool :=
  match e.nodes.head? with
  | some (.root n g) =>
    nodesIn e [.root n g] &&
      (summands e).any fun s ↦
        match expOf (.root n g) s with
        | some j => decide (j % (n : ℤ) ≠ 0) && decide (1 < Nat.gcd j.natAbs n)
        | none => false
  | _ => false

/-! ### On a radical curve `yⁿ = G(x)` (`where`) -/

/-- `uDecideKRT` in the shape of `UCorrect` (`radDecideD_spec`). -/
theorem uDecideKRT_correct (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UCorrect.{0} (uDecideKRT search cert) :=
  fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKRT_ok search cert e ans h Kc E hC hc x ρ hx hR hG

/-- a189's `uDecideEigSum` in the shape of `UCorrect` (`y where y^6 = x^2 (x + 1)^3`). -/
theorem uDecideEigSum_correct : UCorrect.{0} uDecideEigSum :=
  fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideEigSum_ok e ans h Kc E hC hc x ρ hx hR hG

end KR212

end Uni
