import RischTragerBronstein.Mixed.UnifiedConicTrig
import RischTragerBronstein.Mixed.UnifiedExpVar
import RischTragerBronstein.Mixed.UnifiedSubst
import RischTragerBronstein.Mixed.CurveMonic
import RischTragerBronstein.Mixed.UnifiedAsinEx

/-!
# Readings of a transcendental tower in a new variable, for any decider

Radicals of exponentials beside a logarithm (`√(eˣ + 2) log(x + 2)`, `x ∛(eˣ + 3) log x`), arctangents
of an exponential or of a logarithm (`atan(eˣ)`, `x atan(eˣ)`, `atan(log x)`), radicals of a
logarithm of a linear polynomial beside an exponential (`√(log(2 − x) + 2) eˣ`): the tower of the
expression has a radical or an arctangent over a transcendental level, and the tower deciders do not
take it as it stands. In a new variable the same field is a tower over a curve (or over `ℚ(v)`)
that the deciders take:

* `v = eˣ` (`uDecideE0G`, `uDecideXE`): `x = log v` is a logarithm over `ℚ(v, √(v + 2))`;
* `u = log x` (`uDecideLGw`, the reading `logSubE` of `UnifiedSubst` for any decider);
* `x = w + r` (`twShiftG`): the shift, with the polynomial arguments of the nodes written in a
  canonical form (`twNrm`) and those of the logarithms made monic (`log(2 − x) = log(−w)` is read as
  `log w`: in the semantics of `UE` a logarithm is any solution of `L′ = a′/a`, the same for `a` and
  `c a`, `c` a nonzero rational). The values of the new nodes are those of the old ones (`twShRho`,
  a table read through the reading, injective on the nodes by a check), the derivation and the
  field are the same.

Each reading takes a decider `D` correct in the shape of `uDecideS_spec` (`UOK D`) to a correct
decider: `uDecideLGw_ok`, `uDecideE0G_ok`, `uDecideXE_ok`, `twShiftG_ok`; `twrRead D`, `twrRead_ok`
tries them in turn (with the shifts proposed by `twShCands`: the roots of the linear arguments of
the logarithms).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE Biquad

/-! ### The readings `u = log x`, `v = exp x` for any decider -/

/-- **`e` read in `u = log x`** (`logSubE`) and decided by `D`. -/
def uDecideLGw (D : UE → Option Bool) (e : UE) : Option Bool :=
  if logSubOK e then D (logSubE e) else none

/-- **`uDecideLGw` is correct** for every correct `D`. -/
theorem uDecideLGw_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideLGw D) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideLGw at h
  split_ifs at h with hok
  obtain ⟨hx0, hDA, hconst', hu, hR', hG', hval⟩ := logSub_core e hok hC hconst x ρ hx hR hG
  have key := @hD (logSubE e) ans h K F _ _ _ _ (rescale dF x) hDA _ _ hC hconst'
    (ρ (.log .x)) _ hu hR' hG'
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dF x _ hx0

/-- **`uDecideE0G` is correct** for every correct `D` (`uDecideE0G_spec`). -/
theorem uDecideE0G_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideE0G D) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  exact uDecideE0G_spec D (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    hD e₀ ans' h' _ _ hC' hc' x' ρ' hx' hR' hG') e ans h hC hconst x ρ hx hR hG

/-- **`uDecideXE` is correct** for every correct `D` (`uDecideXE_spec`). -/
theorem uDecideXE_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideXE D) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  exact uDecideXE_spec D (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    hD e₀ ans' h' _ _ hC' hc' x' ρ' hx' hR' hG') e ans h hC hconst x ρ hx hR hG

/-! ### Polynomial arguments in a canonical form -/

/-- `x · u`, without the factor `1`. -/
def twMulXU (u : UE) : UE := if u = .cst 1 then .x else .mul .x u

/-- **The canonical expression of a polynomial** (Horner, without the zero terms). -/
def twPolyUE : CPoly ℚ → UE
  | [] => .cst 0
  | [c] => .cst c
  | c :: d :: cs => if c = 0 then twMulXU (twPolyUE (d :: cs)) else .add (.cst c) (twMulXU (twPolyUE (d :: cs)))

lemma twMulXU_nodes (u : UE) (hu : u.nodes = []) : (twMulXU u).nodes = [] := by
  unfold twMulXU; split_ifs <;> simp [nodes, hu]

lemma twPolyUE_nodes : ∀ p : CPoly ℚ, (twPolyUE p).nodes = []
  | [] => rfl
  | [_] => rfl
  | c :: d :: cs => by
    have h := twPolyUE_nodes (d :: cs)
    unfold twPolyUE
    split_ifs <;> simp [nodes, twMulXU_nodes _ h]

lemma twMulXU_val {F : Type*} [Field F] [CharZero F] (x : F) (ρ : UE → F) (u : UE) :
    UE.val x ρ (twMulXU u) = x * UE.val x ρ u := by
  unfold twMulXU; split_ifs with h
  · subst h; simp [UE.val]
  · rfl

lemma twPolyUE_val {F : Type*} [Field F] [CharZero F] (x : F) (ρ : UE → F) :
    ∀ p : CPoly ℚ, UE.val x ρ (twPolyUE p) = P x p
  | [] => by simp [twPolyUE, UE.val, P]
  | [c] => by simp [twPolyUE, UE.val, P]
  | c :: d :: cs => by
    have ih := twPolyUE_val x ρ (d :: cs)
    have e1 : P x (c :: d :: cs) = (c : F) + x * P x (d :: cs) := by
      simp only [P, CPoly.toPoly_cons, map_add, map_mul, aeval_X, aeval_C, eq_ratCast]
    have e2 : twPolyUE (c :: d :: cs) = if c = 0 then twMulXU (twPolyUE (d :: cs))
        else .add (.cst c) (twMulXU (twPolyUE (d :: cs))) := rfl
    rw [e1, e2]
    split_ifs with hc
    · rw [twMulXU_val, ih, hc]; simp
    · rw [UE.val, twMulXU_val, ih]; rfl

lemma twPolyUE_ne_cst : ∀ (p : CPoly ℚ), 2 ≤ p.length → ∀ c : ℚ, twPolyUE p ≠ .cst c
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | c :: d :: cs, _, q => by
    unfold twPolyUE twMulXU
    split_ifs <;> simp

/-- **The argument of a node in a canonical form**: a polynomial of positive degree is written
`twPolyUE`, made monic when `mon`; any other argument is left as it is. -/
def twNrm (mon : Bool) (a : UE) : UE :=
  match polyOf a with
  | some p =>
    if 2 ≤ (CPoly.trim p).length ∧ (CPoly.trim p).getLastD 0 ≠ 0 then
      twPolyUE (bif mon then CPoly.smul ((CPoly.trim p).getLastD 0)⁻¹ (CPoly.trim p)
        else CPoly.trim p)
    else a
  | none => a

lemma twNrm_nodes (mon : Bool) (a : UE) : (twNrm mon a).nodes = a.nodes := by
  unfold twNrm
  split
  · rename_i p hp
    split_ifs
    · rw [twPolyUE_nodes, polyOf_nodes a p hp]
    · rfl
  · rfl

lemma twNrm_val {F : Type*} [Field F] [CharZero F] (x : F) (ρ : UE → F) (mon : Bool) (a : UE) :
    ∃ c : ℚ, c ≠ 0 ∧ (mon = false → c = 1) ∧
      UE.val x ρ (twNrm mon a) = (c : F) * UE.val x ρ a := by
  unfold twNrm
  split
  · rename_i p hp
    split_ifs with h2
    · rw [twPolyUE_val, UE.polyOf_val x ρ a p hp]
      cases mon
      · exact ⟨1, one_ne_zero, fun _ ↦ rfl, by simp [P_trim']⟩
      · refine ⟨((CPoly.trim p).getLastD 0)⁻¹, inv_ne_zero h2.2, fun h ↦ absurd h (by decide), ?_⟩
        simp [P_smul, P_trim']
    · exact ⟨1, one_ne_zero, fun _ ↦ rfl, by simp⟩
  · exact ⟨1, one_ne_zero, fun _ ↦ rfl, by simp⟩

lemma twNrm_cst (mon : Bool) (a : UE) (c : ℚ) (h : twNrm mon a = .cst c) : a = .cst c := by
  unfold twNrm at h
  split at h
  · split_ifs at h with h2
    · exfalso
      cases mon
      · exact twPolyUE_ne_cst _ h2.1 c h
      · exact twPolyUE_ne_cst _ (by simpa [CPoly.smul] using h2.1) c h
    · exact h
  · exact h

/-! ### The affine change `x = s w + r` -/

/-- **The expression in `w = x − r`**: `x ↦ w + r`, the polynomial arguments of the nodes in
canonical form, those of the logarithms monic. -/
def twShS (r : ℚ × ℚ) : UE → UE
  | .x => .add (.mul (.cst r.1) .x) (.cst r.2)
  | .cst q => .cst q
  | .add a b => .add (twShS r a) (twShS r b)
  | .mul a b => .mul (twShS r a) (twShS r b)
  | .neg a => .neg (twShS r a)
  | .inv a => .inv (twShS r a)
  | .root n a => .root n (twNrm false (twShS r a))
  | .exp a => .exp (twNrm false (twShS r a))
  | .log a => .log (twNrm true (twShS r a))
  | .atan a => .atan (twNrm false (twShS r a))

lemma twShS_cst (r : ℚ × ℚ) : ∀ (a : UE) (c : ℚ), twShS r a = .cst c → a = .cst c
  | .cst _, _, h => h
  | .x, _, h => by simp [twShS] at h
  | .add _ _, _, h => by simp [twShS] at h
  | .mul _ _, _, h => by simp [twShS] at h
  | .neg _, _, h => by simp [twShS] at h
  | .inv _, _, h => by simp [twShS] at h
  | .root _ _, _, h => by simp [twShS] at h
  | .exp _, _, h => by simp [twShS] at h
  | .log _, _, h => by simp [twShS] at h
  | .atan _, _, h => by simp [twShS] at h

/-- Every node of the reading is the reading of a node. -/
lemma twShS_nodes (r : ℚ × ℚ) : ∀ (t m : UE), m ∈ (twShS r t).nodes → ∃ n ∈ t.nodes, m = twShS r n
  | .x, m, h => by simp [twShS, nodes] at h
  | .cst _, m, h => by simp [twShS, nodes] at h
  | .add a b, m, h => by
    simp only [twShS, nodes, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r b m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
  | .mul a b, m, h => by
    simp only [twShS, nodes, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r b m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
  | .neg a, m, h => by
    simp only [twShS, nodes] at h
    obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
    exact ⟨n, by simp [nodes, hn], rfl⟩
  | .inv a, m, h => by
    simp only [twShS, nodes] at h
    obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
    exact ⟨n, by simp [nodes, hn], rfl⟩
  | .root k a, m, h => by
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
    · exact ⟨.root k a, by simp [nodes], rfl⟩
  | .exp a, m, h => by
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
    · exact ⟨.exp a, by simp [nodes], rfl⟩
  | .log a, m, h => by
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
    · exact ⟨.log a, by simp [nodes], rfl⟩
  | .atan a, m, h => by
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, rfl⟩ := twShS_nodes r a m h
      exact ⟨n, by simp [nodes, hn], rfl⟩
    · exact ⟨.atan a, by simp [nodes], rfl⟩

/-- The reading of every node is a node of the reading. -/
lemma twShS_mem (r : ℚ × ℚ) : ∀ (t n : UE), n ∈ t.nodes → twShS r n ∈ (twShS r t).nodes
  | .x, n, h => by simp [nodes] at h
  | .cst _, n, h => by simp [nodes] at h
  | .add a b, n, h => by
    simp only [nodes, List.mem_append] at h
    simp only [twShS, nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (twShS_mem r a n h)
    · exact Or.inr (twShS_mem r b n h)
  | .mul a b, n, h => by
    simp only [nodes, List.mem_append] at h
    simp only [twShS, nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (twShS_mem r a n h)
    · exact Or.inr (twShS_mem r b n h)
  | .neg a, n, h => by
    simp only [nodes] at h
    exact twShS_mem r a n h
  | .inv a, n, h => by
    simp only [nodes] at h
    exact twShS_mem r a n h
  | .root k a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (twShS_mem r a n h)
    · exact Or.inr rfl
  | .exp a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (twShS_mem r a n h)
    · exact Or.inr rfl
  | .log a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (twShS_mem r a n h)
    · exact Or.inr rfl
  | .atan a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [twShS, nodes, List.mem_append, twNrm_nodes, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (twShS_mem r a n h)
    · exact Or.inr rfl

/-- **The values of the new nodes**: the value of the node of `e` whose reading it is. -/
noncomputable def twShRho {F : Type*} [Zero F] (r : ℚ × ℚ) (e : UE) (ρ : UE → F) (m : UE) : F :=
  match e.nodes.find? (fun n ↦ decide (twShS r n = m)) with
  | some n => ρ n
  | none => 0

/-- The reading is injective on the nodes of `e`. -/
def twShInj (r : ℚ × ℚ) (e : UE) : Bool :=
  e.nodes.all fun n ↦ e.nodes.all fun n' ↦ !decide (twShS r n = twShS r n') || decide (n = n')

lemma twShRho_spec {F : Type*} [Zero F] (r : ℚ × ℚ) (e : UE) (ρ : UE → F) (hinj : twShInj r e = true)
    (n : UE) (hn : n ∈ e.nodes) : twShRho r e ρ (twShS r n) = ρ n := by
  unfold twShRho
  simp only [twShInj, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hinj
  cases hf : e.nodes.find? (fun n' ↦ decide (twShS r n' = twShS r n)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf n hn
    simp at this
  | some n' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    rcases hinj n' h2 n hn with h | h
    · exact absurd h1 h
    · rw [h]

section Sem

variable {F : Type*} [Field F] [CharZero F]

lemma twShS_val (r : ℚ × ℚ) (e : UE) (ρ : UE → F) (hinj : twShInj r e = true) (x w : F)
    (hxw : x = r.1 * w + r.2) :
    ∀ t : UE, (∀ n ∈ t.nodes, n ∈ e.nodes) →
      UE.val w (twShRho r e ρ) (twShS r t) = UE.val x ρ t
  | .x, _ => by simp [twShS, UE.val, hxw]
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [twShS, UE.val]
    rw [twShS_val r e ρ hinj x w hxw a (fun n hn ↦ h n (by simp [nodes, hn])),
      twShS_val r e ρ hinj x w hxw b (fun n hn ↦ h n (by simp [nodes, hn]))]
  | .mul a b, h => by
    simp only [twShS, UE.val]
    rw [twShS_val r e ρ hinj x w hxw a (fun n hn ↦ h n (by simp [nodes, hn])),
      twShS_val r e ρ hinj x w hxw b (fun n hn ↦ h n (by simp [nodes, hn]))]
  | .neg a, h => by
    simp only [twShS, UE.val]
    rw [twShS_val r e ρ hinj x w hxw a (fun n hn ↦ h n (by simpa [nodes] using hn))]
  | .inv a, h => by
    simp only [twShS, UE.val]
    rw [twShS_val r e ρ hinj x w hxw a (fun n hn ↦ h n (by simpa [nodes] using hn))]
  | .root k a, h => twShRho_spec r e ρ hinj (.root k a) (h _ (by simp [nodes]))
  | .exp a, h => twShRho_spec r e ρ hinj (.exp a) (h _ (by simp [nodes]))
  | .log a, h => twShRho_spec r e ρ hinj (.log a) (h _ (by simp [nodes]))
  | .atan a, h => twShRho_spec r e ρ hinj (.atan a) (h _ (by simp [nodes]))

end Sem

/-- **The decision after the affine change `x = s w + r`** (`r = (s, r)`), with the derivation
`s d/dx`: the reading must be injective on the nodes, `s ≠ 0`. -/
def twShiftG (D : UE → Option Bool) (r : ℚ × ℚ) (e : UE) : Option Bool :=
  if decide (r.1 ≠ 0) && twShInj r e then D (.mul (.cst r.1) (twShS r e)) else none

set_option maxHeartbeats 3200000 in
-- the five clauses of `Realizes` for the rescaled derivation, and the generation
/-- **`twShiftG` is correct** for every correct `D` and every `(s, r)`. -/
theorem twShiftG_ok (D : UE → Option Bool) (hD : UOK D) (r : ℚ × ℚ) : UOK (twShiftG D r) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hconst x ρ hx hR hG
  unfold twShiftG at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hs0, hinj⟩ := hchk
  have hs0' : ((r.1 : ℚ) : F) ≠ 0 := by exact_mod_cast hs0
  set w : F := (x - (r.2 : F)) / (r.1 : F) with hw
  have hxw : x = r.1 * w + r.2 := by rw [hw]; field_simp; ring
  have hd : ∀ z : F, (rescale dF (r.1 : F)).deriv z = (r.1 : F) * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra K F _ _ _ _ (rescale dF (r.1 : F)) :=
    @DifferentialAlgebra.mk K F _ _ _ _ (rescale dF (r.1 : F)) (fun a ↦ by
      change (r.1 : F) * dF.deriv (algebraMap K F a) = algebraMap K F (a′)
      rw [show dF.deriv (algebraMap K F a) = algebraMap K F (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : F, (rescale dF (r.1 : F)).deriv z = 0 →
      z ∈ Set.range (algebraMap K F) := fun z hz ↦ by
    rw [hd] at hz
    exact hconst z ((mul_eq_zero.mp hz).resolve_left hs0')
  have hxd : x′ = (r.1 : F) * w′ := by
    conv_lhs => rw [hxw]
    rw [map_add, Derivation.leibniz, Tower.NestP.deriv_ratCastK (K := F) r.1,
      Tower.NestP.deriv_ratCastK (K := F) r.2, smul_zero, add_zero, add_zero, smul_eq_mul]
  have hw' : (rescale dF (r.1 : F)).deriv w = 1 := by rw [hd, ← hxd, hx]
  set ρ' := twShRho r e ρ with hρ'
  have hsub : ∀ n ∈ e.nodes, ∀ s ∈ n.nodes, s ∈ e.nodes := fun n hn s hs ↦
    nodes_sub e n hn s hs
  have hval : ∀ n ∈ e.nodes, ∀ a : UE, (∀ s ∈ a.nodes, s ∈ n.nodes) →
      UE.val w ρ' (twShS r a) = UE.val x ρ a := fun n hn a ha ↦
    twShS_val r e ρ hinj x w hxw a fun s hs ↦ hsub n hn s (ha s hs)
  have hnd : ∀ m ∈ (twShS r e).nodes, ∃ n ∈ e.nodes, m = twShS r n := twShS_nodes r e
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  have hR' : @Realizes F _ _ (rescale dF (r.1 : F)) w ρ' (twShS r e) := by
    refine ⟨fun k b hm ↦ ?_, fun b hm ↦ ?_, fun b hm ↦ ?_, fun b hm ↦ ?_,
      fun c hm hc P hP ↦ ?_⟩
    · obtain ⟨n, hn, heq⟩ := hnd _ hm
      cases n <;> simp only [twShS, reduceCtorEq, UE.exp.injEq, UE.root.injEq, UE.log.injEq,
        UE.atan.injEq] at heq
      rename_i k' a
      obtain ⟨rfl, rfl⟩ := heq
      have e1 : ρ' (.root k (twNrm false (twShS r a))) = ρ (.root k a) :=
        twShRho_spec r e ρ hinj _ hn
      obtain ⟨c, -, hc1, hcv⟩ := twNrm_val w ρ' false (twShS r a)
      rw [e1, hcv, hc1 rfl, hval _ hn a (fun s hs ↦ by simp [nodes, hs])]
      simp only [Rat.cast_one, one_mul]
      exact hRr k a hn
    · obtain ⟨n, hn, heq⟩ := hnd _ hm
      cases n <;> simp only [twShS, reduceCtorEq, UE.exp.injEq, UE.root.injEq, UE.log.injEq,
        UE.atan.injEq] at heq
      rename_i a
      subst heq
      have e1 : ρ' (.exp (twNrm false (twShS r a))) = ρ (.exp a) := twShRho_spec r e ρ hinj _ hn
      obtain ⟨c, -, hc1, hcv⟩ := twNrm_val w ρ' false (twShS r a)
      rw [e1, hcv, hc1 rfl, hval _ hn a (fun s hs ↦ by simp [nodes, hs])]
      simp only [Rat.cast_one, one_mul]
      obtain ⟨h1, h2⟩ := hRe a hn
      refine ⟨?_, h2⟩
      rw [hd, hd, h1]
      ring
    · obtain ⟨n, hn, heq⟩ := hnd _ hm
      cases n <;> simp only [twShS, reduceCtorEq, UE.exp.injEq, UE.root.injEq, UE.log.injEq,
        UE.atan.injEq] at heq
      rename_i a
      subst heq
      have e1 : ρ' (.log (twNrm true (twShS r a))) = ρ (.log a) := twShRho_spec r e ρ hinj _ hn
      obtain ⟨c, hc0, -, hcv⟩ := twNrm_val w ρ' true (twShS r a)
      rw [e1, hcv, hval _ hn a (fun s hs ↦ by simp [nodes, hs])]
      obtain ⟨h1, h2⟩ := hRl a hn
      have hc0' : (c : F) ≠ 0 := by exact_mod_cast hc0
      refine ⟨?_, mul_ne_zero hc0' h2⟩
      rw [hd, hd, h1, Derivation.leibniz, Tower.NestP.deriv_ratCastK (K := F) c, smul_zero,
        add_zero, smul_eq_mul]
      field_simp
    · obtain ⟨n, hn, heq⟩ := hnd _ hm
      cases n <;> simp only [twShS, reduceCtorEq, UE.exp.injEq, UE.root.injEq, UE.log.injEq,
        UE.atan.injEq] at heq
      rename_i a
      subst heq
      have e1 : ρ' (.atan (twNrm false (twShS r a))) = ρ (.atan a) := twShRho_spec r e ρ hinj _ hn
      obtain ⟨c, -, hc1, hcv⟩ := twNrm_val w ρ' false (twShS r a)
      rw [e1, hcv, hc1 rfl, hval _ hn a (fun s hs ↦ by simp [nodes, hs])]
      simp only [Rat.cast_one, one_mul]
      obtain ⟨h1, h2⟩ := hRa a hn
      refine ⟨?_, h2⟩
      rw [hd, hd, h1]
      ring
    · obtain ⟨n, hn, heq⟩ := hnd _ hm
      cases n <;> simp only [twShS, reduceCtorEq, UE.exp.injEq, UE.root.injEq, UE.log.injEq,
        UE.atan.injEq] at heq
      rename_i a
      have ha : a = .cst c := twShS_cst r a c (twNrm_cst true _ c heq.symm)
      subst ha
      have e1 := twShRho_spec r e ρ hinj _ hn
      simp only [twShS] at e1
      have h3 : twNrm true (.cst c) = .cst c := heq.symm
      rw [h3] at e1
      have e2 : ρ' (.log (.cst c)) = ρ (.log (.cst c)) := e1
      rw [e2]
      exact hRt c hn hc P hP
  have hG' : Gen K w ρ' (twShS r e) := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · rw [hxw]
      have h1 : ((r.1 : ℚ) : F) = algebraMap K F (r.1 : K) := by simp
      have h2 : ((r.2 : ℚ) : F) = algebraMap K F (r.2 : K) := by simp
      rw [h1, h2]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (subset_adjoin K _ (Or.inl rfl))) (IntermediateField.algebraMap_mem _ _)
    · rw [← twShRho_spec r e ρ hinj n hn]
      exact subset_adjoin K _ (Or.inr ⟨_, twShS_mem r e n hn, rfl⟩)
  have key := @hD (.mul (.cst r.1) (twShS r e)) ans h K F _ _ _ _ (rescale dF (r.1 : F)) hDA _ _
    hC hconst' w ρ' hw' hR' hG'
  rw [key]
  show @HasElementaryIntegral F _ (rescale dF (r.1 : F))
      ((r.1 : F) * UE.val w ρ' (twShS r e)) ↔ _
  rw [twShS_val r e ρ hinj x w hxw e fun _ hs ↦ hs]
  exact hasElementaryIntegral_rescale_iff dF _ _ hs0'

/-! ### The readings in turn -/

/-- The affine changes `x = s w + r` proposed: for a linear argument `α x + β` (`β ≠ 0`) of a
logarithm other than `x`, `(1, −β/α)` (the argument becomes `α w`, read as `w`); for a linear
argument `k x + c` of an exponential other than `x`, `(1/k, −c/k)` (the argument becomes `w`). -/
def twShCands (e : UE) : List (ℚ × ℚ) :=
  (e.nodes.filterMap fun n ↦ match n with
    | .log a => match (polyOf a).map CPoly.trim with
      | some [β, α] => if α ≠ 0 ∧ a ≠ .x then some (1, -β / α) else none
      | _ => none
    | .exp a => match (polyOf a).map CPoly.trim with
      | some [c, k] => if k ≠ 0 ∧ a ≠ .x then some (1 / k, -c / k) else none
      | _ => none
    | _ => none).eraseDups

/-- The first answer of `f` on a list. -/
def twFirst {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => none
  | r :: L => (f r).orElse fun _ ↦ twFirst f L

lemma twFirst_some {α : Type} (f : α → Option Bool) (ans : Bool) :
    ∀ l : List α, twFirst f l = some ans → ∃ r ∈ l, f r = some ans
  | [], h => by simp [twFirst] at h
  | r :: l, h => by
    simp only [twFirst] at h
    rcases orElse_some_T h with h | h
    · exact ⟨r, List.mem_cons_self .., h⟩
    · obtain ⟨r', hr', h'⟩ := twFirst_some f ans l h
      exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩

lemma twFirst_ok {α : Type} (D' : α → UE → Option Bool) (hD' : ∀ r, UOK (D' r))
    (L : UE → List α) : UOK (fun e ↦ twFirst (fun r ↦ D' r e) (L e)) := by
  intro e ans h
  obtain ⟨r, -, hr⟩ := twFirst_some _ ans (L e) h
  exact hD' r e ans hr

/-- **The three readings** with `D`: `v = exp x` without (`uDecideE0G`) and with (`uDecideXE`)
the node `log v`, `u = log x` (`uDecideLGw`). -/
def twBase (D : UE → Option Bool) (e : UE) : Option Bool :=
  ((uDecideE0G D e).orElse fun _ ↦ uDecideXE D e).orElse fun _ ↦ uDecideLGw D e

theorem twBase_ok (D : UE → Option Bool) (hD : UOK D) : UOK (twBase D) :=
  ((uDecideE0G_ok D hD).orElse (uDecideXE_ok D hD)).orElse (uDecideLGw_ok D hD)

/-- **The readings in turn**: `twBase`, then after each affine change of `twShCands`. -/
def twrRead (D : UE → Option Bool) (e : UE) : Option Bool :=
  (twBase D e).orElse fun _ ↦ twFirst (fun r ↦ twShiftG (twBase D) r e) (twShCands e)

/-- **`twrRead` is correct** for every correct `D`. -/
theorem twrRead_ok (D : UE → Option Bool) (hD : UOK D) : UOK (twrRead D) :=
  (twBase_ok D hD).orElse
    (twFirst_ok (fun r ↦ twShiftG (twBase D) r) (fun r ↦ twShiftG_ok _ (twBase_ok D hD) r)
      twShCands)

/-! ### Exponentials of the multiples of one argument (with arctangents and nested exponentials) -/

/-- Expressions with the exponentials of the multiples of one argument (`UP` extended with
arctangents and non-proportional exponentials); `expK k` is `exp((k + 1) a)`. -/
inductive TWP : Type
  | u (e : UE) : TWP
  | add (a b : TWP) : TWP
  | mul (a b : TWP) : TWP
  | neg (a : TWP) : TWP
  | inv (a : TWP) : TWP
  | expK (k : ℕ) : TWP
  | exp (a : TWP) : TWP
  | root (n : ℕ) (a : TWP) : TWP
  | log (a : TWP) : TWP
  | atan (a : TWP) : TWP
  deriving DecidableEq, Repr, Inhabited

namespace TWP

/-- **The reading**: `exp((k + 1) a)` as a product of `k + 1` factors `exp a`. -/
def read (a : UE) : TWP → UE
  | .u e => e
  | .add p q => .add (read a p) (read a q)
  | .mul p q => .mul (read a p) (read a q)
  | .neg p => .neg (read a p)
  | .inv p => .inv (read a p)
  | .expK k => UT.upow (.exp a) (k + 1)
  | .exp p => .exp (read a p)
  | .root n p => .root n (read a p)
  | .log p => .log (read a p)
  | .atan p => .atan (read a p)

/-- The value: `exp((k + 1) a)` is the `(k + 1)`-th power of the value of the node `exp a`; a
non-proportional exponential, a root, a logarithm or an arctangent has the value of its node. -/
noncomputable def val {E : Type*} [Field E] (x : E) (ρ : UE → E) (a : UE) : TWP → E
  | .u e => UE.val x ρ e
  | .add p q => val x ρ a p + val x ρ a q
  | .mul p q => val x ρ a p * val x ρ a q
  | .neg p => -val x ρ a p
  | .inv p => (val x ρ a p)⁻¹
  | .expK k => ρ (.exp a) ^ (k + 1)
  | .exp p => ρ (.exp (read a p))
  | .root n p => ρ (.root n (read a p))
  | .log p => ρ (.log (read a p))
  | .atan p => ρ (.atan (read a p))

lemma read_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (a : UE) :
    ∀ e : TWP, UE.val x ρ (e.read a) = e.val x ρ a
  | .u _ => rfl
  | .add p q => by rw [read, UE.val, val, read_val x ρ a p, read_val x ρ a q]
  | .mul p q => by rw [read, UE.val, val, read_val x ρ a p, read_val x ρ a q]
  | .neg p => by rw [read, UE.val, val, read_val x ρ a p]
  | .inv p => by rw [read, UE.val, val, read_val x ρ a p]
  | .expK k => by rw [read, UT.upow_val, val]; rfl
  | .exp _ => rfl
  | .root _ _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

end TWP

/-- **Dependent exponentials (`TWP`) for any correct decider `D` (`UOK`)**: an answer of `D` on
`e.read a` is the decision for `e.val x ρ a`, in every differential field in which the nodes of
`e.read a` are realized and which they generate. -/
theorem twpRun_spec (D : UE → Option Bool) (hD : UOK D) (a : UE) (e : TWP) (ans : Bool)
    (h : D (e.read a) = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ (e.read a))
    (hG : Gen Kc x ρ (e.read a)) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ a) := by
  rw [← TWP.read_val x ρ a e]
  exact hD (e.read a) ans h Kc E hC hconst x ρ hx hR hG

/-- **`AX.axDecide` then `twrRead` on the power reading `e.read a`** (`exp(k a)` as `(exp a)ᵏ`). -/
def twrReadP (D : UE → Option Bool) (a : UE) (e : TWP) : Option Bool :=
  (AX.axDecide (e.read a)).orElse fun _ ↦ twrRead D (e.read a)

/-- **`twrReadP` is correct** for every correct `D` (`UOK`). -/
theorem twrReadP_spec (D : UE → Option Bool) (hD : UOK D) (a : UE) (e : TWP) (ans : Bool)
    (h : twrReadP D a e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ (e.read a))
    (hG : Gen Kc x ρ (e.read a)) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ a) :=
  twpRun_spec _ (AX.axDecide_ok.orElse (twrRead_ok D hD)) a e ans h hC hconst x ρ hx hR hG

/-! ### The gate (cheap, syntactic) -/

/-- An exponential or a logarithm. -/
def twrEL : UE → Bool
  | .exp _ => true
  | .log _ => true
  | _ => false

/-- **The gate of `twrRead`**: an arctangent of an argument with an exponential or a logarithm,
or a square or cube root of such an argument beside an exponential or a logarithm that is not in it; and one of
the readings applies (`exp x` or `log x` a node, or a shift proposed). -/
def twrGate (e : UE) : Bool :=
  let ns := e.nodes
  let tr : UE → Bool := fun a ↦ a.nodes.any twrEL
  let atanT := ns.any fun n ↦ match n with
    | .atan a => tr a
    | _ => false
  let rootT := ns.any fun n ↦ match n with
    | .root k a => decide (k ≤ 3) && tr a && ns.any fun m ↦ twrEL m && !(a.nodes.contains m)
    | _ => false
  (atanT || rootT) && (ns.contains (.exp .x) || ns.contains (.log .x) || !(twShCands e).isEmpty)

end Uni
