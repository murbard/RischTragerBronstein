import RischTragerBronstein.Mixed.LWCheckG

/-!
# `W ≠ 0` after the normalization of the dependent nodes (a159, a172)

a157's `lwG_ne` reads the constant `W` of an answer through the nodes of the shadow of the
expression itself. The routes `trigDepK` (and `TL.trigLinK` when `normDep` applies) answer with a
`W` written over the **normal form** of `normDep`: its nodes are the images `D.sub t` of the nodes
that are not rewritten and the new nodes `exp(pb)` and `root(N, D.sub a)` of the plan `D`,
realized by `D.rho` (`exp(pb) ↦ ∏ ρ(tᵢ)^{cᵢ}`, `root(N, D.sub a) ↦ ∏ ρ(tᵢ)^{cᵢ}`, Bézout words in
the members of each family).

In the field of the germs at `z₀` (extended to root families `D.rt ≠ []` by a172, via
`Complex.cpow_nat_mul` on the principal powers):

* `fv_sub`: the function of `D.sub u` is that of `u` (including root families `D.rt`);
* `good_sub`: `Good` passes to the normal form;
* **`rho_germ`**: the plan's values are the germs of the functions of the new nodes
  (`∏ exp(kᵢ pb)^{cᵢ} = exp(pb)`, `∏ (w^{1/N})^{(N/nᵢ) cᵢ} = w^{1/N}` when the Bézout sum is `1`),
  and `rho_coe`: the values of `D.rho` in `RF z₀ (eT bs e)` are these germs;
* **`lwG_ne_dep`**: `lwG_ne` for the normal form, the table checked by `lwChkG` on the
  normalized arguments and expression;
* **`trigDepK_realG`**: the hypothesis `W ≠ 0` of `trigDepK_spec` discharged;
* **`trigLinK_realG'`**: `TL.trigLinK` with `depOK = true` (`LinHypT` through the plan).
-/

open Polynomial Differential Filter Topology
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

namespace Uni.LW

open RM Biquad

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

/-! ### The functions of the normal form -/

section FV

/-- The function of an expression at a point is its value in `ℂ` at the node values. -/
lemma fv_eq_val (ov : UE → Option ℂ) (z : ℂ) :
    ∀ e : UE, fv ov e z = UE.val z (fun s ↦ fv ov s z) e
  | .x => rfl
  | .cst q => by simp [fv, UE.val]
  | .add a b => by simp only [fv, UE.val, Pi.add_apply, ← fv_eq_val ov z a, ← fv_eq_val ov z b]
  | .mul a b => by simp only [fv, UE.val, Pi.mul_apply, ← fv_eq_val ov z a, ← fv_eq_val ov z b]
  | .neg a => by simp only [fv, UE.val, Pi.neg_apply, ← fv_eq_val ov z a]
  | .inv a => by simp only [fv, UE.val, Pi.inv_apply, ← fv_eq_val ov z a]
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

lemma fv_polyT (ov : UE → Option ℂ) (p : CPoly ℚ) (z : ℂ) : fv ov (polyT p) z = P z p := by
  rw [fv_eq_val, polyT_val]

lemma fv_depPowU (ov : UE → Option ℂ) (t : UE) (j : ℕ) (z : ℂ) :
    fv ov (depPowU t j) z = fv ov t z ^ (j + 1) := by
  rw [fv_eq_val, val_depPowU, ← fv_eq_val]

lemma fv_depPowZU (ov : UE → Option ℂ) (t : UE) (k : ℤ) (hk : k ≠ 0) (z : ℂ) :
    fv ov (depPowZU t k) z = fv ov t z ^ k := by
  rw [fv_eq_val, val_depPowZU _ _ _ _ hk, ← fv_eq_val]

lemma good_depPowU {z₀ : ℂ} {ov : UE → Option ℂ} {t : UE} (h : Good z₀ ov t) :
    ∀ j, Good z₀ ov (depPowU t j)
  | 0 => h
  | j + 1 => ⟨good_depPowU h j, h⟩

lemma good_depPowZU {z₀ : ℂ} {ov : UE → Option ℂ} {t : UE} (h : Good z₀ ov t) (k : ℤ) :
    Good z₀ ov (depPowZU t k) := by
  unfold depPowZU
  split_ifs
  · exact good_depPowU h _
  · exact good_depPowU h _

/-- An expression whose nodes are good is good. -/
lemma good_of_nodes {z₀ : ℂ} {ov : UE → Option ℂ} :
    ∀ u : UE, (∀ s ∈ u.nodes, Good z₀ ov s) → Good z₀ ov u
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .add a b, h => ⟨good_of_nodes a fun s hs ↦ h s (List.mem_append_left _ hs),
      good_of_nodes b fun s hs ↦ h s (List.mem_append_right _ hs)⟩
  | .mul a b, h => ⟨good_of_nodes a fun s hs ↦ h s (List.mem_append_left _ hs),
      good_of_nodes b fun s hs ↦ h s (List.mem_append_right _ hs)⟩
  | .neg a, h => good_of_nodes a h
  | .inv a, h => good_of_nodes a h
  | .root _ _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .exp _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .log _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .atan _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

lemma good_expPolyT {z₀ : ℂ} (pb : CPoly ℚ) : Good z₀ ov₀ (UE.exp (polyT pb)) := by
  refine ⟨good_of_nodes _ (by simp [nodes_polyT]), fun c hc ↦ absurd hc (by simp), fun _ ↦ ?_⟩
  have hf : fv ov₀ (polyT pb) = fun z ↦ aeval z (CPoly.toPoly pb) := by
    funext z; rw [fv_polyT]; rfl
  rw [hf]
  exact (Polynomial.differentiable_aeval _).analyticAt z₀

/-- Principal powers of a common `N`-th root: `(w^{1/N})^{N/n} = w^{1/n}` when `0 < n`, `0 < N`,
`n ∣ N`. -/
lemma cpow_root_div (w : ℂ) {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (hd : n ∣ N) :
    (w ^ ((N : ℂ)⁻¹)) ^ (N / n) = w ^ ((n : ℂ)⁻¹) := by
  rw [← Complex.cpow_nat_mul]
  congr 1
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : ((N / n : ℕ) : ℂ) * (n : ℂ) = (N : ℂ) := by exact_mod_cast Nat.div_mul_cancel hd
  field_simp
  linear_combination hmul

variable {D : DepPlan} {sh : UE} (hok : D.OK sh)
include hok

/-- The function of an exponential rewritten by the plan. -/
lemma fv_of_expOf {a : UE} {k : ℤ} {pb : CPoly ℚ} (h : D.expOf a = some (k, pb)) (z : ℂ) :
    fv ov₀ a z = (k : ℂ) * P z pb ∧ k ≠ 0 := by
  obtain ⟨p, hp, hm⟩ := D.expOf_spec h
  obtain ⟨hk, hz, -⟩ := hok.ex _ hm
  refine ⟨?_, hk⟩
  rw [fv_eq_val, polyOfQ_val z _ a p hp]
  have h0 : P z (CPoly.sub p (CPoly.smul (k : ℚ) pb)) = 0 := by
    simp only [P, (CPoly.isZero_iff _).mp hz, map_zero]
  rw [P_sub, P_smul] at h0
  rw [sub_eq_zero.mp h0]
  push_cast
  rfl

/-- **The function of the normal form is the function of the expression.** -/
theorem fv_sub : ∀ u : UE, fv ov₀ (D.sub u) = fv ov₀ u
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by
    simp only [DepPlan.sub, fv]; rw [fv_sub a, fv_sub b]
  | .mul a b => by
    simp only [DepPlan.sub, fv]; rw [fv_sub a, fv_sub b]
  | .neg a => by simp only [DepPlan.sub, fv]; rw [fv_sub a]
  | .inv a => by simp only [DepPlan.sub, fv]; rw [fv_sub a]
  | .root n a => by
    rcases hR : D.rootOf n a with _ | N
    · simp only [DepPlan.sub, hR, fv]; rw [fv_sub a]
    · simp only [DepPlan.sub, hR]
      obtain ⟨hn0, hdvd, w₀, hr⟩ := D.rootOf_spec hR
      have hN0 : 0 < N := (hok.rt _ hr).1
      have hm0 : 0 < N / n := Nat.div_pos (Nat.le_of_dvd hN0 hdvd) hn0
      funext z
      rw [fv_depPowU, Nat.sub_add_cancel hm0]
      simp only [fv]
      rw [fv_sub a]
      exact cpow_root_div _ hn0 hN0 hdvd
  | .exp a => by
    rcases hE : D.expOf a with _ | ⟨k, pb⟩
    · simp only [DepPlan.sub, hE]
      funext z; simp only [fv, Option.getD_none]; rw [fv_sub a]
    · simp only [DepPlan.sub, hE]
      funext z
      obtain ⟨hv, hk⟩ := fv_of_expOf hok hE z
      rw [fv_depPowZU _ _ _ hk]
      simp only [fv, Option.getD_none]
      rw [hv, fv_polyT, Complex.exp_int_mul]
  | .log a => by simp only [DepPlan.sub, fv]; rw [fv_sub a]
  | .atan a => by simp only [DepPlan.sub, fv]; rw [fv_sub a]

/-- **`Good` passes to the normal form.** -/
theorem good_sub {z₀ : ℂ} : ∀ u : UE, Good z₀ ov₀ u → Good z₀ ov₀ (D.sub u)
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .add a b, h => ⟨good_sub a h.1, good_sub b h.2⟩
  | .mul a b, h => ⟨good_sub a h.1, good_sub b h.2⟩
  | .neg a, h => good_sub a h
  | .inv a, h => good_sub a h
  | .root n a, h => by
    rcases hR : D.rootOf n a with _ | N
    · simp only [DepPlan.sub, hR]
      refine ⟨good_sub a h.1, h.2.1, ?_⟩
      rw [fv_sub hok a]
      rcases h.2.2 with h2 | ⟨c, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨c, rfl⟩
    · simp only [DepPlan.sub, hR]
      obtain ⟨_, _, w₀, hr⟩ := D.rootOf_spec hR
      have hN0 : 0 < N := (hok.rt _ hr).1
      apply good_depPowU
      refine ⟨good_sub a h.1, hN0.ne', ?_⟩
      rw [fv_sub hok a]
      rcases h.2.2 with h2 | ⟨c, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨c, rfl⟩
  | .exp a, h => by
    rcases hE : D.expOf a with _ | ⟨k, pb⟩
    · simp only [DepPlan.sub, hE]
      refine ⟨good_sub a h.1, fun c hc ↦ absurd hc (by simp), fun _ ↦ ?_⟩
      rw [fv_sub hok a]
      exact h.2.2 rfl
    · simp only [DepPlan.sub, hE]
      exact good_depPowZU (good_expPolyT pb) k
  | .log a, h => by
    simp only [DepPlan.sub]
    refine ⟨good_sub a h.1, ?_⟩
    rw [fv_sub hok a]
    rcases h.2 with h2 | ⟨c, hc, rfl⟩
    · exact Or.inl h2
    · exact Or.inr ⟨c, hc, rfl⟩
  | .atan a, h => by
    simp only [DepPlan.sub]
    refine ⟨good_sub a h.1, ?_⟩
    rw [fv_sub hok a]
    exact h.2

end FV

/-! ### The values of the plan -/

section Rho

lemma wprod_map {E E' : Type*} [Field E] [Field E'] (φ : E →+* E') (ρ : UE → E)
    (w : List (UE × ℤ)) : φ (wprod ρ w) = wprod (fun s ↦ φ (ρ s)) w := by
  simp only [wprod, map_list_prod, List.map_map, Function.comp_def, map_zpow₀]

lemma wprod_congr {E : Type*} [Field E] {ρ₁ ρ₂ : UE → E} :
    ∀ w : List (UE × ℤ), (∀ q ∈ w, ρ₁ q.1 = ρ₂ q.1) → wprod ρ₁ w = wprod ρ₂ w
  | [], _ => rfl
  | q :: w, h => by
    rw [wprod_cons, wprod_cons, h q List.mem_cons_self,
      wprod_congr w fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')]

/-- `D.rho` commutes with ring homomorphisms. -/
lemma rho_map {E E' : Type*} [Field E] [Field E'] (φ : E →+* E') (D : DepPlan) (sh : UE)
    (ρ : UE → E) (t' : UE) : φ (D.rho sh ρ t') = D.rho sh (fun s ↦ φ (ρ s)) t' := by
  unfold DepPlan.rho
  split
  · rfl
  · split
    · exact wprod_map φ ρ _
    · split
      · exact wprod_map φ ρ _
      · exact map_zero φ

/-- `D.rho` depends only on the values at the nodes. -/
lemma rho_congr {E : Type*} [Field E] {D : DepPlan} {sh : UE} (hok : D.OK sh) {ρ₁ ρ₂ : UE → E}
    (h : ∀ s ∈ sh.nodes, ρ₁ s = ρ₂ s) (t' : UE) : D.rho sh ρ₁ t' = D.rho sh ρ₂ t' := by
  unfold DepPlan.rho
  split
  · next t ht =>
    exact h t (List.mem_filter.mp (List.mem_of_find?_eq_some ht)).1
  · split
    · next w hw =>
      exact wprod_congr _ fun q hq ↦ h _ ((hok.ew w (List.mem_of_find?_eq_some hw)).1 q hq).1
    · split
      · next r hr =>
        exact wprod_congr _ fun q hq ↦ h _ ((hok.rt r (List.mem_of_find?_eq_some hr)).2.1 q hq).1
      · rfl

lemma wprod_pow {E : Type*} [Field E] (ρ : UE → E) (X : E) (hX : X ≠ 0) (kf : UE → ℤ) :
    ∀ w : List (UE × ℤ), (∀ q ∈ w, ρ q.1 = X ^ kf q.1) →
      wprod ρ w = X ^ (w.map fun q ↦ q.2 * kf q.1).sum
  | [], _ => by simp [wprod]
  | q :: w, h => by
    rw [wprod_cons, h q List.mem_cons_self, wprod_pow ρ X hX kf w fun q' hq' ↦
      h q' (List.mem_cons_of_mem _ hq'), List.map_cons, List.sum_cons, ← zpow_mul,
      ← zpow_add₀ hX, mul_comm (kf q.1)]

lemma wprod_zero {E : Type*} [Field E] (ρ : UE → E) (kf : UE → ℤ) :
    ∀ w : List (UE × ℤ), (∀ q ∈ w, ρ q.1 = 0 ∧ 0 < kf q.1) →
      (w.map fun q ↦ q.2 * kf q.1).sum ≠ 0 → wprod ρ w = 0
  | [], _, hsum => absurd rfl hsum
  | q :: w, h, hsum => by
    rw [wprod_cons]
    obtain ⟨hq0, _⟩ := h q List.mem_cons_self
    by_cases hq2 : q.2 = 0
    · simp only [List.map_cons, List.sum_cons, hq2, zero_mul, zero_add] at hsum
      rw [wprod_zero ρ kf w (fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')) hsum, mul_zero]
    · rw [hq0, zero_zpow _ hq2, zero_mul]

variable {z₀ : ℂ}

lemma ρM_congr {ov : UE → Option ℂ} {s t : UE} (h : fv ov s = fv ov t) :
    ρM z₀ ov s = ρM z₀ ov t := by
  unfold ρM; rw [h]

lemma mk_exp_ne (g : ℂ → ℂ) (hm : MeromorphicAt (fun z ↦ Complex.exp (g z)) z₀) :
    mk (fun z ↦ Complex.exp (g z)) hm ≠ 0 := by
  intro h
  rw [mk_zero, mk_eq_mk] at h
  obtain ⟨z, hz⟩ := h.exists
  exact Complex.exp_ne_zero _ hz

variable {D : DepPlan} {sh : UE} (hok : D.OK sh)
include hok

/-- **The plan's values are the germs of the functions of the nodes of the normal form.** -/
theorem rho_germ (hgs : Good z₀ ov₀ sh) :
    ∀ t' ∈ (D.sub sh).nodes, D.rho sh (ρM z₀ ov₀) t' = ρM z₀ ov₀ t' := by
  intro t' ht'
  rcases DepPlan.nodes_sub sh t' ht' with ⟨t, ht, hk, rfl⟩ | ⟨a, k, pb, ha, hE, rfl⟩ |
    ⟨n, a, N, ha, hN, rfl⟩
  · rw [DepPlan.rho_kept hok _ ht hk]
    exact ρM_congr (fv_sub hok t).symm
  · have hpb : ∃ w ∈ D.ew, w.1 = pb := by
      obtain ⟨p, -, hm⟩ := D.expOf_spec hE
      exact (hok.ex _ hm).2.2
    obtain ⟨w, hw, hw1, hrho⟩ := DepPlan.rho_expBase hok (ρM z₀ ov₀) hpb
    rw [hrho]
    have hgX := good_expPolyT (z₀ := z₀) pb
    set X := ρM z₀ ov₀ (UE.exp (polyT pb)) with hXdef
    have hXe : X = mk (fun z ↦ Complex.exp (P z pb)) (by
        have := mer _ hgX
        simpa [fv, fv_polyT] using this) := by
      rw [hXdef, ρM_eq (mer _ hgX), mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by simp [fv, fv_polyT]
    have hX0 : X ≠ 0 := by rw [hXe]; exact mk_exp_ne _ _
    obtain ⟨hmem, hsum⟩ := hok.ew w hw
    rw [wprod_pow _ X hX0 D.kE w.2 ?_, hsum, zpow_one]
    intro q hq
    obtain ⟨hq1, hf⟩ := hmem q hq
    rcases hb : q.1 with _ | _ | _ | _ | _ | _ | _ | b | _ | _ <;>
      rw [hb] at hf <;> simp only [DepPlan.inFamE, Bool.false_eq_true] at hf
    simp only [decide_eq_true_eq] at hf
    obtain ⟨⟨kq, pb'⟩, hbE, he⟩ := Option.map_eq_some_iff.mp hf
    simp only at he
    rw [hw1] at he
    subst pb'
    have hkE : D.kE (UE.exp b) = kq := by simp [DepPlan.kE, hbE]
    rw [hkE]
    have hfb : fv ov₀ (UE.exp b) = fun z ↦ Complex.exp (P z pb) ^ kq := by
      funext z
      obtain ⟨hv, -⟩ := fv_of_expOf hok hbE z
      simp only [fv, Option.getD_none]
      rw [hv, Complex.exp_int_mul]
    have hmb : MeromorphicAt (fv ov₀ (UE.exp b)) z₀ := by
      rw [hfb]
      have := (mer _ hgX)
      simp only [fv, Option.getD_none, fv_polyT] at this
      exact this.zpow kq
    rw [ρM_eq hmb, hXe, mk_zpow_eq, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by rw [hfb]; rfl
  · obtain ⟨_, _, w₀, hr₀⟩ := D.rootOf_spec hN
    obtain ⟨r, hr, hr1, hr2, hrho⟩ := DepPlan.rho_rootBase hok (ρM z₀ ov₀) hr₀
    rw [hrho]
    obtain ⟨hNr, hmem, hsum⟩ := hok.rt r hr
    rw [hr2] at hNr hsum
    rw [hr1, hr2] at hmem
    have hgra : Good z₀ ov₀ (.root n a) := good_of_node _ hgs _ ha
    have hgX : Good z₀ ov₀ (.root N (D.sub a)) := by
      refine ⟨good_sub hok a hgra.1, hNr.ne', ?_⟩
      rw [fv_sub hok a]
      rcases hgra.2.2 with h2 | ⟨c, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨c, rfl⟩
    set X := ρM z₀ ov₀ (.root N (D.sub a)) with hXdef
    have hpow : ∀ q ∈ r.2.2, ρM z₀ ov₀ q.1 = X ^ kR N q.1 ∧ 0 < kR N q.1 := by
      intro q hq
      obtain ⟨hq1, hf⟩ := hmem q hq
      rcases hq' : q.1 with _ | _ | _ | _ | _ | _ | ⟨nq, aq⟩ | _ | _ | _ <;>
        rw [hq'] at hf <;> simp only [inFamR, Bool.false_eq_true] at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨haq, hnq0⟩, hdvd⟩ := hf
      subst aq
      have hm0 : 0 < N / nq := Nat.div_pos (Nat.le_of_dvd hNr hdvd) hnq0
      have hkR : kR N (.root nq a) = ((N / nq : ℕ) : ℤ) := rfl
      rw [hkR]
      refine ⟨?_, by exact_mod_cast hm0⟩
      rw [zpow_natCast]
      have hgq : Good z₀ ov₀ (.root nq a) := good_of_node _ hgs _ (hq' ▸ hq1)
      rw [hXdef, ρM_eq (mer _ hgq), ρM_eq (mer _ hgX), mk_pow, mk_eq_mk]
      refine Eventually.of_forall fun z ↦ ?_
      simp only [Pi.pow_apply, fv, fv_sub hok a]
      exact (cpow_root_div _ hnq0 hNr hdvd).symm
    by_cases hX0 : X = 0
    · rw [hX0]
      refine wprod_zero _ (kR N) r.2.2 (fun q hq ↦ ?_) (by rw [hsum]; exact one_ne_zero)
      obtain ⟨hp1, hp2⟩ := hpow q hq
      have hkp : ∃ m : ℕ, 0 < m ∧ kR N q.1 = (m : ℤ) :=
        ⟨(kR N q.1).toNat, by omega, (Int.toNat_of_nonneg hp2.le).symm⟩
      obtain ⟨m, hm0, hkm⟩ := hkp
      rw [hp1, hX0, hkm, zpow_natCast, zero_pow hm0.ne']
      exact ⟨rfl, by rw [← hkm]; exact hp2⟩
    · rw [wprod_pow _ X hX0 (kR N) r.2.2 (fun q hq ↦ (hpow q hq).1), hsum, zpow_one]

end Rho

/-- **The values of the plan in the field of the functions**: the germs of the nodes of the
normal form. -/
theorem rho_coe {z₀ : ℂ} {D : DepPlan} {bs : List UE} {e : UTN}
    (hg : Good z₀ ov₀ (eT bs e)) (hok : D.OK (e.shadow bs))
    (t' : UE) (ht' : t' ∈ (D.sub (e.shadow bs)).nodes) :
    cR z₀ (eT bs e) (D.rho (e.shadow bs) (ρR z₀ ov₀ (eT bs e)) t') = ρM z₀ ov₀ t' := by
  have hgs : Good z₀ ov₀ (e.shadow bs) := good_of_sub hg _ fun s hs ↦ shadow_sub _ hs
  rw [rho_map, rho_congr hok (ρ₁ := fun s ↦ cR z₀ (eT bs e) (ρR z₀ ov₀ (eT bs e) s))
    (ρ₂ := ρM z₀ ov₀) (fun s hs ↦ by exact ρR_coe (shadow_sub _ hs)) t']
  exact rho_germ hok hgs t' ht'


/-! ### `W ≠ 0` for the normal form -/

section Dep

variable {z₀ : ℂ} {bs : List UE} {e : UTN} {D : DepPlan}

/-- The nodes of the normal form: good, with the plan's values as their germs. -/
lemma dep_nodes (hg : Good z₀ ov₀ (eT bs e)) (hok : D.OK (e.shadow bs)) :
    Good z₀ ov₀ (D.sub (e.shadow bs)) ∧ ∀ s ∈ (D.sub (e.shadow bs)).nodes, Good z₀ ov₀ s ∧
      cR z₀ (eT bs e) (D.rho (e.shadow bs) (ρR z₀ ov₀ (eT bs e)) s) = ρM z₀ ov₀ s := by
  have hgs : Good z₀ ov₀ (e.shadow bs) := good_of_sub hg _ fun s hs ↦ shadow_sub _ hs
  have hgs' := good_sub hok _ hgs
  exact ⟨hgs', fun s hs ↦ ⟨good_of_node _ hgs' s hs, rho_coe hg hok s hs⟩⟩

/-- **A zero Laurent normal form over `x` and the nodes of the normal form vanishes as a
function.** -/
lemma rel_germ_dep (hgs' : Good z₀ ov₀ (D.sub (e.shadow bs))) (D' : UE)
    (hD : ∀ s ∈ D'.nodes, s ∈ (D.sub (e.shadow bs)).nodes)
    (hz : TL.zt (.x :: (D.sub (e.shadow bs)).nodes) D' = true) :
    ∀ᶠ z in 𝓝[≠] z₀, fv ov₀ D' z = 0 := by
  have hR : UE.Realizes (xM z₀) (ρM z₀ ov₀) (D.sub (e.shadow bs)) := realizes_M _ hgs'
  have h0 := TL.zt_spec (xM z₀) (ρM z₀ ov₀) _
    (TL.atoms_ne (xM z₀) (ρM z₀ ov₀) _ hR xM_deriv) D' hz
  have hgD : Good z₀ ov₀ D' := good_of_nodes D' fun s hs ↦ good_of_node _ hgs' s (hD s hs)
  rw [val_M D' hgD, mk_zero, mk_eq_mk] at h0
  exact h0

/-- The arguments of the normal form have the functions of the arguments. -/
lemma fv_arg_dep (hok : D.OK (e.shadow bs)) (m : ℕ) :
    fv ov₀ (UTN.arg (bs.map D.sub) m) = fv ov₀ (UTN.arg bs m) := by
  rw [arg_map, fv_sub hok]

/-- **`W ≠ 0` for the functions, after `normDep`**: `lwChkG` passes on the normalized arguments
and expression; the nodes of the normal form take the plan's values (`D.rho`), whose germs are
the functions (`rho_coe`). -/
theorem lwG_ne_dep (hg : Good z₀ ov₀ (eT bs e)) (hok : D.OK (e.shadow bs))
    {w : UE} {d : GD} (hd : lwChkG (bs.map D.sub) (e.mapU D.sub) w d = true)
    {M : Type*} [Field M] (φ : RM.RF z₀ ov₀ (eT bs e) →+* M) (i : M) (hi : i ^ 2 = -1)
    (ρ' : UE → M) (hκ : ρ' UT.kap = i)
    (hτ : ∀ jj : ℂ, (jj = Complex.I ∨ jj = -Complex.I) →
      i = φ (algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) jj) →
      ∀ u t, (UT.tau u, t) ∈ d.tbl → ∃ Y, ρ' (UT.tau u) = φ Y ∧
        ∃ hm, cR z₀ (eT bs e) Y = mk (fun z ↦ Complex.exp (jj * fv ov₀ u z)) hm)
    (hρ : ∀ s ∈ (D.sub (e.shadow bs)).nodes,
      ρ' s = φ (D.rho (e.shadow bs) (ρR z₀ ov₀ (eT bs e)) s)) :
    UE.val (φ (xR z₀ ov₀ (eT bs e))) ρ' w ≠ 0 := by
  obtain ⟨hgs', hnod⟩ := dep_nodes hg hok
  have hRs := DepPlan.realizes_sub hok (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (shadow_realizesF hg)
  have hsh := shadow_mapU D bs e
  have hlen' : (bs.map D.sub).length = bs.length := List.length_map _
  have hd' := hd
  simp only [lwChkG, Bool.and_eq_true] at hd'
  obtain ⟨hgd, hL⟩ := hd'
  match hn : nf (lookG d.tbl) w, hL with
  | some L, hL =>
    set F := RM.RF z₀ ov₀ (eT bs e)
    have hI : (φ (algebraMap ℂ F Complex.I)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
    obtain ⟨jj, hjj, hij⟩ : ∃ jj : ℂ, (jj = Complex.I ∨ jj = -Complex.I) ∧
        i = φ (algebraMap ℂ F jj) := by
      have : (i - φ (algebraMap ℂ F Complex.I)) * (i + φ (algebraMap ℂ F Complex.I)) = 0 := by
        linear_combination hi - hI
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨Complex.I, Or.inl rfl, by linear_combination h⟩
      · exact ⟨-Complex.I, Or.inr rfl, by rw [map_neg, map_neg]; linear_combination h⟩
    have hj2 : jj ^ 2 = -1 := by
      rcases hjj with rfl | rfl
      · exact Complex.I_sq
      · rw [neg_sq, Complex.I_sq]
    simp only [gdOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hsh, hlen'] at hgd
    obtain ⟨⟨hpr, hpt⟩, htb⟩ := hgd
    set ρh := D.rho (e.shadow bs) (ρR z₀ ov₀ (eT bs e)) with hρh
    set usE : List F := d.pr.map fun a ↦ ρh (.exp a) with husE
    set usT : List F := d.pt.map fun m ↦ EG z₀ bs e jj m with husT
    have hus : ∀ u ∈ usE ++ usT, u ≠ 0 := by
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        exact (hRs.2.1 _ (hpr a ha).1).2
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
        exact EG_ne hg hjj (hpt m hm).1
    -- the germs of the pivots
    have hgE : List.Forall₂ (fun p g ↦ ∃ hm, cR z₀ (eT bs e) p =
        mk (fun z ↦ Complex.exp (g z)) hm) usE (d.pr.map fun a ↦ fv ov₀ a) := by
      refine forall₂_map _ _ _ d.pr fun a ha ↦ ?_
      obtain ⟨hga, hca⟩ := hnod _ (hpr a ha).1
      have hf : fv ov₀ (UE.exp a) = fun z ↦ Complex.exp (fv ov₀ a z) := fv_exp_none rfl
      refine ⟨hf ▸ mer _ hga, ?_⟩
      rw [hca, ρM_eq (mer _ hga), mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by rw [hf]
    have hgT : List.Forall₂ (fun p g ↦ ∃ hm, cR z₀ (eT bs e) p =
        mk (fun z ↦ Complex.exp (g z)) hm) usT
        (d.pt.map fun m z ↦ jj * fv ov₀ (UTN.arg (bs.map D.sub) m) z) := by
      refine forall₂_map _ _ _ d.pt fun m hm ↦ ?_
      rw [fv_arg_dep hok m]
      exact EG_coe hg hjj (hpt m hm).1
    have hlen : usE.length = d.pr.length := by simp [usE]
    rw [nf_sound jj (usE ++ usT) hj2 hus φ (φ (xR z₀ ov₀ (eT bs e))) ρ' (lookG d.tbl)
      (by rw [hκ, hij]) ?_ w L hn]
    · exact (map_ne_zero φ).mpr (lw_ne jj _ hj2 hus L hL)
    intro n t ht
    have hmem := lookG_mem ht
    have hent := htb _ hmem
    simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at hent
    obtain ⟨⟨ha1, hb0⟩, hrest⟩ := hent
    cases htA : tauArg? n with
    | some u =>
      rw [htA] at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨_, hr0⟩, hv⟩, hsu⟩, hzt⟩ := hrest
      have hnu := tauArg?_eq htA
      subst hnu
      obtain ⟨Y, hY, hm, hYg⟩ := hτ jj hjj hij u t hmem
      rw [hY]
      congr 1
      apply (cR z₀ (eT bs e)).injective
      set w' := t.v.drop d.pr.length with hw'
      have hev : t.ev jj (usE ++ usT) =
          algebraMap ℂ F (Complex.exp (jj * t.hi)) * mono usT w' := by
        have hv' : t.v = List.replicate usE.length 0 ++ w' := by rw [hlen]; exact hv
        simp only [Tm.ev, ha1, hb0, hr0, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero,
          zero_add, one_mul]
        rw [hv', mono_append_rep]
      obtain ⟨hm2, hmono⟩ := mono_germ usT _ hgT w'
      rw [hev, map_mul, hYg, hmono,
        show cR z₀ (eT bs e) (algebraMap ℂ F (Complex.exp (jj * t.hi))) =
          algebraMap ℂ (Mer z₀) (Complex.exp (jj * t.hi)) from rfl,
        Mer.algebraMap_eq, mk_mul, mk_eq_mk]
      have hD := relE_sub (h := t.hi) (v := w') (subSh_spec hsu)
        (us := d.pt.map (UTN.arg (bs.map D.sub)))
        (fun u' hu' ↦ by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu'
          exact subSh_spec (hpt m hm).2)
      filter_upwards [rel_germ_dep hgs' _ hD hzt] with z hz
      rw [fv_relE] at hz
      have hmap : ((d.pt.map fun m z ↦ jj * fv ov₀ (UTN.arg (bs.map D.sub) m) z).map (· z)) =
          (((d.pt.map (UTN.arg (bs.map D.sub))).map fun u ↦ fv ov₀ u z).map (jj * ·)) := by
        simp [List.map_map, Function.comp_def]
      simp only [Pi.mul_apply]
      rw [hmap, dotC_map_mul, ← Complex.exp_add]
      congr 1
      linear_combination jj * hz
    | none =>
      rw [htA] at hrest
      rcases n with _ | _ | _ | _ | _ | _ | _ | a | _ | _
      all_goals first | (simp at hrest; done) | skip
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨hsh', hi0⟩, hvl⟩, hsa⟩, hzt⟩ := hrest
      rw [hρ _ hsh']
      congr 1
      apply (cR z₀ (eT bs e)).injective
      have hev : t.ev jj (usE ++ usT) = algebraMap ℂ F (Complex.exp t.hr) * mono usE t.v := by
        simp only [Tm.ev, ha1, hb0, hi0, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero,
          mul_zero, one_mul]
        rw [mono_append_le _ _ _ (by rw [hlen]; exact hvl)]
      obtain ⟨hga, hca⟩ := hnod _ hsh'
      obtain ⟨hm2, hmono⟩ := mono_germ usE _ hgE t.v
      rw [hev, map_mul, hmono,
        show cR z₀ (eT bs e) (algebraMap ℂ F (Complex.exp t.hr)) =
          algebraMap ℂ (Mer z₀) (Complex.exp t.hr) from rfl,
        Mer.algebraMap_eq, mk_mul]
      rw [hca, ρM_eq (mer _ hga), mk_eq_mk]
      have hD := relE_sub (h := t.hr) (v := t.v) (subSh_spec hsa) (us := d.pr)
        (fun u' hu' ↦ subSh_spec (hpr u' hu').2)
      filter_upwards [rel_germ_dep hgs' _ hD hzt] with z hz
      rw [fv_relE] at hz
      simp only [Pi.mul_apply, List.map_map, Function.comp_def]
      rw [fv_exp_none rfl, ← Complex.exp_add]
      beta_reduce
      congr 1
      linear_combination hz

end Dep

/-! ### The composed theorems -/

section Composed

variable (z₀ : ℂ) (bs : List UE) (e : UTN)

/-- **`trigDepK` decides the functions, `W ≠ 0` discharged by `lwChkG` on the normal form**
(both exponential and root families in the plan; the nodes `exp(i u)` of the table with arguments
in the normalized list, `tauInBs`). -/
theorem trigDepK_realG (Dc : List UE → UTN → Option (Option UE)) (hT : TOKN Dc)
    {r : Option UE} (h : trigDepK Dc bs e = some r) (hg : Good z₀ ov₀ (eT bs e))
    (hw : ∀ w, r = some w → ∃ d,
      lwChkG (bs.map (depPlan (e.shadow bs)).sub) (e.mapU (depPlan (e.shadow bs)).sub) w d = true ∧
      tauInBs (bs.map (depPlan (e.shadow bs)).sub) d = true) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  have hd : depOK (e.shadow bs) = true := by
    unfold trigDepK at h; split_ifs at h with hd; exact hd
  have hok : (depPlan (e.shadow bs)).OK (e.shadow bs) := by
    simp only [depOK, Bool.and_eq_true] at hd
    exact DepPlan.ok_spec _ hd.1
  refine trigDepK_spec (Kc := ℂ) Dc hT bs e r h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e))
    (ρR z₀ ov₀ (eT bs e)) (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _) (shadow_realizesF hg)
    (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (gen_T hg) ?_
  intro w hwr M _ φ i hi ρ' hκ hτ hρ
  obtain ⟨d, hd, hb⟩ := hw w hwr
  refine lwG_ne_dep hg hok hd φ i hi ρ' hκ ?_ hρ
  intro jj hjj hij u t hut
  set D := depPlan (e.shadow bs)
  have hu : u ∈ bs.map D.sub := by
    simp only [tauInBs, List.all_eq_true] at hb
    have := hb _ hut
    simpa [tauArg?_tau] using this
  obtain ⟨m, hm, hmu⟩ := List.getElem_of_mem hu
  have hm' : m < bs.length := by simpa using hm
  have hau : UTN.arg (bs.map D.sub) m = u := (arg_eq hm).trans hmu
  subst hau
  obtain ⟨hM, hE⟩ := EG_coe hg hjj hm'
  refine ⟨EG z₀ bs e jj m, ?_, ?_⟩
  · rw [hτ m hm', hij, EG, map_add, map_mul]
  · rw [fv_arg_dep hok m]
    exact ⟨hM, hE⟩

/-- **The linearization `TL.trigLinK` decides the functions with `normDep` applied
(`depOK = true`), `W ≠ 0` discharged by `lwChkG` on the normal form**: `LinHypT` holds, the
values `∏ (Cⱼ + i Sⱼ)^{βⱼ}` of the nodes `exp(i u)`, `u = ∑ βⱼ bⱼ` (normalized arguments), being
the germs `exp(± I u)`. -/
theorem trigLinK_realG' (Td : List UE → UTN → Option (Option UE)) (hT : TOKN Td) {w : UE}
    (h : TL.trigLinK Td bs e = some (some w)) (hdep : depOK (e.shadow bs) = true)
    (hg : Good z₀ ov₀ (eT bs e))
    (hw : ∃ d, lwChkG (bs.map (depPlan (e.shadow bs)).sub)
      (e.mapU (depPlan (e.shadow bs)).sub) w d = true) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  have hok : (depPlan (e.shadow bs)).OK (e.shadow bs) := by
    have hd := hdep
    simp only [depOK, Bool.and_eq_true] at hd
    exact DepPlan.ok_spec _ hd.1
  refine TL.trigLinK_spec (Kc := ℂ) Td hT bs e (some w) h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e))
    (ρR z₀ ov₀ (eT bs e)) (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _) (shadow_realizesF hg)
    (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (trigRel_T hg) (gen_T hg) ?_
  intro w' hw'
  obtain rfl := Option.some.inj hw'
  rw [TL.LinHypT, if_pos hdep]
  intro M _ φ i hi ρ' hκ hτ hρ
  obtain ⟨d, hd⟩ := hw
  set D := depPlan (e.shadow bs)
  obtain ⟨hgs', hnod⟩ := dep_nodes hg hok
  have hRF := shadow_realizesF hg
  refine lwG_ne_dep hg hok hd φ i hi ρ' hκ ?_ hρ
  intro jj hjj hij u t hut
  have hsh := shadow_mapU D bs e
  obtain ⟨hwn, hsu⟩ := ent_tau hd hut
  rw [hsh] at hsu
  obtain ⟨β, hval, hρu⟩ := hτ u hwn
  have hlen' : (bs.map D.sub).length = bs.length := List.length_map _
  rw [hlen'] at hval hρu
  refine ⟨∏ j ∈ Finset.range bs.length, EG z₀ bs e jj j ^ TL.vget β j, ?_, ?_⟩
  · rw [hρu, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_zpow₀, EG, map_add, map_mul, hij]
  · obtain ⟨⟨hs, hS⟩, ⟨hp, hP⟩⟩ := prodE_germ (e := e) hg hjj β bs.length le_rfl
    -- the arguments of the normal form have the values of the arguments
    have harg : ∀ j < bs.length, UE.val (xR z₀ ov₀ (eT bs e)) (D.rho (e.shadow bs)
        (ρR z₀ ov₀ (eT bs e))) (UTN.arg (bs.map D.sub) j) =
        UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j) := by
      intro j hj
      rw [arg_map]
      exact DepPlan.val_sub hok _ _ hRF _ fun s hs ↦
        List.mem_append_left _ (UTN.nodes_sumL bs _ (UTN.arg_mem bs j hj) s hs)
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [harg j (Finset.mem_range.mp hj)]] at hval
    have hgu : Good z₀ ov₀ u := good_of_nodes u fun s hs ↦ (hnod s (hsu s hs)).1
    have hvu : cR z₀ (eT bs e) (UE.val (xR z₀ ov₀ (eT bs e))
        (D.rho (e.shadow bs) (ρR z₀ ov₀ (eT bs e))) u) = mk (fv ov₀ u) (mer u hgu) := by
      rw [← val_map (cR z₀ (eT bs e)) _ _ (ρM z₀ ov₀) u fun s hs ↦ (hnod s (hsu s hs)).2.symm]
      exact val_M u hgu
    rw [hval, hS] at hvu
    rw [mk_eq_mk] at hvu
    have hE : (fun z ↦ Complex.exp (jj * ∑ j ∈ Finset.range bs.length,
        (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z)) =ᶠ[𝓝[≠] z₀]
        (fun z ↦ Complex.exp (jj * fv ov₀ u z)) := by
      filter_upwards [hvu] with z hz
      beta_reduce at hz ⊢
      rw [hz]
    refine ⟨hp.congr hE, ?_⟩
    rw [hP, mk_eq_mk]
    exact hE

end Composed

end Uni.LW
