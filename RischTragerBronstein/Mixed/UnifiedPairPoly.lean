import RischTragerBronstein.Mixed.UnifiedClassCore
import RischTragerBronstein.Mixed.ExpSumPrde

/-!
# Sums of exponentials of polynomials: a class elementary for one value of the constant only

`xpPar` answers when the parametric Risch equation `y′ + χ y = a_s − c a_t` of two terms of one
character has no solution. When it has a solution `(c, y)`, `(a_s − c a_t) m_s` is elementary
and the class `(a_s + K a_t) m_s`, `K = m_t/m_s`, is elementary exactly when `K = −c`
(`cos x² + cos(x² + 1)`: `c = 1`, is `e^{i} = −1`?). `xpPair` proposes `c` from the solver and
checks it by the decision of the term `(a_s − c a_t) m_s`; its answer is *not elementary* under
the hypothesis `m_t/m_s + c ≠ 0`, an explicit expression in the nodes.

* `Uni.candP`: the constant of the solution of the parametric equation, when the exponents of
  the two monomials differ by a nonzero constant;
* **`Uni.xpPair`** (`xpPair_spec`, `xpPair_ok : UOKN xpPair`);
* **`Uni.tDecideXPK`** (`tDecideXPK_spec`): `runTrigNK xpPair`;
* `Uni.runRealK` (**`runRealK_spec`**): the same on an input without sine and cosine, `i`
  adjoined inside the theorem (`runTrigNK` on `e + 0 · cos(0)`, as `runReal`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The constant `c` of a solution of `y′ + χ y = a_s − c a_t`, when the exponents of the two
monomials differ by a nonzero constant. -/
def candP (ps : List (CPoly (NFC.NF f))) (s t : XT) : List (ℚ × ℚ) :=
  if (trim (CPoly.sub (qcomb ps t.1) (qcomb ps s.1))).length = 1 then
    match frK f s.2, frK f t.2 with
    | some u, some w =>
      (((CPoly.prdeRationalG (CPoly.deriv (qcomb ps s.1)) [1] (CPoly.mul u.1 w.2)
        (CPoly.mul w.1 u.2) (CPoly.mul u.2 w.2)).map fun cy ↦
          (cy.1.1.getD 0 0, cy.1.1.getD 1 0)).toList).filter fun pq ↦ !decide (pq = (0, 0))
    | _, _ => []
  else []

/-- The characters of two exponent vectors are equal. -/
def sameCh (ps : List (CPoly (NFC.NF f))) (c c' : List ℤ) : Bool :=
  isZero (CPoly.sub (CPoly.deriv (qcomb ps c)) (CPoly.deriv (qcomb ps c')))

/-- **No constant `K` makes `(a_s + K a_t) m_s` elementary**: the parametric Risch equation of
the two coefficients has no solution; or it has the solution `(c, z)`, the equation of `a_t`
alone has none — so that `K = −c` is the only candidate — and the term `(a_s − c a_t) m_s` is
decided *not elementary* (`dT`). -/
def uncP (dT : XT → Option Bool) (ps : List (CPoly (NFC.NF f))) (s t : XT) : Bool :=
  match frK f s.2, frK f t.2 with
  | some u, some w =>
    match CPoly.prdeRationalG (CPoly.deriv (qcomb ps s.1)) [1] (CPoly.mul u.1 w.2)
      (CPoly.mul w.1 u.2) (CPoly.mul u.2 w.2) with
    | none => true
    | some cy =>
      (CPoly.prdeRationalG (CPoly.deriv (qcomb ps s.1)) [1] (CPoly.mul w.1 u.2) []
        (CPoly.mul u.2 w.2)).isNone &&
      decide (cy.1 = ((cy.1.1.getD 0 0 : ℚ) : NFC.NF f) +
        ((cy.1.1.getD 1 0 : ℚ) : NFC.NF f) * NFC.mk f [0, 1]) &&
      (dT (s.1, .add s.2 (.neg (.mul (cstU (cy.1.1.getD 0 0) (cy.1.1.getD 1 0)) t.2))) ==
        some false)
  | _, _ => false

end Dec

/-- **Sums of exponentials of polynomials over `ℚ(i)`, a class of terms of one character that
are not elementary**, for a finder `F` (`pairFind`, `classFind`): `some none` — not elementary;
`some (some w)` — not elementary when `w ≠ 0`. -/
def xpPairG (F : Finder) (e : UE) : Option (Option UE) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) then
      (polys fIae (expNodes e)).bind fun ps ↦
        (xpar (expNodes e) e).bind fun l ↦
          F (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
            (fun c c' ↦ !sameCh fIae ps c c') (decT fIae ps) (candP fIae ps)
            (uncP fIae (decT fIae ps) ps) (expNodes e) (grpX l)
    else none
  else none

/-- **Sums of exponentials of polynomials over `ℚ(i)`, two terms of one character that are not
elementary**: `some (some w)` — not elementary when `w ≠ 0`. -/
def xpPair (e : UE) : Option (Option UE) := xpPairG pairFind e

/-- `runTrigNK` with `xpPair`, under the gate of `tDecideXP`. -/
def tDecideXPK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xpPair bs e else none

/-- **A decider over `ℚ(i)` that answers under a hypothesis, on an expression without `i`**:
`runTrigNK D` on `e + 0 · cos(0)`. -/
def runRealK (D : UE → Option (Option UE)) (e : UE) : Option (Option UE) :=
  if xcount e ≤ 256 then runTrigNK D [.cst 0] (realN e) else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, then the terms one by one
/-- **`xpPairG` is correct** for a correct finder: not elementary, when the expression it
returns does not vanish. -/
theorem xpPairG_spec (F : Finder) (hF : FindOK F) (e : UE) (r : Option UE)
    (h : xpPairG F e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpPairG at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hN
  obtain ⟨hnodes, hκm⟩ := hN
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes hps hl
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, expNodes, List.mem_dedup] at hN
    exact (List.mem_filter.mp hN).1
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  -- the generators
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ P : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative P) * ρ N := fun N hN ↦ by
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, toPoly p, by rw [h1, hv, deriv_eval₂_const ι hιc x hx]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
  have hgsP : Differential.XP.GenP x gs := by
    intro g hg
    rw [hgsdef] at hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    refine ⟨h2, h1, ?_, UE.val x ρ a, ?_, rfl⟩
    · show (UE.val x ρ a)′ ∈ _
      rw [hv, deriv_eval₂_const ι hιc x hx]
      exact eval₂_mem_PX ι hιc x _
    · rw [hv]
      exact eval₂_mem_PX ι hιc x _
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgsP g hg).1, (hgsP g hg).2.1⟩
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x {t | t ∈ gs.map Prod.fst} ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · refine Subfield.subset_closure (Or.inl (Or.inr ?_))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ P : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative P) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xpar_spec x ρ ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpX_spec x ρ ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hchar : ∀ v : List ℤ, Differential.lin gs v =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps v))) := fun v ↦ by
    rw [hgsdef, hlin v, toPoly_deriv]
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool), zDec fIae ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDec at hbz
    split at hbz
    · cases hbz
    · rename_i p ps'
      obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
      split_ifs at hbz with hda
      obtain rfl := Option.some.inj hbz
      rcases hns' : ns with _ | ⟨N, ns'⟩
      · rw [hns'] at hps
        cases hps
      · have hNm : N ∈ ns := by rw [hns']; exact List.mem_cons_self ..
        rw [hns'] at hps
        obtain ⟨a, ha, hps⟩ := Option.bind_eq_some_iff.mp hps
        obtain ⟨p', hp', hps⟩ := Option.bind_eq_some_iff.mp hps
        obtain ⟨ps'', -, hps⟩ := Option.map_eq_some_iff.mp hps
        obtain ⟨rfl, -⟩ := List.cons.inj hps
        obtain rfl := expArg_some ha
        obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hNm)
        have hv := polyK_val x ρ fIae UT.kap ι hιg a p' hp'
        have key := Tower.decideExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
          p' hda hC hconst ι x (ρ (.exp a)) hιc hx
          (by rw [h1, hv, deriv_eval₂_const ι hιc x hx]) h2 (ns.map ρ) hts (genT _)
          (fun _ ↦ NFC.mk fIae [0, 1]) t
        rw [toMEc_val x ρ _ rfl hιg c t ht] at key
        exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool), decT fIae ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    have hm0 : Differential.mono gs s.1 ≠ 0 := by
      rw [hgsdef, mono_gsOf]
      exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
    have hmd : (Differential.mono gs s.1)′ =
        eval₂ ι x (derivative (toPoly (qcomb ps s.1))) * Differential.mono gs s.1 := by
      rw [Differential.XP.mono_deriv' gs s.1 hgs2, hgsdef, hlin]
    unfold decT at hb'
    split_ifs at hb' with hz
    · -- the monomial is a constant
      have hz' : derivative (toPoly (qcomb ps s.1)) = 0 := by
        rw [← toPoly_deriv]
        exact (CPoly.isZero_iff _).mp hz
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [hmd, hz', eval₂_zero, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ hm0, one_mul] at h3
    · obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      split_ifs at hb' with hda
      obtain rfl := Option.some.inj hb'
      have key := Tower.decideExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
        (qcomb ps s.1) hda hC hconst ι x (Differential.mono gs s.1) hιc hx hmd hm0 (ns.map ρ) hts
        (genT _) (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
      have hv : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
          fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
        rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
        rfl
      rw [hv] at key
      exact key
  have hinj : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have hsm : ∀ c c' : List ℤ, sameCh fIae ps c c' = true ↔
      Differential.lin gs c = Differential.lin gs c' := fun c c' ↦ by
    rw [hchar, hchar, sameCh, CPoly.isZero_iff, toPoly_sub]
    constructor
    · intro h1
      rw [sub_eq_zero.mp h1]
    · intro h1
      refine sub_eq_zero.mpr (sub_eq_zero.mp (hinj _ ?_))
      rw [eval₂_sub, h1, sub_self]
  subst hgsdef
  rw [← hnsdef] at h
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XP.RX x := fun s hs ↦ by
    obtain ⟨-, t', ht'⟩ := g1 s hs
    exact toMEc_RX x ρ hκ' s.2 t' ht'
  refine hF E x ρ ns
    (fun N hN ↦ by
      obtain ⟨a, p, rfl, -⟩ := hpm N hN
      rfl) hκ' hgs2 l' g2 (Differential.XP.RX x)
    (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ hc))
    hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XP.hasElementaryIntegral_term_of_sum' x hx _ hgsP gen G c2 c1 w hwG hw0 hEG)
    (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
    (fun c c' ↦ !sameCh fIae ps c c')
    (fun s _ hnz h0 ↦ by
      rw [hchar] at h0
      have h1 := (CPoly.isZero_iff _).mpr (hinj _ h0)
      simp [h1] at hnz)
    (fun s _ t _ h1 ↦ (hsm _ _).mp h1)
    (fun s _ t _ h1 h2 ↦ by
      simp [(hsm _ _).mpr h2] at h1)
    (decT fIae ps) hT (candP fIae ps) (uncP fIae (decT fIae ps) ps) ?_
    e hvale r h hw
  -- the parametric rule
  intro s hs t ht hu hs0 K hK hE
  unfold uncP at hu
  split at hu
  · rename_i u w hus hwt
    obtain ⟨hu0, hua⟩ := frK_val fIae x ρ ι hιg hinj s.2 u hus
    obtain ⟨hw0, hwa⟩ := frK_val fIae x ρ ι hιg hinj t.2 w hwt
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
      Differential.XB.exists_rde_of_sum_poly x hx _ hgsP gen
        [(s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)]
        (fun p hp ↦ by
          rw [List.mem_singleton.mp hp]
          exact add_mem (hcoefR s hs)
            (mul_mem (Subfield.subset_closure (Set.mem_insert_of_mem _ hK)) (hcoefR t ht)))
        (List.nodup_singleton _) (s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)
        (List.mem_singleton_self _) hs0
        (by
          rw [List.map_singleton, List.sum_singleton, Differential.XP.termVal', mono_gsOf]
          exact hE)
    have hev : ∀ P : (NFC.NF fIae)[X], ψ (eval₂ ι x P) = eval₂ (ψ.comp ι) (ψ x) P :=
      fun P ↦ Polynomial.hom_eval₂ P ι ψ x
    have hιc' : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ by
      change (ψ (ι r))′ = 0
      rw [hψd, hιc, map_zero]
    have hx' : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
    have hinj' : ∀ P : (NFC.NF fIae)[X], eval₂ (ψ.comp ι) (ψ x) P = 0 → P = 0 :=
      eval₂_x_inj (ψ.comp ι) hιc' (ψ x) hx'
    have hu1 : eval₂ (ψ.comp ι) (ψ x) (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj' _ h0)
    have hw1 : eval₂ (ψ.comp ι) (ψ x) (toPoly w.2) ≠ 0 := fun h0 ↦ hw0 (hinj' _ h0)
    have hGn0 : toPoly (CPoly.deriv (qcomb ps s.1)) ≠ 0 := fun h0 ↦ hs0 (by
      rw [hchar, h0, eval₂_zero])
    have hK' : (ψ K)′ = 0 := by rw [hψd, hK, map_zero]
    simp only at heq
    rw [hchar, hua, hwa, map_add, map_mul, map_div₀, map_div₀, hev, hev, hev, hev, hev] at heq
    have hD0 : toPoly (CPoly.mul u.2 w.2) ≠ 0 := by
      rw [toPoly_mul]
      exact mul_ne_zero hu0 hw0
    have heqA : y′ + eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * y =
        eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul u.1 w.2)) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul u.2 w.2)) +
          ψ K * (eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul w.1 u.2)) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul u.2 w.2))) := by
      rw [heq, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul, eval₂_mul]
      field_simp
    split at hu
    · rename_i hnone
      exact Differential.XB.no_rde_of_prde (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hGn0 hD0 hnone
        (ψ K) y hK' hy heqA
    · rename_i cy hcy
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
      obtain ⟨⟨hA1, hcrep⟩, hdN⟩ := hu
      have hKc := Differential.XB.prde_const_unique (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hGn0 hD0
        cy.1 cy.2 hcy (Option.isNone_iff_eq_none.mp hA1) (ψ K) y hK' hy heqA
      have hK2 : K = -ι cy.1 := ψ.injective (by
        rw [hKc, map_neg]
        rfl)
      have hιcy : ι cy.1 = UE.val x ρ (cstU (cy.1.1.getD 0 0) (cy.1.1.getD 1 0)) := by
        conv_lhs => rw [hcrep]
        rw [map_add, map_mul, map_ratCast, map_ratCast, hιg]
        rfl
      have h1 : tvx x ρ ns
          (s.1, .add s.2 (.neg (.mul (cstU (cy.1.1.getD 0 0) (cy.1.1.getD 1 0)) t.2))) =
          (UE.val x ρ s.2 + K * UE.val x ρ t.2) * monoV (ns.map ρ) s.1 := by
        rw [tvx, hK2, hιcy]
        simp only [UE.val]
        ring
      have h2 := (hT _ false hdN).mp (by rw [h1]; exact hE)
      cases h2
  · cases hu

/-- **`xpPair` is correct**: not elementary, when the expression it returns does not vanish. -/
theorem xpPair_spec (e : UE) (r : Option UE) (h : xpPair e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) :=
  xpPairG_spec pairFind pairFind_ok e r h hC hconst x ρ hx hR hG hw

/-- **`runRealK D` is correct** for a correct `D` (`UOKN`): an answer `some r` means that the
value of `e` has no elementary integral, provided, when `r = some w`, that `w` does not vanish
in the realizations of the reading of `e + 0 · cos(0)`: `i² = −1`, `ρ′ κ = i`,
`ρ′ (exp(κ · 0)) = 1`, `ρ′ = φ ∘ ρ` on the nodes of `e`. -/
theorem runRealK_spec (D : UE → Option (Option UE)) (hD : UOKN D) (e : UE) (r : Option UE)
    (h : runRealK D e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i → ρ' (UT.tau (.cst 0)) = 1 →
        (∀ s ∈ e.nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runRealK at h
  split_ifs at h
  have hR' : Realizes x ρ ((realN e).shadow [.cst 0]) := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := hR
    refine ⟨fun n a hm ↦ r1 n a ((shadow_realN_nodes e _).mp hm),
      fun a hm ↦ r2 a ((shadow_realN_nodes e _).mp hm),
      fun a hm ↦ r3 a ((shadow_realN_nodes e _).mp hm),
      fun a hm ↦ r4 a ((shadow_realN_nodes e _).mp hm),
      fun c hm ↦ r5 c ((shadow_realN_nodes e _).mp hm)⟩
  have hz0 : (UE.val x ρ (.cst 0))′ = 0 := by
    change (((0 : ℚ) : E))′ = 0
    exact Differential.deriv_ratCast_L _
  have key := runTrigNK_spec D hD [.cst 0] (realN e) r h hC x ρ (fun _ ↦ 0) (fun _ ↦ 1) hx hR'
    (fun j hj ↦ by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      change (0 : E)′ = (UE.val x ρ (.cst 0))′ * 1
      rw [hz0, map_zero, zero_mul])
    (fun j hj ↦ by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      change (1 : E)′ = -((UE.val x ρ (.cst 0))′ * 0)
      simp)
    (fun j _ ↦ by norm_num)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · exact subset_adjoin Kc _ (Set.mem_insert _ _)
      · exact subset_adjoin Kc _ (Set.mem_insert_of_mem _
          (Or.inr ⟨s, (shadow_realN_nodes e s).mpr hs, rfl⟩)))
    (fun w hw' M _ φ i hi ρ' hκ hτ hsh ↦ hw w hw' M φ i hi ρ' hκ
      (by
        have h0 := hτ 0 (by simp)
        simpa [UTN.arg] using h0)
      (fun s hs ↦ hsh s ((shadow_realN_nodes e s).mpr hs)))
  have hv : (realN e).val x ρ (fun _ ↦ (0 : E)) (fun _ ↦ (1 : E)) = UE.val x ρ e := by
    simp [realN, UTN.val, UE.val]
  rw [hv] at key
  exact key

theorem xpPair_ok : UOKN xpPair :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xpPair_spec e₀ r h hC hconst x ρ hx hR hG hw

/-- **Sines and cosines of several polynomial arguments beside exponentials of polynomials, a
class of two terms that is elementary for one value of the constant only**: an answer of
`tDecideXPK` means *not elementary*, in every differential field generated over its constants
by `x`, the values `S j`, `C j` of the sines and the cosines of the arguments and the values of
the other nodes, when the expression `w = m_t/m_s + c` it returns does not vanish in the
realizations of the reading (`runTrigNK_spec`). -/
theorem tDecideXPK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXPK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXPK at h
  split_ifs at h
  exact runTrigNK_spec xpPair xpPair_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Spec

end Uni
