import RischTragerBronstein.Mixed.UnifiedTrigDep

/-!
# Sums of exponentials of polynomials: several terms of one character

Two terms `a₁ m₁`, `a₂ m₂` of the expansion whose monomials have the same character
(`e^{i(x² + 1)}` and `e^{ix²}`) differ by a constant factor `m₁/m₂` that the equations of the
nodes do not determine, so `xpDecide` gives no answer when such a class contains a term that is
not elementary. But the factor is a **nonzero** constant: if all the terms of the class but one
are elementary, the class is elementary exactly when the remaining term is, whatever the
constants are. So `cos x² + x cos(x² + 1)` is not elementary without any hypothesis on the
constant `e^{i}`.

* **`Uni.xpDecideC`** (`xpDecideC_spec`, `xpDecideC_ok : UOK xpDecideC`): as `xpDecide`, and
  *not elementary* when a term of non-zero character is not elementary while the other terms of
  its character are. The decisions of the terms are computed once.
* **`Uni.tDecideXPC`** (`tDecideXPC_spec`, `tDecideXPC_tok`): `runTrigN xpDecideC` under the
  gate of `tDecideXP`.

When two terms of one character are both not elementary (`cos x² + cos(x² + 1)`) the answer
depends on the constant (here on `e^{i} ≠ −1`) and there is still no answer.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- `t` is `s`, or has another character. -/
def otherCh (ps : List (CPoly (NFC.NF f))) (s t : XT) : Bool :=
  decide (t.1 = s.1) ||
    !isZero (CPoly.sub (CPoly.deriv (qcomb ps t.1)) (CPoly.deriv (qcomb ps s.1)))

/-- The other terms with the character of `s` are elementary. -/
def singleE (ps : List (CPoly (NFC.NF f))) (ds : List (XT × Option Bool)) (s : XT) : Bool :=
  ds.all fun td ↦ otherCh f ps s td.1 || td.2 == some true

end Dec

/-- **Sums of exponentials of polynomials over `ℚ(i)`, classes of one character**: as
`xpDecide`; *not elementary* when a term of non-zero character is not elementary and every
other term of the same character is (the terms of one character differ by nonzero constant
factors). -/
def xpDecideC (e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) then
      (polys fIae (expNodes e)).bind fun ps ↦
        (xpar (expNodes e) e).bind fun l ↦
          if ((grpX l).map fun s ↦ (s, decT fIae ps s)).all (fun sd ↦ sd.2.isSome) then
            if ((grpX l).map fun s ↦ (s, decT fIae ps s)).all (fun sd ↦ sd.2 == some true) then
              some true
            else if ((grpX l).map fun s ↦ (s, decT fIae ps s)).any fun sd ↦
                sd.2 == some false && !zeroCh fIae ps sd.1 &&
                  singleE fIae ps ((grpX l).map fun s ↦ (s, decT fIae ps s)) sd.1 then some false
            else none
          else none
    else none
  else none

/-- **Sines and cosines of several polynomial arguments, with exponentials of polynomials**:
`runTrigN` with `xpDecideC`, under the gate of `tDecideXP`. -/
def tDecideXPC (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xpDecideC bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the number field `ℚ(i)` as a field of constants, then the terms one by one
/-- **`xpDecideC` is correct** (the shape of `uDecideS_spec`). -/
theorem xpDecideC_spec (e : UE) (ans : Bool) (h : xpDecideC e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpDecideC at h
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
  have hT : ∀ s ∈ l', ∀ b' : Bool, decT fIae ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s _ b' hb'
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
  have hds : ∀ s ∈ l', (s, decT fIae ps s) ∈ l'.map fun s ↦ (s, decT fIae ps s) :=
    fun s hs ↦ List.mem_map.mpr ⟨s, hs, rfl⟩
  split_ifs at h with hall hbt hany
  · -- every term is elementary
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [hvale]
    refine hei_list_sum _ l' fun s hs ↦ ?_
    have h1 := List.all_eq_true.mp hbt _ (hds s hs)
    rw [beq_iff_eq] at h1
    exact (hT s hs true h1).mpr rfl
  · -- a term is not elementary, the others of its character are
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exfalso
    obtain ⟨sd, hsd, hs'⟩ := List.any_eq_true.mp hany
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs'
    obtain ⟨⟨hsd', hsz⟩, hsing⟩ := hs'
    have hsz' : Differential.lin gs s.1 ≠ 0 := by
      rw [hchar]
      intro h0
      have h1 := eval₂_x_inj ι hιc x hx _ h0
      rw [zeroCh, (CPoly.isZero_iff _).mpr h1] at hsz
      cases hsz
    -- the other terms of the character of `s` removed
    obtain ⟨l2, hl2⟩ : ∃ l2 : List XT, l2 = l'.filter (otherCh fIae ps s) := ⟨_, rfl⟩
    have hl2m : ∀ t ∈ l2, t ∈ l' ∧ otherCh fIae ps s t = true := fun t ht ↦ by
      rw [hl2] at ht
      exact List.mem_filter.mp ht
    have hrest : HasElementaryIntegral
        ((l'.filter fun a ↦ !otherCh fIae ps s a).map (tvx x ρ ns)).sum := by
      refine hei_list_sum _ _ fun t ht ↦ ?_
      obtain ⟨htl, htp⟩ := List.mem_filter.mp ht
      have h1 := List.all_eq_true.mp hsing _ (hds t htl)
      rw [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · rw [h1] at htp
        cases htp
      · exact (hT t htl true h1).mpr rfl
    have hE2 : HasElementaryIntegral (l2.map (tvx x ρ ns)).sum := by
      have h1 : (l2.map (tvx x ρ ns)).sum = UE.val x ρ e -
          ((l'.filter fun a ↦ !otherCh fIae ps s a).map (tvx x ρ ns)).sum := by
        rw [hvale, sum_filter_split (otherCh fIae ps s) (tvx x ρ ns) l', hl2]
        ring
      rw [h1]
      exact hE.sub hrest
    have g2' : (l2.map Prod.fst).Nodup := by
      rw [hl2]
      exact g2.sublist (List.filter_sublist.map _)
    have hs2 : s ∈ l2 := by
      rw [hl2]
      exact List.mem_filter.mpr ⟨hs, by simp [otherCh]⟩
    -- the terms grouped by character
    obtain ⟨G, c1, c2, c3, -, c5⟩ := Differential.XP.exists_class_groups x gs hgs2
      (l2.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun p hp ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hp
        obtain ⟨-, t, ht⟩ := g1 s' (hl2m s' hs').1
        exact toMEc_RX x ρ hκ' s'.2 t ht)
      (by
        rw [List.map_map]
        exact g2')
    have hsumG : (G.map (Differential.XP.termVal' gs)).sum = (l2.map (tvx x ρ ns)).sum := by
      rw [c3, List.map_map]
      congr 1
      exact List.map_congr_left fun s' _ ↦ htv s'
    have hwG : (s.1, UE.val x ρ s.2) ∈ G := by
      refine c5 _ (List.mem_map.mpr ⟨s, hs2, rfl⟩) fun p hp hc ↦ ?_
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hp
      have h1 := (hl2m s' hs').2
      rw [otherCh, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      rcases h1 with h1 | h1
      · have := List.inj_on_of_nodup_map g2 (hl2m s' hs').1 hs h1
        rw [this]
      · exfalso
        simp only at hc
        rw [hchar, hchar] at hc
        have h2 : eval₂ ι x (toPoly (CPoly.sub (CPoly.deriv (qcomb ps s'.1))
            (CPoly.deriv (qcomb ps s.1)))) = 0 := by
          rw [toPoly_sub, eval₂_sub, hc, sub_self]
        have h3 := eval₂_x_inj ι hιc x hx _ h2
        rw [(CPoly.isZero_iff _).mpr h3] at h1
        cases h1
    have hmain := Differential.XP.hasElementaryIntegral_term_of_sum' x hx gs hgsP gen G c2 c1
      (s.1, UE.val x ρ s.2) hwG hsz' (by rw [hsumG]; exact hE2)
    rw [htv] at hmain
    have := (hT s hs false hsd').mp hmain
    cases this

theorem xpDecideC_ok : UOK xpDecideC :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xpDecideC_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several polynomial arguments beside exponentials of polynomials,
several terms of one character**: an answer of `tDecideXPC` is the decision, in every
differential field generated over its constants by `x`, the values `S j`, `C j` of the sines
and the cosines of the arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and
the values of the other nodes. -/
theorem tDecideXPC_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXPC bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXPC at h
  split_ifs at h
  exact runTrigN_spec xpDecideC xpDecideC_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideXPC_tok : TOK tDecideXPC :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXPC_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
