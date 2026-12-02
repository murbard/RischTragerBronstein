import RischTragerBronstein.Mixed.ClassMultiK

/-!
# Classes of several terms over `ℚ(i)(x)`: the relations between the constants

`xpMulti` (`UnifiedClassMulti.lean`) answers *not elementary* when no constants `K_u` make the
merged class `(a_s + ∑ K_u a_u) m_s` elementary. When the coefficients are dependent modulo the
image of `y ↦ y′ + χ y` (`exp(x²) + exp(x² + 1)/x + exp(x² + 2)(1 + 1/x)`: `K₂ = −1`,
`K₁ = 1`), the constants that make it elementary satisfy linear relations `c₀ + ∑ c_u K_u = 0`
over `ℚ(i)`; for the realized constants `K_u = m_u/m_s = e^{h_u}` the class is then not
elementary unless `W = c₀ + ∑ c_u m_u/m_s = 0`, which the Lindemann–Weierstrass theorem
excludes (the `h_u ∈ ℚ(i)` distinct and nonzero). The answer is *not elementary* under the
hypothesis `W ≠ 0`.

* `Uni.relPar` (**`relPar_spec`**): the parametric equation over `ℚ(i)(x)` with several
  parameters: no solution (`c₀ = 1`, `c = 0`), or a relation proposed from the residuals of the
  elimination loop and checked by `relQ` (`rel_of_relQ`);
* **`Uni.xpMultiK`** (`xpMultiK_spec`, `xpMultiK_ok : UOKN xpMultiK`), `Uni.tDecideXPMK`
  (`runTrigNK`), `runRealK xpMultiK` for the inputs without sine and cosine.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- An element of `ℚ(i)` as `(p, q)`, `p + q i` (checked). -/
def toQQ (c : NFC.NF f) : Option (ℚ × ℚ) :=
  if c = ((c.1.getD 0 0 : ℚ) : NFC.NF f) + ((c.1.getD 1 0 : ℚ) : NFC.NF f) * NFC.mk f [0, 1] then
    some (c.1.getD 0 0, c.1.getD 1 0)
  else none

/-- A relation proposed from the residuals (at most six candidates), checked by `relQ`. -/
def relFind (Gn D A₀ : CPoly (NFC.NF f)) (As : List (CPoly (NFC.NF f))) :
    Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  ((relCands (resRows Gn A₀ As D) As.length).take 6).findSome? fun c ↦
    if decide (c.2.length = As.length) && relQ Gn D ((c.1, A₀) :: c.2.zip As) then
      (toQQ f c.1).bind fun q0 ↦ (mapO (toQQ f) c.2).map fun qs ↦ (q0, qs)
    else none

/-- **The relations of `y′ + Gn y = A₀/D + ∑ K_j A_j/D`**: no solution for any constants
(the relation `1 = 0`), or a checked relation. -/
def relPar (Gn A₀ : CPoly (NFC.NF f)) (As : List (CPoly (NFC.NF f))) (D : CPoly (NFC.NF f)) :
    Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  if !CPoly.prdeRationalM Gn [1] A₀ As D then some ((1, 0), As.map fun _ ↦ (0, 0))
  else relFind f Gn D A₀ As

/-- The test of `xpMultiK`: the coefficients over one denominator, then `relPar`. -/
def relPM (ps : List (CPoly (NFC.NF f))) (s : XT) (R : List XT) :
    Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  match (frK f s.2).bind fun u ↦ frAcc f (u.1, [], u.2) R with
  | some a => relPar f (CPoly.deriv (qcomb ps s.1)) a.1 a.2.1 a.2.2
  | none => none

/-- The exponents of two monomials differ by a nonzero constant. -/
def lwP (ps : List (CPoly (NFC.NF f))) (u s : XT) : Bool :=
  decide ((trim (CPoly.sub (qcomb ps u.1) (qcomb ps s.1))).length = 1)

end Dec

section RelSpec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
variable {E : Type} [Field E] [Differential E] [CharZero E]

/-- The value of `(p, q)`: `p + q i`, `i = ι(mk [0, 1])`. -/
noncomputable def qv (ι : NFC.NF f →+* E) (q : ℚ × ℚ) : E :=
  (q.1 : E) + (q.2 : E) * ι (NFC.mk f [0, 1])

lemma toQQ_ι (ι : NFC.NF f →+* E) (c : NFC.NF f) (q : ℚ × ℚ) (h : toQQ f c = some q) :
    ι c = qv f ι q := by
  unfold toQQ at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  conv_lhs => rw [hc]
  rw [map_add, map_mul, map_ratCast, map_ratCast]
  rfl

lemma qv_cstU (x : E) (ρ : UE → E) (ι : NFC.NF f →+* E) (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (q : ℚ × ℚ) : UE.val x ρ (cstU q.1 q.2) = qv f ι q := by
  rw [qv, hι]
  rfl

lemma zip_sumKA (ι : NFC.NF f →+* E) (x : E) (D : CPoly (NFC.NF f)) :
    ∀ (ks : List E) (cs : List (NFC.NF f)) (As : List (CPoly (NFC.NF f))),
      cs.length = As.length →
      ((ks.zip (cs.zip As)).map fun kp ↦
        kp.1 * (eval₂ ι x (toPoly kp.2.2) / eval₂ ι x (toPoly D))).sum =
      Differential.XB.sumKA ι x D ks As
  | k :: ks, c :: cs, A :: As, h => by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      zip_sumKA ι x D ks cs As (by simpa using h), Differential.XB.sumKA]
  | [], _, _, _ => by simp [Differential.XB.sumKA]
  | _ :: _, [], [], _ => by simp [Differential.XB.sumKA]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

lemma zip_rel (ι : NFC.NF f →+* E) :
    ∀ (ks : List E) (cs : List (NFC.NF f)) (qs : List (ℚ × ℚ)) (As : List (CPoly (NFC.NF f))),
      cs.length = As.length → cs.map (toQQ f) = qs.map some →
      ((ks.zip (cs.zip As)).map fun kp ↦ kp.1 * ι kp.2.1).sum =
        ((ks.zip qs).map fun kq ↦ qv f ι kq.2 * kq.1).sum
  | k :: ks, c :: cs, q :: qs, A :: As, h, hq => by
    simp only [List.map_cons, List.cons.injEq] at hq
    rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, zip_rel ι ks cs qs As (by simpa using h) hq.2,
      toQQ_ι f ι c q hq.1, mul_comm]
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], [], _, _, _ => by simp
  | _ :: _, [], _ :: _, _, _, hq => by simp at hq
  | _ :: _, _ :: _, [], _, _, hq => by simp at hq
  | _ :: _, _ :: _, _ :: _, [], h, _ => by simp at h

set_option maxHeartbeats 1600000 in
/-- **The relations of `relPar` hold**: for every solution `y ∈ C(x)` of
`y′ + Gn y = A₀/D + ∑ K_j A_j/D` with constants `K_j`, `c₀ + ∑ c_j K_j = 0`. -/
theorem relPar_spec (ι : NFC.NF f →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (Gn A₀ D : CPoly (NFC.NF f)) (As : List (CPoly (NFC.NF f))) (c : (ℚ × ℚ) × List (ℚ × ℚ))
    (h : relPar f Gn A₀ As D = some c) (hGn : toPoly Gn ≠ 0) (hD0 : toPoly D ≠ 0)
    (ks : List E) (hlen : ks.length = As.length) (hks : ∀ k ∈ ks, k′ = 0)
    (y : E) (hy : y ∈ Fl x [])
    (heq : y′ + eval₂ ι x (toPoly Gn) * y =
      eval₂ ι x (toPoly A₀) / eval₂ ι x (toPoly D) + Differential.XB.sumKA ι x D ks As) :
    qv f ι c.1 + ((ks.zip c.2).map fun kq ↦ qv f ι kq.2 * kq.1).sum = 0 := by
  classical
  unfold relPar at h
  split_ifs at h with hp
  · simp only [Bool.not_eq_true'] at hp
    exact (Differential.XB.no_rde_of_prdeM ι hι x hx Gn A₀ D As hGn hD0 hp ks hks hlen y hy
      heq).elim
  · unfold relFind at h
    obtain ⟨c', -, hc'⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hc' with hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨hl, hq⟩ := hq
    obtain ⟨q0, hq0, hc'⟩ := Option.bind_eq_some_iff.mp hc'
    obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp hc'
    have hrel := rel_of_relQ ι hι x hx Gn D _ hq hGn hD0 (1 :: ks)
      (by simp [hlen, hl]) (fun k hk ↦ by
        rcases List.mem_cons.mp hk with rfl | hk
        · simp
        · exact hks k hk) y hy (by
          rw [List.zip_cons_cons, List.map_cons, List.sum_cons, zip_sumKA f ι x D ks c'.2 As hl,
            heq, one_mul])
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, one_mul,
      zip_rel f ι ks c'.2 qs As hl (mapO_spec _ _ _ hqs), toQQ_ι f ι _ _ hq0] at hrel
    exact hrel

end RelSpec

/-- **Sums of exponentials of polynomials over `ℚ(i)`, a class of three or more terms, the
relations between the constants**: `some none` — not elementary; `some (some W)` — not
elementary when `W ≠ 0`. -/
def xpMultiK (e : UE) : Option (Option UE) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) then
      (polys fIae (expNodes e)).bind fun ps ↦
        (xpar (expNodes e) e).bind fun l ↦
          if (grpX l).any (fun s ↦ !isZero (CPoly.deriv (qcomb ps s.1)) &&
              decide (3 ≤ ((grpX l).filter fun u ↦ sameCh fIae ps u.1 s.1).length)) then
            multiRuleK 2 (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
              (fun c c' ↦ !sameCh fIae ps c c') (lwP fIae ps) (relPM fIae ps) (expNodes e)
              ((grpX l).map fun s ↦ (s, decT fIae ps s))
          else none
    else none
  else none

/-- `runTrigNK` with `xpMultiK`, under the gate of `tDecideXP`. -/
def tDecideXPMK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xpMultiK bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, then the rule
/-- **`xpMultiK` is correct**: not elementary, when the expression it returns does not
vanish. -/
theorem xpMultiK_spec (e : UE) (r : Option UE) (h : xpMultiK e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpMultiK at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hN
  obtain ⟨hnodes, hκm⟩ := hN
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hgate
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes hps hl h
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
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XP.RX x := fun s hs ↦ by
    obtain ⟨-, t', ht'⟩ := g1 s hs
    exact toMEc_RX x ρ hκ' s.2 t' ht'
  refine multiRuleK_spec x ρ ns
    (fun N hN ↦ by
      obtain ⟨a', p, rfl, -⟩ := hpm N hN
      rfl) hgs2 l' g2 (Differential.XP.RX x)
    (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ hc)) hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XP.hasElementaryIntegral_term_of_sum' x hx _ hgsP gen G c2 c1 w hwG hw0 hEG)
    2 (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
    (fun c c' ↦ !sameCh fIae ps c c')
    (fun s _ hnz h0 ↦ by
      rw [hchar] at h0
      have h1 := (CPoly.isZero_iff _).mpr (hinj _ h0)
      simp [h1] at hnz)
    (fun s _ t _ h1 ↦ (hsm _ _).mp h1)
    (fun s _ t _ h1 h2 ↦ by
      simp [(hsm _ _).mpr h2] at h1)
    (decT fIae ps) hT (lwP fIae ps) (relPM fIae ps) ?_ e hvale r h hw
  -- the relations of the parametric equation with several parameters
  intro s hs R hRl c hu hclen hs0 K hK hE
  unfold relPM at hu
  split at hu
  · rename_i a ha
    obtain ⟨u, hus, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨hu0, hua⟩ := frK_val fIae x ρ ι hιg hinj s.2 u hus
    obtain ⟨hD0, hA0, hlen, hsum⟩ := frAcc_spec fIae x ρ ι hιg hinj (UE.val x ρ s.2) R []
      (u.1, [], u.2) a hu0 hua.symm rfl (fun K ↦ by simp [Differential.XB.sumKA]) ha
    simp only [List.nil_append] at hlen hsum
    have hKR : ∀ u ∈ R, K u ∈ Differential.XP.RX x := fun u hu ↦
      Subfield.subset_closure (Set.mem_insert_of_mem _ (hK u hu))
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
      Differential.XB.exists_rde_of_sum_poly x hx _ hgsP gen
        [(s.1, UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum)]
        (fun p hp ↦ by
          rw [List.mem_singleton.mp hp]
          refine add_mem (hcoefR s hs) (list_sum_mem fun z hz ↦ ?_)
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          exact mul_mem (hKR u hu) (hcoefR u (hRl u hu)))
        (List.nodup_singleton _) (s.1, UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum)
        (List.mem_singleton_self _) hs0
        (by
          rw [List.map_singleton, List.sum_singleton, Differential.XP.termVal', mono_gsOf]
          exact hE)
    have hιc' : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ by
      change (ψ (ι r))′ = 0
      rw [hψd, hιc, map_zero]
    have hx' : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
    have hGn0 : toPoly (CPoly.deriv (qcomb ps s.1)) ≠ 0 := fun h0 ↦ hs0 (by
      rw [hchar, h0, eval₂_zero])
    have key := relPar_spec fIae (ψ.comp ι) hιc' (ψ x) hx' _ a.1 a.2.2 a.2.1 c hu hGn0 hD0
      (R.map fun u ↦ ψ (K u)) (by rw [List.length_map, hlen]) (fun k hk ↦ by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk
        rw [hψd, hK u hu, map_zero]) y hy (by
        have h1 : ψ (Differential.lin (gsOf x ρ ns) s.1) =
            eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) := by
          rw [hchar, Polynomial.hom_eval₂]
        have h2 : ψ (UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum) =
            eval₂ (ψ.comp ι) (ψ x) (toPoly a.1) / eval₂ (ψ.comp ι) (ψ x) (toPoly a.2.2) +
              Differential.XB.sumKA (ψ.comp ι) (ψ x) a.2.2 (R.map fun u ↦ ψ (K u)) a.2.1 := by
          rw [← hsum K, ← hA0, map_add, map_div₀, Polynomial.hom_eval₂, Polynomial.hom_eval₂,
            sumKA_map fIae ψ ι x, List.map_map, Function.comp_def]
        rw [← h1, ← h2]
        exact heq)
    have hq : ∀ q : ℚ × ℚ, ψ (UE.val x ρ (cstU q.1 q.2)) = qv fIae (ψ.comp ι) q := fun q ↦ by
      rw [qv_cstU fIae x ρ ι hιg q, qv, qv, map_add, map_mul, map_ratCast, map_ratCast]
      rfl
    apply ψ.injective
    rw [map_add, map_list_sum, map_zero, List.map_map, hq]
    rw [List.zip_map_left, List.map_map] at key
    refine Eq.trans ?_ key
    congr 1
    refine congrArg List.sum (List.map_congr_left fun uc _ ↦ ?_)
    simp only [Function.comp_apply, map_mul, hq, Prod.map_fst, Prod.map_snd, id_eq]
  · cases hu

theorem xpMultiK_ok : UOKN xpMultiK :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xpMultiK_spec e₀ r h hC hconst x ρ hx hR hG hw

/-- **Sines and cosines of several polynomial arguments beside exponentials of polynomials, a
class of three or more terms, the relations between the constants**: an answer of
`tDecideXPMK` means *not elementary* when the expression `W` it returns does not vanish in the
realizations of the reading (`runTrigNK_spec`). -/
theorem tDecideXPMK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXPMK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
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
  unfold tDecideXPMK at h
  split_ifs at h
  exact runTrigNK_spec xpMultiK xpMultiK_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Spec

end Uni
