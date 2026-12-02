import RischTragerBronstein.Mixed.ExpSumParam
import RischTragerBronstein.Mixed.UnifiedSumReal

/-!
# Sums of exponentials of polynomials: two terms of one character, the parametric equation

`xpDecideC` gives no answer when a class of terms of one character has two members that are not
elementary (`cos x² + cos(x² + 1)/x`: the terms `e^{ix²}/2` and `e^{i(x² + 1)}/(2x)`): the
class is `(a₁ + K a₂) m₁` with a constant `K ≠ 0` that the equations of the nodes do not
determine. Here the question "is the class elementary for **some** constant `K`?" is decided by
the parametric Risch equation `y′ + χ y = a₁ − c a₂` over `ℚ(i)(x)` (`CPoly.prdeRationalG`,
complete over every extension of the constants): without a solution `(c, y)`, the class is not
elementary whatever the constant is, and the sum is not elementary.

* `Uni.frK` (`frK_val`): a coefficient as a quotient of polynomials in `x` over `ℚ(i)`;
* **`Uni.xpPar`** (`xpPar_spec`): *not elementary* when a term `s` of non-zero character is not
  elementary, another term `t` has the character of `s`, the parametric equation of the pair
  has no solution, and the other terms of that character are elementary;
* **`Uni.xpDecideP`** (`xpDecideP_spec`, `xpDecideP_ok : UOK xpDecideP`): `xpDecideC`, then
  `xpPar`;
* **`Uni.tDecideXPP`** (`tDecideXPP_spec`, `tDecideXPP_tok`): `runTrigN xpDecideP` under the gate
  of `tDecideXP`; `Uni.xpDecideRP`: the same on an input without sine and cosine (`runReal`).

When the parametric equation has a solution `(c, y)` the class is elementary exactly when
`K = −c`, a statement about the value of the constant (`cos x² + cos(x² + 1)`: `e^{i} = −1`?)
that no equation of the differential field decides: no answer.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The quotient of polynomials in `x` over `ℚ(κ)` of an expression in `x`, `κ = i`. -/
def frK : UE → Option (CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : NFC.NF f)], [1])
  | .add a b => (frK a).bind fun u ↦ (frK b).bind fun v ↦
      some (CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul v.1 u.2), CPoly.mul u.2 v.2)
  | .mul a b => (frK a).bind fun u ↦ (frK b).bind fun v ↦
      some (CPoly.mul u.1 v.1, CPoly.mul u.2 v.2)
  | .neg a => (frK a).bind fun u ↦ some (CPoly.neg u.1, u.2)
  | .inv a => (frK a).bind fun u ↦ if CPoly.isZero u.1 then none else some (u.2, u.1)
  | .root n a => if UE.root n a = UT.kap then some ([NFC.mk f [0, 1]], [1]) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma frK_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (e : UE) (w : CPoly (NFC.NF f) × CPoly (NFC.NF f)), frK f e = some w →
      toPoly w.2 ≠ 0 ∧ UE.val x ρ e = eval₂ ι x (toPoly w.1) / eval₂ ι x (toPoly w.2)
  | .x, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, CPoly.toPoly]
  | .cst q, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, CPoly.toPoly]
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frK_val x ρ ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frK_val x ρ ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_add, eval₂_mul,
      eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frK_val x ρ ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frK_val x ρ ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frK_val x ρ ι hι hinj a u hu
    refine ⟨hu0, ?_⟩
    rw [UE.val, hua, toPoly_neg, eval₂_neg, neg_div]
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frK_val x ρ ι hι hinj a u hu
    have hn0 : toPoly u.1 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
    refine ⟨hn0, ?_⟩
    rw [UE.val, hua, inv_div]
  | .root n a, w, h => by
    unfold frK at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr, ← hι]
    simp [CPoly.toPoly]
  | .exp _, w, h => by cases h
  | .log _, w, h => by cases h
  | .atan _, w, h => by cases h

/-- **No constant `c` and no `y ∈ C(x)`** with `y′ + χ y = a_s − c a_t`, `χ` the character of
`s`: the parametric Risch equation of the pair has no solution. -/
def noComb (ps : List (CPoly (NFC.NF f))) (s t : XT) : Bool :=
  match frK f s.2, frK f t.2 with
  | some u, some w =>
    (CPoly.prdeRationalG (CPoly.deriv (qcomb ps s.1)) [1] (CPoly.mul u.1 w.2)
      (CPoly.mul w.1 u.2) (CPoly.mul u.2 w.2)).isNone
  | _, _ => false

/-- Another term `t` has the character of `s`, the parametric equation of the pair has no
solution, and the other terms of that character are elementary. -/
def pairN (ps : List (CPoly (NFC.NF f))) (ds : List (XT × Option Bool)) (s : XT) : Bool :=
  ds.any fun td ↦ !decide (td.1.1 = s.1) &&
    isZero (CPoly.sub (CPoly.deriv (qcomb ps td.1.1)) (CPoly.deriv (qcomb ps s.1))) &&
    noComb f ps s td.1 &&
    ds.all fun ud ↦ decide (ud.1.1 = td.1.1) || otherCh f ps s ud.1 || ud.2 == some true

end Dec

/-- **Two terms of one character, the parametric equation**: *not elementary* when a term of
non-zero character is not elementary, the parametric Risch equation of that term with another
term of its character has no solution, and the remaining terms of that character are
elementary. -/
def xpPar (e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) then
      (polys fIae (expNodes e)).bind fun ps ↦
        (xpar (expNodes e) e).bind fun l ↦
          if ((grpX l).map fun s ↦ (s, decT fIae ps s)).all (fun sd ↦ sd.2.isSome) then
            if ((grpX l).map fun s ↦ (s, decT fIae ps s)).any fun sd ↦
                sd.2 == some false && !zeroCh fIae ps sd.1 &&
                  pairN fIae ps ((grpX l).map fun s ↦ (s, decT fIae ps s)) sd.1 then some false
            else none
          else none
    else none
  else none

/-- **Sums of exponentials of polynomials over `ℚ(i)`**: `xpDecideC`, then the parametric
equation for two terms of one character. -/
def xpDecideP (e : UE) : Option Bool := (xpDecideC e).orElse fun _ ↦ xpPar e

/-- **Sines and cosines of several polynomial arguments, with exponentials of polynomials**:
`runTrigN` with `xpDecideP`, under the gate of `tDecideXP`. -/
def tDecideXPP (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xpDecideP bs e else none

/-- The same on an input without sine and cosine. -/
def xpDecideRP (e : UE) : Option Bool :=
  if xcount e ≤ 256 then runReal xpDecideP e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, then the terms one by one
/-- **`xpPar` is correct** (the shape of `uDecideS_spec`). -/
theorem xpPar_spec (e : UE) (ans : Bool) (h : xpPar e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpPar at h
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
  split_ifs at h with hall hany
  obtain rfl := Option.some.inj h
  refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
  exfalso
  obtain ⟨sd, hsd, hs'⟩ := List.any_eq_true.mp hany
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs'
  obtain ⟨⟨hsd', hsz⟩, hpair⟩ := hs'
  have hinj : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have hGn0 : toPoly (CPoly.deriv (qcomb ps s.1)) ≠ 0 := fun h0 ↦ by
    rw [zeroCh, (CPoly.isZero_iff _).mpr h0] at hsz
    cases hsz
  have hsz' : Differential.lin gs s.1 ≠ 0 := by
    rw [hchar]
    exact fun h0 ↦ hGn0 (hinj _ h0)
  unfold pairN at hpair
  obtain ⟨td, htd, ht'⟩ := List.any_eq_true.mp hpair
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htd
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht'
  obtain ⟨⟨⟨htne, htch⟩, hnc⟩, hall2⟩ := ht'
  have hch : Differential.lin gs t.1 = Differential.lin gs s.1 := by
    rw [hchar, hchar]
    have h1 := (CPoly.isZero_iff _).mp htch
    rw [toPoly_sub] at h1
    rw [sub_eq_zero.mp h1]
  -- the two coefficients
  unfold noComb at hnc
  split at hnc
  · rename_i u w hu hw
    obtain ⟨hu0, hua⟩ := frK_val fIae x ρ ι hιg hinj s.2 u hu
    obtain ⟨hw0, hwa⟩ := frK_val fIae x ρ ι hιg hinj t.2 w hw
    obtain ⟨E', iF, iD, iC, ψ, hψd, k, y, hk, hy, heq⟩ := Differential.XB.rde_of_class2 x hx gs
      hgsP gen (l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun q hq ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, t', ht'⟩ := g1 s' hs'
        exact toMEc_RX x ρ hκ' s'.2 t' ht')
      (by
        rw [List.map_map]
        exact g2)
      (s.1, UE.val x ρ s.2) (t.1, UE.val x ρ t.2) (List.mem_map.mpr ⟨s, hs, rfl⟩)
      (List.mem_map.mpr ⟨t, ht, rfl⟩) (fun h0 ↦ htne (Prod.mk.inj h0).1) hch hsz'
      (fun q hq hne1 hne2 hc ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        rw [htv]
        have h1 := List.all_eq_true.mp hall2 _ (hds s' hs')
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
        rcases h1 with (h1 | h1) | h1
        · exfalso
          have := List.inj_on_of_nodup_map g2 hs' ht h1
          rw [this] at hne2
          exact hne2 rfl
        · exfalso
          rw [otherCh, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
          rcases h1 with h1 | h1
          · have := List.inj_on_of_nodup_map g2 hs' hs h1
            rw [this] at hne1
            exact hne1 rfl
          · simp only at hc
            rw [hchar, hchar] at hc
            have h2 : eval₂ ι x (toPoly (CPoly.sub (CPoly.deriv (qcomb ps s'.1))
                (CPoly.deriv (qcomb ps s.1)))) = 0 := by
              rw [toPoly_sub, eval₂_sub, hc, sub_self]
            have h3 := hinj _ h2
            rw [(CPoly.isZero_iff _).mpr h3] at h1
            cases h1
        · exact (hT s' hs' true h1).mpr rfl)
      (by
        rw [List.map_map]
        have h1 : (l'.map (Differential.XP.termVal' gs ∘ fun s : XT ↦ (s.1, UE.val x ρ s.2))) =
            l'.map (tvx x ρ ns) := List.map_congr_left fun s' _ ↦ htv s'
        rw [h1, ← hvale]
        exact hE)
    -- the equation in the extension, on the codes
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
    simp only at heq
    rw [hchar, hua, hwa, map_div₀, map_div₀, hev, hev, hev, hev, hev] at heq
    refine Differential.XB.no_rde_of_prde (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hGn0
      (by rw [toPoly_mul]; exact mul_ne_zero hu0 hw0) (Option.isNone_iff_eq_none.mp hnc)
      k y hk hy ?_
    rw [heq, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul, eval₂_mul]
    field_simp
  · cases hnc

/-- **`xpDecideP` is correct** (the shape of `uDecideS_spec`). -/
theorem xpDecideP_spec (e : UE) (ans : Bool) (h : xpDecideP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpDecideP at h
  rcases h1 : xpDecideC e with _ | b
  · rw [h1] at h
    exact xpPar_spec e ans h hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact xpDecideC_spec e _ h1 hC hconst x ρ hx hR hG

theorem xpDecideP_ok : UOK xpDecideP :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xpDecideP_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several polynomial arguments beside exponentials of polynomials, two
terms of one character**: an answer of `tDecideXPP` is the decision, in every differential field
generated over its constants by `x`, the values `S j`, `C j` of the sines and the cosines of the
arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values of the other
nodes. -/
theorem tDecideXPP_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXPP bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXPP at h
  split_ifs at h
  exact runTrigN_spec xpDecideP xpDecideP_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem xpDecideRP_spec (e : UE) (ans : Bool) (h : xpDecideRP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpDecideRP at h
  split_ifs at h
  exact runReal_spec xpDecideP xpDecideP_ok e ans h hC x ρ hx hR hG

end Spec

theorem tDecideXPP_tok : TOK tDecideXPP :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXPP_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
