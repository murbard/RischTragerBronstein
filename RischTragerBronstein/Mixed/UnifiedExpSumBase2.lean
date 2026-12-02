import RischTragerBronstein.Mixed.UnifiedPairV
import RischTragerBronstein.Mixed.UnifiedExpSumBaseClass
import RischTragerBronstein.Mixed.UnifiedExpSumBaseV

/-!
# Sums of exponentials over `ℚ(i)(x)(eˣ)`: exponents and coefficients read from their codes

Two limits of `xbDecideC` (`UnifiedExpSumBaseClass.lean`) are removed with the value of the code
of a tree over `x`, `i` and the base `v = exp a₁(x)` (`rdP_val`, `rdV_val`, `qcV_lin`):

* **an exponent free of `v` after cancellation between the nodes** (`x sin(x + eˣ) sin(eˣ)`:
  the monomial `exp(i(x + v))/exp(i v)` has the exponent `i x`): `termDecE`, `termDecX` took
  the polynomial of the exponent from the nodes one by one (`qcombO`: every node with a
  non-zero exponent free of `v`); `qDec` takes it from the combination `qcV` of the arguments,
  a polynomial in `v` whose coefficients of positive degree vanish (`qOfV`), and decides the
  term by `Tower.decide3` of the shape `expExp` or by `Tower.decideExp`;
* **a coefficient that vanishes identically after the terms are merged** (`zeroC`: the
  numerators of its reading `rdV` are zero): the term is `0`, elementary.

* `Uni.decTB2`: `zeroC`, then `decTB`, then `qDec`, then `vDec` (a coefficient with the base
  and an exponent free of it, `x eˣ e^{ix}` in `x eˣ cos²(eˣ) cos x`: the Risch equation of the
  term from the splitting theorem `exists_rde_of_sum_expBase`, decided level by level in `v`;
  `vDec_tvx`);
* **`Uni.xbForC2`**, **`Uni.xbDecideC2`** (`xbDecideC2_spec`, `xbDecideC2_ok : UOK xbDecideC2`):
  `xbDecideC` with `decTB2`;
* **`Uni.tDecideXBC2`** (`tDecideXBC2_spec`, `tDecideXBC2_tok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The decision for a tree over `x`, the base and `t₂ = exp(q(x))`, `q` given: the shape
`expExp`. -/
def termDecEq (p q : CPoly (NFC.NF f)) (t : ME) : Option Bool :=
  if (Tower.Tower3Spec.expExp p q).certs then
    some (Tower.decide3 (.expExp p q) (fun _ ↦ NFC.mk f [0, 1]) t)
  else none

/-- The decision for one term `c · t^v` with `c` free of the base and `t^v = exp(q(x))`, `q`
given: `Tower.decideExp`. -/
def termDecXq (q : CPoly (NFC.NF f)) (s : XT) : Option Bool :=
  (toMEc s.2).bind fun t ↦
    if trim (CPoly.deriv q) = [] then none
    else some (Tower.decideExp q (fun _ ↦ NFC.mk f [0, 1]) (ME.mul t (ME.atom 1)))

/-- The decision for one term whose exponent `∑ vⱼ aⱼ` is free of the base after
cancellation. -/
def qDec (base : UE) (p : CPoly (NFC.NF f)) (ns : List UE) (s : XT) : Option Bool :=
  (qcV f base ns s.1).bind fun Q ↦ (qOfV Q).bind fun q ↦
    match (toMEb base s.2).bind fun t ↦ termDecEq f p q (ME.mul t (ME.atom 2)) with
    | some b => some b
    | none => termDecXq f q s

/-- The decision for one term: a coefficient that vanishes, then `decTB`, then an exponent free
of the base after cancellation, then the same with the base in the coefficient (`vDec`). -/
def decTB2 (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (ns : List UE) (s : XT) : Option Bool :=
  match zeroC f base s.2 with
  | some b => some b
  | none =>
    match decTB f base p ps tAs s with
    | some b => some b
    | none =>
      match qDec f base p ns s with
      | some b => some b
      | none => vDec f base p ns s

end Dec

/-- **Sums of exponentials over `ℚ(i)(x)(v)`, the base `v = exp(a1)` given, classes of one
character.** -/
def xbForC2 (a1 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
          decide (s ∈ xbNs a1 e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
        (xbNs a1 e).all (gateN (.exp a1)) && kfreeP .x a1 then
      (polyK fIae UT.kap a1).bind fun p ↦
        if isZero (CPoly.deriv p) then none
        else
          (argTrees (.exp a1) (xbNs a1 e)).bind fun tAs ↦
            (xparB (.exp a1) (xbNs a1 e) e).bind fun l ↦
              clsAnsB fIae p tAs ((grpX l).map fun s ↦
                (s, decTB2 fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs (xbNs a1 e) s))
    else none
  else none

/-- **Sums of exponentials over `ℚ(i)(x)(v)`**: `xbDecideC` with the exponents and the
coefficients read from their codes. -/
def xbDecideC2 (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] => xbForC2 a1 e
  | _ => none

/-- `runTrigN` with `xbDecideC2`, under the gate of `tDecideXB`. -/
def tDecideXBC2 (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xbDecideC2 bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`vDec` for a term of a sum over the base `v = exp(a1)`**: the Risch equation of the term
alone comes from the splitting theorem over `C(x)(v)` (`exists_rde_of_sum_expBase`, a list with
one term). -/
theorem vDec_tvx (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] {L : Type} [Field L]
    [Differential L] [CharZero L] (x : L) (ρ : UE → L)
    (ι : NFC.NF f →+* L) (hιg : ι (NFC.mk f [0, 1]) = ρ UT.kap) (hιc : ∀ r, (ι r)′ = 0)
    (hx : x′ = 1) (a1 : UE) (v lv : L) (hvdef : v = ρ (.exp a1)) (p : CPoly (NFC.NF f))
    (hv0 : v ≠ 0) (hlvdef : lv = eval₂ ι x (derivative (toPoly p))) (hv : v′ = lv * v)
    (hl : lv ∈ Differential.XP.PX x) (hl0 : lv ≠ 0)
    (hlp : ∃ q ∈ Differential.XP.PX x, q′ = lv)
    (inj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) (ns : List UE)
    (hgsB : ∀ g' ∈ gsOf x ρ ns, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 ∧
      g'.2 ∈ Differential.XB.PXV x v ∧ ∃ q ∈ Differential.XB.RXV x v, q′ = g'.2)
    (hspan : ∀ (c : List ℤ) (n : ℤ), Differential.lin (gsOf x ρ ns) c = n * lv → n = 0)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ (gsOf x ρ ns).map Prod.fst}) ∪ {c : L | c′ = 0}))
    (hlinQ : ∀ (c : List ℤ) (Q : List (CPoly (NFC.NF f))) (q : CPoly (NFC.NF f)),
      qcV f (.exp a1) ns c = some Q → qOfV Q = some q →
      Differential.lin (gsOf x ρ ns) c = eval₂ ι x (derivative (toPoly q)))
    (s : XT) (b : Bool) (h : vDec f (.exp a1) p ns s = some b) :
    HasElementaryIntegral (tvx x ρ ns s) ↔ b = true := by
  have hgs2 : ∀ g' ∈ gsOf x ρ ns, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 := fun g' hg' ↦
    ⟨(hgsB g' hg').1, (hgsB g' hg').2.1⟩
  have htv : tvx x ρ ns s = UE.val x ρ s.2 * Differential.mono (gsOf x ρ ns) s.1 := by
    rw [tvx, mono_gsOf]
  rw [htv]
  refine vDec_spec f x ρ ι hιg hιc hx (.exp a1) v hvdef p hv0 (by rw [hv, hlvdef])
    (by rw [← hlvdef]; exact hl0) inj ns s b h _ ?_ ?_
  · intro Q q hQ hq
    rw [Differential.XP.mono_deriv' _ s.1 hgs2, hlinQ s.1 Q q hQ hq]
  · intro Q q hQ hq hq0 hmem hE
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
      Differential.XB.exists_rde_of_sum_expBase x hx v lv hv0 hv hl hl0 hlp _ hgsB hspan gen
        [(s.1, UE.val x ρ s.2)] (fun q' hq' ↦ by rw [List.mem_singleton.mp hq']; exact hmem)
        (List.nodup_singleton _) (s.1, UE.val x ρ s.2) (List.mem_singleton_self _)
        (by
          show Differential.lin _ s.1 ≠ 0
          rw [hlinQ s.1 Q q hQ hq]
          exact hq0)
        (by
          rw [List.map_singleton, List.sum_singleton]
          exact hE)
    refine ⟨E', iF, iD, iC, ψ, hψd, y, hy, ?_⟩
    rw [← hlinQ s.1 Q q hQ hq]
    exact heq

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xbForC2` is correct** (the shape of `uDecideS_spec`). -/
theorem xbForC2_spec (a1 e : UE) (ans : Bool) (h : xbForC2 a1 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbForC2 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨hnodes0, hκm⟩, hbm⟩, hgate0⟩, hkf⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.exp a1 ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hdp
  obtain ⟨tAs, htAs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hlx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = xbNs a1 e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hgate0 htAs hlx h
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hgate : ∀ N ∈ ns, gateN (.exp a1) N = true := List.all_eq_true.mp hgate0
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, xbNs] at hN
    have h1 := (List.mem_filter.mp hN).1
    rw [expNodes, List.mem_dedup] at h1
    exact (List.mem_filter.mp h1).1
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  -- the base
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.exp a1) := ⟨_, rfl⟩
  obtain ⟨hτ₁, hv0'⟩ := hR.2.1 a1 hbm
  have hv0 : v ≠ 0 := by rw [hvdef]; exact hv0'
  have hav := polyK_val x ρ fIae UT.kap ι hιg a1 p hp
  obtain ⟨lv, hlvdef⟩ : ∃ lv : E, lv = eval₂ ι x (derivative (toPoly p)) := ⟨_, rfl⟩
  have hlv' : (UE.val x ρ a1)′ = lv := by
    rw [hlvdef, hav, deriv_eval₂_const ι hιc x hx]
  have hv : v′ = lv * v := by rw [hvdef, hτ₁, hlv']
  have hvι : v′ = eval₂ ι x (derivative (toPoly p)) * v := by rw [hv, hlvdef]
  have hl : lv ∈ Differential.XP.PX x := by
    rw [hlvdef]
    exact eval₂_mem_PX ι hιc x _
  have hl0 : lv ≠ 0 := by
    rw [hlvdef]
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    rw [(CPoly.isZero_iff _).mpr h1] at hdp
    exact hdp rfl
  have hlp : ∃ q ∈ Differential.XP.PX x, q′ = lv :=
    ⟨UE.val x ρ a1, by rw [hav]; exact eval₂_mem_PX ι hιc x _, hlv'⟩
  have inj₁ : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have inj₂ := exp_inj₂ ι hιc x hx inj₁ v lv hv0 hv hl hl0
  have hinjQ := ev2_inj x hx v lv hv0 hv hl hl0
  -- rational polynomials in `x` and `v`
  have hlvS : lv ∈ SQ ({x, v} : Set E) := by
    have h1 : UE.val x ρ a1 ∈ SQ ({x} : Set E) :=
      kfreeP_mem x ρ .x ({x} : Set E) rfl (fun a ha ↦ by cases ha) a1 hkf
    have h2 := SQ_deriv ({x} : Set E) (fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht, hx]
      exact one_mem _) h1
    rw [hlv'] at h2
    exact SQ_mono (by intro t ht; exact Or.inl ht) h2
  have hSd : ∀ z ∈ SQ ({x, v} : Set E), z′ ∈ SQ ({x, v} : Set E) := fun z hz ↦
    SQ_deriv _ (fun t ht ↦ by
      rcases ht with rfl | ht
      · rw [hx]
        exact one_mem _
      · rw [Set.mem_singleton_iff.mp ht, hv]
        exact mul_mem hlvS (Subring.subset_closure (Or.inl (Or.inr rfl)))) hz
  have hS_PXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.PXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ Differential.XB.PXV x v := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert _ _))
      · exact Subring.subset_closure (Set.mem_insert _ _)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure
          (Set.mem_insert_of_mem _ (Differential.deriv_ratCast_L q)))
    exact fun z hz ↦ hle hz
  have hS_RXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.RXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ (Differential.XB.RXV x v).toSubring := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact SubfieldClass.ratCast_mem (Differential.XB.RXV x v) q
    exact fun z hz ↦ hle hz
  have hκP : ρ UT.kap ∈ Differential.XB.PXV x v :=
    Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ'))
  have hκR : ρ UT.kap ∈ Differential.XB.RXV x v :=
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ'))
  -- the generators
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → E, g = Tower.envA ι x v (fun _ ↦ NFC.mk fIae [0, 1]) := ⟨_, rfl⟩
  have hgv : ∀ (a : UE) (t : ME), toMEkp UT.kap (.exp a1) (.exp a1) a = some t →
      t.ev g = UE.val x ρ a := fun a t ht ↦ by
    rw [hgdef, hvdef]
    exact toMEkp_val x ρ UT.kap (.exp a1) (.exp a1) _ rfl rfl rfl hιg a t ht
  have hatm := argTrees_mem (.exp a1) ns tAs htAs
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ tq : ME, (ρ N)′ = (tq.ev g)′ * ρ N := fun N hN ↦ by
    obtain ⟨a, t, rfl, ht⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, t, by rw [hgv a t ht, h1]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
  have hgslen : gs.length = ns.length := by rw [hgsdef, gsOf, List.length_map]
  have hgsB : ∀ g' ∈ gs, (g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 ∧ g'.2 ∈ Differential.XB.PXV x v ∧
      ∃ q ∈ Differential.XB.RXV x v, q′ = g'.2) ∧
      ∃ s ∈ SQ ({x, v} : Set E), g'.2 = ρ UT.kap * s := by
    intro g' hg'
    rw [hgsdef] at hg'
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg'
    have hgN := hgate N hN
    obtain ⟨a, t, rfl, -⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    match a, hgN with
    | .mul k r, hgN =>
      simp only [gateN, Bool.and_eq_true, decide_eq_true_eq] at hgN
      obtain ⟨rfl, hr⟩ := hgN
      have hrS : UE.val x ρ r ∈ SQ ({x, v} : Set E) :=
        kfreeP_mem x ρ (.exp a1) _ (Or.inl rfl) (fun a' ha' ↦ by
          rw [ha', ← hvdef]
          exact Subring.subset_closure (Or.inl (Or.inr rfl))) r hr
      have hval : UE.val x ρ (.mul UT.kap r) = ρ UT.kap * UE.val x ρ r := rfl
      have hd : (UE.val x ρ (.mul UT.kap r))′ = ρ UT.kap * (UE.val x ρ r)′ := by
        rw [hval, Derivation.leibniz, hκ']
        simp
      refine ⟨⟨h2, h1, ?_, UE.val x ρ (.mul UT.kap r), ?_, rfl⟩, (UE.val x ρ r)′, hSd _ hrS, ?_⟩
      · change (UE.val x ρ (.mul UT.kap r))′ ∈ _
        rw [hd]
        exact mul_mem hκP (hS_PXV _ (hSd _ hrS))
      · rw [hval]
        exact mul_mem hκR (hS_RXV _ hrS)
      · exact hd
  have hgs2 : ∀ g' ∈ gs, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 := fun g' hg' ↦
    ⟨(hgsB g' hg').1.1, (hgsB g' hg').1.2.1⟩
  have hspan : ∀ (c : List ℤ) (n : ℤ), Differential.lin gs c = n * lv → n = 0 := by
    intro c n hcn
    obtain ⟨s, hs, hlin⟩ := lin_kappa (SQ ({x, v} : Set E)) (ρ UT.kap) gs
      (fun g' hg' ↦ (hgsB g' hg').2) c
    rw [hlin] at hcn
    exact kappa_span x v (ρ UT.kap) hκ2 hinjQ s lv hs hlvS hl0 n hcn
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]
        exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev g)′ * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xparB_spec x ρ (.exp a1) ns hns0 e l hlx
  obtain ⟨g1, g2, g3⟩ := grpXB_spec x ρ (.exp a1) ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hcd : ∀ c : List ℤ, ((ctree tAs c).ev g)′ = Differential.lin gs c := fun c ↦ by
    rw [hgsdef]
    exact ctree_deriv x ρ (.exp a1) g hgv ns tAs htAs c
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      ((ctree tAs c).ev g)′ * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hcd]
  have hch : ∀ (c : List ℤ) (bz : Bool), Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) = some bz →
      (bz = true ↔ Differential.lin gs c = 0) := fun c bz hbz ↦ by
    rw [← hcd c, hgdef]
    exact Tower.chZero_spec (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) _ bz hbz ι x v
      (Differential.mono gs c) hιc hx inj₁ inj₂ hvι (by rw [← hgdef]; exact hmd c) (hm0 c)
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEb (.exp a1) c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c := fun c t t₂ ht ↦ by
    rw [hvdef]
    exact toMEb_val x ρ (.exp a1) _ rfl rfl hιg c t ht
  -- a tree over `x`, `v` and a monomial of the exponentials
  have hlinq := qcombO_lin fIae x ρ ι hιg hιc hx ns
  have hGA : ∀ (c : List ℤ) (t : ME) (b' : Bool), termDecA fIae p tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecA at hb'
    obtain ⟨a, ha, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expArgExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) a ha hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [← hgdef]; exact hmd c) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGE : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecE fIae p (polysO fIae ns) c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecE at hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlinq c q hq]) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGG : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecG fIae p (polysO fIae ns) tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecG at hb'
    rcases h1 : termDecA fIae p tAs c t with _ | b1
    · rw [h1] at hb'
      exact hGE c t b' hb'
    · rw [h1] at hb'
      obtain rfl := Option.some.inj hb'
      exact hGA c t _ h1
  -- a term free of the base
  have hFx : ∀ F : IntermediateField Kc E, x ∈ F → ∀ P : (NFC.NF fIae)[X], eval₂ ι x P ∈ F :=
    fun F hxF P ↦ by
      rw [eval₂_eq_sum_range]
      refine sum_mem fun i _ ↦ mul_mem ?_ (pow_mem hxF i)
      obtain ⟨k, hk⟩ := hconst _ (hιc (P.coeff i))
      rw [← hk]
      exact F.algebraMap_mem k
  have hFg : ∀ F : IntermediateField Kc E, x ∈ F → v ∈ F → ∀ tq : ME, tq.ev g ∈ F :=
    fun F hxF hvF tq ↦ Tower.ev_mem_subfield F.toSubfield g (fun i ↦ by
      rw [hgdef]
      match i with
      | 0 => exact hxF
      | 1 => exact hvF
      | 2 => exact hvF
      | n + 3 =>
        obtain ⟨k, hk⟩ := hconst _ (hιc (NFC.mk fIae [0, 1]))
        change ι (NFC.mk fIae [0, 1]) ∈ F
        rw [← hk]
        exact F.algebraMap_mem k) tq
  have hchain : ∀ (t : E) (ns' : List UE), (∀ N ∈ ns', N ∈ ns) →
      Tower.ExpChain Kc x t (ns'.map ρ ++ [v]) := by
    intro t ns'
    induction ns' with
    | nil =>
      intro _
      refine ⟨trivial, hv0, UE.val x ρ a1, ?_, by rw [hlv']; exact hv⟩
      rw [hav]
      exact hFx _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl))) _
    | cons N ns' ih =>
      intro hsub
      obtain ⟨hN0, tq, htq⟩ := hnode N (hsub N (List.mem_cons_self ..))
      refine ⟨ih fun N' hN' ↦ hsub N' (List.mem_cons_of_mem _ hN'), hN0, tq.ev g, ?_, htq⟩
      exact hFg _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl)))
        (subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))) tq
  have genX : ∀ t : E, ∀ z : E,
      z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ns.map ρ ++ [v]}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hs')))
  have hX : ∀ (s : XT) (b' : Bool), termDecX fIae (polysO fIae ns) s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold termDecX at hb'
    obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hda
    obtain rfl := Option.some.inj hb'
    have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
      q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
      (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hgsdef, hlinq s.1 q hq]) (hm0 s.1)
      (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
      (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
    have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
        fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
      rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
      rfl
    rw [hv'] at key
    exact key
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool), zDecB fIae (.exp a1) p (polysO fIae ns) tAs c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecB at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGG u t bz hu
    rw [hvc c t _ ht] at key
    exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool),
      decTB fIae (.exp a1) p (polysO fIae ns) tAs s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB at hb'
    obtain ⟨z, hz, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    have hzc := hch s.1 z hz
    split_ifs at hb' with hzt
    · -- the monomial is a constant
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [Differential.XP.mono_deriv' gs s.1 hgs2, hzc.mp hzt, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecB at hb'
      have hB1 : ∀ b₁ : Bool, ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) = some b₁ →
          (HasElementaryIntegral (tvx x ρ ns s) ↔ b₁ = true) := by
        intro b₁ hb₁
        obtain ⟨t, ht, hb₁⟩ := Option.bind_eq_some_iff.mp hb₁
        have key := hGG s.1 (ME.mul t (ME.atom 2)) b₁ hb₁
        have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
            (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
          rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
          rfl
        rw [hv'] at key
        exact key
      rcases h1 : ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) with _ | b1
      · rw [h1] at hb'
        exact hX s b' hb'
      · rw [h1] at hb'
        obtain rfl := Option.some.inj hb'
        exact hB1 _ h1
  have hlinQ : ∀ (c : List ℤ) (Q : List (CPoly (NFC.NF fIae))) (q : CPoly (NFC.NF fIae)),
      qcV fIae (.exp a1) ns c = some Q → qOfV Q = some q →
      Differential.lin gs c = eval₂ ι x (derivative (toPoly q)) := fun c Q q hQ hq ↦ by
    rw [hgsdef, qcV_lin fIae x ρ (.exp a1) ι hιg ns c Q hQ, qOfV_val ι x _ Q q hq,
      deriv_eval₂_const ι hιc x hx]
  have hT2 : ∀ (s : XT) (b' : Bool),
      decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB2 at hb'
    split at hb'
    · -- the coefficient vanishes
      rename_i bz hz
      obtain rfl := Option.some.inj hb'
      obtain ⟨hb1, hval0⟩ := zeroC_val fIae x ρ (.exp a1) ι hιg inj₁ s.2 bz hz
      rw [hb1, tvx, hval0, zero_mul]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hei_list_sum (fun a : E ↦ a) [] (fun a ha ↦ by cases ha)⟩
    · split at hb'
      · rename_i b1 h1
        obtain rfl := Option.some.inj hb'
        exact hT s _ h1
      · -- the exponent is free of the base after cancellation
        split at hb'
        · rename_i b3 h3
          cases hb'
          revert h3
          intro hb'
          unfold qDec at hb'
          obtain ⟨Q, hQ, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          have hlq := hlinQ s.1 Q q hQ hq
          split at hb'
          · rename_i b2 h2
            obtain rfl := Option.some.inj hb'
            obtain ⟨t, ht, h2⟩ := Option.bind_eq_some_iff.mp h2
            unfold termDecEq at h2
            split_ifs at h2 with hcert
            obtain rfl := Option.some.inj h2
            have key := Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
              (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
              hC hconst ι x v (Differential.mono gs s.1) hιc hx hvι hv0
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1) (ns.map ρ)
              (by rw [← hgdef]; exact hts) (genT _) (ME.mul t (ME.atom 2))
            have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
                (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
              rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
          · unfold termDecXq at hb'
            obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
            split_ifs at hb' with hda
            obtain rfl := Option.some.inj hb'
            have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
              q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1)
              (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
              (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
            have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
                fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
              rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
        · -- the base in the coefficient: level by level in `v`
          exact vDec_tvx fIae x ρ ι hιg hιc hx a1 v lv hvdef p hv0 hlvdef hv hl hl0 hlp inj₁ ns
            (by rw [← hgsdef]; exact fun g' hg' ↦ (hgsB g' hg').1)
            (by rw [← hgsdef]; exact hspan) (by rw [← hgsdef]; exact gen)
            (by rw [← hgsdef]; exact hlinQ) s b' hb'
  obtain ⟨dT, hdT⟩ : ∃ dT : XT → Option Bool,
      dT = decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns := ⟨_, rfl⟩
  rw [← hdT] at h hT2
  have hT : ∀ s ∈ l', ∀ b' : Bool, dT s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := fun s _ ↦ hT2 s
  have hds : ∀ s ∈ l', (s, dT s) ∈ l'.map fun s ↦ (s, dT s) :=
    fun s hs ↦ List.mem_map.mpr ⟨s, hs, rfl⟩
  unfold clsAnsB at h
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
    simp only [Bool.and_eq_true, beq_iff_eq] at hs'
    obtain ⟨⟨hsd', hsz⟩, hsing⟩ := hs'
    have hsz' : Differential.lin gs s.1 ≠ 0 := fun h0 ↦ by
      have := (hch s.1 false hsz).mpr h0
      cases this
    have hmain := Differential.XB.hei_term_of_class (Differential.XB.RXV x v)
      (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)))
      gs hgs2
      (fun G c1 c2 w hw hw0 hEG ↦
        Differential.XB.hasElementaryIntegral_term_of_sum_expBase x hx v lv hv0 hv hl hl0 hlp gs
          (fun g' hg' ↦ (hgsB g' hg').1) hspan gen G c2 c1 w hw hw0 hEG)
      (l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun q hq ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, t, ht⟩ := g1 s' hs'
        rw [hvdef]
        exact toMEb_RXV x ρ (.exp a1) hκ' s'.2 t ht)
      (by
        rw [List.map_map]
        exact g2)
      (s.1, UE.val x ρ s.2) (List.mem_map.mpr ⟨s, hs, rfl⟩) hsz'
      (fun q hq hne hc ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        rw [htv]
        have h1 := List.all_eq_true.mp hsing _ (hds s' hs')
        rw [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with h1 | h1
        · exfalso
          rw [otherChB, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
          rcases h1 with h1 | h1
          · have := List.inj_on_of_nodup_map g2 hs' hs h1
            rw [this] at hne
            exact hne rfl
          · simp only at hc
            have h2 : Differential.lin gs (List.zipWith (· - ·) s'.1 s.1) = 0 := by
              rw [Differential.lin_sub gs s'.1 s.1 (by rw [hgslen]; exact (g1 s' hs').1)
                (by rw [hgslen]; exact (g1 s hs).1), hc, sub_self]
            have := (hch _ false h1).mpr h2
            cases this
        · exact (hT s' hs' true h1).mpr rfl)
      (by
        rw [List.map_map]
        have h1 : (l'.map (Differential.XP.termVal' gs ∘ fun s : XT ↦ (s.1, UE.val x ρ s.2))) =
            l'.map (tvx x ρ ns) := List.map_congr_left fun s' _ ↦ htv s'
        rw [h1, ← hvale]
        exact hE)
    rw [htv] at hmain
    have := (hT s hs false hsd').mp hmain
    cases this

/-- **`xbDecideC2` is correct** (the shape of `uDecideS_spec`). -/
theorem xbDecideC2_spec (e : UE) (ans : Bool) (h : xbDecideC2 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbDecideC2 at h
  split at h
  · exact xbForC2_spec _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem xbDecideC2_ok : UOK xbDecideC2 :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xbDecideC2_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several arguments in `ℚ[x, eˣ]`**: an answer of `tDecideXBC2` is the
decision, in every differential field generated over its constants by `x`, the values `S j`,
`C j` of the sines and the cosines of the arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`,
`Sⱼ² + Cⱼ² = 1`) and the values of the other nodes. -/
theorem tDecideXBC2_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXBC2 bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXBC2 at h
  split_ifs at h
  exact runTrigN_spec xbDecideC2 xbDecideC2_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideXBC2_tok : TOK tDecideXBC2 :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXBC2_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
