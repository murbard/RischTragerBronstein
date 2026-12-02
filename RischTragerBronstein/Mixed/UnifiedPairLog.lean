import RischTragerBronstein.Mixed.UnifiedPairV
import RischTragerBronstein.Mixed.UnifiedPairPoly
import RischTragerBronstein.Mixed.ExpSumPrde
import RischTragerBronstein.Mixed.ExpSumRdeEdge

/-!
# Sums of exponentials over `ℚ(i)(x)(log(αx + β))`: two terms of one character

`xlDecide` gives no answer when a class of terms of one character has two members that are not
elementary (`log x cos x² + cos(x² + 1)/x`, `log x cos x² + log x cos(x² + 1)`). The class is
`(a_s + K a_t) m_s`, `K = m_t/m_s` a constant that the equations of the nodes do not determine.

* `Uni.uncL` (the parametric rule over the base): the coefficients are polynomials in
  `v = log(αx + β)` over `ℚ(i)(x)` of degree `≤ n`; a solution `y ∈ C(x)(v)` of
  `y′ + χ y = a_s + K a_t` gives a solution `z ∈ C(x)` of the equation of the coefficients of
  `vⁿ` (`Differential.XB.rde_top_logBase`), a parametric Risch equation over `C(x)`: when
  `CPoly.prdeRationalG` finds no solution `(c, z)`, no constant `K` makes the class elementary
  (`no_rde_of_prde`), and the answer *not elementary* needs no hypothesis; when it finds
  `(c, z)` and the equation of the top coefficient of `a_t` alone has no solution, `K = −c` is
  the only candidate (`prde_const_unique`), and the class is not elementary when the term
  `(a_s − c a_t) m_s` is decided *not elementary*; when the equations of the two top
  coefficients have solutions `Y_s/D_s`, `Y_t/D_t` (checked by `solOK`), the same for the
  coefficients of `v^{n−1}` with the right-hand sides `c_{n−1} − n (Y/D)/(x − a)`
  (`uncLn`, `Differential.XB.rde_top2_logBase`);
* `Uni.candL`: the constants `c` proposed for the rule "`(a_s − c a_t) m_s` elementary":
  `a_s/a_t` at a rational point, and the constant of the parametric equation of the top
  coefficients;
* **`Uni.xlPair`** (`xlPair_spec`, `xlPair_ok : UOKN (xlPair k)`), **`Uni.xlDecideU`**
  (`xlDecideU_ok : UOK xlDecideU`: the answers without hypothesis), `Uni.tDecideXLU`
  (`tDecideXLU_spec`, `tDecideXLU_tok`), `Uni.xlDecideUR`, **`Uni.tDecideXLK`**
  (`tDecideXLK_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **No constant `K` and no `z ∈ C(x)`** with `z′ + χ z = A₀/D + K A₁/D`, when a solution
would make `(a_s + K a_t) m_s` elementary: the parametric Risch equation has no solution; or it
has the solution `(c, z)`, the equation of `A₁/D` alone has none — so that `K = −c` is the only
candidate — and the term `(a_s − c a_t) m_s` is decided *not elementary* (`dT`). -/
def parNo (dT : XT → Option Bool) (Gn : CPoly (NFC.NF f)) (s t : XT)
    (A₀ A₁ D : CPoly (NFC.NF f)) : Bool :=
  match CPoly.prdeRationalG Gn [1] A₀ A₁ D with
  | none => true
  | some cy =>
    (CPoly.prdeRationalG Gn [1] A₁ [] D).isNone &&
    decide (cy.1 = ((cy.1.1.getD 0 0 : ℚ) : NFC.NF f) +
      ((cy.1.1.getD 1 0 : ℚ) : NFC.NF f) * NFC.mk f [0, 1]) &&
    (dT (s.1, .add s.2 (.neg (.mul (cstU (cy.1.1.getD 0 0) (cy.1.1.getD 1 0)) t.2))) ==
      some false)

/-- The rule of `uncL` for the coefficients `us`, `wt` of degree `≤ n` in `v`: the equation of
the coefficients of `vⁿ` (`parNo`); or, when the equations of the two top coefficients have the
solutions `Y_s/D_s`, `Y_t/D_t` (checked by `solOK`), the equation of the coefficients of
`v^{n−1}`, with the right-hand sides `c_{n−1} − n (Y/D) v′`, `v′ = En/Ed`. -/
def uncLn (dT : XT → Option Bool) (En Ed Gn : CPoly (NFC.NF f)) (s t : XT)
    (us wt : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)) (n : ℕ) : Bool :=
  parNo f dT Gn s t (CPoly.mul (us.1.getD n []) wt.2) (CPoly.mul (wt.1.getD n []) us.2)
      (CPoly.mul us.2 wt.2) ||
    (decide (0 < n) &&
      match CPoly.prdeRationalG Gn [1] (us.1.getD n []) [] us.2,
        CPoly.prdeRationalG Gn [1] (wt.1.getD n []) [] wt.2 with
      | some ys, some yt =>
        solOK Gn ys.2 (us.1.getD n []) us.2 && solOK Gn yt.2 (wt.1.getD n []) wt.2 &&
        parNo f dT Gn s t
          (CPoly.mul (CPoly.sub (CPoly.mul (us.1.getD (n - 1) []) Ed)
            (CPoly.smul ((n : ℕ) : NFC.NF f) (CPoly.mul ys.2 En))) (CPoly.mul wt.2 Ed))
          (CPoly.mul (CPoly.sub (CPoly.mul (wt.1.getD (n - 1) []) Ed)
            (CPoly.smul ((n : ℕ) : NFC.NF f) (CPoly.mul yt.2 En))) (CPoly.mul us.2 Ed))
          (CPoly.mul (CPoly.mul us.2 Ed) (CPoly.mul wt.2 Ed))
      | _, _ => false)

/-- **No constant `K` makes `(a_s + K a_t) m_s` elementary**: the parametric Risch equation of
the coefficients of the highest power of `v`, or of the next one (`uncLn`); `v′ = En/Ed`. -/
def uncL (dT : XT → Option Bool) (En Ed : CPoly (NFC.NF f)) (base : UE)
    (ps : List (CPoly (NFC.NF f))) (s t : XT) : Bool :=
  match rdV f base s.2, rdV f base t.2 with
  | some us, some wt =>
    uncLn f dT En Ed (CPoly.deriv (qcomb ps s.1)) s t us wt
      (max us.1.length wt.1.length - 1)
  | _, _ => false

/-- The constant of the parametric equation of the coefficients of `v^{n−1}` (as in `uncLn`),
a proposal. -/
def cand2L (En Ed Gn : CPoly (NFC.NF f)) (us wt : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))
    (n : ℕ) : List (ℚ × ℚ) :=
  if 0 < n then
    match CPoly.prdeRationalG Gn [1] (us.1.getD n []) [] us.2,
      CPoly.prdeRationalG Gn [1] (wt.1.getD n []) [] wt.2 with
    | some ys, some yt =>
      (((CPoly.prdeRationalG Gn [1]
        (CPoly.mul (CPoly.sub (CPoly.mul (us.1.getD (n - 1) []) Ed)
          (CPoly.smul ((n : ℕ) : NFC.NF f) (CPoly.mul ys.2 En))) (CPoly.mul wt.2 Ed))
        (CPoly.mul (CPoly.sub (CPoly.mul (wt.1.getD (n - 1) []) Ed)
          (CPoly.smul ((n : ℕ) : NFC.NF f) (CPoly.mul yt.2 En))) (CPoly.mul us.2 Ed))
        (CPoly.mul (CPoly.mul us.2 Ed) (CPoly.mul wt.2 Ed))).map fun cy ↦
          (cy.1.1.getD 0 0, cy.1.1.getD 1 0)).toList).filter fun pq ↦ !decide (pq = (0, 0))
    | _, _ => []
  else []

/-- The constants proposed for `(a_s − c a_t) m_s` elementary, when the exponents of the two
monomials differ by a nonzero constant. -/
def candL (k : Bool) (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f)))
    (s t : XT) : List (ℚ × ℚ) :=
  if k && decide ((trim (CPoly.sub (qcomb ps t.1) (qcomb ps s.1))).length = 1) then
    candE base s t ++
      match rdV f base s.2, rdV f base t.2 with
      | some us, some wt =>
        (((CPoly.prdeRationalG (CPoly.deriv (qcomb ps s.1)) [1]
          (CPoly.mul (us.1.getD (max us.1.length wt.1.length - 1) []) wt.2)
          (CPoly.mul (wt.1.getD (max us.1.length wt.1.length - 1) []) us.2)
          (CPoly.mul us.2 wt.2)).map fun cy ↦
            (cy.1.1.getD 0 0, cy.1.1.getD 1 0)).toList).filter (fun pq ↦ !decide (pq = (0, 0))) ++
        cand2L f En Ed (CPoly.deriv (qcomb ps s.1)) us wt (max us.1.length wt.1.length - 1)
      | _, _ => []
  else []

end Dec

/-- **A class of terms of one character over `ℚ(i)(x)(log u)`, the logarithm given**, for a
finder `F`: `some none` — not elementary; `some (some w)` — not elementary when `w ≠ 0` (only
with `k`). -/
def xlPairForG (F : Finder) (k : Bool) (u e : UE) : Option (Option UE) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.log u) ||
          decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.log u ∈ e.nodes) then
      (primED false u).bind fun ED ↦
        if primChk false u ED.1 ED.2 && !isZero ED.2 && affChk ED then
          (polys fIae (expNodes e)).bind fun ps ↦
            (xparN (.log u) (expNodes e) e).bind fun l ↦
              F (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
                (fun c c' ↦ !sameCh fIae ps c c')
                (decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps)
                (candL fIae k (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps)
                (uncL fIae (decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps)
                  (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps) (expNodes e) (grpX l)
        else none
    else none
  else none

/-- **A class of terms of one character over `ℚ(i)(x)(log u)`**, for a finder `F`. -/
def xlPairG (F : Finder) (k : Bool) (e : UE) : Option (Option UE) :=
  match primNodes e with
  | [(false, u)] => xlPairForG F k u e
  | _ => none

/-- **Two terms of one character over `ℚ(i)(x)(log u)`.** -/
def xlPair (k : Bool) (e : UE) : Option (Option UE) := xlPairG pairFind k e

/-- The answers of `xlPair` that need no hypothesis. -/
def xlDecideU (e : UE) : Option Bool :=
  match xlPair false e with
  | some none => some false
  | _ => none

/-- `runTrigN` with `xlDecideU`, under the gate of `tDecideXL`. -/
def tDecideXLU (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xlDecideU bs e else none

/-- The same on an input without sine and cosine. -/
def xlDecideUR (e : UE) : Option Bool :=
  if xcount e ≤ 256 then runReal xlDecideU e else none

/-- `runTrigNK` with `xlPair`, under the gate of `tDecideXL`. -/
def tDecideXLK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK (xlPair true) bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xlPairForG` is correct** for a correct finder: not elementary, when the expression it
returns does not vanish. -/
theorem xlPairForG_spec (F : Finder) (hF : FindOK F) (k : Bool) (u e : UE) (r : Option UE)
    (h : xlPairForG F k u e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlPairForG at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨hnodes0, hκm⟩, hbm⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.log u ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨hpc, hEd⟩, haff⟩ := hchk
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hps hl
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.log u ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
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
  -- the logarithm
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.log u) := ⟨_, rfl⟩
  have hpd : v′ = P x ED.1 / P x ED.2 := by
    rw [hvdef]
    exact prim_deriv false u ED.1 ED.2 hpc hC x ρ hx e hR hbm
  have hEd0 : P x ED.2 ≠ 0 := P_ne_zero hC x hx _ hEd
  have hvι : v′ = eval₂ ι x (toPoly (castNF fIae ED.1)) /
      eval₂ ι x (toPoly (castNF fIae ED.2)) := by
    rw [eval₂_castNF, eval₂_castNF]; exact hpd
  obtain ⟨a, ha, hv⟩ : ∃ a : E, a′ = 0 ∧ v′ * (x - a) = 1 := by
    unfold affChk at haff
    split at haff
    · rename_i c b c' h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at haff
      obtain ⟨rfl, hc0⟩ := haff
      have hcE : (c : E) ≠ 0 := by exact_mod_cast hc0
      have hP1 : P x ED.1 = (c : E) := by
        unfold P
        rw [← toPoly_trim, h1]
        simp [CPoly.toPoly]
      have hP2 : P x ED.2 = (b : E) + (c : E) * x := by
        unfold P
        rw [← toPoly_trim, h2]
        simp [CPoly.toPoly]
      refine ⟨((-(b / c) : ℚ) : E), Differential.deriv_ratCast_L _, ?_⟩
      rw [hP2] at hEd0
      rw [hpd, hP1, hP2]
      push_cast
      field_simp
      ring
    · cases haff
  -- the generators
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative Q) * ρ N := fun N hN ↦ by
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
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative Q) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xparN_spec x ρ (.log u) ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpXN_spec x ρ (.log u) ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hchar : ∀ c : List ℤ, Differential.lin gs c =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps c))) := fun c ↦ by
    rw [hgsdef, hlin c, toPoly_deriv]
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      eval₂ ι x (derivative (toPoly (qcomb ps c))) * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlin]
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEn (.log u) c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c :=
    fun c t t₂ ht ↦ by
      rw [hvdef]
      exact toMEn_val x ρ (.log u) _ rfl rfl hιg c t ht
  -- a tree over `x`, `v` and a monomial of the exponentials
  have hGD : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      gDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) ps c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold gDecL at hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expPrim_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) _ _ _ (qcomb ps c) (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι (hmd c) (hm0 c) (ns.map ρ) hts
      (genT _) t
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool),
      zDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecL at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGD w t bz hw
    rw [hvc c t _ ht] at key
    exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool),
      decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTL at hb'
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
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecL at hb'
      obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      have key := hGD s.1 (ME.mul t (ME.atom 2)) b' hb'
      have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
          (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
        rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
        rfl
      rw [hv'] at key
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
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XB.RXV x v := fun s hs ↦ by
    obtain ⟨-, t, ht⟩ := g1 s hs
    rw [hvdef]
    exact toMEn_RXV x ρ (.log u) hκ' s.2 t ht
  have hSc : ∀ c : E, c′ = 0 → c ∈ Differential.XB.RXV x v := fun c hc ↦
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  subst hgsdef
  rw [← hnsdef] at h
  refine hF E x ρ ns
    (fun N hN ↦ by
      obtain ⟨a', p, rfl, -⟩ := hpm N hN
      rfl) hκ' hgs2 l' g2 (Differential.XB.RXV x v) hSc hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XB.hasElementaryIntegral_term_of_sum_logBase x hx v a ha hv _ hgsP gen
        G c2 c1 w hwG hw0 hEG)
    (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
    (fun c c' ↦ !sameCh fIae ps c c')
    (fun s _ hnz h0 ↦ by
      rw [hchar] at h0
      have h1 := (CPoly.isZero_iff _).mpr (hinj _ h0)
      simp [h1] at hnz)
    (fun s _ t _ h1 ↦ (hsm _ _).mp h1)
    (fun s _ t _ h1 h2 ↦ by
      simp [(hsm _ _).mpr h2] at h1)
    (decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps) hT
    (candL fIae k (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps)
    (uncL fIae (decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps)
      (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps) ?_
    e hvale r h hw
  -- the parametric rule
  intro s hs t ht hu hs0 K hK hE
  unfold uncL at hu
  split at hu
  · rename_i us wt hus hwt
    obtain ⟨hu0, hua⟩ := rdV_val fIae x ρ (.log u) ι hιg hinj s.2 us hus
    obtain ⟨hw0, hwa⟩ := rdV_val fIae x ρ (.log u) ι hιg hinj t.2 wt hwt
    rw [← hvdef] at hua hwa
    obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = max us.1.length wt.1.length - 1 := ⟨_, rfl⟩
    rw [← hndef] at hu
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
      Differential.XB.exists_rde_of_sum_logBase x hx v a ha hv _ hgsP gen
        [(s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)]
        (fun p hp ↦ by
          rw [List.mem_singleton.mp hp]
          exact add_mem (hcoefR s hs) (mul_mem (hSc K hK) (hcoefR t ht)))
        (List.nodup_singleton _) (s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)
        (List.mem_singleton_self _) hs0
        (by
          rw [List.map_singleton, List.sum_singleton, Differential.XP.termVal', mono_gsOf]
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
    have hu1 : eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) ≠ 0 := fun h0 ↦ hu0 (hinj' _ h0)
    have hw1 : eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2) ≠ 0 := fun h0 ↦ hw0 (hinj' _ h0)
    have hGn0 : toPoly (CPoly.deriv (qcomb ps s.1)) ≠ 0 := fun h0 ↦ hs0 (by
      rw [hchar, h0, eval₂_zero])
    have hK' : (ψ K)′ = 0 := by rw [hψd, hK, map_zero]
    have hPXm : ∀ P : (NFC.NF fIae)[X],
        eval₂ (ψ.comp ι) (ψ x) P ∈ Differential.Fl (ψ x) [] := fun P ↦
      Differential.XP.PX_le_Fl (ψ x) [] (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) P)
    simp only at heq
    rw [hchar, hua, hwa, map_add, map_mul, map_div₀, map_div₀, hev, hev, hev,
      evV_map, evV_map] at heq
    obtain ⟨cs, hcsdef⟩ : ∃ cs : List E', cs = lcomb (eval₂ (ψ.comp ι) (ψ x) (toPoly us.2))⁻¹
        (ψ K * (eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2))⁻¹)
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q))
        (wt.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)) := ⟨_, rfl⟩
    have hcs : ∀ c ∈ cs, c ∈ Differential.Fl (ψ x) [] := by
      rw [hcsdef]
      refine mem_lcomb _ _ _ (inv_mem (hPXm _))
        (mul_mem (Differential.const_mem_Fl (ψ x) [] hK') (inv_mem (hPXm _))) _ _ ?_ ?_
      · intro c hc
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
        exact hPXm _
      · intro c hc
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
        exact hPXm _
    have hlen : cs.length ≤ n + 1 := by
      rw [hcsdef, length_lcomb, List.length_map, List.length_map, hndef]
      omega
    have hsum : y′ + eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * y =
        Differential.XB.hsum (ψ v) cs := by
      rw [heq, hcsdef, hsum_lcomb]
      simp only [evV]
      ring
    have hD0 : toPoly (CPoly.mul us.2 wt.2) ≠ 0 := by
      rw [toPoly_mul]
      exact mul_ne_zero hu0 hw0
    -- the parametric equation over `C(x)`
    have hpar : ∀ A₀ A₁ D : CPoly (NFC.NF fIae), toPoly D ≠ 0 →
        parNo fIae (decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps)
          (CPoly.deriv (qcomb ps s.1)) s t A₀ A₁ D = true →
        ∀ z ∈ Differential.Fl (ψ x) [],
          z′ + eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * z =
            eval₂ (ψ.comp ι) (ψ x) (toPoly A₀) / eval₂ (ψ.comp ι) (ψ x) (toPoly D) +
              ψ K * (eval₂ (ψ.comp ι) (ψ x) (toPoly A₁) /
                eval₂ (ψ.comp ι) (ψ x) (toPoly D)) → False := by
      intro A₀ A₁ D hD0 hp z hz heqA
      unfold parNo at hp
      split at hp
      · rename_i hnone
        exact Differential.XB.no_rde_of_prde (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hGn0 hD0 hnone
          (ψ K) z hK' hz heqA
      · rename_i cy hcy
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        obtain ⟨⟨hA1, hcrep⟩, hdN⟩ := hp
        have hKc := Differential.XB.prde_const_unique (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hGn0
          hD0 cy.1 cy.2 hcy (Option.isNone_iff_eq_none.mp hA1) (ψ K) z hK' hz heqA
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
    unfold uncLn at hu
    rcases Bool.or_eq_true _ _ |>.mp hu with hu | hu
    · -- the coefficients of `vⁿ`
      obtain ⟨z, hz, hzeq⟩ := Differential.XB.rde_top_logBase (ψ x) hx' (ψ v) (ψ a)
        (by rw [hψd, ha, map_zero])
        (by rw [hψd, ← map_sub, ← map_mul, hv, map_one])
        _ (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) (fun h0 ↦ hGn0 (hinj' _ h0)) y hy cs hcs n hlen
        hsum
      rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev] at hzeq
      refine hpar _ _ _ hD0 hu z hz ?_
      rw [hzeq, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul, eval₂_mul]
      field_simp
    · -- the coefficients of `v^{n−1}`
      rw [Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨hn0, hu⟩ := hu
      split at hu
      swap
      · cases hu
      rename_i ys yt hys hyt
      simp only [Bool.and_eq_true] at hu
      obtain ⟨⟨hsol1, hsol2⟩, hp2⟩ := hu
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hp2
      have hz1 := solOK_val (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hsol1 hu1
      have hz2 := solOK_val (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hsol2 hw1
      obtain ⟨zs, hzsdef⟩ : ∃ zs : E', zs = eval₂ (ψ.comp ι) (ψ x) (toPoly ys.2) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) := ⟨_, rfl⟩
      obtain ⟨zt, hztdef⟩ : ∃ zt : E', zt = eval₂ (ψ.comp ι) (ψ x) (toPoly yt.2) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2) := ⟨_, rfl⟩
      rw [← hzsdef] at hz1
      rw [← hztdef] at hz2
      have hzsm : zs ∈ Differential.Fl (ψ x) [] := by
        rw [hzsdef]
        exact div_mem (hPXm _) (hPXm _)
      have hztm : zt ∈ Differential.Fl (ψ x) [] := by
        rw [hztdef]
        exact div_mem (hPXm _) (hPXm _)
      have hztop : (zs + ψ K * zt)′ +
          eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * (zs + ψ K * zt) =
          cs.getD (m + 1) 0 := by
        rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, map_add, Derivation.leibniz, hK']
        simp only [smul_eq_mul]
        linear_combination hz1 + ψ K * hz2
      obtain ⟨w, hwm, hweq⟩ := Differential.XB.rde_top2_logBase (ψ x) hx' (ψ v) (ψ a)
        (by rw [hψd, ha, map_zero])
        (by rw [hψd, ← map_sub, ← map_mul, hv, map_one])
        _ (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) (fun h0 ↦ hGn0 (hinj' _ h0)) y hy cs hcs m
        (by omega) hsum (zs + ψ K * zt)
        (add_mem hzsm (mul_mem (Differential.const_mem_Fl (ψ x) [] hK') hztm)) hztop
      have hvE : (ψ v)′ = eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.1)) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.2)) := by
        rw [hψd, hvι, map_div₀, hev, hev]
      have hEd1 : eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.2)) ≠ 0 := by
        rw [← hev, eval₂_castNF]
        exact (map_ne_zero_iff _ ψ.injective).mpr hEd0
      rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, hvE, hzsdef, hztdef] at hweq
      refine hpar _ _ _ (by
        rw [toPoly_mul, toPoly_mul, toPoly_mul]
        refine mul_ne_zero (mul_ne_zero hu0 ?_) (mul_ne_zero hw0 ?_)
        · exact fun h0 ↦ hEd1 (by rw [h0, eval₂_zero])
        · exact fun h0 ↦ hEd1 (by rw [h0, eval₂_zero])) hp2 w hwm ?_
      rw [hweq]
      simp only [toPoly_mul, toPoly_sub, toPoly_smul, eval₂_mul, eval₂_sub, eval₂_C,
        map_natCast, eval₂_natCast, Nat.cast_add, Nat.cast_one, eval₂_add, eval₂_one, map_add,
        map_one]
      field_simp
      ring
  · cases hu

/-- **`xlPairG` is correct** for a correct finder. -/
theorem xlPairG_spec (F : Finder) (hF : FindOK F) (k : Bool) (e : UE) (r : Option UE)
    (h : xlPairG F k e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlPairG at h
  split at h
  · exact xlPairForG_spec F hF k _ e r h hC hconst x ρ hx hR hG hw
  · cases h

/-- **`xlPair` is correct.** -/
theorem xlPair_spec (k : Bool) (e : UE) (r : Option UE) (h : xlPair k e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) :=
  xlPairG_spec pairFind pairFind_ok k e r h hC hconst x ρ hx hR hG hw

theorem xlPair_ok (k : Bool) : UOKN (xlPair k) :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xlPair_spec k e₀ r h hC hconst x ρ hx hR hG hw

/-- **`xlDecideU` is correct** (the shape of `uDecideS_spec`): no hypothesis. -/
theorem xlDecideU_spec (e : UE) (ans : Bool) (h : xlDecideU e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlDecideU at h
  split at h
  · rename_i hp
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exact absurd hE (xlPair_spec false e none hp hC hconst x ρ hx hR hG
      (fun w hw' ↦ by cases hw'))
  · cases h

theorem xlDecideU_ok : UOK xlDecideU :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xlDecideU_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several polynomial arguments over a logarithm, two terms of one
character, the parametric rule**: an answer of `tDecideXLU` is the decision (*not elementary*),
in every differential field generated over its constants by `x`, the values `S j`, `C j` of the
sines and the cosines of the arguments and the values of the other nodes. -/
theorem tDecideXLU_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXLU bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXLU at h
  split_ifs at h
  exact runTrigN_spec xlDecideU xlDecideU_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem xlDecideUR_spec (e : UE) (ans : Bool) (h : xlDecideUR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlDecideUR at h
  split_ifs at h
  exact runReal_spec xlDecideU xlDecideU_ok e ans h hC x ρ hx hR hG

/-- **Sines and cosines of several polynomial arguments over a logarithm, a class of two terms
that is elementary for one value of the constant only**: an answer of `tDecideXLK` means *not
elementary* when the expression `w = m_t/m_s + c` it returns does not vanish in the
realizations of the reading (`runTrigNK_spec`). -/
theorem tDecideXLK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXLK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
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
  unfold tDecideXLK at h
  split_ifs at h
  exact runTrigNK_spec (xlPair true) (xlPair_ok true) bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Spec

theorem tDecideXLU_tok : TOK tDecideXLU :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXLU_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
