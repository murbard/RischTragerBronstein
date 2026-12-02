import RischTragerBronstein.Mixed.UnifiedExpSumBase2
import RischTragerBronstein.Algebraic.HypDecide

/-!
# Sums of exponentials over `ℚ(i)(x)(v)` with real exponentials beside the base

`e^{x²} x cos(eˣ) cos x` (§8d of the design notes, item 6): beside the base `v = eˣ` and the
exponentials `exp(i r)`, `r ∈ ℚ[x, v]`, a **real exponential** `exp r`, `r ∈ ℚ[x]`. `xbDecideC2`
refuses it (two nodes `exp(a(x))`, and `kappa_span` covers only characters in `i · ℚ[x, v]`).

The condition of the splitting theorem over the base (`hspan`: no integer combination of the
characters is a nonzero integer multiple of `a₁′`) is proved here by a **linear functional**:
`φ` on the coefficients of positive degree of the polynomials of `ℚ[x]`, vanishing on the
exponents `r` of the real exponentials and not on `a₁` (found by Gram–Schmidt, not trusted;
checked by `phiOK`). A combination `∑ cₖ gₖ` of the characters is `W′(x) + i s`, `W ∈ ℚ[x]` with
`φ(W) = 0`, `s ∈ ℚ[x, v]` (`lin_kappaR`); `W′ + i s = n a₁′` gives `s = 0` and `W′ = n a₁′`
(`kappa_span`, the squares), so `n a₁ − W` is constant and `n φ(a₁) = φ(W) = 0`.

* `Uni.xbForR`, **`Uni.xbForR_spec`**: `xbForC2` with the real exponentials admitted (the rest of
  the proof unchanged: only the generator data `hgsB` and `hspan` differ);
* `Uni.xbDecideR` (`xbDecideR_ok`): every exponential of a rational polynomial in turn as the
  base, when there are at least two;
* **`Uni.tDecideXBR`** (`tDecideXBR_spec`, `tDecideXBR_tok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### The functional -/

/-- A real exponential `exp r`, `r ∈ ℚ[x]`. -/
def gateR : UE → Bool
  | .exp r => (polyOfQ r).isSome
  | _ => false

/-- The polynomials of the real exponentials among the nodes. -/
def realPolys (ns : List UE) : List (CPoly ℚ) :=
  ns.filterMap fun N ↦ match N with
    | .exp r => polyOfQ r
    | _ => none

/-- `∑ φᵢ p_{i+1}`: a linear form on the coefficients of positive degree. -/
def dotH (φ : List ℚ) (p : CPoly ℚ) : ℚ :=
  ∑ i ∈ Finset.range φ.length, φ.getD i 0 * p.getD (i + 1) 0

/-- The same on `ℚ[X]`. -/
noncomputable def lphi (φ : List ℚ) (W : ℚ[X]) : ℚ :=
  ∑ i ∈ Finset.range φ.length, φ.getD i 0 * W.coeff (i + 1)

lemma lphi_zero (φ : List ℚ) : lphi φ 0 = 0 := by simp [lphi]

lemma lphi_toPoly (φ : List ℚ) (p : CPoly ℚ) : lphi φ (toPoly p) = dotH φ p := by
  simp only [lphi, dotH, CPoly.coeff_toPoly]

lemma lphi_add (φ : List ℚ) (A B : ℚ[X]) : lphi φ (A + B) = lphi φ A + lphi φ B := by
  simp only [lphi, coeff_add, mul_add, Finset.sum_add_distrib]

lemma lphi_sub (φ : List ℚ) (A B : ℚ[X]) : lphi φ (A - B) = lphi φ A - lphi φ B := by
  simp only [lphi, coeff_sub, mul_sub, Finset.sum_sub_distrib]

lemma lphi_C_mul (φ : List ℚ) (q : ℚ) (A : ℚ[X]) : lphi φ (C q * A) = q * lphi φ A := by
  simp only [lphi, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma lphi_of_derivative_zero (φ : List ℚ) (W : ℚ[X]) (h : derivative W = 0) : lphi φ W = 0 := by
  unfold lphi
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 := congrArg (fun P : ℚ[X] ↦ P.coeff i) h
  simp only [coeff_derivative, coeff_zero] at h1
  have h2 : ((i : ℚ) + 1) ≠ 0 := by positivity
  rw [(mul_eq_zero.mp h1).resolve_right h2, mul_zero]

/-- Gram–Schmidt (not trusted). -/
def vdotQ (a b : List ℚ) : ℚ := (List.zipWith (· * ·) a b).sum

def projOut (u b : List ℚ) : List ℚ :=
  if vdotQ b b = 0 then u else List.zipWith (fun ui bi ↦ ui - (vdotQ u b / vdotQ b b) * bi) u b

def gsOrthQ : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], acc => acc
  | w :: ws, acc => gsOrthQ ws (acc.foldl projOut w :: acc)

/-- The coefficients of positive degree, `m` of them. -/
def hvecQ (m : ℕ) (p : CPoly ℚ) : List ℚ := (List.range m).map fun i ↦ p.getD (i + 1) 0

/-- **The functional** (not trusted): the part of `a₁` orthogonal to the exponents. -/
def findPhi (pa : CPoly ℚ) (rs : List (CPoly ℚ)) : List ℚ :=
  let m := (pa :: rs).foldl (fun k p ↦ max k p.length) 0
  (gsOrthQ (rs.map (hvecQ m)) []).foldl projOut (hvecQ m pa)

/-- **The check of the functional.** -/
def phiOK (a1 : UE) (ns : List UE) : Bool :=
  match polyOfQ a1 with
  | some pa =>
    let φ := findPhi pa (realPolys ns)
    (realPolys ns).all (fun r ↦ dotH φ r == 0) && dotH φ pa != 0
  | none => false

lemma phiOK_spec (a1 : UE) (ns : List UE) (h : phiOK a1 ns = true) :
    ∃ (pa : CPoly ℚ) (φ : List ℚ), polyOfQ a1 = some pa ∧ (∀ r ∈ realPolys ns, dotH φ r = 0) ∧
      dotH φ pa ≠ 0 := by
  unfold phiOK at h
  split at h
  · next pa hpa =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨pa, _, hpa, h.1, h.2⟩
  · cases h

section SQR

variable {E : Type*} [Field E] [CharZero E] [Differential E]

lemma aeval_mem_SQ (x : E) (T : Set E) (hx : x ∈ T) (Q : ℚ[X]) : aeval x Q ∈ SQ T := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Rat.smul_def]
  have h1 : ((Q.coeff i : ℚ) : E) ∈ SQ T := Subring.subset_closure (Or.inr ⟨Q.coeff i, rfl⟩)
  have hx' : x ∈ SQ T := Subring.subset_closure (Set.mem_union_left _ hx)
  exact mul_mem h1 (pow_mem hx' i)

/-- **A combination of the characters**: `W′(x) + i s` with `φ(W) = 0`. -/
lemma lin_kappaR (S : Subring E) (κ x : E) (φ : List ℚ) : ∀ (gs : List (E × E)),
    (∀ g ∈ gs, ∃ s ∈ S, ∃ W : ℚ[X], lphi φ W = 0 ∧ g.2 = aeval x (derivative W) + κ * s) →
    ∀ c : List ℤ, ∃ s ∈ S, ∃ W : ℚ[X], lphi φ W = 0 ∧
      Differential.lin gs c = aeval x (derivative W) + κ * s
  | [], _, c => ⟨0, zero_mem _, 0, lphi_zero φ, by simp [Differential.lin]⟩
  | g :: gs, _, [] => ⟨0, zero_mem _, 0, lphi_zero φ, by simp [Differential.lin]⟩
  | g :: gs, hgs, k :: c => by
    obtain ⟨s₁, hs₁, W₁, hW₁, h₁⟩ := hgs g (List.mem_cons_self ..)
    obtain ⟨s₂, hs₂, W₂, hW₂, h₂⟩ :=
      lin_kappaR S κ x φ gs (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) c
    refine ⟨(k : E) * s₁ + s₂, add_mem (mul_mem (intCast_mem _ k) hs₁) hs₂,
      C (k : ℚ) * W₁ + W₂, ?_, ?_⟩
    · rw [lphi_add, lphi_C_mul, hW₁, hW₂]; ring
    · rw [Differential.lin_cons, h₁, h₂, derivative_add, derivative_C_mul, map_add, map_mul,
        aeval_C]
      simp only [eq_ratCast, Rat.cast_intCast]
      ring

end SQR

/-! ### The decider -/

/-- **Sums of exponentials over `ℚ(i)(x)(v)`, the base `v = exp(a1)` given, real exponentials
`exp r`, `r ∈ ℚ[x]`, admitted beside the `exp(i r)`**, when the functional exists. -/
def xbForR (a1 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
          decide (s ∈ xbNs a1 e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
        (xbNs a1 e).all (fun N ↦ gateN (.exp a1) N || gateR N) && kfreeP .x a1 &&
        phiOK a1 (xbNs a1 e) then
      (polyK fIae UT.kap a1).bind fun p ↦
        if isZero (CPoly.deriv p) then none
        else
          (argTrees (.exp a1) (xbNs a1 e)).bind fun tAs ↦
            (xparB (.exp a1) (xbNs a1 e) e).bind fun l ↦
              clsAnsB fIae p tAs ((grpX l).map fun s ↦
                (s, decTB2 fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs (xbNs a1 e) s))
    else none
  else none

/-- **Several exponentials of rational polynomials**: each in turn as the base (only when there
are at least two: one is the case of `xbDecideC2`). -/
def xbDecideR (e : UE) : Option Bool :=
  match baseNodes e with
  | [] => none
  | [_] => none
  | bn => bn.findSome? fun N ↦ match N with
    | .exp a1 => xbForR a1 e
    | _ => none

/-- `runTrigN` with `xbDecideR`, under the gate of `tDecideXB`. -/
def tDecideXBR (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xbDecideR bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xbForR` is correct** (the shape of `uDecideS_spec`). -/
theorem xbForR_spec (a1 e : UE) (ans : Bool) (h : xbForR a1 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbForR at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨⟨hnodes0, hκm⟩, hbm⟩, hgate0⟩, hkf⟩, hphi⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.exp a1 ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hdp
  obtain ⟨tAs, htAs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hlx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = xbNs a1 e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hgate0 htAs hlx h hphi
  obtain ⟨pa, φ, hpa, hφr, hφa⟩ := phiOK_spec a1 ns hphi
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hgate : ∀ N ∈ ns, (gateN (.exp a1) N || gateR N) = true := List.all_eq_true.mp hgate0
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
      ∃ s ∈ SQ ({x, v} : Set E), ∃ W : ℚ[X], lphi φ W = 0 ∧
        g'.2 = aeval x (derivative W) + ρ UT.kap * s := by
    intro g' hg'
    rw [hgsdef] at hg'
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg'
    have hgN := hgate N hN
    obtain ⟨a, t, rfl, -⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    rw [Bool.or_eq_true] at hgN
    rcases hgN with hgN | hgN
    · match a, hgN with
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
        refine ⟨⟨h2, h1, ?_, UE.val x ρ (.mul UT.kap r), ?_, rfl⟩, (UE.val x ρ r)′, hSd _ hrS,
          0, lphi_zero φ, ?_⟩
        · change (UE.val x ρ (.mul UT.kap r))′ ∈ _
          rw [hd]
          exact mul_mem hκP (hS_PXV _ (hSd _ hrS))
        · rw [hval]
          exact mul_mem hκR (hS_RXV _ hrS)
        · rw [derivative_zero, map_zero, zero_add]
          exact hd
    · -- a real exponential `exp r`, `r ∈ ℚ[x]`
      simp only [gateR, Option.isSome_iff_exists] at hgN
      obtain ⟨pr, hpr⟩ := hgN
      have hvr : UE.val x ρ a = aeval x (toPoly pr) := polyOfQ_val x ρ a pr hpr
      have hrS : UE.val x ρ a ∈ SQ ({x, v} : Set E) := by
        rw [hvr]
        exact aeval_mem_SQ x _ (Or.inl rfl) _
      have hd : (UE.val x ρ a)′ = aeval x (derivative (toPoly pr)) := by
        rw [hvr, Differential.deriv_aeval_rat x hx]
      refine ⟨⟨h2, h1, hS_PXV _ (hSd _ hrS), UE.val x ρ a, hS_RXV _ hrS, rfl⟩, 0, zero_mem _,
        toPoly pr, ?_, ?_⟩
      · rw [lphi_toPoly]
        exact hφr pr (List.mem_filterMap.mpr ⟨.exp a, hN, hpr⟩)
      · rw [mul_zero, add_zero]
        exact hd
  have hgs2 : ∀ g' ∈ gs, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 := fun g' hg' ↦
    ⟨(hgsB g' hg').1.1, (hgsB g' hg').1.2.1⟩
  have hspan : ∀ (c : List ℤ) (n : ℤ), Differential.lin gs c = n * lv → n = 0 := by
    intro c n hcn
    obtain ⟨s, hs, W, hW, hlin⟩ := lin_kappaR (SQ ({x, v} : Set E)) (ρ UT.kap) x φ gs
      (fun g' hg' ↦ (hgsB g' hg').2) c
    rw [hlin] at hcn
    -- the imaginary part vanishes: `n lv = W′(x)`
    have hD : (n : E) * lv - aeval x (derivative W) = 0 := by
      by_contra hD0
      have hDS : (n : E) * lv - aeval x (derivative W) ∈ SQ ({x, v} : Set E) :=
        sub_mem (mul_mem (intCast_mem _ n) hlvS) (aeval_mem_SQ x _ (Or.inl rfl) _)
      have h1 := kappa_span x v (ρ UT.kap) hκ2 hinjQ s _ hs hDS hD0 1 (by
        push_cast
        linear_combination hcn)
      exact one_ne_zero h1
    -- `lv` is the derivative of `a₁ ∈ ℚ[x]`
    have hlva : lv = aeval x (derivative (toPoly pa)) := by
      rw [← hlv', polyOfQ_val x ρ a1 pa hpa]
      exact Differential.deriv_aeval_rat x hx _
    have injQ : ∀ Q : ℚ[X], aeval x Q = 0 → Q = 0 := fun Q hQ ↦ by
      have h1 := hinjQ (C Q) (by rw [eval₂_C]; exact hQ)
      exact C_eq_zero.mp h1
    have hW0 : derivative (C (n : ℚ) * toPoly pa - W) = 0 := by
      apply injQ
      rw [derivative_sub, derivative_C_mul, map_sub, map_mul, aeval_C, ← hlva]
      simp only [eq_ratCast, Rat.cast_intCast]
      exact hD
    have hL := lphi_of_derivative_zero φ _ hW0
    rw [lphi_sub, lphi_C_mul, hW, lphi_toPoly, sub_zero] at hL
    have h2 : (n : ℚ) = 0 := (mul_eq_zero.mp hL).resolve_right hφa
    exact_mod_cast h2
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

/-- **`xbDecideR` is correct** (the shape of `uDecideS_spec`). -/
theorem xbDecideR_spec (e : UE) (ans : Bool) (h : xbDecideR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbDecideR at h
  split at h
  · cases h
  · cases h
  · obtain ⟨N, -, hN⟩ := List.exists_of_findSome?_eq_some h
    split at hN
    · exact xbForR_spec _ e ans hN hC hconst x ρ hx hR hG
    · cases hN

theorem xbDecideR_ok : UOK xbDecideR :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xbDecideR_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several arguments in `ℚ[x, eˣ]`**: an answer of `tDecideXBR` is the
decision, in every differential field generated over its constants by `x`, the values `S j`,
`C j` of the sines and the cosines of the arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`,
`Sⱼ² + Cⱼ² = 1`) and the values of the other nodes. -/
theorem tDecideXBR_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXBR bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXBR at h
  split_ifs at h
  exact runTrigN_spec xbDecideR xbDecideR_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

theorem tDecideXBR_tok : TOK tDecideXBR :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXBR_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
