import RischTragerBronstein.Mixed.FrontRootAutoP
import RischTragerBronstein.Mixed.UnifiedRootPole

/-!
# Cube, fourth and sixth roots over a logarithm with poles: the components in lowest terms

The certificate `rootTowerX` of `uDecideS` runs `frontRootAutoP` / `frontRootAutoX` on the
components of `SE.splitN` as they are, and these front ends refuse a component that is not in
lowest terms in the top generator (`∛(log²x − log x + x)/(x (log x − 2))`: the tool's own route
answers, with the components reduced by `TW.reduceT`, and the reference function was outside
its class). Here, as `uDecideRPF` does over an exponential: the reduced components `es` are
checked against `SE.splitN` (`compsAgree`), then `frontRootSumP` (the top generator a
logarithm) or `frontRootSumX` decides.

* `frontRootAutoPG`, **`frontRootAutoPG_sound`**; `frontRootAutoXG`, **`frontRootAutoXG_sound`**;
* `runRootTowerG`, **`runRootTowerG_spec`**; `rootPCandsL` (untrusted candidates over one
  logarithm); `uDecideRPL`, **`uDecideRPL_spec`** (the shape of `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField Finset

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The front end for `∫ s`, `s` rational in `θ`, `θⁿ = a`, with the components `es`**:
`es` checked against `s.splitN n a` (`compsAgree`), then `frontRootSumP`. -/
def frontRootAutoPG (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (N : ℕ) : Option Bool :=
  if compsAgree Fc (rspE a es pls) n (s.splitN n a) es then
    frontRootSumP Fc M n zN a es pls gss ps bound rs N
  else none

/-- The same with `frontRootSumX`. -/
def frontRootAutoXG (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (N : ℕ) : Option Bool :=
  if compsAgree Fc (rspE a es pls) n (s.splitN n a) es then
    frontRootSumX Fc M n zN a es pls gss ps bound rs N
  else none

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The sum of the components `es` is the value of `s`, from the data of an answer. -/
lemma evS_eq_sum_of_agree (n : ℕ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (hag : compsAgree Fc (rspE a es pls) n (s.splitN n a) es = true)
    (hdata : ∃ (m : ℕ) (qa : LC (m + 1)), (rspE a es pls).nodesOf.length = m + 1 ∧
      certC Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1) = true ∧
      comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) a = some qa ∧
      degG (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = 0 ∧
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) = true ∧
      0 < degG (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) ∧ 0 < n)
    (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a) :
    evS T (rspE a es pls).nodesOf θ s = ∑ j ∈ range n,
      evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ := hdata
  have hTn : T.n = m + 1 := by rw [hn]; exact hlen
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es pls)) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ n = T.evP m (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
      ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  have hsplit := SE.splitN_spec T _ n hn0 a θ hθ (T.F T.n).toSubfield (evE_mem T _)
    (fun w hw h0 ↦ theta_indep T m hTr _ hsqc hdegpos n hn0 θ hθA w
      (fun i ↦ by rw [← hTn]; exact hw i) h0) s
  have hag' := compsAgree_spec (rspE a es pls) n (s.splitN n a) es hag T m hlen hTr
  rw [hsplit]
  unfold valV
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hag' j (Finset.mem_range.mp hj)]

/-- **Every answer of `frontRootAutoPG` is correct.** -/
theorem frontRootAutoPG_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (N : ℕ) (b : Bool)
    (hb : frontRootAutoPG Fc M n zN a s es pls gss ps bound rs N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es pls).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rspE a es pls).nodesOf θ s) ↔ b = true := by
  unfold frontRootAutoPG at hb
  split_ifs at hb with hag
  rw [evS_eq_sum_of_agree n a s es pls hag
    (frontRootSumP_data M n zN a es pls gss ps bound rs N b hb) hmon hdeg T hn θ hθ]
  exact frontRootSumP_sound hmon hdeg M n zN a es pls gss ps bound rs N b hb T hn θ hθ hgen

/-- **Every answer of `frontRootAutoXG` is correct.** -/
theorem frontRootAutoXG_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (N : ℕ) (b : Bool)
    (hb : frontRootAutoXG Fc M n zN a s es pls gss ps bound rs N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es pls).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rspE a es pls).nodesOf θ s) ↔ b = true := by
  unfold frontRootAutoXG at hb
  split_ifs at hb with hag
  rw [evS_eq_sum_of_agree n a s es pls hag
    (frontRootSumX_data M n zN a es pls gss ps bound rs N b hb) hmon hdeg T hn θ hθ]
  exact frontRootSumX_sound hmon hdeg M n zN a es pls gss ps bound rs N b hb T hn θ hθ hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- The decisions `frontRootAutoPG` (`useP`) and `frontRootAutoXG` over `ℚ(ζₙ)`,
`n = 3, 4, 6`. -/
def rootGrun (useP : Bool) (n : ℕ) (ae : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (N : ℕ) : Option Bool :=
  if n = 3 then
    if useP then
      frontRootAutoPG (lineC [0, -1]) [1, 1, 1] 3 [0, 1] ae s es pls gss [7, 13, 19, 31, 37, 43]
        30 (fun _ ↦ 2) N
    else
      frontRootAutoXG (lineC [0, -1]) [1, 1, 1] 3 [0, 1] ae s es pls gss [7, 13, 19, 31, 37, 43]
        30 (fun _ ↦ 2) N
  else if n = 4 then
    if useP then
      frontRootAutoPG (lineC [0, -1]) [1, 0, 1] 4 [0, 1] ae s es pls gss [5, 13, 17, 29, 37, 41]
        30 (fun _ ↦ 2) N
    else
      frontRootAutoXG (lineC [0, -1]) [1, 0, 1] 4 [0, 1] ae s es pls gss [5, 13, 17, 29, 37, 41]
        30 (fun _ ↦ 2) N
  else if n = 6 then
    if useP then
      frontRootAutoPG (lineC [0, -1]) [1, -1, 1] 6 [0, 1] ae s es pls gss [7, 13, 19, 31, 37, 43]
        30 (fun _ ↦ 2) N
    else
      frontRootAutoXG (lineC [0, -1]) [1, -1, 1] 6 [0, 1] ae s es pls gss [7, 13, 19, 31, 37, 43]
        30 (fun _ ↦ 2) N
  else none

/-- **A cube, fourth or sixth root over a tower with poles, the components given**: `es`
(checked against `SE.splitN`), the poles `pls`, the residue data `gss`. -/
def runRootTowerG (useP : Bool) (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (N : ℕ) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root n aU) e).bind fun s ↦
    if towerOK n aU e ae s (rspE ae es pls) then rootGrun useP n ae s es pls gss N else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runRootTowerG` is correct** (the shape of `uDecideS_spec`). -/
theorem runRootTowerG_spec (useP : Bool) (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (N : ℕ) (e : UE)
    (ans : Bool) (h : runRootTowerG useP n aU es pls gss N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootTowerG at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n aU e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  unfold rootGrun at h
  split_ifs at h with h3 hP h4 hP h6 hP
  · have hrun := h
    subst h3
    exact (frontRootAutoPG_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 1, 1] 3 [0, 1]
      ae s es pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 3 aU)) hθ hgen).symm
  · have hrun := h
    subst h3
    exact (frontRootAutoXG_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 1, 1] 3 [0, 1]
      ae s es pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 3 aU)) hθ hgen).symm
  · have hrun := h
    subst h4
    exact (frontRootAutoPG_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 0, 1] 4 [0, 1]
      ae s es pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 4 aU)) hθ hgen).symm
  · have hrun := h
    subst h4
    exact (frontRootAutoXG_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 0, 1] 4 [0, 1]
      ae s es pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 4 aU)) hθ hgen).symm
  · have hrun := h
    subst h6
    exact (frontRootAutoPG_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, -1, 1] 6 [0, 1]
      ae s es pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 6 aU)) hθ hgen).symm
  · have hrun := h
    subst h6
    exact (frontRootAutoXG_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, -1, 1] 6 [0, 1]
      ae s es pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 6 aU)) hθ hgen).symm

/-- The candidates of `uDecideRPL` (the tool's `poleRoute` for `n = 3, 4, 6` over a logarithm):
the one node `root n aU` over one logarithm `T`, the radicand with a coefficient that depends on
`x`, the components of `SE.splitN` in lowest terms in `T` (`TW.reduceT`), their poles
(`TW.polesOf`), the residue data `g` among the first three of the tool's list at every pole (a
failed decision takes seconds at each). Untrusted: `runRootTowerG` checks them. -/
def rootPCandsL (e : UE) : List (ℕ × UE × List EE × List (List EE) × List (List (CPoly ℚ))) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n aU] =>
    if !(n = 3 ∨ n = 4 ∨ n = 6) then [] else
    match toEEt aU, toSEr (.root n aU) e, toEEr (.root n aU) e with
    | some ae, some se, some ey =>
      match (EE.add ae ey).nodesOf with
      | [T] =>
        match T with
        | .log _ =>
          match eeToT T ae with
          | some (An, _) =>
            -- (a radicand with constant coefficients in `T = log x`: nothing here; the routes
            -- with `u = log x` as the variable decide it on the curve over `ℚ`)
            if An.all (fun (c : QF) ↦ decide (c.num.length ≤ 1) && decide (c.den = [1])) then []
            else
            let comps := (se.splitN n ae).map fun (c : EE) ↦ (reduceT T c).getD c
            match (comps.zipIdx.mapM fun (ej : EE × ℕ) ↦
                if ej.2 = 0 then some [] else polesOf T false An ej.1) with
            | some pls =>
              if pls.all List.isEmpty then [] else
              let gcands : List (CPoly ℚ) := [[1], [-1], [2]]
              gcands.map fun g ↦ (n, aU, comps, pls, pls.map (fun l ↦ l.map fun _ ↦ g))
            | none => []
          | none => []
        | _ => []
      | _ => []
    | _, _, _ => []
  | _ => []

/-- **The decision on a unified expression with one root of index 3, 4 or 6 over a logarithm,
with poles**: the candidates of `rootPCandsL`, checked by `runRootTowerG`, the front end for a
logarithm first, at the bound `8`. -/
def uDecideRPL (e : UE) : Option Bool :=
  (rootPCandsL e).findSome? fun c ↦
    (runRootTowerG true c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 8 e).orElse fun _ ↦
      runRootTowerG false c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 8 e

/-- **`uDecideRPL` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRPL_spec (e : UE) (ans : Bool) (h : uDecideRPL e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  rcases h1 : runRootTowerG true c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 8 e with _ | b
  · rw [h1] at hc
    exact runRootTowerG_spec false _ _ _ _ _ 8 e ans (by simpa using hc) hC x ρ hx hR hG
  · rw [h1] at hc
    obtain rfl : b = ans := by simpa using hc
    exact runRootTowerG_spec true _ _ _ _ _ 8 e b h1 hC x ρ hx hR hG

end Uni
