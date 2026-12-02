import RischTragerBronstein.Mixed.KXBranchL
import RischTragerBronstein.Mixed.UnifiedSqrtBranchP

/-!
# A square root over an exponential with a branch point above `t = 0`, with poles related among
themselves

`UnifiedSqrtBranchP` with the solver `kxDecideBrDL` (`KXBranchL.lean`) in place of
`kxDecideBrD`: after the certificate reading one pole, the certificate of a combination of the
poles (at least two poles). The functions answer wherever those of `UnifiedSqrtBranchP` do,
with the same answer. `sqrt(exp(3*x)+(x^2-5)*exp(2*x)+6*exp(x))/(x*(exp(x)-2)*(exp(x)-3))`
(`Δ₂ + Δ₃ ~ 0`, residue divisor `Δ₃ − Δ₂`; the half base gives no model with rational poles,
`√2`, `√3`) is *not elementary*.

* `frontSqrtPellBLE`, `frontSqrtPellBL`, `frontSqrtPellBL_sound`, `frontSqrtPellBL_irr`;
* `runSqrtPBL`, `uDecideBrPL`, **`uDecideBrPL_spec`**; `uDecideLauBPL`,
  **`uDecideLauBPL_spec`**; `uDecideBrPAL`, **`uDecideBrPAL_spec`** (the shape of
  `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- Compile pole expressions and use `kxDecideBrDL` below an exponential (a radicand of odd
degree with `A(0) = 0`). -/
def frontSqrtPellBLE (E a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPEWith [c0, [1]]
    (fun K _ m g A B kt l cq ↦ kxDecideBrDL [c0, [1]] K m g A B kt l cq)
    E a e1 cs [] 0 (fun _ ↦ 2)

/-- The tower of `e1 * √a` and the decision `kxDecideBrDL`. -/
def frontSqrtPellBL (a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPellBLE c0 (spE a e1 cs) a e1 cs

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

theorem frontSqrtPellBLE_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (E a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellBLE c0 E a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T E.nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPEWith_sound _ hmon hdeg E a e1 cs _ _ _ b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp hcop θ hθ hgen B kt l cq b hb
  exact T.kxDecideBrDL_correct hmon hdeg m hn hc hk A hsq hp hcop θ hθ hgen B kt l cq b hb

/-- **Every answer of `frontSqrtPellBL` is correct.** -/
theorem frontSqrtPellBL_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellBL c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 cs).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 cs).nodesOf e1 * θ) ↔ b = true :=
  frontSqrtPellBLE_sound c0 hmon hdeg _ a e1 cs b hb T hn θ hθ hgen

/-- **`√a` is not in the tower** when `frontSqrtPellBL` answers. -/
lemma frontSqrtPellBL_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]])
    (a e1 : EE) (cs : List EE) (b : Bool) (hb : frontSqrtPellBL c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  unfold frontSqrtPellBL frontSqrtPellBLE at hb
  exact frontSqrtPEWith_irr hmon hdeg _ _ a e1 cs _ _ _ b hb T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root with a branch point above `t = 0`, with poles, by a certificate reading one
pole or a combination of the poles**: `e = e₁ √a` (`SE.split`, `e₀ = 0` checked) with the poles
`cs` of `e₁`; the decision `frontSqrtPellBL`. -/
def runSqrtPBL (aU : UE) (cs : List EE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 cs) = true then
      frontSqrtPellBL [0, -1] ae (s.split ae).2 cs
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPBL` is correct.** -/
theorem runSqrtPBL_spec (aU : UE) (cs : List EE) (e : UE) (ans : Bool)
    (h : runSqrtPBL aU cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPBL at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtPellBL_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtPellBL_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **The certificates at a branch point above `t = 0`**, on the first candidate of the library
(`sqrtPACands`, untrusted), checked by `runSqrtPBL`. -/
def uDecideBrPL (e : UE) : Option Bool :=
  (sqrtPACands e).head?.bind fun c ↦ runSqrtPBL c.1 c.2.1 e

/-- **`uDecideBrPL` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideBrPL_spec (e : UE) (ans : Bool) (h : uDecideBrPL e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  exact runSqrtPBL_spec c.1 c.2.1 e ans hc hC x ρ hx hR hG

/-- **`uDecideBrPL` after the normalization** of the one square root of the expression, its
radicand a Laurent polynomial in `exp b` with an odd least exponent (`lauDataO`). -/
def uDecideLauBPL (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauDataO b (.cst 0) a e).bind fun p ↦ uDecideBrPL p.2
  | _ => none

/-- **`uDecideLauBPL` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauBPL_spec (b e : UE) (ans : Bool) (h : uDecideLauBPL b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauBPL at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_coreO (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideBrPL_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

/-- **A square root over one exponential `T = exp b` with branch points above `T = 0` and at
infinity, with poles** (`uDecideBrPA` with the certificate of a combination): the radicand
`T N(T)` as it is, or after `lauDataO`. -/
def uDecideBrPAL (b e : UE) : Option Bool :=
  (uDecideBrPL e).orElse fun _ ↦ uDecideLauBPL b e

/-- **`uDecideBrPAL` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideBrPAL_spec (b e : UE) (ans : Bool) (h : uDecideBrPAL b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideBrPAL at h
  rcases h1 : uDecideBrPL e with _ | b'
  · rw [h1] at h
    exact uDecideLauBPL_spec b e ans (by simpa using h) hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl : b' = ans := by simpa using h
    exact uDecideBrPL_spec e b' h1 hC hconst x ρ hx hR hG

end Uni
