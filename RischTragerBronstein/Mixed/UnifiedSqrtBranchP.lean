import RischTragerBronstein.Mixed.KXBranch
import RischTragerBronstein.Mixed.UnifiedSqrtBranch
import RischTragerBronstein.Mixed.UnifiedSqrtEvenK
import RischTragerBronstein.Mixed.UnifiedSqrtPolePellD

/-!
# A square root over an exponential with a branch point above `t = 0`, with poles

`e = e₁ √a`, `a = A(t)` squarefree of odd degree in `t = exp(…)` with `A(0) = 0`, `e₁` with
simple poles at constants `t = c_q ≠ 0`. `kxDecideBrD` (`KXBranch.lean`): *not elementary* when
a squared residue is not constant, or when they are constant and the Manin certificate for the
poles alone passes.

* `frontSqrtPellB`, `frontSqrtPellB_sound` (the front end `frontSqrtPEWith`, which has no
  condition on `A(0)`);
* `runSqrtPB`, `uDecideBrP` (the first candidate of `sqrtPACands`), **`uDecideBrP_spec`**;
* `uDecideLauBP` (after `lauDataO`, an odd least exponent), `uDecideBrPA` (both),
  **`uDecideBrPA_spec`**;
* the relation cases: `relDB` (the deciders of a remainder, with the pole-free deciders
  `uDecideKP`, `uDecideKEK`, `uDecideKB` first), `uDecideRelG` (`uDecideRelK` for any decider of
  the remainder, `uDecideRelG_ok`), `uDecideRelB`, **`uDecideRelB_spec`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- Compile pole expressions and use `kxDecideBrD` below an exponential (a radicand of odd
degree with `A(0) = 0`). -/
def frontSqrtPellBE (E a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPEWith [c0, [1]]
    (fun K _ m g A B kt l cq ↦ kxDecideBrD [c0, [1]] K m g A B kt l cq)
    E a e1 cs [] 0 (fun _ ↦ 2)

/-- Automatically build the tower and look for a Manin certificate for `e1 * √a`. -/
def frontSqrtPellB (a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPellBE c0 (spE a e1 cs) a e1 cs

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- Every answer has the requested expression semantics. -/
theorem frontSqrtPellBE_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (E a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellBE c0 E a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T E.nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPEWith_sound _ hmon hdeg E a e1 cs _ _ _ b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp hcop θ hθ hgen B kt l cq b hb
  exact T.kxDecideBrD_correct hmon hdeg m hn hc hk A hsq hp hcop θ hθ hgen B kt l cq b hb

/-- The tower-building front end is sound. -/
theorem frontSqrtPellB_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellB c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 cs).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 cs).nodesOf e1 * θ) ↔ b = true :=
  frontSqrtPellBE_sound c0 hmon hdeg _ a e1 cs b hb T hn θ hθ hgen

/-- **`√a` is not in the tower** when `frontSqrtPellB` answers. -/
lemma frontSqrtPellB_irr (hmon : (toB [c0, [1]]).Monic) (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]])
    (a e1 : EE) (cs : List EE) (b : Bool) (hb : frontSqrtPellB c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  unfold frontSqrtPellB frontSqrtPellBE at hb
  exact frontSqrtPEWith_irr hmon hdeg _ _ a e1 cs _ _ _ b hb T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root with a branch point above `t = 0`, with poles, by the Manin certificate
for the poles**:
`e` has the one
node `√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0` checked) with
the poles `cs` of `e₁`; the decision `frontSqrtPellB`. -/
def runSqrtPB (aU : UE) (cs : List EE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 cs) = true then
      frontSqrtPellB [0, -1] ae (s.split ae).2 cs
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPB` is correct**: in every differential field `E` with
`x′ = 1`, in which `ρ` realizes the nodes of `e` and which is generated over its constants by
`x` and the node values, `⟦e⟧` has an elementary integral iff the answer is `true`. -/
theorem runSqrtPB_spec (aU : UE) (cs : List EE) (e : UE) (ans : Bool)
    (h : runSqrtPB aU cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPB at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtPellB_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtPellB_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **The Manin certificate for the poles at a branch point above `t = 0`**, on the first
candidate of the library (`sqrtPACands`, untrusted), checked by `runSqrtPB`. -/
def uDecideBrP (e : UE) : Option Bool :=
  (sqrtPACands e).head?.bind fun c ↦ runSqrtPB c.1 c.2.1 e

/-- **`uDecideBrP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideBrP_spec (e : UE) (ans : Bool) (h : uDecideBrP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  exact runSqrtPB_spec c.1 c.2.1 e ans hc hC x ρ hx hR hG

/-- **`uDecideBrP` after the normalization** of the one square root of the expression, its
radicand a Laurent polynomial in `exp b` with an odd least exponent (`lauDataO`). -/
def uDecideLauBP (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauDataO b (.cst 0) a e).bind fun p ↦ uDecideBrP p.2
  | _ => none

/-- **`uDecideLauBP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauBP_spec (b e : UE) (ans : Bool) (h : uDecideLauBP b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauBP at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_coreO (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideBrP_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

/-- **A square root over one exponential `T = exp b` with branch points above `T = 0` and at
infinity, with poles**: the radicand `T N(T)` as it is, or after `lauDataO`. -/
def uDecideBrPA (b e : UE) : Option Bool :=
  (uDecideBrP e).orElse fun _ ↦ uDecideLauBP b e

/-- **`uDecideBrPA` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideBrPA_spec (b e : UE) (ans : Bool) (h : uDecideBrPA b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideBrPA at h
  rcases h1 : uDecideBrP e with _ | b'
  · rw [h1] at h
    exact uDecideLauBP_spec b e ans (by simpa using h) hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl : b' = ans := by simpa using h
    exact uDecideBrP_spec e b' h1 hC hconst x ρ hx hR hG

/-! ### The relation cases with the pole-free deciders on the remainders -/

open REL

theorem uDecideKP_okB : UOK uDecideKP :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKP_spec e ans h hC hc x ρ hx hR hG

/-- The deciders of a remainder: without poles `uDecideKP` (odd degree, `A(0) ≠ 0`),
`uDecideKEK` (even degree), `uDecideKB` (a branch point above `t = 0`), then `relDE`. -/
def relDB (e : UE) : Option Bool :=
  (((uDecideKP e).orElse fun _ ↦ uDecideKEK e).orElse fun _ ↦ uDecideKB e).orElse fun _ ↦
    relDE e

theorem relDB_ok : UOK relDB :=
  ((uDecideKP_okB.orElse uDecideKEK_ok).orElse uDecideKB_ok).orElse relDE_ok

/-- **The relation case `U = (√a − h)/(√a + h)`** (`RelP.relProp`, as `uDecideRelK`) with any
decider of the remainder. -/
def uDecideRelG (D : UE → Option Bool) (e : UE) : Option Bool :=
  (RelP.relProp e).bind fun p ↦ (relE p.1 e).orElse fun _ ↦ relRun D p.1 p.2 e

/-- **`uDecideRelG` is correct** for every correct decider of the remainder. -/
theorem uDecideRelG_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideRelG D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold uDecideRelG at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases orElse_some_T h with h | h
  · exact relE_spec p.1 e ans h x ρ hx hR
  · exact relRun_ok _ hD p.1 p.2 e ans h K' F' hC hc x ρ hx hR hG

/-- **The relation cases with `relDB` on the remainders**: `U = (√a − h)/(√a + h)`, then
`U = p + q √a` (twice). -/
def uDecideRelB (e : UE) : Option Bool :=
  (uDecideRelG relDB e).orElse fun _ ↦
    uDecideRelE (fun e' ↦ (relDB e').orElse fun _ ↦ uDecideRelE relDB e') e

theorem uDecideRelB_ok : UOK uDecideRelB :=
  (uDecideRelG_ok _ relDB_ok).orElse
    (uDecideRelE_ok _ (relDB_ok.orElse (uDecideRelE_ok relDB relDB_ok)))

/-- **`uDecideRelB` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelB_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelB e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelB_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
