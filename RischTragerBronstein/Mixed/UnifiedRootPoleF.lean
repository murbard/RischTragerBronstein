import RischTragerBronstein.Mixed.FrontRootSumXF
import RischTragerBronstein.Mixed.UnifiedRootPole

/-!
# Cube, fourth and sixth roots over an exponential with poles: the faster unified decider

`uDecideRPF`: `uDecideRP` (`UnifiedRootPole.lean`) with `frontRootSumXF` in place of
`frontRootSumXZ`: the components with poles decided by `kyDecideR3F` (the independence
certificates `kyIndep3` for cube roots of quadratics with rational data, `kyDecideC` and the
Mordell–Weil relation branch, in an order chosen by a modular test; the relation candidates
filtered modulo two primes first; the columns by the adjugate), height level `6`. The same
candidates (`rootPCands`), checked the same way (`compsAgree`, `towerOK`).

* `frontRootAutoXF`, **`frontRootAutoXF_sound`**; `runRootTowerXF`, **`runRootTowerXF_spec`**;
* **`uDecideRPF_spec`**: every answer of `uDecideRPF` is correct (the shape of `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField Finset

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The front end for `∫ s`, `s` rational in `θ`, `θⁿ = a`, with the components `es`**:
`es` checked against `s.splitN n a` (`compsAgree`), then `frontRootSumXF`. -/
def frontRootAutoXF (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (kmax : ℕ) (N : ℕ) : Option Bool :=
  if compsAgree Fc (rspE a es pls) n (s.splitN n a) es then
    frontRootSumXF Fc M n zN a es pls gss ps bound rs g0s cands kmax N
  else none

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **What an answer of `frontRootSumXF` certifies about `a`** (the proof of
`frontRootSumX_data`). -/
lemma frontRootSumXF_data (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (es : List EE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ))
    (kmax : ℕ) (N : ℕ) (b : Bool)
    (hb : frontRootSumXF Fc M n zN a es pls gss ps bound rs g0s cands kmax N = some b) :
    ∃ (m : ℕ) (qa : LC (m + 1)), (rspE a es pls).nodesOf.length = m + 1 ∧
      certC Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1) = true ∧
      comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) a = some qa ∧
      degG (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = 0 ∧
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) = true ∧
      0 < degG (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) ∧ 0 < n := by
  classical
  unfold frontRootSumXF at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es pls).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es pls).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls))
      (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.mp hcs
  rcases hqa : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m)
      (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero))))) = true ∨
      degG (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero))))) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, -, hn0, -⟩ := hd2
  exact ⟨m, qa, hlen, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hsq,
    Nat.pos_of_ne_zero hdegpos, Nat.pos_of_ne_zero hn0⟩

/-- **Every answer of `frontRootAutoXF` is correct**: for every realization `T` of the compiled
tower and every `n`-th root `θ` of `a` generating `L` over it, `∫ s` is elementary iff the
answer is `true`. -/
theorem frontRootAutoXF_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (kmax : ℕ) (N : ℕ) (b : Bool)
    (hb : frontRootAutoXF Fc M n zN a s es pls gss ps bound rs g0s cands kmax N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es pls).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rspE a es pls).nodesOf θ s) ↔ b = true := by
  classical
  unfold frontRootAutoXF at hb
  split_ifs at hb with hag
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootSumXF_data M n zN a es pls gss ps bound rs g0s cands kmax N b hb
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
  have hsum : evS T (rspE a es pls).nodesOf θ s = ∑ j ∈ range n,
      evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) * θ ^ j := by
    rw [hsplit]
    unfold valV
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hag' j (Finset.mem_range.mp hj)]
  rw [hsum]
  exact frontRootSumXF_sound hmon hdeg M n zN a es pls gss ps bound rs g0s cands kmax N b hb T hn θ hθ
    hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- The decision `frontRootAutoXF` over `ℚ(ζₙ)`, `n = 3, 4, 6`, with the primes `ps` of the
torsion tests. -/
def rootXFrun (n : ℕ) (ae : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) : Option Bool :=
  if n = 3 then
    frontRootAutoXF (lineC [0, -1]) [1, 1, 1] 3 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 3) 6 N
  else if n = 4 then
    frontRootAutoXF (lineC [0, -1]) [1, 0, 1] 4 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 4) 6 N
  else if n = 6 then
    frontRootAutoXF (lineC [0, -1]) [1, -1, 1] 6 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 6) 6 N
  else none

/-- **A cube, fourth or sixth root over a tower with poles, by the relation branch**: the
components `es` (checked against `SE.splitN`), the poles `pls`, the residue data `gss`, the
candidates `g0s`, the primes `ps`; the decision `frontRootAutoXF` over `ℚ(ζₙ)`. -/
def runRootTowerXF (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) (e : UE) :
    Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root n aU) e).bind fun s ↦
    if towerOK n aU e ae s (rspE ae es pls) then rootXFrun n ae s es pls gss g0s ps N else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runRootTowerXF` is correct** (the shape of `uDecideS_spec`). -/
theorem runRootTowerXF_spec (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) (e : UE)
    (ans : Bool) (h : runRootTowerXF n aU es pls gss g0s ps N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootTowerXF at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n aU e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  unfold rootXFrun at h
  split_ifs at h with h3 h4 h6
  · have hrun := h
    subst h3
    exact (frontRootAutoXF_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 1, 1] 3 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ 6 N ans hrun T hTn (ρ (.root 3 aU)) hθ hgen).symm
  · have hrun := h
    subst h4
    exact (frontRootAutoXF_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 0, 1] 4 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ 6 N ans hrun T hTn (ρ (.root 4 aU)) hθ hgen).symm
  · have hrun := h
    subst h6
    exact (frontRootAutoXF_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, -1, 1] 6 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ 6 N ans hrun T hTn (ρ (.root 6 aU)) hθ hgen).symm

/-- **The decision `frontRootAutoXF` on a unified expression**, the components, poles, residue
data and primes proposed by the library (`rootPCands`) and checked by `runRootTowerXF`. -/
def uDecideRPF (e : UE) : Option Bool :=
  (rootPCands e).findSome? fun c ↦ runRootTowerXF c.n c.aU c.es c.pls c.gss c.g0s c.ps 8 e

/-- **`uDecideRPF` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRPF_spec (e : UE) (ans : Bool) (h : uDecideRPF e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact runRootTowerXF_spec _ _ _ _ _ _ _ 8 e ans hc hC x ρ hx hR hG

end Uni
