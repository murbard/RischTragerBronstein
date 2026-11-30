import RischTragerBronstein.Mixed.FrontRootSumXZ
import RischTragerBronstein.Mixed.FrontRootAutoX
import RischTragerBronstein.Mixed.UnifiedSqrtPole

/-!
# Cube, fourth and sixth roots over an exponential with poles: the relation branch as a unified
decider

`frontRootSumXZ` (`FrontRootSumXZ.lean`: `frontRootSumXR`, the components with poles below an
exponential decided by `kyDecideR` with the Mordell–Weil relation branch, the zero components
answered at once) decides `∫ ∑ⱼ eⱼ θʲ`, `θⁿ = a`; `rtb` runs `frontRootSumXR` on such integrands
(`rootSumR` in the route `poleRoute` of `integratePE`), with the components put in lowest terms
in `T` (`reduceT`): on the components of `SE.splitN`, which keep the common factors of their
numerators and denominators, the pole data do not match and the decision gives no answer
(`(eˣ + 1)(5eˣ − 1)∛(5e²ˣ + 2eˣ + 1)/(2(eˣ − 1)(5e²ˣ + 2eˣ + 1))`). Here:

* `compsAgree E n es₀ es`: for every `j < n`, `es₀ⱼ − esⱼ` compiles in the tower of `E` to a code
  with numerator zero; `compsAgree_spec`: then `es₀ⱼ` and `esⱼ` have the same value in every
  realization of the tower. So the components may be rewritten by untrusted code (`reduceT`)
  and checked.
* `frontRootAutoXZ M n zN a s es`: `compsAgree` between `s.splitN n a` and `es`, then
  `frontRootSumXZ` on `es`; `frontRootAutoXZ_sound`: every answer is the decision for `∫ s`
  (`SE.splitN_spec`, `theta_indep`, `frontRootSumXZ_sound`).
* `runRootTowerXZ n aU es pls gss g0s N e`: the unified expression `e` with one node `root n aU`
  over exponentials and logarithms (`towerOK`, the tower of `rspE a es pls`), `n = 3, 4, 6`
  over `ℚ(ζₙ)`; `runRootTowerXZ_spec` in the shape of `uDecideS_spec` (`tower_core`).
* `uDecideRP e`: the components in lowest terms (`TW.reduceT`), their poles (`TW.polesOf`), the
  residue data and the candidates `γ₀` of the tool's `poleRoute`, proposed by the library
  (`rootPCands`) and checked by `runRootTowerXZ`; correct by `uDecideRP_spec`.
-/

open Polynomial Differential IntermediateField Finset

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The components `es` agree with `es₀`** in the tower of `E`: `es₀ⱼ − esⱼ` compiles to a code
with numerator zero, for every `j < n`. -/
def compsAgree (E : EE) (n : ℕ) (es0 es : List EE) : Bool :=
  match E.nodesOf.length with
  | 0 => false
  | m + 1 => (List.range n).all fun j ↦
      match comp Fc E.nodesOf (ksOf Fc E) (m + 1)
          (EE.add (es0.getD j (EE.cst 0)) (EE.neg (es.getD j (EE.cst 0)))) with
      | some q => GPoly.isZero (MO Fc (ksOf Fc E) m) q.1
      | none => false

/-- **The front end for `∫ s`, `s` rational in `θ`, `θⁿ = a`, with the components `es`**:
`es` checked against `s.splitN n a` (`compsAgree`), then `frontRootSumXZ`. -/
def frontRootAutoXZ (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (N : ℕ) : Option Bool :=
  if compsAgree Fc (rspE a es pls) n (s.splitN n a) es then
    frontRootSumXZ Fc M n zN a es pls gss ps bound rs g0s cands N
  else none

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`compsAgree` is correct**: the agreeing components have the same values. -/
lemma compsAgree_spec (E : EE) (n : ℕ) (es0 es : List EE)
    (h : compsAgree Fc E n es0 es = true) (T : MTower Fc (ksOf Fc E) Cc L) (m : ℕ)
    (hlen : E.nodesOf.length = m + 1) (hTr : T.Tr (m + 1)) :
    ∀ j < n, evE Fc T E.nodesOf (es0.getD j (EE.cst 0)) =
      evE Fc T E.nodesOf (es.getD j (EE.cst 0)) := by
  intro j hj
  unfold compsAgree at h
  rw [hlen] at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have hj' := h j (List.mem_range.mpr hj)
  rcases hq : comp Fc E.nodesOf (ksOf Fc E) (m + 1)
      (EE.add (es0.getD j (EE.cst 0)) (EE.neg (es.getD j (EE.cst 0)))) with _ | q
  · rw [hq] at hj'; cases hj'
  rw [hq] at hj'
  have hTm : T.Tr m := hTr.of_succ
  have hv := comp_spec Fc T E.nodesOf (m + 1) hTr _ q hq
  have hp0 : GPoly.toPoly (T.MP m hTm) q.1 = 0 := (GPoly.isZero_iff (T.MP m hTm) _).mp hj'
  have h0 : T.evP m q.1 = 0 := by
    rw [← T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q.1, hp0, map_zero]
  obtain ⟨B, Dn⟩ := q
  have hz : T.ev (m + 1) ((B, Dn) : LC (m + 1)) = 0 := by
    rw [show T.ev (m + 1) ((B, Dn) : LC (m + 1)) = T.evP m B / T.evP m Dn from rfl]
    rw [show T.evP m B = 0 from h0, zero_div]
  rw [hz] at hv
  simp only [evE] at hv
  linear_combination -hv

/-- **What an answer of `frontRootSumXZ` certifies about `a`** (the proof of
`frontRootSumX_data`). -/
lemma frontRootSumXZ_data (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (es : List EE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ))
    (N : ℕ) (b : Bool)
    (hb : frontRootSumXZ Fc M n zN a es pls gss ps bound rs g0s cands N = some b) :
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
  unfold frontRootSumXZ at hb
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

/-- **Every answer of `frontRootAutoXZ` is correct**: for every realization `T` of the compiled
tower and every `n`-th root `θ` of `a` generating `L` over it, `∫ s` is elementary iff the
answer is `true`. -/
theorem frontRootAutoXZ_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (N : ℕ) (b : Bool)
    (hb : frontRootAutoXZ Fc M n zN a s es pls gss ps bound rs g0s cands N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es pls).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rspE a es pls).nodesOf θ s) ↔ b = true := by
  classical
  unfold frontRootAutoXZ at hb
  split_ifs at hb with hag
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootSumXZ_data M n zN a es pls gss ps bound rs g0s cands N b hb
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
  exact frontRootSumXZ_sound hmon hdeg M n zN a es pls gss ps bound rs g0s cands N b hb T hn θ hθ
    hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- The relation candidates `(N, a)` of the tool's `rootSumR` (`relCandsCLI`): `N ∈ {1, 2}`,
orders `a` over `t = 0` with entries `≤ 2` (`n = 3`) or `≤ 1` (`n = 4, 6`), one of them `0`. -/
def relCandsL (n : ℕ) : List (ℕ × List ℕ) :=
  let vs := (natVecs (if n = 3 then 2 else 1) n).filter fun a ↦ a.contains 0
  (vs.map fun a ↦ (1, a)) ++ (vs.map fun a ↦ (2, a))

/-- The decision `frontRootAutoXZ` over `ℚ(ζₙ)`, `n = 3, 4, 6`, with the primes `ps` of the
torsion tests. -/
def rootXZrun (n : ℕ) (ae : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) : Option Bool :=
  if n = 3 then
    frontRootAutoXZ (lineC [0, -1]) [1, 1, 1] 3 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 3) N
  else if n = 4 then
    frontRootAutoXZ (lineC [0, -1]) [1, 0, 1] 4 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 4) N
  else if n = 6 then
    frontRootAutoXZ (lineC [0, -1]) [1, -1, 1] 6 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 6) N
  else none

/-- **A cube, fourth or sixth root over a tower with poles, by the relation branch**: the
components `es` (checked against `SE.splitN`), the poles `pls`, the residue data `gss`, the
candidates `g0s`, the primes `ps`; the decision `frontRootAutoXZ` over `ℚ(ζₙ)`. -/
def runRootTowerXZ (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) (e : UE) :
    Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root n aU) e).bind fun s ↦
    if towerOK n aU e ae s (rspE ae es pls) then rootXZrun n ae s es pls gss g0s ps N else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runRootTowerXZ` is correct** (the shape of `uDecideS_spec`). -/
theorem runRootTowerXZ_spec (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) (e : UE)
    (ans : Bool) (h : runRootTowerXZ n aU es pls gss g0s ps N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootTowerXZ at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n aU e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  unfold rootXZrun at h
  split_ifs at h with h3 h4 h6
  · have hrun := h
    subst h3
    exact (frontRootAutoXZ_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 1, 1] 3 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ N ans hrun T hTn (ρ (.root 3 aU)) hθ hgen).symm
  · have hrun := h
    subst h4
    exact (frontRootAutoXZ_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 0, 1] 4 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ N ans hrun T hTn (ρ (.root 4 aU)) hθ hgen).symm
  · have hrun := h
    subst h6
    exact (frontRootAutoXZ_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, -1, 1] 6 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ N ans hrun T hTn (ρ (.root 6 aU)) hθ hgen).symm

/-- A candidate of `uDecideRP`: the index, the radicand, the components, their poles, the
residue data, the candidates `γ₀`, the primes of the torsion tests. -/
structure RPCand where
  n : ℕ
  aU : UE
  es : List EE
  pls : List (List EE)
  gss : List (List (CPoly ℚ))
  g0s : List (CPoly ℚ)
  ps : List ℕ

/-- The orders of the primes of the torsion tests (`p ≡ 1 mod n`) tried by `uDecideRP`: the
order selects the first two good primes of `torsOracleC`, whose torsion orders bound the
principal-divisor test `prinTestK`. The tool's order last, after two orders under which the
decision of `(eˣ + 1)(5eˣ − 1)∛(5e²ˣ + 2eˣ + 1)/(2(eˣ − 1)(5e²ˣ + 2eˣ + 1))` (and of its
non-elementary companion with `+ ∛(5e²ˣ + 2eˣ + 1)`) takes about 35 s and 60 s on the Mac mini
instead of 4 min (with the primes `7, 31` or `7, 43` it gives no answer). -/
def rpPrimes (n : ℕ) : List (List ℕ) :=
  if n = 4 then [[5, 13, 17, 29, 37, 41]]
  else [[7, 37, 13, 19, 31, 43], [7, 19, 13, 31, 37, 43], [7, 13, 19, 31, 37, 43]]

/-- The candidates of `uDecideRP` (the tool's `poleRoute` for `n = 3, 4, 6` over an
exponential): the one node `root n aU` over one exponential `T`, the components of
`SE.splitN` in lowest terms in `T` (`TW.reduceT`), their poles (`TW.polesOf`), the residue data
`g` of the list `gcands` at every pole, the candidates `γ₀ ∈ gcands`, the orders `rpPrimes n` of
the primes. Untrusted: `runRootTowerXZ` checks them. -/
def rootPCands (e : UE) : List RPCand :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n aU] =>
    if !(n = 3 ∨ n = 4 ∨ n = 6) then [] else
    match toEEt aU, toSEr (.root n aU) e, toEEr (.root n aU) e with
    | some ae, some se, some ey =>
      match (EE.add ae ey).nodesOf with
      | [T] =>
        match T with
        | .exp _ =>
          match eeToT T ae with
          | some (An, _) =>
            let comps := (se.splitN n ae).map fun (c : EE) ↦ (reduceT T c).getD c
            match (comps.zipIdx.mapM fun (ej : EE × ℕ) ↦
                if ej.2 = 0 then some [] else polesOf T true An ej.1) with
            | some pls =>
              if pls.all List.isEmpty then [] else
              let gcands : List (CPoly ℚ) := [[1], [-1], [2], [1 / 2], [3], [1 / 3], [0, 1],
                [0, -1], [4], [1 / 4]]
              gcands.flatMap fun g ↦ (rpPrimes n).map fun ps ↦
                ⟨n, aU, comps, pls, pls.map (fun l ↦ l.map fun _ ↦ g), gcands, ps⟩
            | none => []
          | none => []
        | _ => []
      | _ => []
    | _, _, _ => []
  | _ => []

/-- **The decision `frontRootAutoXZ` on a unified expression**, the components, poles, residue
data and primes proposed by the library (`rootPCands`) and checked by `runRootTowerXZ`. -/
def uDecideRP (e : UE) : Option Bool :=
  (rootPCands e).findSome? fun c ↦ runRootTowerXZ c.n c.aU c.es c.pls c.gss c.g0s c.ps 8 e

/-- **`uDecideRP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRP_spec (e : UE) (ans : Bool) (h : uDecideRP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact runRootTowerXZ_spec _ _ _ _ _ _ _ 8 e ans hc hC x ρ hx hR hG

end Uni
