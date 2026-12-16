import RischTragerBronstein.Mixed.CurveRdeFast
import RischTragerBronstein.Mixed.FrontFastW
import RischTragerBronstein.Mixed.UnifiedTrigSub

/-!
# Fast Intra-Level Reduced RDE, Limited Integration, and Bézout / Hermite Steps

`FrontFastW` (`elMWFR`) normalizes each level's top integrand once with `redFast` and pre-reduces
the tower kinds with `redKinds`, but inside each level `m`:
1. `stepMW` runs `GPoly.expSplit`, `GPoly.hermite`, `GPoly.divMod`, `GPoly.residueCheck`, and a
   second duplicate `GPoly.residuePoly` (`solveBezout`) over the unreducing ring `MO Fc ks m`;
2. `prdePrimC` calls `redL Fc ks m` (nested Euclidean `gcd` over unreduced fractions) at every
   degree step of `rdeLoop`;
3. `peOutC` passes unreduced `residE` polynomial coefficients directly into `mrel`, causing nested
   `cross` / `scaledWs` denominator products to explode;
4. `MO Fc ks 0` (`curveOps Fc`) leaves `ℚ(x)` rational coefficients unreduced, and `curveRdeG` /
   `curveRdeL` scale `Eb + 1` basis columns by the full product `prodQs` rather than the `lcm` of
   their `x`-denominators.

This module builds `sem`-congruence-verified fast intra-level variants throughout:
* `redFastL0`: fast checked code reduction at every tower level including level `0`
  (`redL Fc ks 0 (cvRed Fc q)` at `m = 0`, `redFast Fc ks m q` at `m + 1`), preserving semantics
  (`ev_redFastL0`, `sem_redFastL0`);
* `curveRdeFastG`, `curveRdeFastL`, `prde0FastC`, `paramLim0FastC`: `lcm`-cleared base RDE and
  parametric limited integration on `Fc`, reducing column degrees from `(Eb + 1) · deg Q` to
  `deg(lcm Q)` while preserving `RdeSpecK` and `LimSpec`;
* `peOutFastC`, `prdePrimFastC`, `prdeExpFastC`, `expLimStepFastC`, `primLimStepFastC`,
  `prdeFastC`, `paramLimFastC`: reduced-code intra-level RDE and limited integration replacing
  `redL` with `redFastL0`, normalizing `rdeLoop` via `(MO Fc ks m).normalizeBy (redFastL0 Fc ks m)`,
  and normalizing intermediate `FRep`, weights, residuals, and outputs (`mspecsFast`);
* `expSplitFast`, `hermiteFast`, `divModFast`, `residuePolyFast`, `residueCheckWith`, `stepMWFast`,
  `elMWFast`, `frontIntegrateFast`: fast checked intra-level Hermite and Bézout / residue steps
  sharing a single `residuePolyFast` computation (`elMWFast_valid`, `elMWFast_elementary`,
  `elMWFast_none`, `frontIntegrateFast_valid`, `frontIntegrateFast_elementary`,
  `frontIntegrateFast_none`);
* `Uni.uDecideMTRdeFast` and `Uni.uDecideMTRdeFast_ok : Uni.UOK Uni.uDecideMTRdeFast`: certified
  unified-expression fast decider for deep mixed `exp`/`log` towers.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower.NestM

variable {α : Type} {K Cs : Type*} [Field K] [Differential K] [CharZero K] [Field Cs] [CharZero Cs]
variable (ι : Cs →+* K) {O : COps α} (M : CField α K O)

/-- Post-normalizing the code outputs of an `RdeSpecK` solver preserves `RdeSpecK`. -/
lemma RdeSpecK.map_output {f : K} {lk : List α → List (List ℚ × α)} (h : RdeSpecK ι M f lk)
    (g : α → α) (hg : ∀ a, M.sem (g a) = M.sem a) :
    RdeSpecK ι M f (fun ws ↦ (lk ws).map fun r ↦ (r.1, g r.2)) where
  sound ws r hr := by
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    rw [hg]; exact h.sound ws r0 hr0
  complete ws c hc z hz := by
    obtain ⟨γ, hγ1, hγ2⟩ := h.complete ws c hc z hz
    refine ⟨γ, fun i ↦ ?_, ?_⟩
    · rw [hγ1 i, List.length_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem ((lk ws).map _) _ (by simpa using hk'),
        List.getD_eq_getElem (lk ws) _ hk', List.getElem_map]
    · rw [hγ2, List.length_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem ((lk ws).map _) _ (by simpa using hk'),
        List.getD_eq_getElem (lk ws) _ hk', List.getElem_map, hg]

end Tower.NestM

namespace Tower.NestP

open Tower.NestM

variable {α : Type} {K Cs : Type*} [Field K] [Differential K] [CharZero K] [Field Cs] [CharZero Cs]
variable (ι : Cs →+* K) {O : COps α} (M : CField α K O)

/-- Feeding value-preserving rewrites of inputs into a `LimSpec` solver preserves `LimSpec`. -/
lemma LimSpec.map_input {lim : List α → List (List ℚ × α)} (h : LimSpec ι M lim)
    (g : α → α) (hg : ∀ a, M.sem (g a) = M.sem a) :
    LimSpec ι M (fun ws ↦ lim (ws.map g)) where
  sound ws r hr := by
    rw [h.sound _ r hr, sQ_map M g hg]
  complete ws c hc z hz := by
    exact h.complete (ws.map g) c (fun i hi ↦ hc i (by simpa using hi)) z
      (by rw [sC_map ι M g hg]; exact hz)

/-- Post-normalizing the code outputs of a `LimSpec` solver preserves `LimSpec`. -/
lemma LimSpec.map_output {lim : List α → List (List ℚ × α)} (h : LimSpec ι M lim)
    (g : α → α) (hg : ∀ a, M.sem (g a) = M.sem a) :
    LimSpec ι M (fun ws ↦ (lim ws).map fun r ↦ (r.1, g r.2)) where
  sound ws r hr := by
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    rw [hg]; exact h.sound ws r0 hr0
  complete ws c hc z hz := by
    obtain ⟨γ, hγ1, hγ2⟩ := h.complete ws c hc z hz
    refine ⟨γ, fun i ↦ ?_, ?_⟩
    · rw [hγ1 i, List.length_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem ((lim ws).map _) _ (by simpa using hk'),
        List.getD_eq_getElem (lim ws) _ hk', List.getElem_map]
    · have hsum : ∑ k ∈ Finset.range (List.map (fun r ↦ (r.1, g r.2)) (lim ws)).length,
          ι (γ.getD k 0) * M.sem ((List.map (fun r ↦ (r.1, g r.2)) (lim ws)).getD k ([], O.zero)).2 =
        ∑ k ∈ Finset.range (lim ws).length,
          ι (γ.getD k 0) * M.sem ((lim ws).getD k ([], O.zero)).2 := by
        rw [List.length_map]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [List.getD_eq_getElem ((lim ws).map _) _ (by simpa using hk'),
          List.getD_eq_getElem (lim ws) _ hk', List.getElem_map, hg]
      rwa [hsum]

end Tower.NestP

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

section FastCodes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- **Full-tower checked fast reduction**: at level `0`, reduces modulo the curve `Fc` and reduces
every `ℚ(x)` fraction to lowest terms; at level `m + 1`, runs `redFast`. -/
def redFastL0 : (m : ℕ) → LC m → LC m
  | 0, q => redL Fc ks 0 (cvRed Fc q)
  | m + 1, q => redFast Fc ks m q

/-- Coefficientwise fast reduction of a polynomial over `LC m`. -/
def redPolyFast (m : ℕ) (p : GPoly (LC m)) : GPoly (LC m) :=
  p.map (redFastL0 Fc ks m)

/-- Normalize an `FRep (LC m)` by `redFastL0`. -/
def redFRepFast (m : ℕ) (fr : FRep (LC m)) : FRep (LC m) :=
  ⟨redFastL0 Fc ks m fr.h, fr.logs.map fun cw ↦ (redFastL0 Fc ks m cw.1, redFastL0 Fc ks m cw.2)⟩

/-- Verified normalized operations at level `m`: every operation post-normalized by `redFastL0`. -/
def O_red (m : ℕ) : COps (LC m) :=
  (MO Fc ks m).normalizeBy (redFastL0 Fc ks m)

/-- Fast untrusted candidate operations at level `m` (used inside checked Hermite / Bézout steps
to avoid intermediate `redFastOK` cross-multiplication overhead). -/
def O_cand : (m : ℕ) → COps (LC m)
  | 0 => (MO Fc ks 0).normalizeBy (redFastL0 Fc ks 0)
  | m + 1 => (MO Fc ks (m + 1)).normalizeBy (redFastCand Fc ks m)

/-- Fast level-`0` parametric RDE on the curve: reduces inputs/outputs by `redFastL0` and solves
with `lcm`-scaled `curveRdeFastL`. -/
def prde0FastC (fr : FRep (LC 0)) (W : List (LC 0)) : List (List ℚ × LC 0) :=
  let fr' := redFRepFast Fc ks 0 fr
  let W' := W.map (redFastL0 Fc ks 0)
  (curveRdeFastL Fc fr'.h (logsQ Fc ks fr'.logs) W').map fun r ↦ (r.1, redFastL0 Fc ks 0 r.2)

/-- Fast level-`0` parametric limited integration on the curve. -/
def paramLim0FastC (W : List (LC 0)) : List (List ℚ × LC 0) :=
  let W' := W.map (redFastL0 Fc ks 0)
  (curveRdeFast Fc (curveOps Fc).zero W').map fun r ↦ (r.1, redFastL0 Fc ks 0 r.2)

/-- Final constant system of an RDE level with `residE` coefficients reduced by `redFastL0` before
entering `mrel` and outputs reduced by `redFastL0`. -/
def peOutFastC (m : ℕ) (w A B : GPoly (LC m)) (Cs : List (GPoly (LC m))) (n : ℕ)
    (Q : GPoly (LC m)) (Bs : List (List ℚ × GPoly (LC m))) : List (List ℚ × LC (m + 1)) :=
  let O := MO Fc ks m
  let U := mrel Fc ks (m + 1) (Bs.map fun b ↦
    ((redPolyFast Fc ks m (residE O (mcst Fc ks m) w A B Cs b), [O.one]) : GFrac (LC m)))
  U.map fun u ↦
    let β := (List.range Bs.length).map (u.getD · 0)
    (vcomb n β (Bs.map Prod.fst),
      redFastL0 Fc ks (m + 1) ((lcombGP O (mcst Fc ks m) β (Bs.map Prod.snd), Q) : GFrac (LC m)))

/-- **Fast parametric Risch equation over a logarithmic level** `t′ = η = v′ / v`: replaces
`redL Fc ks m` with `redFastL0 Fc ks m`, runs `rdeLoop` over `O_red`, and normalizes inputs,
residuals, and outputs. -/
def prdePrimCoreFastC (m : ℕ) (η v : LC m)
    (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (lim : List (LC m) → List (List ℚ × LC m))
    (fr : FRep (LC (m + 1))) (W : List (LC (m + 1))) : List (List ℚ × LC (m + 1)) :=
  let O := MO Fc ks m
  let Or := O_red Fc ks m
  let wk : GPoly (LC m) := wKC O (ks m)
  let O' := O.monomial wk
  let cst := mcst Fc ks m
  let fc := fCode O' fr
  let hc := cleanG O fr.h
  let Wc := W.map (cleanG O)
  let n := Wc.length
  let e := lcmList O (Wc.map Prod.snd)
  let D := peDX O wk e (logPoly O false fr.logs) (logBoundC Fc ks m fr.logs)
  let Q := D
  let F := peFX O O' fc Q
  let Rs := peRsX O O' Wc Q
  let A := redPolyFast Fc ks m (peA O F Rs)
  let B := redPolyFast Fc ks m (peB O F Rs)
  let Cs := (peCs O F Rs).map (redPolyFast Fc ks m)
  let R := (Cs.map (degG O)).foldr max 0
  let dA := degG O A
  let bZ := GPoly.isZero O B
  let dB := degG O B
  let lcA := leadG O A
  let lcB := leadG O B
  let Finf := redFastL0 Fc ks m (O.mul lcB (O.inv lcA))
  let qH := (GPoly.divMod Or hc.1 hc.2).1
  let lowF : FRep (LC m) :=
    ⟨qH.getD 0 O.zero, (qH.getD 1 O.zero, v) :: fr.logs.map fun cw ↦ (lcC O cw.1, lcC O cw.2)⟩
  let lim' := fun ws ↦ lim (ws.map (redFastL0 Fc ks m))
  let Nb : Option ℕ := primNbXP O lim' η A B R
  let alg := !bZ && decide (dA < dB)
  let balanced := !bZ && decide (dA = dB)
  let δ := if alg then dB else dA
  let lower' : ℕ → List (LC m) → List (List ℚ × LC m) := fun _ ws ↦
    if balanced then lower (redFRepFast Fc ks m lowF) (ws.map (redFastL0 Fc ks m))
    else lim' ws ++ [([], O.one)]
  let init := (List.range n).map fun i ↦ (unitV n i, ([] : GPoly (LC m)))
  let Bs := match Nb with
    | none => init
    | some N => rdeLoop Or cst (redPolyFast Fc ks m wk) A B Cs n δ alg lcA lcB lower' (N + 1) init
  if balanced && !O.isZero (O.add (fCode O lowF) (O.neg Finf)) then []
  else peOutFastC Fc ks m wk A B Cs n Q Bs

def prdePrimFastC (m : ℕ) (η v : LC m)
    (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (lim : List (LC m) → List (List ℚ × LC m))
    (fr : FRep (LC (m + 1))) (W : List (LC (m + 1))) : List (List ℚ × LC (m + 1)) :=
  prdePrimCoreFastC Fc ks m η v lower lim (redFRepFast Fc ks (m + 1) fr)
    (W.map (redFastL0 Fc ks (m + 1)))

/-- **Fast parametric Risch equation over an exponential level** `t = exp a`, normalizing inputs
and outputs by `redFastL0`. -/
def prdeExpFastC (m : ℕ) (a : LC m)
    (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (fr : FRep (LC (m + 1))) (W : List (LC (m + 1))) : List (List ℚ × LC (m + 1)) :=
  (prdeExpC Fc ks m a (fun fr' ws ↦ lower (redFRepFast Fc ks m fr') (ws.map (redFastL0 Fc ks m)))
    (redFRepFast Fc ks (m + 1) fr) (W.map (redFastL0 Fc ks (m + 1)))).map
    fun r ↦ (r.1, redFastL0 Fc ks (m + 1) r.2)

/-- **Fast exponential limited-integration step**, normalizing inputs, stage calls, and outputs. -/
def expLimStepFastC (m : ℕ) (a : LC m)
    (lim : List (LC m) → List (List ℚ × LC m))
    (rde : LC m → List (LC m) → List (List ℚ × LC m))
    (W : List (LC (m + 1))) : List (List ℚ × LC (m + 1)) :=
  (expLimStepC Fc ks m a (fun ws ↦ lim (ws.map (redFastL0 Fc ks m)))
    (fun h ws ↦ rde (redFastL0 Fc ks m h) (ws.map (redFastL0 Fc ks m)))
    (W.map (redFastL0 Fc ks (m + 1)))).map fun r ↦ (r.1, redFastL0 Fc ks (m + 1) r.2)

/-- **Fast logarithmic limited-integration step**, normalizing inputs, stage calls, and outputs. -/
def primLimStepFastC (m : ℕ) (η : LC m)
    (lim : List (LC m) → List (List ℚ × LC m))
    (W : List (LC (m + 1))) : List (List ℚ × LC (m + 1)) :=
  (primLimStepC Fc ks m η (fun ws ↦ lim (ws.map (redFastL0 Fc ks m)))
    (W.map (redFastL0 Fc ks (m + 1)))).map fun r ↦ (r.1, redFastL0 Fc ks (m + 1) r.2)

mutual

/-- **Fast reduced-code parametric Risch equation** across the mixed tower. -/
def prdeFastC : (m : ℕ) → FRep (LC m) → List (LC m) → List (List ℚ × LC m)
  | 0, fr, W => prde0FastC Fc ks fr W
  | m + 1, fr, W =>
    match ks m with
    | .exp a => prdeExpFastC Fc ks m a (prdeFastC m) fr W
    | .prim η => prdePrimFastC Fc ks m η (redFastL0 Fc ks m (lv m)) (prdeFastC m) (paramLimFastC m)
        fr W

/-- **Fast reduced-code parametric limited integration** across the mixed tower. -/
def paramLimFastC : (m : ℕ) → List (LC m) → List (List ℚ × LC m)
  | 0, W => paramLim0FastC Fc ks W
  | m + 1, W =>
    match ks m with
    | .exp a => expLimStepFastC Fc ks m a (paramLimFastC m) (fun h ↦ prdeFastC m ⟨h, []⟩) W
    | .prim η => primLimStepFastC Fc ks m η (paramLimFastC m) W

end

/-! ### Fast Checked Intra-Level Hermite, DivMod, Bézout, and Witness Steps -/

/-- Fast checked `expSplit`: avoids `solveBezout` entirely when `t ∤ D` (`k = 0`), and otherwise
runs `expSplit` over `O_cand`, reduces the coefficients once, and checks `u * t^k + v * d₁ = A`. -/
def expSplitFast (m : ℕ) (A D : GPoly (LC m)) :
    GPoly (LC m) × GPoly (LC m) × ℕ × GPoly (LC m) :=
  let O := MO Fc ks m
  let kd := GPoly.splitX O D
  if kd.1 == 0 then (redPolyFast Fc ks m A, [], 0, redPolyFast Fc ks m D)
  else
    let uv0 := GPoly.solveBezout (O_cand Fc ks m) (GPoly.monomial O kd.1 O.one) kd.2 A
    let u1 := redPolyFast Fc ks m uv0.1
    let v1 := redPolyFast Fc ks m uv0.2
    let d1 := redPolyFast Fc ks m kd.2
    let chk := GPoly.isZero O (GPoly.sub O (GPoly.add O
      (GPoly.mul O u1 (GPoly.monomial O kd.1 O.one)) (GPoly.mul O v1 d1)) A)
    if chk then (u1, v1, kd.1, d1)
    else GPoly.expSplit (O_red Fc ks m) A D

/-- Fast checked Hermite reduction: computes with `O_cand`, normalizes `(gn, gd, b, s)` once by
`redPolyFast`, and checks `GPoly.hermiteCheck` + `s ∣ D` (falling back to `O_red` if needed). -/
def hermiteFast (m : ℕ) (w A D : GPoly (LC m)) : GPoly.HermiteResult (LC m) :=
  let O := MO Fc ks m
  let Or := O_red Fc ks m
  let h0 := GPoly.hermite (O_cand Fc ks m) w A D
  let h1 : GPoly.HermiteResult (LC m) :=
    ⟨redPolyFast Fc ks m h0.gn, redPolyFast Fc ks m h0.gd,
     redPolyFast Fc ks m h0.b, redPolyFast Fc ks m h0.s⟩
  if GPoly.hermiteCheck O w A D h1 && GPoly.isZero O (GPoly.divMod Or D h1.s).2 then h1
  else GPoly.hermite Or w A D

/-- Fast checked Euclidean division with remainder. -/
def divModFast (m : ℕ) (b s : GPoly (LC m)) : GPoly (LC m) × GPoly (LC m) :=
  let O := MO Fc ks m
  let Or := O_red Fc ks m
  let qr0 := GPoly.divMod (O_cand Fc ks m) b s
  let q1 := redPolyFast Fc ks m qr0.1
  let r1 := redPolyFast Fc ks m qr0.2
  let ok := GPoly.isZero O (GPoly.sub O b (GPoly.add O (GPoly.mul O q1 s) r1)) &&
    (GPoly.isZero O s || decide ((GPoly.trim O r1).length < (GPoly.trim O s).length))
  if ok then (q1, r1) else GPoly.divMod Or b s

/-- Fast checked Bézout residue polynomial `r` (`r * s′ ≡ b (mod s)`). -/
def residuePolyFast (m : ℕ) (w b s : GPoly (LC m)) : GPoly (LC m) :=
  let O := MO Fc ks m
  let Or := O_red Fc ks m
  let r0 := redPolyFast Fc ks m (GPoly.residuePoly (O_cand Fc ks m) w b s)
  let diff := GPoly.sub O (GPoly.mul O r0 (GPoly.derivT O w s)) b
  if GPoly.isZero O (GPoly.divMod Or diff s).2 then r0
  else redPolyFast Fc ks m (GPoly.residuePoly Or w b s)

/-- Residue test using an already-computed residue polynomial `r` (no duplicate `solveBezout`). -/
def residueCheckWith {α : Type} (O : COps α) (s r : GPoly α) : Bool :=
  let T := GPoly.sub O (GPoly.mul O (GPoly.mapD O r) (GPoly.derivX O s))
    (GPoly.mul O (GPoly.derivX O r) (GPoly.mapD O s))
  GPoly.isZero O (GPoly.divMod O T s).2

/-- Fast one-step limited-integration chain witness using `paramLimFastC`. -/
def mchainStepFastW (m : ℕ) (η a Q : LC m) (j : ℕ) : Option (LC m × ℚ) :=
  ((paramLimFastC Fc ks lv m [redFastL0 Fc ks m (mchainRHS Fc ks m η a Q j),
      redFastL0 Fc ks m η]).find?
    fun r ↦ decide (r.1.getD 0 0 ≠ 0)).map
    fun r ↦ (redFastL0 Fc ks m ((MO Fc ks m).mul (mcst Fc ks m (r.1.getD 0 0)⁻¹) r.2),
      -(r.1.getD 1 0 / r.1.getD 0 0))

/-- Fast limited-integration chain witness from index `j` down to `1`. -/
def mchainFastW (m : ℕ) (η : LC m) (Λ : GPoly (LC m)) :
    ℕ → LC m → Option (LC m × GPoly (LC m))
  | 0, Q => some (Q, [(MO Fc ks m).zero, Q])
  | j + 1, Q =>
    (mchainStepFastW Fc ks lv m η (Λ.getD (j + 1) (MO Fc ks m).zero) Q (j + 1)).bind
      fun p ↦ (mchainFastW m η Λ j p.1).map fun R ↦
        (R.1, R.2 ++ [redFastL0 Fc ks m ((MO Fc ks m).add Q (mcst Fc ks m (p.2 / (j + 2 : ℕ))))])

/-- Fast scalar RDE solution at level `m` using `prdeFastC`. -/
def rdeSolFastM (m : ℕ) (h f : LC m) : Option (LC m) :=
  ((prdeFastC Fc ks lv m ⟨h, []⟩ [f]).find? fun r ↦ decide (r.1.getD 0 0 ≠ 0)).map
    fun r ↦ redFastL0 Fc ks m ((MO Fc ks m).mul (mcst Fc ks m (r.1.getD 0 0)⁻¹) r.2)

/-- **Fast intra-level integration step** (`stepMW` with `hermiteFast`, `divModFast`,
single-call `residuePolyFast`, `mchainFastW`, and `rdeSolFastM`). -/
def stepMWFast (m : ℕ) (q : LC (m + 1)) :
    Option (Option (ADW (m + 1))) ⊕ (LC m × LevelW m) :=
  let O := MO Fc ks m
  let Or := O_red Fc ks m
  let q' : GFrac (LC m) := q
  if GPoly.isZero O q'.2 then .inl (some (some (zeroW Fc ks (m + 1))))
  else match ks m with
  | .prim η =>
    let w := redPolyFast Fc ks m (wKC O (.prim η))
    let h := hermiteFast Fc ks m w q'.1 q'.2
    let qr := divModFast Fc ks m h.b h.s
    let r := residuePolyFast Fc ks m w qr.2 h.s
    if !(residueCheckWith Or h.s r) then .inl (some none)
    else match mchainFastW Fc ks lv m η qr.1 qr.1.length O.zero with
      | none => .inl (some none)
      | some (Q1, P) => .inr (redFastL0 Fc ks m (mconst Fc ks m η qr.1 Q1),
          ⟨h.gn, h.gd, P, 0, qr.2, h.s, r⟩)
  | .exp a =>
    let w := redPolyFast Fc ks m (wKC O (.exp a))
    let sp := expSplitFast Fc ks m q'.1 q'.2
    let k := sp.2.2.1
    let h := hermiteFast Fc ks m w sp.1 sp.2.2.2
    let qr := divModFast Fc ks m h.b h.s
    let Λ := redPolyFast Fc ks m
      (GPoly.add O (GPoly.mul O qr.1 (GPoly.monomial O k O.one)) sp.2.1)
    let r := residuePolyFast Fc ks m w qr.2 h.s
    if !(residueCheckWith Or h.s r) then .inl (some none)
    else match (List.range (Λ.length + k + 1)).mapM fun j ↦
        if j = k then some O.zero
        else rdeSolFastM Fc ks lv m
          (redFastL0 Fc ks m (O.mul (mcst Fc ks m ((j : ℚ) - k)) a)) (Λ.getD j O.zero) with
      | none => .inl (some none)
      | some ys => .inr (redFastL0 Fc ks m (Λ.getD k O.zero),
          ⟨h.gn, h.gd, ys, k, qr.2, h.s, r⟩)

/-- **Fast tower integration with antiderivative witnesses (`elMWFast`).** -/
def elMWFast : (m : ℕ) → LC m → ℕ → Option (Option (ADW m))
  | 0, q, N => elMWF Fc ks lv 0 (redFastL0 Fc ks 0 q) N
  | m + 1, q, N =>
    match stepMWFast Fc ks lv m (redFast Fc ks m q) with
    | .inl r => r
    | .inr (c, lw) => (elMWFast m c N).map fun o ↦ o.map fun w0 ↦ ((lw, w0) : LevelW m × ADW m)

end FastCodes

/-! ### Semantic Equivalence and Soundness / Completeness Proofs -/

lemma residueTest_congr_of_dvd {K : Type*} [Field K] [Differential K] {s r₁ r₂ : K[X]}
    (hdvd : s ∣ r₁ - r₂) :
    s ∣ residueTest r₁ s ↔ s ∣ residueTest r₂ s := by
  obtain ⟨q, hq⟩ := hdvd
  have hr1 : r₁ = r₂ + q * s := by linear_combination hq
  have hdiff : residueTest r₁ s = residueTest r₂ s +
      s * (mapCoeffs q * derivative s - derivative q * mapCoeffs s) := by
    rw [hr1]
    unfold residueTest
    rw [map_add, derivative_add, derivative_mul]
    have hmc : mapCoeffs (q * s) = mapCoeffs q * s + q * mapCoeffs s := by
      have hD : ∀ P : K[X], mapCoeffs P = implicitDeriv (0 : K[X]) P := fun P ↦ by
        simp [implicitDeriv]
      rw [hD, hD, hD]
      let _ : Differential K[X] := polynomialOfDeriv (0 : K[X])
      change (q * s)′ = q′ * s + q * s′
      rw [Derivation.leibniz]
      simp [smul_eq_mul]; ring
    rw [hmc]; ring
  rw [hdiff]
  set u : K[X] := mapCoeffs q * derivative s - derivative q * mapCoeffs s
  exact ⟨fun h ↦ by
    have := dvd_sub h (dvd_mul_right s u)
    rwa [add_sub_cancel_right] at this,
    fun h ↦ dvd_add h (dvd_mul_right s u)⟩

universe u

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

/-- `redFastL0` preserves `T.ev` at every level (including level `0`). -/
theorem ev_redFastL0 (m : ℕ) (h : T.Tr m) (q : LC m) :
    T.ev m (redFastL0 Fc ks m q) = T.ev m q := by
  cases m with
  | zero =>
    change T.ev 0 (redL Fc ks 0 (cvRed Fc q)) = T.ev 0 q
    rw [T.ev_redL_zero]
    exact sem_cvRed T.hC T.S T.hx Fc T.hSF q
  | succ m =>
    exact T.ev_redFast m h q

/-- `redFastL0` preserves `(T.MP m h).sem`. -/
theorem sem_redFastL0 (m : ℕ) (h : T.Tr m) (q : LC m) :
    (T.MP m h).sem (redFastL0 Fc ks m q) = (T.MP m h).sem q := by
  apply Subtype.ext
  rw [T.sem_MP m h, T.sem_MP m h, T.ev_redFastL0 m h q]

/-- `redFastL0` at level `m + 1` typed through `T.M1X m h`. -/
lemma sem_M1X_redFastL0 (m : ℕ) (h : T.Tr (m + 1)) (q : GPoly (LC m) × GPoly (LC m)) :
    (T.M1X m h).sem (redFastL0 Fc ks (m + 1) (q : LC (m + 1))) = (T.M1X m h).sem q :=
  T.sem_redFastL0 (m + 1) h q

/-- The `CField` model for `O_red Fc ks m`, definitionally sharing `.sem` with `T.MP m h`. -/
noncomputable def MP_red (m : ℕ) (h : T.Tr m) : CField (LC m) (T.F m) (O_red Fc ks m) :=
  (T.MP m h).normalizeBy (redFastL0 Fc ks m) (T.sem_redFastL0 m h)

@[simp] lemma toPoly_MP_red (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    GPoly.toPoly (T.MP_red m h) p = GPoly.toPoly (T.MP m h) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [GPoly.toPoly_cons, ih]
    rfl

lemma toPoly_redPolyFast (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    GPoly.toPoly (T.MP m h) (redPolyFast Fc ks m p) = GPoly.toPoly (T.MP m h) p := by
  unfold redPolyFast
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons, GPoly.toPoly_cons, T.sem_redFastL0 m h a, ih]

lemma fRepOK_redFRepFast (m : ℕ) (h : T.Tr m) (fr : FRep (LC m))
    (hok : FRepOK (T.MP m h) fr) :
    FRepOK (T.MP m h) (redFRepFast Fc ks m fr) ∧
      (T.MP m h).sem (fCode (MO Fc ks m) (redFRepFast Fc ks m fr)) =
        (T.MP m h).sem (fCode (MO Fc ks m) fr) := by
  refine ⟨fun cw hcw ↦ ?_, ?_⟩
  · obtain ⟨cw0, hcw0, rfl⟩ := List.mem_map.mp hcw
    rw [T.sem_redFastL0 m h]
    exact hok cw0 hcw0
  · simp only [sem_fCode, redFRepFast, T.sem_redFastL0 m h]
    congr 1
    unfold logSumV
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun cw _ ↦ ?_
    simp only [Function.comp_apply, T.sem_redFastL0 m h]

/-- **Specification of `paramLim0FastC` at level `0`.** -/
theorem paramLim0FastC_spec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (h : T.Tr 0) : LimSpec (algebraMap Cc (T.F 0)) (T.MP 0 h) (paramLim0FastC Fc ks) := by
  have hcore : LimSpec (algebraMap Cc (T.F 0)) (T.MP 0 h)
      (curveRdeFast Fc (curveOps Fc).zero) := by
    refine ⟨fun W r hr ↦ ?_, fun W c hc z hz ↦ ?_⟩
    · have hs := curveRdeFast_sound T.hC T.S T.hx Fc T.hSF (curveOps Fc).zero W r hr
      rw [(cM T.hC T.S T.hx Fc T.hSF).sem_zero, Derivation.map_zero, zero_mul, add_zero] at hs
      apply Subtype.ext
      rw [coe_deriv, T.sem_MP, sQ, AddSubmonoidClass.coe_finsetSum]
      refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [IntermediateField.coe_mul, T.sem_MP, coe_ratCast]; rfl
    · have hzE : (z : L)′ + ((cM T.hC T.S T.hx Fc T.hSF).sem (curveOps Fc).zero)′ * (z : L) =
          ∑ j ∈ Finset.range W.length,
            algebraMap Cc L (c.getD j 0) * (cM T.hC T.S T.hx Fc T.hSF).sem (W.getD j []) := by
        rw [(cM T.hC T.S T.hx Fc T.hSF).sem_zero, Derivation.map_zero, zero_mul, add_zero,
          ← coe_deriv, hz, sC, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [IntermediateField.coe_mul, T.sem_MP]; rfl
      obtain ⟨β, hβ1, hβ2⟩ := curveRdeFast_complete T.hC T.S T.hx Fc T.hSF hmon hdeg _ W c (z : L)
        z.2 hzE
      refine ⟨β, fun i ↦ ?_, ?_⟩
      · by_cases hi : i < W.length
        · exact hβ1 i hi
        · rw [hc i (by omega)]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hz0 := getD_fst_ge (α := LC 0) (curveRdeFast Fc (curveOps Fc).zero W)
            (MO Fc ks 0).zero W.length (curveRdeFastG_length Fc _ _ _ W) k i (by omega)
          rw [hz0, map_zero, mul_zero]
      · have key : ∀ y : T.F 0, (z : L) = (y : L) → (z - y)′ = 0 := fun y hy ↦ by
          rw [Subtype.ext hy, sub_self, map_zero]
        apply key
        rw [hβ2, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [IntermediateField.coe_mul]; rfl
  exact (hcore.map_input _ _ (redFastL0 Fc ks 0) (T.sem_redFastL0 0 h)).map_output _ _
    (redFastL0 Fc ks 0) (T.sem_redFastL0 0 h)

/-- **Specification of `prde0FastC` at level `0`.** -/
theorem prde0FastC_spec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (h : T.Tr 0) (fr : FRep (LC 0)) (hok : FRepOK (T.MP 0 h) fr) :
    RdeSpecK (algebraMap Cc (T.F 0)) (T.MP 0 h) ((T.MP 0 h).sem (fCode (MO Fc ks 0) fr))
      (prde0FastC Fc ks fr) := by
  obtain ⟨hok', hfeq⟩ := T.fRepOK_redFRepFast 0 h fr hok
  rw [← hfeq]
  set fr' := redFRepFast Fc ks 0 fr
  have hcore : RdeSpecK (algebraMap Cc (T.F 0)) (T.MP 0 h)
      ((T.MP 0 h).sem (fCode (MO Fc ks 0) fr'))
      (curveRdeFastL Fc fr'.h (logsQ Fc ks fr'.logs)) := by
    have hf := T.sem_fCode0 h fr' hok'
    refine ⟨fun W r hr ↦ ?_, fun W c hc z hz ↦ ?_⟩
    · have hs := curveRdeFastL_sound T.hC T.S T.hx Fc T.hSF fr'.h (logsQ Fc ks fr'.logs) W r hr
      apply Subtype.ext
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv, T.sem_MP, hf, sQ,
        AddSubmonoidClass.coe_finsetSum]
      refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [IntermediateField.coe_mul, T.sem_MP, coe_ratCast]; rfl
    · have hzE : (z : L)′ + (((cM T.hC T.S T.hx Fc T.hSF).sem fr'.h)′ +
          ∑ i ∈ Finset.range (logsQ Fc ks fr'.logs).length,
            (((logsQ Fc ks fr'.logs).getD i (0, [])).1 : L) *
              logDeriv ((cM T.hC T.S T.hx Fc T.hSF).sem
                ((logsQ Fc ks fr'.logs).getD i (0, [])).2)) * (z : L) =
          ∑ j ∈ Finset.range W.length,
            algebraMap Cc L (c.getD j 0) * (cM T.hC T.S T.hx Fc T.hSF).sem (W.getD j []) := by
        rw [← hf, ← coe_deriv, ← IntermediateField.coe_mul, ← IntermediateField.coe_add, hz, sC,
          AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [IntermediateField.coe_mul, T.sem_MP]; rfl
      have hu0 : ∀ i < (logsQ Fc ks fr'.logs).length,
          (cM T.hC T.S T.hx Fc T.hSF).sem ((logsQ Fc ks fr'.logs).getD i (0, [])).2 ≠ 0 :=
        fun i hi ↦ T.logsQ_ne h fr'.logs _ (getD_memC _ _ hi)
      obtain ⟨β, hβ1, hβ2⟩ := curveRdeFastL_complete T.hC T.S T.hx Fc T.hSF hmon hdeg fr'.h
        (logsQ Fc ks fr'.logs) hu0 W c (z : L) z.2 hzE
      refine ⟨β, fun i ↦ ?_, ?_⟩
      · by_cases hi : i < W.length
        · exact hβ1 i hi
        · rw [hc i (by omega)]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hz0 := getD_fst_ge (α := LC 0) (curveRdeFastL Fc fr'.h (logsQ Fc ks fr'.logs) W)
            (MO Fc ks 0).zero W.length (curveRdeFastG_length Fc _ _ _ W) k i (by omega)
          rw [hz0, map_zero, mul_zero]
      · apply Subtype.ext
        rw [hβ2, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [IntermediateField.coe_mul]; rfl
  exact (hcore.map_input _ _ (redFastL0 Fc ks 0) (T.sem_redFastL0 0 h)).map_output _ _
    (redFastL0 Fc ks 0) (T.sem_redFastL0 0 h)

/-! #### Checked Polynomial Primitives (`divModFast`, `expSplitFast`, `hermiteFast`, `residuePolyFast`) -/

lemma divModFast_spec (m : ℕ) (hm : T.Tr m) (b s : GPoly (LC m)) :
    GPoly.toPoly (T.MP m hm) b =
      GPoly.toPoly (T.MP m hm) (divModFast Fc ks m b s).1 * GPoly.toPoly (T.MP m hm) s +
        GPoly.toPoly (T.MP m hm) (divModFast Fc ks m b s).2 := by
  unfold divModFast
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true] at hok
    have h0 := (GPoly.isZero_iff (T.MP m hm) _).mp hok.1
    rw [GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul, sub_eq_zero] at h0
    exact h0
  · have hdm := GPoly.divMod_spec (T.MP_red m hm) b s
    simpa only [toPoly_MP_red] using hdm

lemma divModFast_degree_lt (m : ℕ) (hm : T.Tr m) (b s : GPoly (LC m))
    (hs0 : GPoly.toPoly (T.MP m hm) s ≠ 0) :
    (GPoly.toPoly (T.MP m hm) (divModFast Fc ks m b s).2).degree <
      (GPoly.toPoly (T.MP m hm) s).degree := by
  unfold divModFast
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok.2 with hsz | hlt
    · exact absurd ((GPoly.isZero_iff (T.MP m hm) _).mp hsz) hs0
    · exact GPoly.degree_lt_of_trim_length_lt (T.MP m hm) hlt
  · have hlt := GPoly.divMod_degree_lt (T.MP_red m hm) b s (by simpa only [toPoly_MP_red] using hs0)
    simpa only [toPoly_MP_red] using hlt

lemma poly_divMod_unique {K : Type*} [Field K] {B S Q₁ R₁ Q₂ R₂ : K[X]} (_hS : S ≠ 0)
    (h1 : B = Q₁ * S + R₁) (hd1 : R₁.degree < S.degree)
    (h2 : B = Q₂ * S + R₂) (hd2 : R₂.degree < S.degree) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hdiff : (Q₁ - Q₂) * S = R₂ - R₁ := by linear_combination h2 - h1
  have hQ : Q₁ - Q₂ = 0 := by
    by_contra hne
    have hle : S.degree ≤ ((Q₁ - Q₂) * S).degree := by
      rw [Polynomial.degree_mul]
      exact le_add_of_nonneg_left (Polynomial.zero_le_degree_iff.mpr hne)
    rw [hdiff] at hle
    have hlt : (R₂ - R₁).degree < S.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le R₂ R₁) (max_lt hd2 hd1)
    exact not_lt_of_ge hle hlt
  have hQeq : Q₁ = Q₂ := sub_eq_zero.mp hQ
  refine ⟨hQeq, ?_⟩
  subst hQeq
  linear_combination h1.symm.trans h2

lemma expSplitFast_spec (m : ℕ) (hm : T.Tr m) (A D : GPoly (LC m))
    (hD : GPoly.toPoly (T.MP m hm) D ≠ 0) :
    GPoly.toPoly (T.MP m hm) (expSplitFast Fc ks m A D).1 *
        X ^ (expSplitFast Fc ks m A D).2.2.1 +
      GPoly.toPoly (T.MP m hm) (expSplitFast Fc ks m A D).2.1 *
        GPoly.toPoly (T.MP m hm) (expSplitFast Fc ks m A D).2.2.2 =
        GPoly.toPoly (T.MP m hm) A ∧
    GPoly.toPoly (T.MP m hm) D =
      X ^ (expSplitFast Fc ks m A D).2.2.1 *
        GPoly.toPoly (T.MP m hm) (expSplitFast Fc ks m A D).2.2.2 ∧
    ¬X ∣ GPoly.toPoly (T.MP m hm) (expSplitFast Fc ks m A D).2.2.2 := by
  have hsplit := GPoly.toPoly_splitX (T.MP m hm) D
  have hnX := GPoly.not_X_dvd_splitX (T.MP m hm) D hD
  unfold expSplitFast
  dsimp only
  split_ifs with hk0 hchk
  · have hk : (GPoly.splitX (MO Fc ks m) D).1 = 0 := beq_iff_eq.mp hk0
    rw [hk, pow_zero, one_mul] at hsplit
    simp only [T.toPoly_redPolyFast m hm, GPoly.toPoly_nil, zero_mul, add_zero, pow_zero, mul_one,
      one_mul]
    exact ⟨rfl, rfl, hsplit.symm ▸ hnX⟩
  · have h0 := (GPoly.isZero_iff (T.MP m hm) _).mp hchk
    rw [GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_mul,
      GPoly.toPoly_monomial, (T.MP m hm).sem_one, C_1, one_mul, T.toPoly_redPolyFast m hm,
      T.toPoly_redPolyFast m hm, T.toPoly_redPolyFast m hm, sub_eq_zero] at h0
    refine ⟨h0, ?_, ?_⟩
    · rw [T.toPoly_redPolyFast m hm]; exact hsplit
    · rw [T.toPoly_redPolyFast m hm]; exact hnX
  · have hsp := GPoly.expSplit_spec (T.MP_red m hm) A D (by simpa only [toPoly_MP_red] using hD)
    simpa only [toPoly_MP_red] using hsp

lemma hermiteFast_sound_in (m : ℕ) (hm : T.Tr m) (w A D : GPoly (LC m))
    (hD0 : GPoly.toPoly (T.MP m hm) D ≠ 0)
    (hnormal : ∀ p : (T.F m)[X], Irreducible p → p ∣ GPoly.toPoly (T.MP m hm) D →
      ¬p ∣ implicitDeriv (GPoly.toPoly (T.MP m hm) w) p)
    {K1 : Type*} [Field K1] [Algebra (T.F m)[X] K1] [IsFractionRing (T.F m)[X] K1]
    [Differential (T.F m)[X]] [Differential K1] [DifferentialAlgebra (T.F m)[X] K1]
    (hD : ∀ P : (T.F m)[X], P′ = implicitDeriv (GPoly.toPoly (T.MP m hm) w) P) :
    (algebraMap (T.F m)[X] K1 (GPoly.toPoly (T.MP m hm) A) /
        algebraMap (T.F m)[X] K1 (GPoly.toPoly (T.MP m hm) D) =
      (algebraMap (T.F m)[X] K1 (GPoly.toPoly (T.MP m hm) (hermiteFast Fc ks m w A D).gn) /
        algebraMap (T.F m)[X] K1 (GPoly.toPoly (T.MP m hm) (hermiteFast Fc ks m w A D).gd))′ +
      algebraMap (T.F m)[X] K1 (GPoly.toPoly (T.MP m hm) (hermiteFast Fc ks m w A D).b) /
        algebraMap (T.F m)[X] K1 (GPoly.toPoly (T.MP m hm) (hermiteFast Fc ks m w A D).s)) ∧
    Squarefree (GPoly.toPoly (T.MP m hm) (hermiteFast Fc ks m w A D).s) ∧
    GPoly.toPoly (T.MP m hm) (hermiteFast Fc ks m w A D).s ∣ GPoly.toPoly (T.MP m hm) D := by
  unfold hermiteFast
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true] at hok
    set s1 := redPolyFast Fc ks m (GPoly.hermite (O_cand Fc ks m) w A D).s
    obtain ⟨hid, hsq⟩ := GPoly.hermiteCheck_sound_in (L := K1) (T.MP m hm) w A D _ hD hok.1
    have hrem0 := (GPoly.isZero_iff (T.MP m hm) _).mp hok.2
    have hdm := GPoly.divMod_spec (T.MP_red m hm) D s1
    rw [toPoly_MP_red, toPoly_MP_red, toPoly_MP_red, toPoly_MP_red, hrem0, add_zero] at hdm
    exact ⟨hid, hsq, ⟨_, by rw [hdm]; ring⟩⟩
  · have hD0' : GPoly.toPoly (T.MP_red m hm) D ≠ 0 := by simpa only [toPoly_MP_red] using hD0
    have hnorm' : ∀ p : (T.F m)[X], Irreducible p → p ∣ GPoly.toPoly (T.MP_red m hm) D →
        ¬p ∣ implicitDeriv (GPoly.toPoly (T.MP_red m hm) w) p := by
      simpa only [toPoly_MP_red] using hnormal
    have hD' : ∀ P : (T.F m)[X], P′ = implicitDeriv (GPoly.toPoly (T.MP_red m hm) w) P := by
      simpa only [toPoly_MP_red] using hD
    have hchk := GPoly.hermiteCheck_hermite (T.MP_red m hm) w A D hnorm' hD0'
    obtain ⟨hid, hsq⟩ := GPoly.hermiteCheck_sound_in (L := K1) (T.MP_red m hm) w A D _ hD' hchk
    have hsdvd := GPoly.hermite_s_dvd (T.MP_red m hm) w A D hD0'
    simp only [toPoly_MP_red] at hid hsq hsdvd
    exact ⟨hid, hsq, hsdvd⟩

lemma residuePolyFast_spec (m : ℕ) (hm : T.Tr m) (w b s : GPoly (LC m))
    (hs0 : GPoly.toPoly (T.MP m hm) s ≠ 0)
    (hcop : IsCoprime (implicitDeriv (GPoly.toPoly (T.MP m hm) w) (GPoly.toPoly (T.MP m hm) s))
      (GPoly.toPoly (T.MP m hm) s)) :
    GPoly.toPoly (T.MP m hm) s ∣
      GPoly.toPoly (T.MP m hm) (residuePolyFast Fc ks m w b s) *
        implicitDeriv (GPoly.toPoly (T.MP m hm) w) (GPoly.toPoly (T.MP m hm) s) -
      GPoly.toPoly (T.MP m hm) b := by
  unfold residuePolyFast
  dsimp only
  split_ifs with hok
  · set r0 := redPolyFast Fc ks m (GPoly.residuePoly (O_cand Fc ks m) w b s)
    set diff := GPoly.sub (MO Fc ks m) (GPoly.mul (MO Fc ks m) r0 (GPoly.derivT (MO Fc ks m) w s)) b
    have hrem0 := (GPoly.isZero_iff (T.MP m hm) _).mp hok
    have hdm := GPoly.divMod_spec (T.MP_red m hm) diff s
    rw [toPoly_MP_red, toPoly_MP_red, toPoly_MP_red, toPoly_MP_red, hrem0, add_zero,
      GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_derivT] at hdm
    exact ⟨_, by rw [hdm]; ring⟩
  · rw [T.toPoly_redPolyFast m hm]
    have hsp := GPoly.residuePoly_spec (T.MP_red m hm) w b s
      (by simpa only [toPoly_MP_red] using hs0) (by simpa only [toPoly_MP_red] using hcop)
    simpa only [toPoly_MP_red] using hsp

lemma residueCheckWith_iff {α : Type} {K : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (s r : GPoly α) (hs : GPoly.toPoly M s ≠ 0) :
    residueCheckWith O s r = true ↔
      GPoly.toPoly M s ∣ residueTest (GPoly.toPoly M r) (GPoly.toPoly M s) := by
  simp only [residueCheckWith]
  rw [GPoly.isZero_iff M]
  set T0 := GPoly.sub O (GPoly.mul O (GPoly.mapD O r) (GPoly.derivX O s))
    (GPoly.mul O (GPoly.derivX O r) (GPoly.mapD O s)) with hT0
  have hTpoly : GPoly.toPoly M T0 = residueTest (GPoly.toPoly M r) (GPoly.toPoly M s) := by
    rw [hT0, residueTest, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_mapD,
      GPoly.toPoly_mapD, GPoly.toPoly_derivX, GPoly.toPoly_derivX]
  rw [← hTpoly]
  exact ⟨fun h0 ↦ by
    have := GPoly.divMod_spec M T0 s
    rw [h0, add_zero] at this
    exact ⟨GPoly.toPoly M (GPoly.divMod O T0 s).1, by rw [this]; ring⟩,
    GPoly.divMod_exact M T0 s hs⟩

/-! #### Soundness and Completeness of `peOutFastC`, `prdePrimFastC`, and `mspecsFast` -/

theorem peOutFastC_soundXP (m : ℕ) (h : T.Tr (m + 1)) (DS : DShape (T.F m))
    (hDS : T.wPoly m = DS.W) (fc : GPoly (LC m) × GPoly (LC m))
    (Wc : List (GPoly (LC m) × GPoly (LC m))) (Q : GPoly (LC m))
    (hQ0 : T.σX m h Q ≠ 0) (A B : GPoly (LC m)) (Cs : List (GPoly (LC m)))
    (hA : GPoly.toPoly (T.MX m h) A = GPoly.toPoly (T.MX m h)
      (peA (MO Fc ks m) (peFX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fc Q)
        (peRsX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) Wc Q)))
    (hB : GPoly.toPoly (T.MX m h) B = GPoly.toPoly (T.MX m h)
      (peB (MO Fc ks m) (peFX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fc Q)
        (peRsX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) Wc Q)))
    (hlCs : Cs.length = Wc.length)
    (hCs : ∀ i < Wc.length, GPoly.toPoly (T.MX m h) (Cs.getD i []) =
      GPoly.toPoly (T.MX m h) ((peCs (MO Fc ks m)
        (peFX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fc Q)
        (peRsX (MO Fc ks m) ((MO Fc ks m) .monomial (wKC (MO Fc ks m) (ks m))) Wc Q)).getD i []))
    (Bs : List (List ℚ × GPoly (LC m))) (r : List ℚ × LC (m + 1))
    (hr : r ∈ peOutFastC Fc ks m (wKC (MO Fc ks m) (ks m)) A B Cs Wc.length Q Bs) :
    ((T.M1X m h).sem r.2)′ + (T.M1X m h).sem fc * (T.M1X m h).sem r.2 =
      sQ (T.M1X m h) r.1 Wc := by
  unfold peOutFastC at hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  set β := (List.range Bs.length).map (u.getD · 0)
  have hβD : ∀ l < Bs.length, β.getD l 0 = u.getD l 0 := fun l hl ↦
    NestTower.getD_range_map _ _ hl
  have hcst : ∀ q, (T.MX m h).sem (mcst Fc ks m q) = (q : T.F m) := T.sem_cstX m h
  have hw := T.toPoly_wK_DS m h DS hDS
  have hres0 : ∑ l ∈ Finset.range Bs.length, C ((u.getD l 0 : ℚ) : T.F m) *
      resQX (T.MX m h) DS A B Cs (Bs.getD l ([], [])).1
        (GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2) = 0 := by
    have := T.consys_poly_relX m h _ Bs.length
      (fun l ↦ redPolyFast Fc ks m (residE (MO Fc ks m) (mcst Fc ks m)
        (wKC (MO Fc ks m) (ks m)) A B Cs (Bs.getD l ([], [])))) (List.length_map _)
      (fun l hl ↦ NestTower.getD_map' _ _ ([], []) _ hl) u hu
    rw [← this]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [T.toPoly_redPolyFast m h.of_succ,
      toPoly_residEX DS A B Cs hcst (wKC (MO Fc ks m) (ks m)) hw]
  set c := vcomb Wc.length β (Bs.map Prod.fst) with hcdef
  set Y := GPoly.toPoly (T.MX m h)
    (lcombGP (MO Fc ks m) (mcst Fc ks m) β (Bs.map Prod.snd)) with hY
  have hYs : Y = ∑ l ∈ Finset.range Bs.length, C ((β.getD l 0 : ℚ) : T.F m) *
      GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2 := by
    rw [hY, toPoly_lcombGP (T.MX m h) (mcst Fc ks m) hcst,
      zipWith_sum_getD (fun (q : ℚ) (p : GPoly (LC m)) ↦
        C (q : T.F m) * GPoly.toPoly (T.MX m h) p) 0 [] (by simp), List.length_map]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [NestTower.getD_map' _ _ ([], []) [] (Finset.mem_range.mp hl)]
  have hpoly : resQX (T.MX m h) DS A B Cs c Y = 0 := by
    have := resQ_combX (M := T.MX m h) DS A B Cs Bs β 0
    rw [add_zero, ← hYs, hlCs, ← hcdef] at this
    rw [this, show LopX (T.MX m h) DS A B 0 = 0 by simp [LopX, DzX], add_zero, ← hres0]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hβD l (Finset.mem_range.mp hl)]
  have hid := T.pe_identityXP m h fc Wc Q hQ0 Y (fun i ↦ algebraMap ℚ Cc (c.getD i 0))
  have hlhs : GPoly.toPoly (T.MX m h)
        (peA (MO Fc ks m)
          (peFX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fc Q)
          (peRsX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) Wc Q)) *
        implicitDeriv (T.wPoly m) Y +
      GPoly.toPoly (T.MX m h)
        (peB (MO Fc ks m)
          (peFX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fc Q)
          (peRsX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) Wc Q)) * Y -
      ∑ i ∈ Finset.range Wc.length, C (algebraMap Cc (T.F m) (algebraMap ℚ Cc (c.getD i 0))) *
        GPoly.toPoly (T.MX m h) ((peCs (MO Fc ks m)
          (peFX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fc Q)
          (peRsX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) Wc Q)).getD i [])
      = 0 := by
    have h' := hpoly
    unfold resQX DzX at h'
    rw [hlCs, hA, hB, ← hDS] at h'
    rw [← h']
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [T.algebraMap_ratX, hCs i (Finset.mem_range.mp hi)]
  rw [hlhs, map_zero] at hid
  have hne : T.σX m h
        (peFX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fc Q).2 *
      T.σX m h (prodD (GPoly.mul (MO Fc ks m)) [(MO Fc ks m).one]
        (peRsX (MO Fc ks m) ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) Wc Q)) *
      T.σX m h Q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (T.σX_cleanG_ne m h _) ?_) hQ0
    exact σ_prodD_ne_zero (GPoly.mul (MO Fc ks m)) [(MO Fc ks m).one] (T.σX m h)
      (T.σX_mul m h) (T.σX_one m h) _
      (fun p hp ↦ by
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hp
        exact T.σX_cleanG_ne m h _)
  have hbr := (mul_eq_zero.mp hid.symm).resolve_left hne
  dsimp only
  rw [T.sem_M1X_redFastL0 m h, T.semX m h, ← hY]
  unfold sQ
  have e : ∀ i ∈ Finset.range Wc.length, ((c.getD i 0 : ℚ) : T.F (m + 1)) *
      (T.M1X m h).sem (Wc.getD i ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero) =
      algebraMap Cc (T.F (m + 1)) (algebraMap ℚ Cc (c.getD i 0)) *
        (T.M1X m h).sem (Wc.getD i ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero) :=
    fun i _ ↦ by rw [T.algebraMap_ratX]
  rw [Finset.sum_congr rfl e]
  linear_combination hbr

set_option maxHeartbeats 1600000 in
-- constant-system reassembly over `mrel` with reduced residual polynomials
theorem peOutFastC_completeXP (m : ℕ) (h : T.Tr (m + 1)) (DS : DShape (T.F m))
    (hDS : T.wPoly m = DS.W) (A B : GPoly (LC m)) (Cs : List (GPoly (LC m))) (n : ℕ)
    (Q : GPoly (LC m)) (hQ0 : T.σX m h Q ≠ 0)
    (Bs : List (List ℚ × GPoly (LC m))) (c : List Cc)
    (hcn : ∀ i, n ≤ i → c.getD i 0 = 0) (β : List Cc)
    (hβc : ∀ i, c.getD i 0 = ∑ k ∈ Finset.range Bs.length,
      β.getD k 0 * algebraMap ℚ Cc ((Bs.getD k ([], [])).1.getD i 0))
    (Yv : (T.F m)[X])
    (hYv : Yv = ∑ l ∈ Finset.range Bs.length, C (algebraMap Cc (T.F m) (β.getD l 0)) *
      GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2)
    (hres : ∑ l ∈ Finset.range Bs.length, C (algebraMap Cc (T.F m) (β.getD l 0)) *
        resQX (T.MX m h) DS A B Cs (Bs.getD l ([], [])).1
          (GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2) = 0)
    (y : T.F (m + 1)) (hy : y * T.σX m h Q = T.phi m Yv) :
    ∃ γ : List Cc,
      (∀ i, c.getD i 0 = ∑ k ∈ Finset.range
          (peOutFastC Fc ks m (wKC (MO Fc ks m) (ks m)) A B Cs n Q Bs).length,
        γ.getD k 0 * algebraMap ℚ Cc (((peOutFastC Fc ks m (wKC (MO Fc ks m) (ks m)) A B Cs n Q
          Bs).getD k ([], ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero)).1.getD i 0)) ∧
      y = ∑ k ∈ Finset.range (peOutFastC Fc ks m (wKC (MO Fc ks m) (ks m)) A B Cs n Q Bs).length,
        algebraMap Cc (T.F (m + 1)) (γ.getD k 0) *
          (T.M1X m h).sem ((peOutFastC Fc ks m (wKC (MO Fc ks m) (ks m)) A B Cs n Q Bs).getD k
            ([], ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero)).2 := by
  classical
  have hcst : ∀ q, (T.MX m h).sem (mcst Fc ks m q) = (q : T.F m) := T.sem_cstX m h
  have hw := T.toPoly_wK_DS m h DS hDS
  have hqK : ∀ q : ℚ, algebraMap Cc (T.F (m + 1)) (algebraMap ℚ Cc q) = (q : T.F (m + 1)) :=
    fun q ↦ T.algebraMap_ratX q
  have hphiq : ∀ q : ℚ, T.phi m (C (q : T.F m)) = (q : T.F (m + 1)) := T.phi_C_ratX m
  obtain ⟨vs, hvs⟩ : ∃ vs : List (LC (m + 1)), vs = Bs.map fun b ↦
      ((redPolyFast Fc ks m (residE (MO Fc ks m) (mcst Fc ks m) (wKC (MO Fc ks m) (ks m)) A B Cs b),
        [(MO Fc ks m).one]) : LC (m + 1)) := ⟨_, rfl⟩
  have hlv : vs.length = Bs.length := by rw [hvs]; exact List.length_map _
  obtain ⟨U, hU⟩ : ∃ U, U = mrel Fc ks (m + 1) vs := ⟨_, rfl⟩
  set f : CPoly ℚ → List ℚ × LC (m + 1) := fun u ↦
    (vcomb n ((List.range Bs.length).map (u.getD · 0)) (Bs.map Prod.fst),
      redFastL0 Fc ks (m + 1)
        ((lcombGP (MO Fc ks m) (mcst Fc ks m) ((List.range Bs.length).map (u.getD · 0))
          (Bs.map Prod.snd), Q) : LC (m + 1))) with hf
  have hout : peOutFastC Fc ks m (wKC (MO Fc ks m) (ks m)) A B Cs n Q Bs = U.map f := by
    rw [hU, hvs]; rfl
  rw [hout]
  set βt := (List.range Bs.length).map (β.getD · 0) with hβt
  have hsemv : ∀ l < Bs.length, (T.MP (m + 1) h).sem (vs.getD l (MO Fc ks (m + 1)).zero) =
      T.phi m (resQX (T.MX m h) DS A B Cs (Bs.getD l ([], [])).1
        (GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2)) := fun l hl ↦ by
    have hvl : vs.getD l (MO Fc ks (m + 1)).zero =
        ((redPolyFast Fc ks m (residE (MO Fc ks m) (mcst Fc ks m) (wKC (MO Fc ks m) (ks m)) A B Cs
          (Bs.getD l ([], []))), [(MO Fc ks m).one]) : LC (m + 1)) := by
      rw [hvs]; exact NestTower.getD_map' _ Bs ([], []) _ hl
    rw [hvl]
    change T.σX m h _ / T.σX m h [(MO Fc ks m).one] = _
    rw [T.σX_one, div_one, σX, T.toPoly_redPolyFast m h.of_succ,
      toPoly_residEX DS A B Cs hcst (wKC (MO Fc ks m) (ks m)) hw]
  have h0 : (List.zipWith (fun c v ↦ algebraMap Cc (T.F (m + 1)) c * (T.MP (m + 1) h).sem v)
      βt vs).sum = 0 := by
    rw [NestTower.zipWith_sum_range _ 0 (MO Fc ks (m + 1)).zero _ _ (by simp [hβt, hlv])]
    have e : ∀ l ∈ Finset.range βt.length, algebraMap Cc (T.F (m + 1)) (βt.getD l 0) *
        (T.MP (m + 1) h).sem (vs.getD l (MO Fc ks (m + 1)).zero) =
        T.phi m (C (algebraMap Cc (T.F m) (β.getD l 0)) *
          resQX (T.MX m h) DS A B Cs (Bs.getD l ([], [])).1
            (GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2)) := fun l hl ↦ by
      have hl' : l < Bs.length := by simpa [hβt] using hl
      rw [hsemv l hl', NestTower.getD_range_map _ _ hl', map_mul, ← T.algebraMap_succ]
    rw [Finset.sum_congr rfl e, ← map_sum, show βt.length = Bs.length by simp [hβt], hres, map_zero]
  obtain ⟨γ, hγl, hγ⟩ := T.consys_complete (m + 1) h vs βt (by simp [hβt, hlv]) h0
  rw [← hU] at hγl hγ
  have hβγ : ∀ l < Bs.length, β.getD l 0 = ∑ k ∈ Finset.range U.length,
      γ.getD k 0 * algebraMap ℚ Cc ((U.getD k []).getD l 0) := fun l hl ↦ by
    have := hγ l
    rw [NestTower.getD_range_map _ _ hl, NestTower.zipWith_sum_range _ 0 [] _ _ hγl, hγl] at this
    exact this
  have hlen : (U.map f).length = U.length := List.length_map _
  have hgetD : ∀ k < U.length,
      (U.map f).getD k ([], ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero) =
      f (U.getD k []) := fun k hk ↦ NestTower.getD_map' _ _ [] _ hk
  refine ⟨γ, fun i ↦ ?_, ?_⟩
  · rw [hlen]
    have e : ∀ k ∈ Finset.range U.length, γ.getD k 0 * algebraMap ℚ Cc
        (((U.map f).getD k ([], ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero)).1.getD i 0)
        = γ.getD k 0 * algebraMap ℚ Cc
          ((vcomb n ((List.range Bs.length).map ((U.getD k []).getD · 0))
            (Bs.map Prod.fst)).getD i 0) := fun k hk ↦ by
      rw [hgetD k (Finset.mem_range.mp hk)]
    rw [Finset.sum_congr rfl e]
    by_cases hi : i < n
    · rw [hβc i]
      simp only [getD_vcomb, hi, ↓reduceIte, map_sum, map_mul, Finset.mul_sum, List.length_map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.mp hl
      rw [hβγ l hl', Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [NestTower.getD_range_map _ _ hl', NestTower.getD_map' _ _ ([], []) [] hl']
      ring
    · rw [hcn i (by omega)]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [getD_vcomb, hi, ↓reduceIte, map_zero, mul_zero]
  · set g : ℕ → T.F (m + 1) := fun l ↦ T.phi m (GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2) /
      T.σX m h Q with hg
    have hyv : y = ∑ l ∈ Finset.range Bs.length, algebraMap Cc (T.F (m + 1)) (β.getD l 0) * g l := by
      rw [eq_div_iff hQ0 |>.mpr hy, hYv, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, ← T.algebraMap_succ, hg, mul_div_assoc]
    have hsk : ∀ k < U.length, (T.M1X m h).sem (f (U.getD k [])).2 =
        ∑ l ∈ Finset.range Bs.length, (((U.getD k []).getD l 0 : ℚ) : T.F (m + 1)) * g l :=
      fun k _ ↦ by
      rw [hf]
      dsimp only
      rw [T.sem_M1X_redFastL0 m h, T.semX, σX,
        toPoly_lcombGP (T.MX m h) (mcst Fc ks m) hcst,
        zipWith_sum_getD (fun (q : ℚ) (p : GPoly (LC m)) ↦
          C (q : T.F m) * GPoly.toPoly (T.MX m h) p) 0 [] (by simp), List.length_map, map_sum,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.mp hl
      rw [NestTower.getD_range_map _ _ hl', NestTower.getD_map' _ _ ([], []) [] hl', map_mul,
        hphiq, hg, mul_div_assoc]
    rw [hlen, hyv]
    have e : ∀ k ∈ Finset.range U.length, algebraMap Cc (T.F (m + 1)) (γ.getD k 0) *
        (T.M1X m h).sem
          ((U.map f).getD k ([], ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero)).2 =
        ∑ l ∈ Finset.range Bs.length, algebraMap Cc (T.F (m + 1)) (γ.getD k 0 *
          algebraMap ℚ Cc ((U.getD k []).getD l 0)) * g l := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      rw [hgetD k hk', hsk k hk', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, hqK]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hβγ l (Finset.mem_range.mp hl), map_sum, Finset.sum_mul]

lemma prdePrimCoreFastC_mem (m : ℕ) (η v : LC m)
    (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (lim : List (LC m) → List (List ℚ × LC m))
    (fr : FRep (LC (m + 1))) (W : List (LC (m + 1))) (r : List ℚ × LC (m + 1))
    (hr : r ∈ prdePrimCoreFastC Fc ks m η v lower lim fr W) :
    let O := MO Fc ks m
    let O' := O.monomial (wKC O (ks m))
    let Wc := W.map (cleanG O)
    let D := peDX O (wKC O (ks m)) (lcmList O (Wc.map Prod.snd))
      (logPoly O false fr.logs) (logBoundC Fc ks m fr.logs)
    let F := peFX O O' (fCode O' fr) D
    let Rs := peRsX O O' Wc D
    ∃ Bs : List (List ℚ × GPoly (LC m)),
      r ∈ peOutFastC Fc ks m (wKC O (ks m)) (redPolyFast Fc ks m (peA O F Rs))
        (redPolyFast Fc ks m (peB O F Rs)) ((peCs O F Rs).map (redPolyFast Fc ks m))
        Wc.length D Bs := by
  simp only [prdePrimCoreFastC] at hr
  split at hr
  · simp at hr
  · exact ⟨_, hr⟩

theorem prdePrimCoreFastC_soundXP (m : ℕ) (h : T.Tr (m + 1)) {η : LC m} (hk : ks m = .prim η)
    (v : LC m) (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (lim : List (LC m) → List (List ℚ × LC m))
    (fr : FRep (LC (m + 1))) (W : List (LC (m + 1))) (r : List ℚ × LC (m + 1))
    (hr : r ∈ prdePrimCoreFastC Fc ks m η v lower lim fr W) :
    ((T.MP (m + 1) h).sem r.2)′ + (T.MP (m + 1) h).sem (fCode (MO Fc ks (m + 1)) fr) *
      (T.MP (m + 1) h).sem r.2 = sQ (T.MP (m + 1) h) r.1 W := by
  obtain ⟨Bs, hBs⟩ := prdePrimCoreFastC_mem m η v lower lim fr W r hr
  set O := MO Fc ks m
  set O' := O.monomial (wKC O (ks m))
  set Wc := W.map (cleanG O)
  have hWc0 : ∀ q ∈ Wc.map Prod.snd, GPoly.toPoly (T.MX m h) q ≠ 0 := fun q hq ↦ by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hq'
    intro h0; exact T.σX_cleanG_ne m h w (by rw [σX, h0, map_zero])
  obtain ⟨-, he0, -⟩ := GPolyLcm.lcmList_spec (T.MX m h) _ hWc0
  have hmon := T.peDX_monicXP m h _ (logPoly O false fr.logs) (logBoundC Fc ks m fr.logs)
    he0 (toPoly_logPoly_ne (T.MX m h) _)
  set D := peDX O (wKC O (ks m)) (lcmList O (Wc.map Prod.snd))
    (logPoly O false fr.logs) (logBoundC Fc ks m fr.logs)
  have hQ0 : T.σX m h D ≠ 0 := by
    rw [σX, Ne, map_eq_zero_iff _ (T.phi_injX m h)]; exact hmon.ne_zero
  set F := peFX O O' (fCode O' fr) D
  set Rs := peRsX O O' Wc D
  have hlCs0 : (peCs O F Rs).length = Wc.length := by simp [peCs, length_cross, Rs, peRsX]
  have hs := T.peOutFastC_soundXP m h (primShape (T.ηX m h η)) (T.wPoly_eq_ηX m h hk)
    (fCode O' fr) Wc D hQ0
    (redPolyFast Fc ks m (peA O F Rs)) (redPolyFast Fc ks m (peB O F Rs))
    ((peCs O F Rs).map (redPolyFast Fc ks m))
    (T.toPoly_redPolyFast m h.of_succ _) (T.toPoly_redPolyFast m h.of_succ _)
    (by simp [hlCs0])
    (fun i hi ↦ by
      have hi' : i < (peCs O F Rs).length := by rw [hlCs0]; exact hi
      rw [NestTower.getD_map' _ _ [] [] hi', T.toPoly_redPolyFast m h.of_succ])
    Bs r hBs
  exact hs.trans (T.sQ_cleanXP m h r.1 W)

set_option maxHeartbeats 8000000 in
theorem prdePrimCoreFastC_completeXP (m : ℕ) (h : T.Tr (m + 1)) {η : LC m} (hk : ks m = .prim η)
    (hnd : ∀ y : T.F m, y′ ≠ T.ηX m h η) (v : LC m)
    (hlv : (T.MX m h).sem η = logDeriv ((T.MX m h).sem v))
    (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (hlower : ∀ fr' : FRep (LC m), FRepOK (T.MX m h) fr' →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MX m h) ((T.MX m h).sem (fCode (MO Fc ks m) fr'))
        (lower fr'))
    (lim : List (LC m) → List (List ℚ × LC m))
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MX m h) lim)
    (fr : FRep (GPX m)) (hok : FRepOK (T.M1X m h) fr) (W : List (GPX m)) (c : List Cc)
    (hcW : ∀ i, W.length ≤ i → c.getD i 0 = 0) (y : T.F (m + 1))
    (hy : y′ + (T.M1X m h).sem (fCode ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))) fr) * y =
      sC (algebraMap Cc (T.F (m + 1))) (T.M1X m h) c W) :
    ∃ γ : List Cc,
      (∀ i, c.getD i 0 = ∑ k ∈ Finset.range
          (prdePrimCoreFastC Fc ks m η v lower lim fr W).length,
        γ.getD k 0 * algebraMap ℚ Cc (((prdePrimCoreFastC Fc ks m η v lower lim fr W).getD k
          ([], ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero)).1.getD i 0)) ∧
      y = ∑ k ∈ Finset.range (prdePrimCoreFastC Fc ks m η v lower lim fr W).length,
        algebraMap Cc (T.F (m + 1)) (γ.getD k 0) *
          (T.M1X m h).sem ((prdePrimCoreFastC Fc ks m η v lower lim fr W).getD k
            ([], ((MO Fc ks m).monomial (wKC (MO Fc ks m) (ks m))).zero)).2 := by
  classical
  have hm : T.Tr m := h.of_succ
  set O := MO Fc ks m
  set Or := O_red Fc ks m
  set wk := wKC O (ks m)
  set O' := O.monomial wk
  have hcst : ∀ q, (T.MP_red m hm).sem (mcst Fc ks m q) = (q : T.F m) := T.sem_cstX m h
  have hred : ∀ a, (T.MX m h).sem (redFastL0 Fc ks m a) = (T.MX m h).sem a :=
    T.sem_redFastL0 m hm
  have hw0 := T.toPoly_wK_DS m h (primShape (T.ηX m h η)) (T.wPoly_eq_ηX m h hk)
  have hw : GPoly.toPoly (T.MP_red m hm) (redPolyFast Fc ks m wk) =
      (primShape (T.ηX m h η)).W := by
    rw [toPoly_MP_red, T.toPoly_redPolyFast m hm]; exact hw0
  obtain ⟨Wc, hWc⟩ : ∃ Wc : List (GPX m), Wc = W.map (cleanG O) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = lcmList O (Wc.map Prod.snd) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = peDX O wk e (logPoly O false fr.logs)
      (logBoundC Fc ks m fr.logs) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = peFX O O' (fCode O' fr) D := ⟨_, rfl⟩
  obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = peRsX O O' Wc D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = redPolyFast Fc ks m (peA O F Rs) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = redPolyFast Fc ks m (peB O F Rs) := ⟨_, rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = (peCs O F Rs).map (redPolyFast Fc ks m) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (Cs.map (degG O)).foldr max 0 := ⟨_, rfl⟩
  obtain ⟨qH, hqH⟩ : ∃ qH, qH = (GPoly.divMod Or (cleanG O fr.h).1 (cleanG O fr.h).2).1 :=
    ⟨_, rfl⟩
  obtain ⟨lowF, hlowF⟩ : ∃ lowF : FRep (LC m), lowF =
      ⟨qH.getD 0 O.zero,
        (qH.getD 1 O.zero, v) :: fr.logs.map fun cw ↦ (lcC O cw.1, lcC O cw.2)⟩ := ⟨_, rfl⟩
  obtain ⟨Finf, hFinf⟩ : ∃ Finf, Finf = redFastL0 Fc ks m
      (O.mul (leadG O B) (O.inv (leadG O A))) := ⟨_, rfl⟩
  obtain ⟨lim', hlim'⟩ : ∃ lim' : List (LC m) → List (List ℚ × LC m),
      lim' = fun ws ↦ lim (ws.map (redFastL0 Fc ks m)) := ⟨_, rfl⟩
  obtain ⟨Nb, hNb⟩ : ∃ Nb, Nb = primNbXP O lim' η A B R := ⟨_, rfl⟩
  obtain ⟨alg, halg⟩ : ∃ alg, alg = (!GPoly.isZero O B && decide (degG O A < degG O B)) :=
    ⟨_, rfl⟩
  obtain ⟨bal, hbal⟩ : ∃ bal, bal = (!GPoly.isZero O B && decide (degG O A = degG O B)) :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = if alg then degG O B else degG O A := ⟨_, rfl⟩
  obtain ⟨lower', hlower'⟩ : ∃ lower' : ℕ → List (LC m) → List (List ℚ × LC m),
      lower' = fun (_ : ℕ) ws ↦
        if bal then lower (redFRepFast Fc ks m lowF) (ws.map (redFastL0 Fc ks m))
        else lim' ws ++ [([], O.one)] := ⟨_, rfl⟩
  obtain ⟨init, hinit⟩ : ∃ init, init = (List.range Wc.length).map fun i ↦
      (unitV Wc.length i, ([] : GPoly (LC m))) := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = match Nb with
      | none => init
      | some N => rdeLoop Or (mcst Fc ks m) (redPolyFast Fc ks m wk) A B Cs Wc.length δ alg
          (leadG O A) (leadG O B) lower' (N + 1) init := ⟨_, rfl⟩
  have hunf : prdePrimCoreFastC Fc ks m η v lower lim fr W =
      if (bal && !O.isZero (O.add (fCode O lowF) (O.neg Finf))) = true then []
      else peOutFastC Fc ks m wk A B Cs Wc.length D Bs := by
    subst hBs hinit hlower' hδ hbal halg hNb hlim' hFinf hlowF hqH hR hCs hB hA hRs hF hD he hWc
    rfl
  rw [hunf]
  have hAp : GPoly.toPoly (T.MX m h) A = GPoly.toPoly (T.MX m h) (peA O F Rs) := by
    rw [hA]; exact T.toPoly_redPolyFast m hm _
  have hBp : GPoly.toPoly (T.MX m h) B = GPoly.toPoly (T.MX m h) (peB O F Rs) := by
    rw [hB]; exact T.toPoly_redPolyFast m hm _
  have hlCs0 : (peCs O F Rs).length = Wc.length := by simp [peCs, length_cross, hRs, peRsX]
  have hlCs : Cs.length = Wc.length := by rw [hCs, List.length_map, hlCs0]
  have hCsp : ∀ i < Wc.length, GPoly.toPoly (T.MX m h) (Cs.getD i []) =
      GPoly.toPoly (T.MX m h) ((peCs O F Rs).getD i []) := fun i hi ↦ by
    have hi' : i < (peCs O F Rs).length := by rw [hlCs0]; exact hi
    rw [hCs, NestTower.getD_map' _ _ [] [] hi', T.toPoly_redPolyFast m hm]
  have hWc0 : ∀ q ∈ Wc, GPoly.toPoly (T.MX m h) q.2 ≠ 0 := fun q hq ↦ by
    rw [hWc] at hq
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hq
    intro h0; exact T.σX_cleanG_ne m h w (by rw [σX, h0, map_zero])
  obtain ⟨-, he0, -⟩ := GPolyLcm.lcmList_spec (T.MX m h) (Wc.map Prod.snd) (fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hWc0 q hq)
  rw [← he] at he0
  have hDm : (GPoly.toPoly (T.MX m h) D).Monic := by
    rw [hD]; exact T.peDX_monicXP m h e _ _ he0 (toPoly_logPoly_ne (T.MX m h) _)
  have hQ0 : T.σX m h D ≠ 0 := by
    rw [σX, Ne, map_eq_zero_iff _ (T.phi_injX m h)]; exact hDm.ne_zero
  have hRs2 : ∀ p ∈ Rs, T.σX m h p.2 ≠ 0 := fun p hp ↦ by
    rw [hRs] at hp
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hp
    exact T.σX_cleanG_ne m h _
  have hP : GPoly.toPoly (T.MX m h) (prodD (GPoly.mul O) [O.one] Rs) ≠ 0 := by
    have := σ_prodD_ne_zero (GPoly.mul O) [O.one] (T.σX m h) (T.σX_mul m h)
      (T.σX_one m h) _ hRs2
    intro h0; exact this (by rw [σX, h0, map_zero])
  have hF2 : GPoly.toPoly (T.MX m h) F.2 ≠ 0 := by
    rw [hF]; intro h0; exact T.σX_peFX_ne m h _ D (by rw [σX, h0, map_zero])
  have hA0 : GPoly.toPoly (T.MX m h) A ≠ 0 := by
    rw [hAp, peA, GPoly.toPoly_mul]; exact mul_ne_zero hF2 hP
  have hlW : Wc.length = W.length := by rw [hWc, List.length_map]
  have hlcA := sem_leadGXP (T.MX m h) A
  have hlcB := sem_leadGXP (T.MX m h) B
  have hFinfv : (T.MX m h).sem Finf = (GPoly.toPoly (T.MX m h) B).leadingCoeff /
      (GPoly.toPoly (T.MX m h) A).leadingCoeff := by
    rw [hFinf, hred, (T.MX m h).sem_mul, (T.MX m h).sem_inv, hlcA, hlcB, div_eq_mul_inv]
  have hd0 : GPoly.toPoly (T.MX m h) (cleanG O fr.h).2 ≠ 0 := by
    intro h0; exact T.σX_cleanG_ne m h fr.h (by rw [σX, h0, map_zero])
  have hqHeq : GPoly.toPoly (T.MX m h) qH =
      GPoly.toPoly (T.MX m h) (GPoly.divMod O (cleanG O fr.h).1 (cleanG O fr.h).2).1 := by
    rw [hqH]
    have hd1 := GPoly.divMod_spec (T.MP_red m hm) (cleanG O fr.h).1 (cleanG O fr.h).2
    have hlt1 := GPoly.divMod_degree_lt (T.MP_red m hm) (cleanG O fr.h).1 (cleanG O fr.h).2
      (by simpa only [toPoly_MP_red] using hd0)
    simp only [toPoly_MP_red] at hd1 hlt1
    exact (poly_divMod_unique hd0 hd1 hlt1
      (GPoly.divMod_spec (T.MX m h) (cleanG O fr.h).1 (cleanG O fr.h).2)
      (GPoly.divMod_degree_lt (T.MX m h) (cleanG O fr.h).1 (cleanG O fr.h).2 hd0)).1
  have hqH0 : (T.MX m h).sem (qH.getD 0 O.zero) =
      (T.MX m h).sem ((GPoly.divMod O (cleanG O fr.h).1 (cleanG O fr.h).2).1.getD 0 O.zero) := by
    rw [← coeff_toPoly_getD', ← coeff_toPoly_getD', hqHeq]
  have hqH1 : (T.MX m h).sem (qH.getD 1 O.zero) =
      (T.MX m h).sem ((GPoly.divMod O (cleanG O fr.h).1 (cleanG O fr.h).2).1.getD 1 O.zero) := by
    rw [← coeff_toPoly_getD', ← coeff_toPoly_getD', hqHeq]
  have hbalF : bal = true → FRepOK (T.MX m h) lowF ∧ (T.MX m h).sem (fCode O lowF) =
      (GPoly.toPoly (T.MX m h) B).leadingCoeff / (GPoly.toPoly (T.MX m h) A).leadingCoeff := by
    intro hb
    rw [hbal] at hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
    obtain ⟨hBz, hdeq⟩ := hb
    have hB0 : GPoly.toPoly (T.MX m h) (peB O F Rs) ≠ 0 := fun h0 ↦ by
      rw [← hBp] at h0
      rw [(GPoly.isZero_iff (T.MX m h) _).mpr h0] at hBz; exact Bool.noConfusion hBz
    rw [degG_eq (T.MX m h), degG_eq (T.MX m h), hAp, hBp] at hdeq
    obtain ⟨hok0, hval0⟩ := T.prim_balXP m h hk hnd v hlv fr hok D hDm Rs hP
      (by rw [← hF]; exact hB0) (by rw [← hF]; exact hdeq)
    rw [← hF, ← hAp, ← hBp] at hval0
    refine ⟨fun cw hcw ↦ ?_, ?_⟩
    · rw [hlowF] at hcw
      rcases List.mem_cons.mp hcw with rfl | hcw
      · simp only; rw [hqH1]; exact hok0 _ (by simp [lowFXC])
      · exact hok0 cw (by simp [lowFXC, hcw])
    · rw [hlowF, sem_fCode, logSumV, List.map_cons, List.sum_cons, hqH0, hqH1]
      have h0' := sem_fCode (T.MX m h) (lowFXC Fc ks m v fr)
      simp only [lowFXC, logSumV, List.map_cons, List.sum_cons] at h0'
      rw [← h0', hval0]
  split_ifs with hbad
  · exfalso
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad
    obtain ⟨hb, hok'⟩ := hbad
    obtain ⟨-, hv'⟩ := hbalF hb
    have : O.isZero (O.add (fCode O lowF) (O.neg Finf)) = true := by
      rw [(T.MX m h).isZero_iff, (T.MX m h).sem_add, (T.MX m h).sem_neg, hv', hFinfv,
        add_neg_cancel]
    rw [this] at hok'; exact Bool.noConfusion hok'
  have hgd : ∀ i < Wc.length, Wc.getD i O'.zero = Wc.getD i ([], []) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
  have hy' : y′ + (T.M1X m h).sem (fCode O' fr) * y =
      ∑ i ∈ Finset.range Wc.length, algebraMap Cc (T.F (m + 1)) (c.getD i 0) *
        (T.M1X m h).sem (Wc.getD i ([], [])) := by
    rw [hy, ← T.sC_cleanXP m h, ← hWc, sC]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hgd i (Finset.mem_range.mp hi)]
  obtain ⟨Yv, hYv⟩ := T.prim_denominatorXP m h hk fr hok Wc hWc0 (fun i ↦ c.getD i 0) y hy'
  rw [← he, ← hD] at hYv
  have hyQ : T.phi m Yv / T.σX m h D = y := by rw [← hYv]; field_simp
  have hid := T.pe_identityXP m h (fCode O' fr) Wc D hQ0 Yv (fun i ↦ c.getD i 0)
  rw [← hF, ← hRs, hyQ] at hid
  have hbr : y′ + (T.M1X m h).sem (fCode O' fr) * y -
      ∑ i ∈ Finset.range Wc.length, algebraMap Cc (T.F (m + 1)) (c.getD i 0) *
        (T.M1X m h).sem (Wc.getD i O'.zero) = 0 := by
    rw [hy', sub_eq_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hgd i (Finset.mem_range.mp hi)]
  rw [hbr, mul_zero] at hid
  have hpoly0 := (map_eq_zero_iff _ (T.phi_injX m h)).mp hid
  set DS := primShape (T.ηX m h η)
  have hwP : T.wPoly m = DS.W := T.wPoly_eq_ηX m h hk
  have hresC : resCX (algebraMap Cc (T.F m)) (T.MX m h) DS A B Cs c Yv = 0 := by
    unfold resCX DzX
    rw [hlCs, hAp, hBp, ← hwP, ← hpoly0]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hCsp i (Finset.mem_range.mp hi)]
  obtain ⟨r, hr⟩ : ∃ r, r = ∑ i ∈ Finset.range Cs.length,
      C (algebraMap Cc (T.F m) (c.getD i 0)) * GPoly.toPoly (T.MX m h) (Cs.getD i []) := ⟨_, rfl⟩
  have hrR : r.natDegree ≤ R := by
    rw [hr]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ natDegree_C_mul_le _ _ |>.trans ?_
    rw [hR]; exact natDegree_le_R (T.MX m h) Cs i (Finset.mem_range.mp hi)
  have heq : GPoly.toPoly (T.MX m h) A * implicitDeriv (C (T.ηX m h η)) Yv +
      GPoly.toPoly (T.MX m h) B * Yv = r := by
    rw [hr]; unfold resCX at hresC; exact sub_eq_zero.mp hresC
  have hlimSpec' : LimSpec (algebraMap Cc (T.F m)) (T.MX m h) lim' := by
    rw [hlim']; exact hlim.map_input _ _ _ hred
  have hNbs := T.prim_NbXP m h hnd lim' hlimSpec' A B hA0 Yv r R hrR heq
  rw [← hNb] at hNbs
  have hιd : ∀ κ : Cc, (algebraMap Cc (T.F m) κ)′ = 0 := T.deriv_algebraMap_Cc
  have hιrat : ∀ q : ℚ, algebraMap Cc (T.F m) (algebraMap ℚ Cc q) = (q : T.F m) :=
    fun q ↦ T.algebraMap_ratX q
  have hcCs : ∀ i, Cs.length ≤ i → c.getD i 0 = 0 := fun i hi ↦ hcW i (by omega)
  have hinit' : init = rdeInit (α := LC m) Cs.length := by rw [hinit, hlCs]; rfl
  have hstage : ∃ β : List Cc, (∀ i, c.getD i 0 = ∑ k ∈ Finset.range Bs.length,
      β.getD k 0 * algebraMap ℚ Cc ((Bs.getD k ([], [])).1.getD i 0)) ∧
      Yv = ∑ l ∈ Finset.range Bs.length, C (algebraMap Cc (T.F m) (β.getD l 0)) *
        GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2 := by
    cases hNbv : Nb with
    | none =>
      rw [hNbv] at hBs
      simp only at hBs
      have hY0 := hNbs.2 hNbv
      obtain ⟨β, hβc, -⟩ := rdeInit_completeX (algebraMap Cc (T.F m)) (M := T.MX m h) DS A B
        Cs δ 0 c hcCs Yv (by rw [hY0, natDegree_zero]) (fun d _ ↦ by rw [hresC, coeff_zero])
      rw [← hinit', ← hBs] at hβc
      refine ⟨β, hβc, ?_⟩
      rw [hY0]
      symm
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl' : l < Wc.length := by simpa [hBs, hinit] using hl
      rw [hBs, hinit, NestTower.getD_range_map _ _ hl']
      simp
    | some N =>
      rw [hNbv] at hBs
      simp only at hBs
      have hYN := hNbs.1 N hNbv
      have hge := primNb_geXP _ _ _ _ _ _ _ (hNb.symm.trans hNbv)
      rw [← halg, ← hδ] at hge
      have hC : ∀ i < Cs.length,
          (GPoly.toPoly (T.MP_red m hm) (Cs.getD i [])).natDegree ≤ N + δ := fun i hi ↦ by
        rw [toPoly_MP_red]
        exact (natDegree_le_R (T.MX m h) Cs i hi).trans (by rw [← hR]; exact hge)
      have hδ' : δ = if alg then (GPoly.toPoly (T.MX m h) B).natDegree
          else (GPoly.toPoly (T.MX m h) A).natDegree := by
        rw [hδ, degG_eq (T.MX m h), degG_eq (T.MX m h)]
      rw [← hlCs, hinit'] at hBs
      have hsh : ∀ k : ℕ, DS.sh k = 0 := fun _ ↦ rfl
      cases hag : alg with
      | true =>
        rw [hag] at hδ' halg hBs
        simp only [if_true] at hδ'
        simp only [Bool.true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at halg
        obtain ⟨hBz, hlt⟩ := halg
        rw [degG_eq (T.MX m h), degG_eq (T.MX m h)] at hlt
        have hB0 : GPoly.toPoly (T.MX m h) B ≠ 0 := fun h0 ↦ by
          rw [(GPoly.isZero_iff (T.MX m h) _).mpr h0] at hBz; exact Bool.noConfusion hBz
        obtain ⟨-, hcomp⟩ := rdeLoop_stageX (ι := algebraMap Cc (T.F m)) (M := T.MP_red m hm)
          (cst := mcst Fc ks m) (DS := DS) (A := A) (B := B) (Cl := Cs) (δ := δ) (hcst := hcst)
          (w := redPolyFast Fc ks m wk) (hw := hw) (hιd := hιd) (hιrat := hιrat)
          (by rw [toPoly_MP_red, hδ']; exact hlt.le) (by rw [toPoly_MP_red, hδ']) true
          (leadG O A) (leadG O B) lower'
          (fun _ ↦ ⟨coeff_eq_zero_of_natDegree_lt (by rw [toPoly_MP_red, hδ']; exact hlt),
            by change (T.MX m h).sem _ = _; rw [hlcB, hδ']; rfl,
            by change (T.MX m h).sem _ ≠ 0; rw [hlcB]; exact leadingCoeff_ne_zero.mpr hB0⟩)
          (fun h' ↦ by cases h') N (N + 1) (rdeInit Cs.length)
          (rdeInit_soundX (M := T.MP_red m hm) DS A B Cs δ N hC)
          (rdeInit_completeX (algebraMap Cc (T.F m)) (M := T.MP_red m hm) DS A B Cs δ N)
        rw [← hBs] at hcomp
        obtain ⟨β, hβc, hcoef⟩ := hcomp c hcCs Yv hYN (fun d _ ↦ by
          change (resCX (algebraMap Cc (T.F m)) (T.MX m h) DS A B Cs c Yv).coeff d = 0
          rw [hresC, coeff_zero])
        refine ⟨β, hβc, ?_⟩
        ext i
        rw [hcoef i (Nat.zero_le _), finset_sum_coeff]
        simp only [coeff_C_mul, toPoly_MP_red]
      | false =>
        rw [hag] at hδ' halg hBs
        simp only [Bool.false_eq_true, if_false] at hδ'
        have hBle : (GPoly.toPoly (T.MX m h) B).natDegree ≤
            (GPoly.toPoly (T.MX m h) A).natDegree := by
          by_cases hz : GPoly.isZero O B = true
          · rw [(GPoly.isZero_iff _ _).mp hz, natDegree_zero]; exact Nat.zero_le _
          · by_contra hlt
            push Not at hlt
            rw [degG_eq (T.MX m h), degG_eq (T.MX m h)] at halg
            simp [hz, hlt] at halg
        have hdiff : false = false → (T.MP_red m hm).sem (leadG O A) =
            (GPoly.toPoly (T.MP_red m hm) A).coeff δ ∧ (T.MP_red m hm).sem (leadG O A) ≠ 0 ∧
            ∀ k : ℕ, ∃ f : T.F m,
              (∀ z : T.F m, (GPoly.toPoly (T.MP_red m hm) A).coeff δ * (z′ + DS.sh k * z) +
                (GPoly.toPoly (T.MP_red m hm) B).coeff δ * z =
                  (GPoly.toPoly (T.MP_red m hm) A).coeff δ * (z′ + f * z)) ∧
              RdeSpecK (algebraMap Cc (T.F m)) (T.MP_red m hm) f (lower' k) := by
          intro _
          change (T.MX m h).sem (leadG O A) = (GPoly.toPoly (T.MX m h) A).coeff δ ∧
            (T.MX m h).sem (leadG O A) ≠ 0 ∧ _
          refine ⟨by rw [hlcA, hδ']; rfl, by rw [hlcA]; exact leadingCoeff_ne_zero.mpr hA0,
            fun k ↦ ?_⟩
          cases hbv : bal with
          | true =>
            obtain ⟨hOK, hval⟩ := hbalF hbv
            obtain ⟨hOKr, hfeqr⟩ := T.fRepOK_redFRepFast m hm lowF hOK
            have hb' := hbv
            rw [hbal] at hb'
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb'
            obtain ⟨-, hdeq⟩ := hb'
            rw [degG_eq (T.MX m h), degG_eq (T.MX m h)] at hdeq
            refine ⟨(T.MX m h).sem (fCode O (redFRepFast Fc ks m lowF)), fun z ↦ ?_, ?_⟩
            · rw [toPoly_MP_red, toPoly_MP_red, hfeqr]
              have hlA : (GPoly.toPoly (T.MX m h) A).coeff δ =
                  (GPoly.toPoly (T.MX m h) A).leadingCoeff := by rw [hδ']; rfl
              have hlB : (GPoly.toPoly (T.MX m h) B).coeff δ =
                  (GPoly.toPoly (T.MX m h) B).leadingCoeff := by rw [hδ', hdeq]; rfl
              have hA0' : (GPoly.toPoly (T.MX m h) A).leadingCoeff ≠ 0 :=
                leadingCoeff_ne_zero.mpr hA0
              rw [hlA, hlB, hval, hsh]
              field_simp
              ring
            · have hl : lower' k = fun ws ↦ lower (redFRepFast Fc ks m lowF)
                  (ws.map (redFastL0 Fc ks m)) := by
                funext ws; rw [hlower']; simp [hbv]
              rw [hl]
              change RdeSpecK (algebraMap Cc (T.F m)) (T.MX m h) _ _
              exact (hlower _ hOKr).map_input _ _ _ hred
          | false =>
            refine ⟨0, fun z ↦ ?_, ?_⟩
            · rw [toPoly_MP_red, toPoly_MP_red]
              have hBc0 : (GPoly.toPoly (T.MX m h) B).coeff δ = 0 := by
                by_cases hz : GPoly.isZero O B = true
                · rw [(GPoly.isZero_iff _ _).mp hz, coeff_zero]
                · have hne : (GPoly.toPoly (T.MX m h) B).natDegree ≠
                      (GPoly.toPoly (T.MX m h) A).natDegree := by
                    intro hdeq
                    rw [hbal, degG_eq (T.MX m h), degG_eq (T.MX m h)] at hbv
                    simp [hz, hdeq] at hbv
                  rw [hδ']; exact coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hBc0, hsh]; ring
            · have hl : lower' k = fun ws ↦ lim' ws ++ [([], O.one)] := by
                funext ws; rw [hlower']; simp [hbv]
              rw [hl]
              change RdeSpecK (algebraMap Cc (T.F m)) (T.MX m h) 0 _
              exact rdeSpec_of_limSpec (algebraMap Cc (T.F m)) (T.MX m h) lim' hlimSpec'
                (fun y hy ↦ T.const_F y hy)
        obtain ⟨-, hcomp⟩ := rdeLoop_stageX (ι := algebraMap Cc (T.F m)) (M := T.MP_red m hm)
          (cst := mcst Fc ks m) (DS := DS) (A := A) (B := B) (Cl := Cs) (δ := δ) (hcst := hcst)
          (w := redPolyFast Fc ks m wk) (hw := hw) (hιd := hιd) (hιrat := hιrat)
          (by rw [toPoly_MP_red, hδ']) (by rw [toPoly_MP_red, hδ']; exact hBle) false
          (leadG O A) (leadG O B) lower' (fun h' ↦ by cases h') hdiff N (N + 1)
          (rdeInit Cs.length) (rdeInit_soundX (M := T.MP_red m hm) DS A B Cs δ N hC)
          (rdeInit_completeX (algebraMap Cc (T.F m)) (M := T.MP_red m hm) DS A B Cs δ N)
        rw [← hBs] at hcomp
        obtain ⟨β, hβc, hcoef⟩ := hcomp c hcCs Yv hYN (fun d _ ↦ by
          change (resCX (algebraMap Cc (T.F m)) (T.MX m h) DS A B Cs c Yv).coeff d = 0
          rw [hresC, coeff_zero])
        refine ⟨β, hβc, ?_⟩
        ext i
        rw [hcoef i (Nat.zero_le _), finset_sum_coeff]
        simp only [coeff_C_mul, toPoly_MP_red]
  obtain ⟨β, hβc, hYvs⟩ := hstage
  have hres' : ∑ l ∈ Finset.range Bs.length, C (algebraMap Cc (T.F m) (β.getD l 0)) *
      resQX (T.MX m h) DS A B Cs (Bs.getD l ([], [])).1
        (GPoly.toPoly (T.MX m h) (Bs.getD l ([], [])).2) = 0 := by
    have := resC_combX (algebraMap Cc (T.F m)) (M := T.MX m h) DS A B Cs hιd hιrat Bs c β hβc 0
    rw [add_zero, ← hYvs, hresC, show LopX (T.MX m h) DS A B 0 = 0 by simp [LopX, DzX],
      add_zero] at this
    exact this.symm
  exact T.peOutFastC_completeXP m h DS hwP A B Cs Wc.length D hQ0 Bs c
    (fun i hi ↦ hcW i (by omega)) β hβc Yv hYvs hres' y hYv

theorem prdePrimFastC_spec (m : ℕ) (hM : T.MixHyp (m + 1)) {η : LC m} (hk : ks m = .prim η)
    (v : LC m) (hv : (T.MX m hM.tr).sem v ≠ 0)
    (hlv : (T.MX m hM.tr).sem η = logDeriv ((T.MX m hM.tr).sem v))
    (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (hlower : ∀ fr' : FRep (LC m), FRepOK (T.MX m hM.tr) fr' →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MX m hM.tr) ((T.MX m hM.tr).sem (fCode (MO Fc ks m) fr'))
        (lower fr'))
    (lim : List (LC m) → List (List ℚ × LC m))
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MX m hM.tr) lim)
    (fr : FRep (LC (m + 1))) (hok : FRepOK (T.MP (m + 1) hM.tr) fr) :
    RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hM.tr)
      ((T.MP (m + 1) hM.tr).sem (fCode (MO Fc ks (m + 1)) fr))
      (prdePrimFastC Fc ks m η v lower lim fr) := by
  obtain ⟨hokr, hfeq⟩ := T.fRepOK_redFRepFast (m + 1) hM.tr fr hok
  rw [← hfeq]
  have hcore : RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hM.tr)
      ((T.MP (m + 1) hM.tr).sem (fCode (MO Fc ks (m + 1)) (redFRepFast Fc ks (m + 1) fr)))
      (prdePrimCoreFastC Fc ks m η v lower lim (redFRepFast Fc ks (m + 1) fr)) :=
    ⟨fun W r hr ↦ T.prdePrimCoreFastC_soundXP m hM.tr hk v lower lim _ W r hr,
     fun W c hc y hy ↦ T.prdePrimCoreFastC_completeXP m hM.tr hk
       (MixHyp.ndX T hM (Nat.lt_succ_self m) hk hM.tr) v hlv lower hlower lim hlim _ hokr W c hc
       y hy⟩
  exact hcore.map_input _ _ (redFastL0 Fc ks (m + 1)) (T.sem_redFastL0 (m + 1) hM.tr)

theorem prdeExpFastC_spec (m : ℕ) (hM : T.MixHyp (m + 1)) {a : LC m} (hk : ks m = .exp a)
    (hc2 : ∀ u ∈ mrel Fc ks m ((MO Fc ks m).deriv a :: gensDC Fc ks m), u.getD 0 0 = 0)
    (lower : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (hlower : ∀ fr' : FRep (LC m), FRepOK (T.MX m hM.tr) fr' →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MX m hM.tr) ((T.MX m hM.tr).sem (fCode (MO Fc ks m) fr'))
        (lower fr'))
    (fr : FRep (LC (m + 1))) (hok : FRepOK (T.MP (m + 1) hM.tr) fr) :
    RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hM.tr)
      ((T.MP (m + 1) hM.tr).sem (fCode (MO Fc ks (m + 1)) fr))
      (prdeExpFastC Fc ks m a lower fr) := by
  have hm : T.Tr m := hM.tr.of_succ
  obtain ⟨hokr, hfeq⟩ := T.fRepOK_redFRepFast (m + 1) hM.tr fr hok
  rw [← hfeq]
  have hlower' : ∀ fr' : FRep (LC m), FRepOK (T.MX m hM.tr) fr' →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MX m hM.tr) ((T.MX m hM.tr).sem (fCode (MO Fc ks m) fr'))
        (fun ws ↦ lower (redFRepFast Fc ks m fr') (ws.map (redFastL0 Fc ks m))) := fun fr' hok' ↦ by
    obtain ⟨hok'r, hfeq'⟩ := T.fRepOK_redFRepFast m hm fr' hok'
    rw [← hfeq']
    exact (hlower _ hok'r).map_input _ _ (redFastL0 Fc ks m) (T.sem_redFastL0 m hm)
  have hcore := T.prdeExpX_spec m hM hk hc2 _ hlower' (redFRepFast Fc ks (m + 1) fr) hokr
  exact (hcore.map_input _ _ (redFastL0 Fc ks (m + 1)) (T.sem_redFastL0 (m + 1) hM.tr)).map_output
    _ _ (redFastL0 Fc ks (m + 1)) (T.sem_redFastL0 (m + 1) hM.tr)

theorem expLimStepFastC_spec (m : ℕ) (h : T.Tr (m + 1)) {a : LC m} (hk : ks m = .exp a)
    (hhom : ∀ j : ℤ, j ≠ 0 → ∀ e : T.F m, e ≠ 0 → e′ + (j : T.F m) * T.bX m h a * e ≠ 0)
    (lim : List (LC m) → List (List ℚ × LC m))
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MX m h) lim)
    (rde : LC m → List (LC m) → List (List ℚ × LC m))
    (hrde : ∀ f : LC m,
      RdeSpecK (algebraMap Cc (T.F m)) (T.MX m h) ((T.MX m h).sem f)′ (rde f)) :
    LimSpec (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) h)
      (expLimStepFastC Fc ks m a lim rde) := by
  have hm : T.Tr m := h.of_succ
  have hlim' : LimSpec (algebraMap Cc (T.F m)) (T.MX m h)
      (fun ws ↦ lim (ws.map (redFastL0 Fc ks m))) :=
    hlim.map_input _ _ (redFastL0 Fc ks m) (T.sem_redFastL0 m hm)
  have hrde' : ∀ f : LC m, RdeSpecK (algebraMap Cc (T.F m)) (T.MX m h) ((T.MX m h).sem f)′
      (fun ws ↦ rde (redFastL0 Fc ks m f) (ws.map (redFastL0 Fc ks m))) := fun f ↦ by
    have hf : ((T.MX m h).sem f)′ = ((T.MX m h).sem (redFastL0 Fc ks m f))′ :=
      congrArg Differential.deriv (T.sem_redFastL0 m hm f).symm
    rw [hf]
    exact (hrde (redFastL0 Fc ks m f)).map_input _ _ (redFastL0 Fc ks m) (T.sem_redFastL0 m hm)
  have hcore := T.expLimStepX_spec m h hk hhom _ hlim' _ hrde'
  exact (hcore.map_input _ _ (redFastL0 Fc ks (m + 1)) (T.sem_redFastL0 (m + 1) h)).map_output
    _ _ (redFastL0 Fc ks (m + 1)) (T.sem_redFastL0 (m + 1) h)

theorem primLimStepFastC_spec (m : ℕ) (h : T.Tr (m + 1)) {η : LC m} (hk : ks m = .prim η)
    (hnd : ∀ y : T.F m, y′ ≠ T.ηX m h η)
    (lim : List (LC m) → List (List ℚ × LC m))
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MX m h) lim) :
    LimSpec (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) h)
      (primLimStepFastC Fc ks m η lim) := by
  have hm : T.Tr m := h.of_succ
  have hlim' := hlim.map_input _ _ (redFastL0 Fc ks m) (T.sem_redFastL0 m hm)
  have hcore := T.primLimStep_spec m h hk hnd _ hlim'
  exact (hcore.map_input _ _ (redFastL0 Fc ks (m + 1)) (T.sem_redFastL0 (m + 1) h)).map_output
    _ _ (redFastL0 Fc ks (m + 1)) (T.sem_redFastL0 (m + 1) h)

/-- The fast solver specifications at level `k`. -/
structure MSpecsFast (lv : (m : ℕ) → LC m) (k : ℕ) : Prop where
  hyp : T.MixHyp k
  rde : ∀ fr : FRep (LC k), FRepOK (T.MP k hyp.tr) fr →
    RdeSpecK (algebraMap Cc (T.F k)) (T.MP k hyp.tr) ((T.MP k hyp.tr).sem (fCode (MO Fc ks k) fr))
      (prdeFastC Fc ks lv k fr)
  lim : LimSpec (algebraMap Cc (T.F k)) (T.MP k hyp.tr) (paramLimFastC Fc ks lv k)

/-- **All the fast specifications hold at every certified level below the height.** -/
theorem mspecsFast (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) : ∀ k, k ≤ T.n → certC Fc ks lv k = true → T.MSpecsFast lv k
  | 0, _, _ => ⟨T.mixHyp_zero, fun fr hok ↦ T.prde0FastC_spec hmon hdeg _ fr hok,
      T.paramLim0FastC_spec hmon hdeg _⟩
  | k + 1, hkn, hc => by
    rw [certX_succ, Bool.and_eq_true] at hc
    have IH := mspecsFast hmon hdeg lv k (by omega) hc.1
    have hM := T.mixHyp_succ lv k IH.hyp (by omega) IH.lim hc.2
    have hrdeD := T.rde_deriv_of IH.hyp.tr (prdeFastC Fc ks lv k) IH.rde
    rcases hk : ks k with η | a
    · obtain ⟨hv, hlv⟩ := T.certLevel_prim hk IH.hyp.tr hc.2
      have hv' : (T.MX k hM.tr).sem (redFastL0 Fc ks k (lv k)) ≠ 0 := by
        rw [T.sem_redFastL0 k IH.hyp.tr]; exact hv
      have hlv' : (T.MX k hM.tr).sem η =
          logDeriv ((T.MX k hM.tr).sem (redFastL0 Fc ks k (lv k))) := by
        rw [T.sem_redFastL0 k IH.hyp.tr]; exact hlv
      have hnd := MixHyp.ndX T hM (Nat.lt_succ_self k) hk hM.tr
      refine ⟨hM, fun fr hok ↦ ?_, ?_⟩
      · have e : prdeFastC Fc ks lv (k + 1) fr =
            prdePrimFastC Fc ks k η (redFastL0 Fc ks k (lv k)) (prdeFastC Fc ks lv k)
              (paramLimFastC Fc ks lv k) fr := by
          funext W; simp only [prdeFastC, hk]
        rw [e]
        exact T.prdePrimFastC_spec k hM hk _ hv' hlv' _ IH.rde _ IH.lim fr hok
      · have e : paramLimFastC Fc ks lv (k + 1) =
            primLimStepFastC Fc ks k η (paramLimFastC Fc ks lv k) := by
          funext W; simp only [paramLimFastC, hk]
        rw [e]
        exact T.primLimStepFastC_spec k hM.tr hk hnd _ IH.lim
    · have hc2 := certLevel_exp hk hc.2
      have hhom := MixHyp.homX T hM (Nat.lt_succ_self k) hk hM.tr
      refine ⟨hM, fun fr hok ↦ ?_, ?_⟩
      · have e : prdeFastC Fc ks lv (k + 1) fr =
            prdeExpFastC Fc ks k a (prdeFastC Fc ks lv k) fr := by
          funext W; simp only [prdeFastC, hk]
        rw [e]
        exact T.prdeExpFastC_spec k hM hk hc2 _ IH.rde fr hok
      · have e : paramLimFastC Fc ks lv (k + 1) =
            expLimStepFastC Fc ks k a (paramLimFastC Fc ks lv k)
              (fun h ↦ prdeFastC Fc ks lv k ⟨h, []⟩) := by
          funext W; simp only [paramLimFastC, hk]
        rw [e]
        exact T.expLimStepFastC_spec k hM.tr hk hhom _ IH.lim _ hrdeD

/-! #### Fast Chain, RDE Witness, and `stepMWFast` / `elMWFast` Soundness & Completeness -/

lemma mchainStepFastW_sound (m : ℕ) (h : T.Tr m)
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MP m h) (paramLimFastC Fc ks lv m))
    (η a Q : LC m) (j : ℕ) (Q' : LC m) (γ : ℚ)
    (hs : mchainStepFastW Fc ks lv m η a Q j = some (Q', γ)) :
    ((T.MP m h).sem Q')′ + (γ : T.F m) * (T.MP m h).sem η =
      (T.MP m h).sem (mchainRHS Fc ks m η a Q j) := by
  set M := T.MP m h
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hr0 := List.find?_some hr
  simp only [decide_eq_true_eq] at hr0
  have hmem := List.mem_of_find?_eq_some hr
  have hsd := hlim.sound _ r hmem
  rw [sQ] at hsd
  simp only [List.length_cons, List.length_nil, zero_add, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, List.getD_cons_zero, List.getD_cons_succ,
    T.sem_redFastL0 m h] at hsd
  set r0 := r.1.getD 0 0
  set r1 := r.1.getD 1 0
  have hq : (r0 : T.F m) ≠ 0 := by exact_mod_cast hr0
  rw [T.sem_redFastL0 m h, M.sem_mul, T.sem_mcst, Derivation.leibniz, T.deriv_ratCast, hsd]
  simp only [smul_eq_mul, mul_zero, add_zero]
  push_cast
  field_simp
  ring

theorem mchainFastW_sound (m : ℕ) (h : T.Tr m)
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MP m h) (paramLimFastC Fc ks lv m))
    (η : LC m) (Λ : GPoly (LC m)) :
    ∀ (j : ℕ) (Q R : LC m) (Pl : GPoly (LC m)),
      mchainFastW Fc ks lv m η Λ j Q = some (R, Pl) →
      Pl.length = j + 2 ∧
      (∀ i, 1 ≤ i → i ≤ j → ((T.MP m h).sem (Pl.getD i (MO Fc ks m).zero))′ +
          ((i + 1 : ℕ) : T.F m) * (T.MP m h).sem η *
            (T.MP m h).sem (Pl.getD (i + 1) (MO Fc ks m).zero) =
          (T.MP m h).sem (Λ.getD i (MO Fc ks m).zero)) ∧
      (∃ q : ℚ, (T.MP m h).sem (Pl.getD (j + 1) (MO Fc ks m).zero) = (T.MP m h).sem Q + q) ∧
      (T.MP m h).sem (Pl.getD 1 (MO Fc ks m).zero) = (T.MP m h).sem R ∧
      (T.MP m h).sem (Pl.getD 0 (MO Fc ks m).zero) = 0 := by
  set M := T.MP m h
  set z := (MO Fc ks m).zero
  intro j
  induction j with
  | zero =>
    intro Q R Pl hc
    simp only [mchainFastW, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨rfl, fun i h1 h2 ↦ by omega, ⟨0, by simp⟩, rfl, M.sem_zero⟩
  | succ j ih =>
    intro Q R Pl hc
    simp only [mchainFastW] at hc
    obtain ⟨p, hp, hR⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨⟨R0, Pl0⟩, hR0, he⟩ := Option.map_eq_some_iff.mp hR
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hlen, hrec, ⟨q, hq⟩, hP1, hP0⟩ := ih p.1 R0 Pl0 hR0
    have hγ := T.mchainStepFastW_sound m h hlim η _ Q (j + 1) p.1 p.2 hp
    rw [T.sem_mchainRHS] at hγ
    set topC := redFastL0 Fc ks m ((MO Fc ks m).add Q (mcst Fc ks m (p.2 / (j + 2 : ℕ))))
    have hlt : ∀ i, i < j + 2 → (Pl0 ++ [topC]).getD i z = Pl0.getD i z := fun i hi ↦ by
      rw [List.getD_append _ _ _ _ (by omega)]
    have htop : (Pl0 ++ [topC]).getD (j + 2) z = topC := by
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]; rfl
    have htopv : M.sem topC = M.sem Q + ((p.2 / (j + 2 : ℕ) : ℚ) : T.F m) := by
      simp only [topC, T.sem_redFastL0 m h, M.sem_add, T.sem_mcst]
    refine ⟨by simp [hlen], fun i h1 h2 ↦ ?_, ⟨p.2 / (j + 2 : ℕ), by rw [htop, htopv]⟩,
      by rw [hlt 1 (by omega)]; exact hP1, by rw [hlt 0 (by omega)]; exact hP0⟩
    by_cases hij : i ≤ j
    · rw [hlt i (by omega), hlt (i + 1) (by omega)]
      exact hrec i h1 hij
    · have hi : i = j + 1 := by omega
      subst hi
      rw [hlt (j + 1) (by omega), htop, htopv, hq, Derivation.map_add, T.deriv_ratCast, add_zero]
      have hj2 : ((j + 2 : ℕ) : T.F m) ≠ 0 := by exact_mod_cast (by omega : j + 2 ≠ 0)
      have hγ' : (M.sem p.1)′ = M.sem (Λ.getD (j + 1) z) -
          ((j + 1 + 1 : ℕ) : T.F m) * M.sem η * M.sem Q - (p.2 : T.F m) * M.sem η := by
        rw [← hγ]; ring
      rw [hγ']
      push_cast at hj2 ⊢
      field_simp
      ring

theorem mchainFastW_complete (m : ℕ) (h : T.Tr m)
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MP m h) (paramLimFastC Fc ks lv m))
    (η : LC m) (hnd : ∀ y : T.F m, y′ ≠ (T.MP m h).sem η)
    (Λ : GPoly (LC m)) (p : ℕ → T.F m) :
    ∀ (j : ℕ), (∀ i, 1 ≤ i → i ≤ j →
        (p i)′ + ((i + 1 : ℕ) : T.F m) * (T.MP m h).sem η * p (i + 1) =
          (T.MP m h).sem (Λ.getD i (MO Fc ks m).zero)) →
      ∀ Q : LC m, (p (j + 1) - (T.MP m h).sem Q)′ = 0 →
      ∃ R Pl, mchainFastW Fc ks lv m η Λ j Q = some (R, Pl) ∧
        (p 1 - (T.MP m h).sem R)′ = 0 := by
  classical
  set M := T.MP m h
  intro j
  induction j with
  | zero =>
    intro _ Q hQ
    exact ⟨Q, [(MO Fc ks m).zero, Q], rfl, hQ⟩
  | succ j ih =>
    intro hrec Q hQ
    obtain ⟨κ, hκ⟩ := T.const_F _ hQ
    set f := mchainRHS Fc ks m η (Λ.getD (j + 1) (MO Fc ks m).zero) Q (j + 1)
    set f' := redFastL0 Fc ks m f
    set η' := redFastL0 Fc ks m η
    set sols := paramLimFastC Fc ks lv m [f', η']
    have hpj : (p (j + 1))′ = sC (algebraMap Cc (T.F m)) M [1, -(((j + 2 : ℕ) : Cc)) * κ]
        [f', η'] := by
      rw [sC]
      simp only [List.length_cons, List.length_nil, zero_add, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton, List.getD_cons_zero, List.getD_cons_succ,
        f', η', T.sem_redFastL0 m h, f, T.sem_mchainRHS]
      have := hrec (j + 1) (by omega) le_rfl
      have hp2 : p (j + 1 + 1) = M.sem Q + algebraMap Cc (T.F m) κ := by rw [← hκ]; ring
      rw [hp2] at this
      simp only [map_one, one_mul, map_mul, map_neg, map_natCast]
      rw [show ((j + 1 + 1 : ℕ) : T.F m) = ((j + 2 : ℕ) : T.F m) by push_cast; ring] at this ⊢
      linear_combination this
    obtain ⟨β, hβ1, -⟩ := hlim.complete [f', η'] [1, -(((j + 2 : ℕ) : Cc)) * κ]
      (fun i hi ↦ by
        rcases i with _ | _ | i
        · simp at hi
        · simp at hi
        · rfl) (p (j + 1)) hpj
    have h1 := hβ1 0
    simp only [List.getD_cons_zero] at h1
    have hex : ∃ r ∈ sols, r.1.getD 0 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero fun l hl ↦ by
        have : (sols.getD l ([], (MO Fc ks m).zero)).1.getD 0 0 = 0 := hall _ (by
          rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]; exact List.getElem_mem _)
        rw [this, map_zero, mul_zero]] at h1
      exact one_ne_zero h1
    obtain ⟨r, hr⟩ : ∃ r, sols.find? (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = some r := by
      obtain ⟨r, hrm, hr0⟩ := hex
      exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨r, hrm, by simpa using hr0⟩)
    set Q' := redFastL0 Fc ks m ((MO Fc ks m).mul (mcst Fc ks m (r.1.getD 0 0)⁻¹) r.2)
    set γ := -(r.1.getD 1 0 / r.1.getD 0 0)
    have hstep : mchainStepFastW Fc ks lv m η (Λ.getD (j + 1) (MO Fc ks m).zero) Q (j + 1) =
        some (Q', γ) := by
      simp only [mchainStepFastW]
      change (sols.find? _).map _ = _
      rw [hr]; rfl
    have hγ := T.mchainStepFastW_sound m h hlim η _ Q (j + 1) Q' γ hstep
    have hd : (p (j + 1) - M.sem Q')′ =
        (algebraMap Cc (T.F m) (-(((j + 2 : ℕ) : Cc)) * κ) + (γ : T.F m)) * M.sem η := by
      have e1 : (p (j + 1))′ = M.sem f +
          algebraMap Cc (T.F m) (-(((j + 2 : ℕ) : Cc)) * κ) * M.sem η := by
        rw [hpj, sC]
        simp only [List.length_cons, List.length_nil, zero_add, Finset.sum_range_succ,
          Finset.range_one, Finset.sum_singleton, List.getD_cons_zero, List.getD_cons_succ,
          map_one, one_mul, f', η', T.sem_redFastL0 m h]
      rw [Derivation.map_sub, e1, ← hγ]; ring
    set cc := algebraMap Cc (T.F m) (-(((j + 2 : ℕ) : Cc)) * κ) + (γ : T.F m) with hcc
    by_cases h0 : cc = 0
    · rw [h0, zero_mul] at hd
      obtain ⟨R, Pl, hR, hR1⟩ := ih (fun i h1 h2 ↦ hrec i h1 (by omega)) Q' hd
      refine ⟨R, Pl ++ [redFastL0 Fc ks m ((MO Fc ks m).add Q (mcst Fc ks m (γ / (j + 2 : ℕ))))],
        ?_, hR1⟩
      simp only [mchainFastW, hstep, Option.bind_some, hR, Option.map_some]
    · exfalso
      apply hnd ((p (j + 1) - M.sem Q') / cc)
      have hc' : cc′ = 0 := by
        rw [hcc, Derivation.map_add, T.deriv_algebraMap_Cc, T.deriv_ratCast, add_zero]
      rw [Derivation.leibniz_div, hc', hd]
      simp only [smul_eq_mul, mul_zero, sub_zero]
      field_simp

lemma rdeSolFastM_sound (m : ℕ) (h : T.Tr m)
    (hrde : ∀ fr : FRep (LC m), FRepOK (T.MP m h) fr →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MP m h) ((T.MP m h).sem (fCode (MO Fc ks m) fr))
        (prdeFastC Fc ks lv m fr))
    (hc f y : LC m) (hy : rdeSolFastM Fc ks lv m hc f = some y) :
    ((T.MP m h).sem y)′ + ((T.MP m h).sem hc)′ * (T.MP m h).sem y = (T.MP m h).sem f := by
  classical
  set M := T.MP m h
  have hs : RdeSpecK (algebraMap Cc (T.F m)) M (M.sem hc)′ (prdeFastC Fc ks lv m ⟨hc, []⟩) := by
    have := hrde ⟨hc, []⟩ (fun cw hcw ↦ by simp at hcw)
    rwa [sem_fCode, logSumV, List.map_nil, List.sum_nil, add_zero] at this
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hy
  have hr0 := List.find?_some hr
  simp only [decide_eq_true_eq] at hr0
  have hsd := hs.sound [f] r (List.mem_of_find?_eq_some hr)
  rw [sQ] at hsd
  simp only [List.length_cons, List.length_nil, zero_add, Finset.range_one,
    Finset.sum_singleton, List.getD_cons_zero] at hsd
  have hq : ((r.1.getD 0 0 : ℚ) : T.F m) ≠ 0 := by exact_mod_cast hr0
  rw [T.sem_redFastL0 m h, M.sem_mul, T.sem_mcst, Derivation.leibniz, T.deriv_ratCast]
  simp only [smul_eq_mul, mul_zero, add_zero]
  rw [Rat.cast_inv]
  field_simp
  linear_combination hsd

lemma rdeSolFastM_complete (m : ℕ) (h : T.Tr m)
    (hrde : ∀ fr : FRep (LC m), FRepOK (T.MP m h) fr →
      RdeSpecK (algebraMap Cc (T.F m)) (T.MP m h) ((T.MP m h).sem (fCode (MO Fc ks m) fr))
        (prdeFastC Fc ks lv m fr))
    (hc f : LC m) (hex : ∃ y : T.F m, y′ + ((T.MP m h).sem hc)′ * y = (T.MP m h).sem f) :
    ∃ y0, rdeSolFastM Fc ks lv m hc f = some y0 := by
  classical
  set M := T.MP m h
  have hs : RdeSpecK (algebraMap Cc (T.F m)) M (M.sem hc)′ (prdeFastC Fc ks lv m ⟨hc, []⟩) := by
    have := hrde ⟨hc, []⟩ (fun cw hcw ↦ by simp at hcw)
    rwa [sem_fCode, logSumV, List.map_nil, List.sum_nil, add_zero] at this
  obtain ⟨y, hy⟩ := hex
  obtain ⟨β, hβ, -⟩ := hs.complete [f] [1] (fun i hi ↦ by
    rcases i with _ | i
    · simp at hi
    · rfl) y (by rw [hy, sC]; simp)
  have h1 := hβ 0
  rw [List.getD_cons_zero] at h1
  set sols := prdeFastC Fc ks lv m ⟨hc, []⟩ [f]
  have hex0 : ∃ r ∈ sols, r.1.getD 0 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have : (sols.getD k ([], (MO Fc ks m).zero)).1.getD 0 0 = 0 := hall _ (by
        rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk')
      rw [this, map_zero, mul_zero]] at h1
    exact one_ne_zero h1
  obtain ⟨r, hrm, hr0⟩ := hex0
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨r, hrm, by simpa using hr0⟩)
  exact ⟨_, by simp only [rdeSolFastM]; change (sols.find? _).map _ = _; rw [hr']; rfl⟩

/-- `LevelOK` implies the difference `q - c0` has an elementary integral in every elementary
extension of `L`. -/
lemma LevelOK.hei_sub {m : ℕ} {w : LevelW m} {q : LC (m + 1)} {c0 : LC m}
    (hw : T.LevelOK m w q c0) (hm : T.Tr m) (hmn : m < T.n) :
    HasElementaryIntegralIn (T.ev (m + 1) q - T.ev m c0) := by
  obtain ⟨heq, ht, hsep, hst, hdeg, hr, hT⟩ := hw hm
  have hsub : T.ev (m + 1) q - T.ev m c0 =
      (aeval (T.ts m) (GPoly.toPoly (T.MP m hm) w.gn) /
        aeval (T.ts m) (GPoly.toPoly (T.MP m hm) w.gd) +
        aeval (T.ts m) (GPoly.toPoly (T.MP m hm) w.pc) / T.ts m ^ w.kk)′ +
      aeval (T.ts m) (GPoly.toPoly (T.MP m hm) w.b) /
        aeval (T.ts m) (GPoly.toPoly (T.MP m hm) w.s) := by
    rw [heq]; ring
  rw [hsub]
  refine (hasElementaryIntegralIn_deriv _).add ?_
  rcases hkm : ks m with η | a
  · refine hasElementaryIntegralIn_of_residueTest (F := T.F m) (T.ts m)
      (T.ηeK m hm (ks m)).1 (T.ηeK m hm (ks m)).2 ht 1 one_ne_zero ?_
      (GPoly.toPoly (T.MP m hm) w.s) (GPoly.toPoly (T.MP m hm) w.b)
      (GPoly.toPoly (T.MP m hm) w.r) hsep hst hdeg hr hT
    simp [ηeK, hkm, logDeriv]
  · refine hasElementaryIntegralIn_of_residueTest (F := T.F m) (T.ts m)
      (T.ηeK m hm (ks m)).1 (T.ηeK m hm (ks m)).2 ht (T.ts m) (T.hts0 m hmn a hkm) ?_
      (GPoly.toPoly (T.MP m hm) w.s) (GPoly.toPoly (T.MP m hm) w.b)
      (GPoly.toPoly (T.MP m hm) w.r) hsep hst hdeg hr hT
    have ht0 := T.hts0 m hmn a hkm
    rw [logDeriv, T.ht m hmn, hkm]
    change (T.ev m a)′ * T.ts m / T.ts m = algebraMap (T.F m) L ((T.MP m hm).sem a)′
    rw [mul_div_assoc, div_self ht0, mul_one, ← T.sem_MP m hm a]
    rfl

/-- Every valid witness `T.ValidW m q w` certifies `HasElementaryIntegralIn (T.ev m q)`. -/
lemma ValidW.hei : ∀ {m : ℕ}, m ≤ T.n → T.Tr m → ∀ {q : LC m} {w : ADW m},
    T.ValidW m q w → HasElementaryIntegralIn (T.ev m q)
  | 0, _, _, _, _, ⟨heq, hIn⟩ => heq ▸ hIn
  | m + 1, hmn, htr, q, w, ⟨c0, hL, hV⟩ => by
    have h1 := T.hei_sub hL htr.of_succ (by omega)
    have h2 := ValidW.hei (by omega) htr.of_succ hV
    have heq : T.ev (m + 1) q = (T.ev (m + 1) q - T.ev m c0) + T.ev m c0 := by ring
    rw [heq]
    exact h1.add h2

set_option maxHeartbeats 4000000 in
lemma levelOK_primFast (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hmn : m < T.n) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hkη : ks m = .prim η)
    (qq : LC (m + 1)) (hz : ¬GPoly.isZero (MO Fc ks m) (qq : GFrac (LC m)).2 = true)
    (w : GPoly (LC m)) (hwdef : w = redPolyFast Fc ks m (wKC (MO Fc ks m) (.prim η)))
    (hh : GPoly.HermiteResult (LC m)) (hhe : hh = hermiteFast Fc ks m w (qq : GFrac (LC m)).1
      (qq : GFrac (LC m)).2)
    (qr : GPoly (LC m) × GPoly (LC m)) (hqre : qr = divModFast Fc ks m hh.b hh.s)
    (r : GPoly (LC m)) (hre : r = residuePolyFast Fc ks m w qr.2 hh.s)
    (hres : residueCheckWith (O_red Fc ks m) hh.s r = true)
    (Q1 : LC m) (P : GPoly (LC m))
    (hch : mchainFastW Fc ks lv m η qr.1 qr.1.length (MO Fc ks m).zero = some (Q1, P)) :
    T.LevelOK m ⟨hh.gn, hh.gd, P, 0, qr.2, hh.s, r⟩ qq
      (redFastL0 Fc ks m (mconst Fc ks m η qr.1 Q1)) := by
  classical
  intro hk
  have MS := T.mspecsFast hmon hdeg lv (m + 1) (by omega) hc
  have MSk := T.mspecsFast hmon hdeg lv m (by omega) (certC_le hc m (by omega))
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have htr : Transcendental (T.F m) (T.ts m) := hTr m (by omega)
  have hsemM : ∀ a, (((T.MP m hk).sem a : T.F m) : L) = T.ev m a := T.sem_MP m hk
  have haev : ∀ p, aeval (T.ts m) (GPoly.toPoly (T.MP m hk) p) = T.evP m p :=
    T.aeval_toPoly (T.MP m hk) hsemM
  have hvalq : T.ev (m + 1) qq = aeval (T.ts m) (GPoly.toPoly (T.MP m hk) (qq : GFrac (LC m)).1) /
      aeval (T.ts m) (GPoly.toPoly (T.MP m hk) (qq : GFrac (LC m)).2) := by
    rw [haev, haev]; rfl
  set O := MO Fc ks m
  set M := T.MP m hk
  set t := T.ts m
  set ηv := M.sem η
  set A := (qq : GFrac (LC m)).1
  set D := (qq : GFrac (LC m)).2
  have ht' : t′ = algebraMap (T.F m) L ηv := by
    rw [T.ht m hmn, hkη]; exact (hsemM η).symm
  have hD0 : GPoly.toPoly M D ≠ 0 := fun h0 ↦ hz ((GPoly.isZero_iff M _).mpr h0)
  have hWp : GPoly.toPoly M w = C ηv := by
    rw [hwdef, T.toPoly_redPolyFast m hk]; simp [wKC, ηv]
  have hw : t′ = aeval t (C ηv) := by rw [aeval_C, ht']
  letI := algebraAdjoinSimple (F := T.F m) t
  letI dP : Differential (T.F m)[X] := polynomialOfDeriv (C ηv)
  letI : Differential (T.F m)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  haveI hFR : IsFractionRing (T.F m)[X] (T.F m)⟮t⟯ := isFractionRing_adjoin_simple t htr
  haveI hDAL : DifferentialAlgebra (T.F m)[X] (T.F m)⟮t⟯ := differentialAlgebra_adjoin_simple t _ hw
  have hD : ∀ P : (T.F m)[X], P′ = implicitDeriv (GPoly.toPoly M w) P := fun P ↦ by
    rw [hWp]; rfl
  have hφ : ∀ P : (T.F m)[X], (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ P) : (T.F m)⟮t⟯) : L) =
      aeval t P := fun P ↦ algebraMap_adjoinSimple t P
  have hinjt : ∀ P : (T.F m)[X], aeval t P = 0 → P = 0 := fun P h ↦
    transcendental_iff.mp htr P h
  have hnormAll : ∀ p : (T.F m)[X], Irreducible p → ¬p ∣ p′ := fun p hp h ↦
    T.normal_prim m htr hkη p hp (by rw [T.wPoly_prim hmn hkη, ← T.sem_MP_F]; exact h)
  have hnormal : ∀ p : (T.F m)[X], Irreducible p → p ∣ GPoly.toPoly M D →
      ¬p ∣ implicitDeriv (GPoly.toPoly M w) p := fun p hp _ h ↦ hnormAll p hp (by rwa [hD p])
  obtain ⟨hid, hsq, -⟩ := T.hermiteFast_sound_in m hk w A D hD0 hnormal (K1 := (T.F m)⟮t⟯) hD
  rw [← hhe] at hid hsq
  set Sd := GPoly.toPoly M hh.s with hSd
  have hS0 : Sd ≠ 0 := hsq.ne_zero
  have hsep : Sd.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hdm := T.divModFast_spec m hk hh.b hh.s
  have hdeglt := T.divModFast_degree_lt m hk hh.b hh.s hS0
  rw [← hqre] at hdm hdeglt
  have hcop0 : IsCoprime Sd′ Sd := isCoprime_deriv_of_squarefree hsq fun p hp _ ↦ hnormAll p hp
  have hcop : IsCoprime (implicitDeriv (GPoly.toPoly M w) Sd) Sd := by rw [← hD Sd]; exact hcop0
  have hr := T.residuePolyFast_spec m hk w qr.2 hh.s hS0 hcop
  rw [← hre] at hr
  have hidd : implicitDeriv (GPoly.toPoly M w) Sd = mapCoeffs Sd + C ηv * derivative Sd := by
    rw [hWp, implicitDeriv, Derivation.add_apply, Derivation.smul_apply]; rfl
  have hst : aeval t Sd ≠ 0 := fun h0 ↦ hS0 (hinjt _ h0)
  have hT : Sd ∣ residueTest (GPoly.toPoly M r) Sd :=
    (residueCheckWith_iff (T.MP_red m hk) hh.s r hS0).mp hres
  set Pq := GPoly.toPoly M qr.1
  set Pr := GPoly.toPoly M qr.2
  set g : L := (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gn) /
    algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gd) : (T.F m)⟮t⟯)) : L) with hg
  have hgv : g = aeval t (GPoly.toPoly M hh.gn) / aeval t (GPoly.toPoly M hh.gd) := by
    rw [hg, IntermediateField.coe_div, hφ, hφ]
  have hform : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
      g′ + (aeval t Pq + aeval t Pr / aeval t Sd) := by
    have hid' : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
        g′ + aeval t (GPoly.toPoly M hh.b) / aeval t Sd := by
      have := congrArg Subtype.val hid
      rw [IntermediateField.coe_add, IntermediateField.coe_div, IntermediateField.coe_div, hφ, hφ,
        hφ, hφ] at this
      exact this
    rw [hid', hdm, map_add, map_mul, ← hSd]; field_simp
  have hcoefF : ∀ j, Pq.coeff j = M.sem (qr.1.getD j O.zero) := fun j ↦
    Tower.NestP.coeff_toPoly_getD' M qr.1 j
  have hcoef : ∀ j, ((Pq.coeff j : T.F m) : L) = T.ev m (qr.1.getD j O.zero) := fun j ↦ by
    rw [hcoefF, hsemM]
  obtain ⟨hPlen, hPrec, ⟨q0, hq0⟩, hP1, hP0⟩ :=
    T.mchainFastW_sound m hk MSk.lim η qr.1 qr.1.length O.zero Q1 P hch
  set Pv : ℕ → L := fun i ↦ ((M.sem (P.getD i O.zero) : T.F m) : L) with hPv
  have htop : (Pv (qr.1.length + 1))′ = 0 := by
    simp only [hPv]
    rw [← MTower.coe_deriv, hq0, Derivation.map_add, T.deriv_ratCast, add_zero, M.sem_zero,
      Derivation.map_zero]; rfl
  have hsum := prim_sum_deriv t (ηv : L) ht' (fun i ↦ T.ev m (qr.1.getD i O.zero)) Pv qr.1.length
    (fun i h1 h2 ↦ by
      have := congrArg Subtype.val (hPrec i h1 h2)
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
        MTower.coe_deriv, hsemM (qr.1.getD i O.zero)] at this
      simp only [hPv]; push_cast at this ⊢; exact this) htop
  have hA' : aeval t Pq =
      ∑ i ∈ Finset.range (qr.1.length + 1), T.ev m (qr.1.getD i O.zero) * t ^ i := by
    rw [aeval_eq_sum_range' (n := qr.1.length + 1) (by
      have : Pq.natDegree ≤ qr.1.length := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoefF, List.getD_eq_default _ _ (by exact_mod_cast hN.le), M.sem_zero]
      omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, ← hcoef i]; rfl
  have hPpoly : aeval t (GPoly.toPoly M P) =
      ∑ j ∈ Finset.range (qr.1.length + 1), Pv (j + 1) * t ^ (j + 1) := by
    have hcP : ∀ j, (GPoly.toPoly M P).coeff j = M.sem (P.getD j O.zero) := fun j ↦
      Tower.NestP.coeff_toPoly_getD' M P j
    rw [aeval_eq_sum_range' (n := qr.1.length + 2) (by
      have : (GPoly.toPoly M P).natDegree ≤ qr.1.length + 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcP, List.getD_eq_default _ _ (by omega), M.sem_zero]
      omega), Finset.sum_range_succ']
    have h0 : (GPoly.toPoly M P).coeff 0 = 0 := by rw [hcP]; exact hP0
    rw [h0, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, hcP]; rfl
  have hc0 : T.ev m (redFastL0 Fc ks m (mconst Fc ks m η qr.1 Q1)) =
      T.ev m (qr.1.getD 0 O.zero) - (ηv : L) * Pv 1 := by
    rw [T.ev_redFastL0 m hk, ← hsemM, T.sem_mconst, AddSubgroupClass.coe_sub,
      IntermediateField.coe_mul, hsemM (qr.1.getD 0 O.zero)]
    have : Pv 1 = ((M.sem Q1 : T.F m) : L) := congrArg Subtype.val hP1
    rw [this]
  refine ⟨?_, T.ts_deriv_ηe m hk hmn, hsep, hst, hdeglt, ?_, hT⟩
  · rw [hvalq, hform, ← hgv]
    simp only [pow_zero, div_one, Derivation.map_add]
    rw [hPpoly, hsum, hc0, hA']; ring
  · simp only [ηeK, hkη, map_zero, zero_mul, add_zero]
    rwa [hidd] at hr

set_option maxHeartbeats 8000000 in
lemma levelOK_expFast (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hmn : m < T.n) (hc : certC Fc ks lv (m + 1) = true) {a : LC m} (hka : ks m = .exp a)
    (qq : LC (m + 1)) (hz : ¬GPoly.isZero (MO Fc ks m) (qq : GFrac (LC m)).2 = true)
    (w : GPoly (LC m)) (hwdef : w = redPolyFast Fc ks m (wKC (MO Fc ks m) (.exp a)))
    (sp : GPoly (LC m) × GPoly (LC m) × ℕ × GPoly (LC m))
    (hspe : sp = expSplitFast Fc ks m (qq : GFrac (LC m)).1 (qq : GFrac (LC m)).2)
    (hh : GPoly.HermiteResult (LC m))
    (hhe : hh = hermiteFast Fc ks m w sp.1 sp.2.2.2)
    (qr : GPoly (LC m) × GPoly (LC m)) (hqre : qr = divModFast Fc ks m hh.b hh.s)
    (Λc : GPoly (LC m)) (hΛe : Λc = redPolyFast Fc ks m (GPoly.add (MO Fc ks m)
      (GPoly.mul (MO Fc ks m) qr.1 (GPoly.monomial (MO Fc ks m) sp.2.2.1 (MO Fc ks m).one))
      sp.2.1))
    (r : GPoly (LC m)) (hre : r = residuePolyFast Fc ks m w qr.2 hh.s)
    (hres : residueCheckWith (O_red Fc ks m) hh.s r = true)
    (ys : List (LC m))
    (hys : (List.range (Λc.length + sp.2.2.1 + 1)).mapM (fun j ↦
      if j = sp.2.2.1 then some (MO Fc ks m).zero
      else rdeSolFastM Fc ks lv m
        (redFastL0 Fc ks m ((MO Fc ks m).mul (mcst Fc ks m ((j : ℚ) - sp.2.2.1)) a))
        (Λc.getD j (MO Fc ks m).zero)) = some ys) :
    T.LevelOK m ⟨hh.gn, hh.gd, ys, sp.2.2.1, qr.2, hh.s, r⟩ qq
      (redFastL0 Fc ks m (Λc.getD sp.2.2.1 (MO Fc ks m).zero)) := by
  classical
  intro hk
  have MS := T.mspecsFast hmon hdeg lv (m + 1) (by omega) hc
  have MSk := T.mspecsFast hmon hdeg lv m (by omega) (certC_le hc m (by omega))
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have htr : Transcendental (T.F m) (T.ts m) := hTr m (by omega)
  have hsemM : ∀ c, (((T.MP m hk).sem c : T.F m) : L) = T.ev m c := T.sem_MP m hk
  have haev : ∀ p, aeval (T.ts m) (GPoly.toPoly (T.MP m hk) p) = T.evP m p :=
    T.aeval_toPoly (T.MP m hk) hsemM
  have hvalq : T.ev (m + 1) qq = aeval (T.ts m) (GPoly.toPoly (T.MP m hk) (qq : GFrac (LC m)).1) /
      aeval (T.ts m) (GPoly.toPoly (T.MP m hk) (qq : GFrac (LC m)).2) := by
    rw [haev, haev]; rfl
  set O := MO Fc ks m
  set M := T.MP m hk
  set t := T.ts m
  set η : T.F m := (M.sem a)′
  set A := (qq : GFrac (LC m)).1
  set D := (qq : GFrac (LC m)).2
  have ht0 : t ≠ 0 := T.hts0 m hmn a hka
  have htraw : t′ = (T.ev m a)′ * t := by rw [T.ht m hmn, hka]; rfl
  have hηE : algebraMap (T.F m) L η = (T.ev m a)′ := by rw [← hsemM a]; rfl
  have ht' : t′ = algebraMap (T.F m) L η * t := by rw [htraw, hηE]
  have hD0 : GPoly.toPoly M D ≠ 0 := fun h0 ↦ hz ((GPoly.isZero_iff M _).mpr h0)
  have hWp : GPoly.toPoly M w = C η * X := by
    rw [hwdef, T.toPoly_redPolyFast m hk]
    simp only [wKC, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
    rw [M.sem_zero, M.sem_deriv, C_0, zero_add, mul_comm]
  have hWT : C η * X = T.wPoly m := by rw [T.wPoly_exp hmn hka, ← T.sem_MP_F]
  have hw : t′ = aeval t (C η * X) := by rw [map_mul, aeval_C, aeval_X, ht']
  letI := algebraAdjoinSimple (F := T.F m) t
  letI dP : Differential (T.F m)[X] := polynomialOfDeriv (C η * X)
  letI : Differential (T.F m)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  haveI hFR : IsFractionRing (T.F m)[X] (T.F m)⟮t⟯ := isFractionRing_adjoin_simple t htr
  haveI hDAL : DifferentialAlgebra (T.F m)[X] (T.F m)⟮t⟯ := differentialAlgebra_adjoin_simple t _ hw
  have hD : ∀ P : (T.F m)[X], P′ = implicitDeriv (GPoly.toPoly M w) P := fun P ↦ by
    rw [hWp]; rfl
  have hφ : ∀ P : (T.F m)[X], (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ P) : (T.F m)⟮t⟯) : L) =
      aeval t P := fun P ↦ algebraMap_adjoinSimple t P
  have hinjt : ∀ P : (T.F m)[X], aeval t P = 0 → P = 0 := fun P h ↦
    transcendental_iff.mp htr P h
  obtain ⟨hsp1, hsp2, hsp3⟩ := T.expSplitFast_spec m hk A D hD0
  rw [← hspe] at hsp1 hsp2 hsp3
  set kk := sp.2.2.1
  have hd₁0 : GPoly.toPoly M sp.2.2.2 ≠ 0 := fun h ↦ hD0 (by rw [hsp2, h, mul_zero])
  have hnormal : ∀ p : (T.F m)[X], Irreducible p → p ∣ GPoly.toPoly M sp.2.2.2 →
      ¬p ∣ implicitDeriv (GPoly.toPoly M w) p := fun p hp hpd ↦ by
    rw [hWp, hWT]; exact T.normal_exp m htr hka p hp (fun hX ↦ hsp3 (hX.trans hpd))
  obtain ⟨hid, hsq, hsdvd⟩ :=
    T.hermiteFast_sound_in m hk w sp.1 sp.2.2.2 hd₁0 hnormal (K1 := (T.F m)⟮t⟯) hD
  rw [← hhe] at hid hsq hsdvd
  set Sd := GPoly.toPoly M hh.s with hSd
  have hS0 : Sd ≠ 0 := hsq.ne_zero
  have hsep : Sd.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hdm := T.divModFast_spec m hk hh.b hh.s
  have hdeglt := T.divModFast_degree_lt m hk hh.b hh.s hS0
  rw [← hqre] at hdm hdeglt
  have hΛpoly : GPoly.toPoly M Λc = GPoly.toPoly M qr.1 * X ^ kk + GPoly.toPoly M sp.2.1 := by
    rw [hΛe, T.toPoly_redPolyFast m hk, GPoly.toPoly_add, GPoly.toPoly_mul,
      GPoly.toPoly_monomial, M.sem_one, C_1, one_mul]
  have hcop0 : IsCoprime Sd′ Sd :=
    isCoprime_deriv_of_squarefree hsq fun p hp hpS ↦ by
      rw [hD p]; exact hnormal p hp (hpS.trans hsdvd)
  have hcop : IsCoprime (implicitDeriv (GPoly.toPoly M w) Sd) Sd := by rw [← hD Sd]; exact hcop0
  have hr := T.residuePolyFast_spec m hk w qr.2 hh.s hS0 hcop
  rw [← hre] at hr
  have hidd : implicitDeriv (GPoly.toPoly M w) Sd = mapCoeffs Sd + C η * X * derivative Sd := by
    rw [hWp, implicitDeriv, Derivation.add_apply, Derivation.smul_apply]; rfl
  have hst : aeval t Sd ≠ 0 := fun h0 ↦ hS0 (hinjt _ h0)
  have hT : Sd ∣ residueTest (GPoly.toPoly M r) Sd :=
    (residueCheckWith_iff (T.MP_red m hk) hh.s r hS0).mp hres
  set Λ := GPoly.toPoly M Λc
  set g : L := (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gn) /
    algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gd) : (T.F m)⟮t⟯)) : L) with hg
  have hgv : g = aeval t (GPoly.toPoly M hh.gn) / aeval t (GPoly.toPoly M hh.gd) := by
    rw [hg, IntermediateField.coe_div, hφ, hφ]
  have hid' : aeval t (GPoly.toPoly M sp.1) / aeval t (GPoly.toPoly M sp.2.2.2) =
      g′ + aeval t (GPoly.toPoly M hh.b) / aeval t Sd := by
    have := congrArg Subtype.val hid
    rw [IntermediateField.coe_add, IntermediateField.coe_div, IntermediateField.coe_div, hφ, hφ,
      hφ, hφ] at this
    exact this
  have htk : t ^ kk ≠ 0 := pow_ne_zero _ ht0
  have hd₁' : aeval t (GPoly.toPoly M sp.2.2.2) ≠ 0 := fun h0 ↦ hd₁0 (hinjt _ h0)
  have hform : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
      g′ + aeval t Λ / t ^ kk + aeval t (GPoly.toPoly M qr.2) / aeval t Sd := by
    have hA : aeval t (GPoly.toPoly M A) =
        aeval t (GPoly.toPoly M sp.1) * t ^ kk +
          aeval t (GPoly.toPoly M sp.2.1) * aeval t (GPoly.toPoly M sp.2.2.2) := by
      rw [← hsp1]; simp only [map_add, map_mul, map_pow, aeval_X]
    have hDd : aeval t (GPoly.toPoly M D) = t ^ kk * aeval t (GPoly.toPoly M sp.2.2.2) := by
      rw [hsp2]; simp only [map_mul, map_pow, aeval_X]
    have hb : aeval t (GPoly.toPoly M hh.b) =
        aeval t (GPoly.toPoly M qr.1) * aeval t Sd + aeval t (GPoly.toPoly M qr.2) := by
      rw [hdm, map_add, map_mul]
    have hΛe' : aeval t Λ = aeval t (GPoly.toPoly M qr.1) * t ^ kk +
        aeval t (GPoly.toPoly M sp.2.1) := by
      rw [hΛpoly]; simp only [map_add, map_mul, map_pow, aeval_X]
    calc aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D)
        = aeval t (GPoly.toPoly M sp.1) / aeval t (GPoly.toPoly M sp.2.2.2) +
          aeval t (GPoly.toPoly M sp.2.1) / t ^ kk := by rw [hA, hDd]; field_simp
      _ = g′ + aeval t (GPoly.toPoly M hh.b) / aeval t Sd +
          aeval t (GPoly.toPoly M sp.2.1) / t ^ kk := by rw [hid']
      _ = _ := by rw [hb, hΛe']; field_simp; ring
  have hcoef : ∀ j, Λ.coeff j = M.sem (Λc.getD j O.zero) := fun j ↦
    Tower.NestP.coeff_toPoly_getD' M Λc j
  set B := Λc.length + kk + 1
  obtain ⟨hyslen, hyspec⟩ := mapM_some_spec _ O.zero (List.range B) ys hys
  rw [List.length_range] at hyslen
  set yv : ℕ → L := fun j ↦ ((M.sem (ys.getD j O.zero) : T.F m) : L) with hyv
  have hysol : ∀ j, j < B → (yv j)′ + ((j : L) - kk) * (T.ev m a)′ * yv j =
      if j = kk then 0 else T.ev m (Λc.getD j O.zero) := by
    intro j hj
    have := hyspec j (by simpa using hj)
    simp only [List.getElem_range] at this
    by_cases hjk : j = kk
    · rw [if_pos hjk] at this ⊢
      have h0 : ys.getD j O.zero = O.zero := (Option.some.inj this).symm
      simp only [hyv, h0, M.sem_zero, ZeroMemClass.coe_zero, Derivation.map_zero, mul_zero,
        add_zero]
    · rw [if_neg hjk] at this ⊢
      have hs := T.rdeSolFastM_sound m hk MSk.rde _ _ _ this
      rw [T.sem_redFastL0 m hk, M.sem_mul, T.sem_mcst, Derivation.leibniz, T.deriv_ratCast] at hs
      simp only [smul_eq_mul, mul_zero, add_zero] at hs
      have := congrArg Subtype.val hs
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
        MTower.coe_deriv, MTower.coe_deriv, hsemM, hsemM] at this
      simp only [hyv]
      rw [hsemM (Λc.getD j O.zero)] at this
      rw [← this, hsemM]
      push_cast; ring
  have hpoly : (aeval t (GPoly.toPoly M ys) / t ^ kk)′ =
      aeval t Λ / t ^ kk - T.ev m (redFastL0 Fc ks m (Λc.getD kk O.zero)) := by
    rw [T.ev_redFastL0 m hk]
    have hcY : ∀ j, (GPoly.toPoly M ys).coeff j = M.sem (ys.getD j O.zero) := fun j ↦
      Tower.NestP.coeff_toPoly_getD' M ys j
    have hYsum : aeval t (GPoly.toPoly M ys) = ∑ j ∈ Finset.range B, yv j * t ^ j := by
      rw [aeval_eq_sum_range' (n := B) (by
        have : (GPoly.toPoly M ys).natDegree ≤ ys.length - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [hcY, List.getD_eq_default _ _ (by omega), M.sem_zero]
        omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, hcY]; rfl
    have hΛsum : aeval t Λ = ∑ j ∈ Finset.range B, T.ev m (Λc.getD j O.zero) * t ^ j := by
      rw [aeval_eq_sum_range' (n := B) (by
        have : Λ.natDegree ≤ Λc.length := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [hcoef, List.getD_eq_default _ _ (by exact_mod_cast hN.le), M.sem_zero]
        omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, hcoef, ← hsemM]; rfl
    have hkB : kk ∈ Finset.range B := Finset.mem_range.mpr (by omega)
    rw [hYsum, hΛsum, Finset.sum_div, Finset.sum_div, map_sum]
    rw [← Finset.add_sum_erase _ _ hkB, ← Finset.add_sum_erase _ _ hkB]
    have hkt : T.ev m (Λc.getD kk O.zero) * t ^ kk / t ^ kk = T.ev m (Λc.getD kk O.zero) := by
      field_simp
    have hfirst : (yv kk * t ^ kk / t ^ kk)′ = 0 := by
      rw [deriv_mono_div ht0 htraw, hysol kk (by omega), if_pos rfl, zero_mul, zero_div]
    rw [hfirst, hkt, zero_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ kk := Finset.ne_of_mem_erase hj
    have hjB : j < B := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    rw [deriv_mono_div ht0 htraw, hysol j hjB, if_neg hjk]
  refine ⟨?_, T.ts_deriv_ηe m hk hmn, hsep, hst, hdeglt, ?_, hT⟩
  · rw [hvalq, hform, ← hgv, Derivation.map_add, hpoly]; ring
  · simp only [ηeK, hka, map_zero, C_0, zero_add]; rwa [hidd] at hr

lemma stepMWFast_levelOK (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hmT : m < T.n) (hc1 : certC Fc ks lv (m + 1) = true) (q : LC (m + 1)) (c : LC m)
    (lw : LevelW m) (hs : stepMWFast Fc ks lv m q = .inr (c, lw)) : T.LevelOK m lw q c := by
  unfold stepMWFast at hs
  dsimp only at hs
  split_ifs at hs with hz
  cases hkm : ks m with
  | prim η =>
    simp only [hkm] at hs
    split_ifs at hs with hr
    split at hs
    · cases hs
    · rename_i Q1 P hch
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact T.levelOK_primFast hmon hdeg m hmT hc1 hkm q hz _ rfl _ rfl _ rfl _ rfl
        (by simpa using hr) Q1 P hch
  | exp a =>
    simp only [hkm] at hs
    split_ifs at hs with hr
    split at hs
    · cases hs
    · rename_i ys hys
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact T.levelOK_expFast hmon hdeg m hmT hc1 hkm q hz _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
        (by simpa using hr) ys hys

set_option maxHeartbeats 8000000 in
/-- **Necessity of `stepMWFast`**: when `stepMWFast` returns `.inl (some none)` at a certified
top level `m + 1`, the integrand has no elementary integral. -/
lemma stepMWFast_none_top (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) (hgen : ∀ z : L, z ∈ T.F (m + 1)) (qq : LC (m + 1))
    (hs : stepMWFast Fc ks lv m qq = .inl (some none)) :
    ¬HasElementaryIntegral (T.ev (m + 1) qq) := by
  classical
  have hcK : certC Fc ks lv m = true := certC_le hc m (by omega)
  have MS := T.mspecsFast hmon hdeg lv (m + 1) (by omega) hc
  have MSk := T.mspecsFast hmon hdeg lv m (by omega) hcK
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hk : T.Tr m := hTr.of_succ
  have hmn : m < T.n := by omega
  have htr : Transcendental (T.F m) (T.ts m) := hTr m (by omega)
  have hsemM : ∀ c, (((T.MP m hk).sem c : T.F m) : L) = T.ev m c := T.sem_MP m hk
  have haev : ∀ p, aeval (T.ts m) (GPoly.toPoly (T.MP m hk) p) = T.evP m p :=
    T.aeval_toPoly (T.MP m hk) hsemM
  have hvalq : T.ev (m + 1) qq = aeval (T.ts m) (GPoly.toPoly (T.MP m hk) (qq : GFrac (LC m)).1) /
      aeval (T.ts m) (GPoly.toPoly (T.MP m hk) (qq : GFrac (LC m)).2) := by
    rw [haev, haev]; rfl
  have hgenK : IntermediateField.adjoin (T.F m) {T.ts m} = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ (T.mem_F_succ).mp (hgen z)
  set O := MO Fc ks m
  set M := T.MP m hk
  set t := T.ts m
  set A := (qq : GFrac (LC m)).1
  set D := (qq : GFrac (LC m)).2
  unfold stepMWFast at hs
  dsimp only at hs
  split_ifs at hs with hz
  · cases hs
  have hD0 : GPoly.toPoly M D ≠ 0 := fun h0 ↦ hz ((GPoly.isZero_iff M _).mpr h0)
  have hinjt : ∀ P : (T.F m)[X], aeval t P = 0 → P = 0 := fun P h ↦
    transcendental_iff.mp htr P h
  cases hkm : ks m with
  | prim η =>
    simp only [hkm] at hs
    set ηv := M.sem η
    set w := redPolyFast Fc ks m (wKC O (.prim η))
    set hh := hermiteFast Fc ks m w A D
    set qr := divModFast Fc ks m hh.b hh.s
    set r := residuePolyFast Fc ks m w qr.2 hh.s
    have ht' : t′ = algebraMap (T.F m) L ηv := by rw [T.ht m hmn, hkm]; exact (hsemM η).symm
    have hWp : GPoly.toPoly M w = C ηv := by
      rw [T.toPoly_redPolyFast m hk]; simp [wKC, ηv]
    have hw : t′ = aeval t (C ηv) := by rw [aeval_C, ht']
    letI := algebraAdjoinSimple (F := T.F m) t
    letI dP : Differential (T.F m)[X] := polynomialOfDeriv (C ηv)
    letI : Differential (T.F m)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
    haveI hFR : IsFractionRing (T.F m)[X] (T.F m)⟮t⟯ := isFractionRing_adjoin_simple t htr
    haveI hDAL : DifferentialAlgebra (T.F m)[X] (T.F m)⟮t⟯ :=
      differentialAlgebra_adjoin_simple t _ hw
    have hD : ∀ P : (T.F m)[X], P′ = implicitDeriv (GPoly.toPoly M w) P := fun P ↦ by
      rw [hWp]; rfl
    have hφ : ∀ P : (T.F m)[X], (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ P) : (T.F m)⟮t⟯) : L) =
        aeval t P := fun P ↦ algebraMap_adjoinSimple t P
    have hnormAll : ∀ p : (T.F m)[X], Irreducible p → ¬p ∣ p′ := fun p hp h ↦
      T.normal_prim m htr hkm p hp (by rw [T.wPoly_prim hmn hkm, ← T.sem_MP_F]; exact h)
    have hnormal : ∀ p : (T.F m)[X], Irreducible p → p ∣ GPoly.toPoly M D →
        ¬p ∣ implicitDeriv (GPoly.toPoly M w) p := fun p hp _ h ↦ hnormAll p hp (by rwa [hD p])
    obtain ⟨hid, hsq, -⟩ := T.hermiteFast_sound_in m hk w A D hD0 hnormal (K1 := (T.F m)⟮t⟯) hD
    set Sd := GPoly.toPoly M hh.s
    have hS0 : Sd ≠ 0 := hsq.ne_zero
    have hsep : Sd.Separable := PerfectField.separable_iff_squarefree.mpr hsq
    have hdm := T.divModFast_spec m hk hh.b hh.s
    have hdeglt := T.divModFast_degree_lt m hk hh.b hh.s hS0
    have hcop : IsCoprime (implicitDeriv (GPoly.toPoly M w) Sd) Sd := by
      rw [← hD Sd]; exact isCoprime_deriv_of_squarefree hsq fun p hp _ ↦ hnormAll p hp
    have hr := T.residuePolyFast_spec m hk w qr.2 hh.s hS0 hcop
    have hidd : implicitDeriv (GPoly.toPoly M w) Sd = mapCoeffs Sd + C ηv * derivative Sd := by
      rw [hWp, implicitDeriv, Derivation.add_apply, Derivation.smul_apply]; rfl
    have hr' : Sd ∣ GPoly.toPoly M r * (mapCoeffs Sd + C ηv * derivative Sd) -
        GPoly.toPoly M qr.2 := by rwa [hidd] at hr
    have hst : aeval t Sd ≠ 0 := fun h0 ↦ hS0 (hinjt _ h0)
    set g : L := (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gn) /
      algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gd) : (T.F m)⟮t⟯)) : L)
    set Pq := GPoly.toPoly M qr.1
    set Pr := GPoly.toPoly M qr.2
    have hform : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
        g′ + (aeval t Pq + aeval t Pr / aeval t Sd) := by
      have hid' : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
          g′ + aeval t (GPoly.toPoly M hh.b) / aeval t Sd := by
        have := congrArg Subtype.val hid
        rw [IntermediateField.coe_add, IntermediateField.coe_div, IntermediateField.coe_div, hφ,
          hφ, hφ, hφ] at this
        exact this
      rw [hid', hdm, map_add, map_mul]; field_simp
    intro hf
    rw [hvalq] at hf
    have h1 : HasElementaryIntegral (aeval t Pq + aeval t Pr / aeval t Sd) := by
      have := hf.sub_in (hasElementaryIntegralIn_deriv g)
      rwa [hform, add_sub_cancel_left] at this
    have hT : Sd ∣ residueTest (GPoly.toPoly M r) Sd := by
      obtain ⟨E, _, _, _, _, hE1, gE, hgE⟩ := h1
      haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
      obtain ⟨TE, -, hTEts, -, hTEmem⟩ := T.exists_lift E
      have htrE : Transcendental (TE.F m) (algebraMap L E t) := by
        have := (TE.mspecs hmon hdeg lv (m + 1) (by omega) hc).hyp.tr m (by omega)
        rwa [hTEts] at this
      exact residue_of_lift_prim (F₀ := T.F m) t hgenK ηv ht' Pq Pr Sd (GPoly.toPoly M r) hsq hr'
        E hE1 gE hgE hst (TE.F m) (TE.derivClosed m) (fun f ↦ hTEmem m _ f.2) htrE
    have hrc : residueCheckWith (O_red Fc ks m) hh.s r = true :=
      (residueCheckWith_iff (T.MP_red m hk) hh.s r hS0).mpr hT
    split_ifs at hs with hbad
    · rw [hrc] at hbad; exact Bool.noConfusion hbad
    have hlogIn : HasElementaryIntegralIn (aeval t Pr / aeval t Sd) :=
      hasElementaryIntegralIn_of_residueTest t ηv 0
        (by rw [ht', map_zero, zero_mul, add_zero]) 1 one_ne_zero
        (by rw [map_zero]; simp [logDeriv]) Sd Pr (GPoly.toPoly M r) hsep hst hdeglt
        (by rwa [C_0, zero_mul, add_zero]) hT
    have h2 : HasElementaryIntegral (aeval t Pq) := by
      have := h1.sub_in hlogIn
      rwa [add_sub_cancel_right] at this
    have hcoefF : ∀ j, Pq.coeff j = M.sem (qr.1.getD j O.zero) := fun j ↦
      Tower.NestP.coeff_toPoly_getD' M qr.1 j
    have hcoef : ∀ j, ((Pq.coeff j : T.F m) : L) = T.ev m (qr.1.getD j O.zero) := fun j ↦ by
      rw [hcoefF, hsemM]
    have hdq : Pq.natDegree ≤ qr.1.length := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hcoefF, List.getD_eq_default _ _ (by exact_mod_cast hN.le), M.sem_zero]
    obtain ⟨E2, _, _, _, _, hE2, g2, hg2⟩ := h2
    haveI : CharZero E2 := charZero_of_injective_algebraMap (algebraMap L E2).injective
    obtain ⟨TE, -, hTEts, hTEev, hTEmem⟩ := T.exists_lift E2
    have MSE := TE.mspecsFast hmon hdeg lv (m + 1) (by omega) hc
    have MSEk := TE.mspecsFast hmon hdeg lv m (by omega) hcK
    have hTEk : TE.Tr m := MSEk.hyp.tr
    have htrE : Transcendental (TE.F m) (algebraMap L E2 t) := by
      have := MSE.hyp.tr m (by omega)
      rwa [hTEts] at this
    obtain ⟨p, hpF, hrec, htop, -⟩ := poly_of_lift_prim t hgenK ηv ht' Pq qr.1.length hdq E2 hE2
      g2 hg2 (TE.F m) (TE.derivClosed m) (fun f ↦ hTEmem m _ f.2) htrE
    set p' : ℕ → TE.F m := fun i ↦ ⟨p i, hpF i⟩
    have hsemE : ∀ a, (((TE.MP m hTEk).sem a : TE.F m) : E2) = algebraMap L E2 (T.ev m a) :=
      fun a ↦ by rw [TE.sem_MP, hTEev]
    have hηE : (((TE.MP m hTEk).sem η : TE.F m) : E2) =
        algebraMap L E2 (algebraMap (T.F m) L ηv) := by rw [hsemE, ← hsemM]; rfl
    have hrec' : ∀ i, 1 ≤ i → i ≤ qr.1.length → (p' i)′ + ((i + 1 : ℕ) : TE.F m) *
        (TE.MP m hTEk).sem η * p' (i + 1) = (TE.MP m hTEk).sem (qr.1.getD i O.zero) := by
      intro i h1 _
      apply Subtype.ext
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
        MTower.coe_deriv, hηE, hsemE, ← hcoef i]
      have := hrec i h1; push_cast at this ⊢; exact this
    have hQ0 : (p' (qr.1.length + 1) - (TE.MP m hTEk).sem O.zero)′ = 0 := by
      rw [(TE.MP m hTEk).sem_zero, sub_zero]
      exact Subtype.ext (by rw [MTower.coe_deriv]; exact htop)
    have hndE : ∀ y : TE.F m, y′ ≠ (TE.MP m hTEk).sem η := fun y hy ↦
      MSE.hyp.nd m (by omega) η hkm y (by rw [hy, TE.sem_MP_F])
    obtain ⟨R, Pl, hR, -⟩ :=
      TE.mchainFastW_complete m hTEk MSEk.lim η hndE qr.1 p' qr.1.length hrec' O.zero hQ0
    change (match mchainFastW Fc ks lv m η qr.1 qr.1.length O.zero with
      | none => _ | some _ => _) = _ at hs
    rw [hR] at hs
    cases hs
  | exp a =>
    simp only [hkm] at hs
    set η : T.F m := (M.sem a)′
    set w := redPolyFast Fc ks m (wKC O (.exp a))
    set sp := expSplitFast Fc ks m A D
    set kk := sp.2.2.1
    set hh := hermiteFast Fc ks m w sp.1 sp.2.2.2
    set qr := divModFast Fc ks m hh.b hh.s
    set Λc := redPolyFast Fc ks m (GPoly.add O (GPoly.mul O qr.1 (GPoly.monomial O kk O.one)) sp.2.1)
    set r := residuePolyFast Fc ks m w qr.2 hh.s
    have ht0 : t ≠ 0 := T.hts0 m hmn a hkm
    have htraw : t′ = (T.ev m a)′ * t := by rw [T.ht m hmn, hkm]; rfl
    have hηE : algebraMap (T.F m) L η = (T.ev m a)′ := by rw [← hsemM a]; rfl
    have ht' : t′ = algebraMap (T.F m) L η * t := by rw [htraw, hηE]
    have hEl : IsElementaryExtension (T.F m) L :=
      isElementaryExtension_exp (F₀ := T.F m) t hgenK ht0 (T.ev m a) ⟨M.sem a, hsemM a⟩
        (by rw [logDeriv, htraw, mul_div_assoc, div_self ht0, mul_one])
    have hWp : GPoly.toPoly M w = C η * X := by
      rw [T.toPoly_redPolyFast m hk]
      simp only [wKC, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
      rw [M.sem_zero, M.sem_deriv, C_0, zero_add, mul_comm]
    have hWT : C η * X = T.wPoly m := by rw [T.wPoly_exp hmn hkm, ← T.sem_MP_F]
    have hw : t′ = aeval t (C η * X) := by rw [map_mul, aeval_C, aeval_X, ht']
    letI := algebraAdjoinSimple (F := T.F m) t
    letI dP : Differential (T.F m)[X] := polynomialOfDeriv (C η * X)
    letI : Differential (T.F m)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
    haveI hFR : IsFractionRing (T.F m)[X] (T.F m)⟮t⟯ := isFractionRing_adjoin_simple t htr
    haveI hDAL : DifferentialAlgebra (T.F m)[X] (T.F m)⟮t⟯ :=
      differentialAlgebra_adjoin_simple t _ hw
    have hD : ∀ P : (T.F m)[X], P′ = implicitDeriv (GPoly.toPoly M w) P := fun P ↦ by
      rw [hWp]; rfl
    have hφ : ∀ P : (T.F m)[X], (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ P) : (T.F m)⟮t⟯) : L) =
        aeval t P := fun P ↦ algebraMap_adjoinSimple t P
    obtain ⟨hsp1, hsp2, hsp3⟩ := T.expSplitFast_spec m hk A D hD0
    have hd₁0 : GPoly.toPoly M sp.2.2.2 ≠ 0 := fun h ↦ hD0 (by rw [hsp2, h, mul_zero])
    have hnormal : ∀ p : (T.F m)[X], Irreducible p → p ∣ GPoly.toPoly M sp.2.2.2 →
        ¬p ∣ implicitDeriv (GPoly.toPoly M w) p := fun p hp hpd ↦ by
      rw [hWp, hWT]; exact T.normal_exp m htr hkm p hp (fun hX ↦ hsp3 (hX.trans hpd))
    obtain ⟨hid, hsq, hsdvd⟩ :=
      T.hermiteFast_sound_in m hk w sp.1 sp.2.2.2 hd₁0 hnormal (K1 := (T.F m)⟮t⟯) hD
    set Sd := GPoly.toPoly M hh.s
    have hS0 : Sd ≠ 0 := hsq.ne_zero
    have hXS : ¬X ∣ Sd := fun hX ↦ hsp3 (hX.trans hsdvd)
    have hdm := T.divModFast_spec m hk hh.b hh.s
    have hdeglt := T.divModFast_degree_lt m hk hh.b hh.s hS0
    have hΛpoly : GPoly.toPoly M Λc = GPoly.toPoly M qr.1 * X ^ kk + GPoly.toPoly M sp.2.1 := by
      rw [T.toPoly_redPolyFast m hk, GPoly.toPoly_add, GPoly.toPoly_mul,
        GPoly.toPoly_monomial, M.sem_one, C_1, one_mul]
    have hcop : IsCoprime (implicitDeriv (GPoly.toPoly M w) Sd) Sd := by
      rw [← hD Sd]
      exact isCoprime_deriv_of_squarefree hsq fun p hp hpS ↦ by
        rw [hD p]; exact hnormal p hp (hpS.trans hsdvd)
    have hr := T.residuePolyFast_spec m hk w qr.2 hh.s hS0 hcop
    have hr' : Sd ∣ GPoly.toPoly M r * (mapCoeffs Sd + C η * X * derivative Sd) -
        GPoly.toPoly M qr.2 := by
      have hidd : implicitDeriv (GPoly.toPoly M w) Sd = mapCoeffs Sd + C η * X * derivative Sd := by
        rw [hWp, implicitDeriv, Derivation.add_apply, Derivation.smul_apply]; rfl
      rwa [hidd] at hr
    have hst : aeval t Sd ≠ 0 := fun h0 ↦ hS0 (hinjt _ h0)
    set Λ := GPoly.toPoly M Λc
    set g : L := (((algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gn) /
      algebraMap (T.F m)[X] (T.F m)⟮t⟯ (GPoly.toPoly M hh.gd) : (T.F m)⟮t⟯)) : L)
    have hid' : aeval t (GPoly.toPoly M sp.1) / aeval t (GPoly.toPoly M sp.2.2.2) =
        g′ + aeval t (GPoly.toPoly M hh.b) / aeval t Sd := by
      have := congrArg Subtype.val hid
      rw [IntermediateField.coe_add, IntermediateField.coe_div, IntermediateField.coe_div, hφ, hφ,
        hφ, hφ] at this
      exact this
    have htk : t ^ kk ≠ 0 := pow_ne_zero _ ht0
    have hd₁' : aeval t (GPoly.toPoly M sp.2.2.2) ≠ 0 := fun h0 ↦ hd₁0 (hinjt _ h0)
    have hform : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
        g′ + aeval t Λ / t ^ kk + aeval t (GPoly.toPoly M qr.2) / aeval t Sd := by
      have hA : aeval t (GPoly.toPoly M A) =
          aeval t (GPoly.toPoly M sp.1) * t ^ kk +
            aeval t (GPoly.toPoly M sp.2.1) * aeval t (GPoly.toPoly M sp.2.2.2) := by
        rw [← hsp1]; simp only [map_add, map_mul, map_pow, aeval_X]
      have hDd : aeval t (GPoly.toPoly M D) = t ^ kk * aeval t (GPoly.toPoly M sp.2.2.2) := by
        rw [hsp2]; simp only [map_mul, map_pow, aeval_X]
      have hb : aeval t (GPoly.toPoly M hh.b) =
          aeval t (GPoly.toPoly M qr.1) * aeval t Sd + aeval t (GPoly.toPoly M qr.2) := by
        rw [hdm, map_add, map_mul]
      have hΛe : aeval t Λ = aeval t (GPoly.toPoly M qr.1) * t ^ kk +
          aeval t (GPoly.toPoly M sp.2.1) := by
        rw [hΛpoly]; simp only [map_add, map_mul, map_pow, aeval_X]
      calc aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D)
          = aeval t (GPoly.toPoly M sp.1) / aeval t (GPoly.toPoly M sp.2.2.2) +
            aeval t (GPoly.toPoly M sp.2.1) / t ^ kk := by rw [hA, hDd]; field_simp
        _ = g′ + aeval t (GPoly.toPoly M hh.b) / aeval t Sd +
            aeval t (GPoly.toPoly M sp.2.1) / t ^ kk := by rw [hid']
        _ = _ := by rw [hb, hΛe]; field_simp; ring
    have hcoef : ∀ j, Λ.coeff j = M.sem (Λc.getD j O.zero) := fun j ↦
      Tower.NestP.coeff_toPoly_getD' M Λc j
    set c0 := Λc.getD kk O.zero
    have hc0L : algebraMap (T.F m) L (Λ.coeff kk) = T.ev m c0 := by
      rw [hcoef kk]; exact hsemM c0
    have hasc : HasElementaryIntegral (algebraMap (T.F m) L (Λ.coeff kk)) →
        HasElementaryIntegralIn (algebraMap (T.F m) L (Λ.coeff kk)) := fun hel ↦ by
      obtain ⟨Tk, hTkn, hTkev, hTkgen, -⟩ := T.exists_sub m (by omega)
      obtain ⟨N₀, hN₀⟩ := elM_decides_any (lv := lv) hmon hdeg hsh Tk m hTkn hcK hTkgen c0
      obtain ⟨b, -, hiff, hIn⟩ := hN₀ N₀ le_rfl
      have hvalL : T.ev m c0 = algebraMap (T.F m) L (Tk.ev m c0) := (hTkev m le_rfl c0).symm
      rw [hc0L, hvalL] at hel ⊢
      exact HasElementaryIntegralIn.of_base hEl (hIn (hiff.mp (hel.of_extension hEl)))
    have key := expGen_decides (F₀ := T.F m) t hgenK η ht0 ht'
      (fun f ↦ ∃ c : LC m, f = M.sem c) (T.expLift (lv := lv) hmon hdeg m hmn hc hkm hk) g Λ kk
      (fun j _ ↦ ⟨_, hcoef j⟩) (GPoly.toPoly M qr.2) Sd (GPoly.toPoly M r) hsq hXS hdeglt hst hr'
      hasc
    rw [← hform] at key
    intro hel
    rw [hvalq] at hel
    obtain ⟨hT, hR, -⟩ := key.mp hel
    have hrc : residueCheckWith (O_red Fc ks m) hh.s r = true :=
      (residueCheckWith_iff (T.MP_red m hk) hh.s r hS0).mpr hT
    split_ifs at hs with hbad
    · rw [hrc] at hbad; exact Bool.noConfusion hbad
    have hall : ∀ j ∈ List.range (Λc.length + kk + 1),
        ((if j = kk then some O.zero
          else rdeSolFastM Fc ks lv m (redFastL0 Fc ks m (O.mul (mcst Fc ks m ((j : ℚ) - kk)) a))
            (Λc.getD j O.zero))).isSome = true := by
      intro j _
      by_cases hjk : j = kk
      · simp [hjk]
      · simp only [if_neg hjk, Option.isSome_iff_exists]
        refine T.rdeSolFastM_complete m hk MSk.rde _ _ ?_
        obtain ⟨y, hy⟩ := hR j hjk
        refine ⟨y, ?_⟩
        rw [T.sem_redFastL0 m hk, T.sem_mulCst m hk, hcoef j] at hy ⊢
        push_cast at hy ⊢
        exact hy
    have his : ((List.range (Λc.length + kk + 1)).mapM fun j ↦
        if j = kk then some O.zero
        else rdeSolFastM Fc ks lv m (redFastL0 Fc ks m (O.mul (mcst Fc ks m ((j : ℚ) - kk)) a))
          (Λc.getD j O.zero)).isSome = true := by
      rw [mapM_isSome_all, List.all_eq_true]
      exact hall
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp his
    change (match (List.range (Λc.length + kk + 1)).mapM _ with
      | none => _ | some _ => _) = _ at hs
    rw [hys] at hs
    cases hs

end MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}

lemma stepMWFast_inl_isSome (m : ℕ) (q : LC (m + 1)) (r : Option (Option (ADW (m + 1))))
    (h : stepMWFast Fc ks lv m q = .inl r) : r.isSome = true := by
  unfold stepMWFast at h
  dsimp only at h
  split_ifs at h
  · cases h; rfl
  · split at h
    · split_ifs at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h
    · split_ifs at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h

/-- **On a line `elMWFast` always answers** (at every bound). -/
lemma elMWFast_isSome_line (hl : isLine Fc = true) :
    ∀ (m : ℕ) (q : LC m) (N : ℕ), (elMWFast Fc ks lv m q N).isSome = true
  | 0, q, N => by
    rw [elMWFast]
    unfold elMWF
    simp only [hl, ↓reduceIte, Option.isSome_some]
  | m + 1, q, N => by
    rw [elMWFast]
    rcases hs : stepMWFast Fc ks lv m (redFast Fc ks m q) with r0 | ⟨c, lw⟩
    · exact stepMWFast_inl_isSome m _ r0 hs
    · dsimp only
      rw [Option.isSome_map]
      exact elMWFast_isSome_line hl m c N

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

/-- **Every antiderivative returned by `elMWFast` is valid.** -/
theorem elMWFast_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n) (hc : certC Fc ks lv n = true)
    (hgen : ∀ z : L, z ∈ T.F n) :
    ∀ m, m ≤ n → ∀ (q : LC m) (N : ℕ) (w : ADW m), elMWFast Fc ks lv m q N = some (some w) →
      T.ValidW m q w
  | 0, _, q, N, w, h => by
    rw [elMWFast] at h
    obtain ⟨N', hN'⟩ := elMWF_elMW (fun hl q0 ↦ elM_line hmon hdeg hsh T n hc hl q0)
      0 (redFastL0 Fc ks 0 q) N _ h
    have hV := T.elMW_valid hmon hdeg hsh n hn hc hgen 0 (Nat.zero_le _) _ N' w hN'
    have hTr0 : T.Tr 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
    exact ⟨(T.ev_redFastL0 0 hTr0 q).symm.trans hV.1, hV.2⟩
  | m + 1, hmn, q, N, w, h => by
    have hc1 := certC_le hc (m + 1) hmn
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg lv (m + 1) (by omega) hc1).hyp.tr
    have hev := T.ev_redFast m hTr q
    rw [elMWFast] at h
    rcases hs : stepMWFast Fc ks lv m (redFast Fc ks m q) with r0 | ⟨c, lw⟩
    · rw [hs] at h
      dsimp only at h
      unfold stepMWFast at hs
      dsimp only at hs
      split_ifs at hs with hz
      · obtain rfl : r0 = some (some (zeroW Fc ks (m + 1))) := Sum.inl.inj hs.symm
        obtain rfl : zeroW Fc ks (m + 1) = w := Option.some.inj (Option.some.inj h)
        have hD0 : GPoly.toPoly (T.MP m hTr.of_succ) (redFast Fc ks m q : GFrac (LC m)).2 = 0 :=
          (GPoly.isZero_iff (T.MP m hTr.of_succ) _).mp hz
        have haev : ∀ p, aeval (T.ts m) (GPoly.toPoly (T.MP m hTr.of_succ) p) = T.evP m p :=
          T.aeval_toPoly (T.MP m hTr.of_succ) (T.sem_MP m hTr.of_succ)
        have hval0 : T.ev (m + 1) (redFast Fc ks m q) = 0 := by
          change T.evP m (redFast Fc ks m q : GFrac (LC m)).1 /
            T.evP m (redFast Fc ks m q : GFrac (LC m)).2 = 0
          rw [← haev, ← haev, hD0, map_zero, div_zero]
        exact T.validW_congr_succ hev (T.validW_zero (m + 1) (by omega) hTr _ hval0)
      · cases ks m <;> simp only at hs
        · split_ifs at hs
          · subst hs; simp at h
          · split at hs <;> (try subst hs; simp at h); cases hs
        · split_ifs at hs
          · subst hs; simp at h
          · split at hs <;> (try subst hs; simp at h); cases hs
    · rw [hs] at h
      dsimp only at h
      obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w0, rfl, rfl⟩ := Option.map_eq_some_iff.mp hoe
      exact ⟨c, T.levelOK_congr hev (T.stepMWFast_levelOK hmon hdeg m (by omega) hc1 _ c lw hs),
        elMWFast_valid hmon hdeg hsh n hn hc hgen m (by omega) c N w0 ho⟩

/-- **The answer "elementary" of `elMWFast` is correct.** -/
theorem elMWFast_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n)
    (hc : certC Fc ks lv n = true) (hgen : ∀ z : L, z ∈ T.F n) (q : LC n) (N : ℕ)
    (w : ADW n) (h : elMWFast Fc ks lv n q N = some (some w)) :
    HasElementaryIntegral (T.ev n q) := by
  have hTr : T.Tr n := (T.mspecs hmon hdeg lv n (by omega) hc).hyp.tr
  exact (T.hei (by omega) hTr (T.elMWFast_valid hmon hdeg hsh n hn hc hgen n le_rfl q N w h)
    ).hasElementaryIntegral

/-- **The answer "not elementary" of `elMWFast` is correct.** -/
theorem elMWFast_none_le (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n)
    (hc : certC Fc ks lv n = true) (hgen : ∀ z : L, z ∈ T.F n) :
    ∀ m, m ≤ n → ∀ (q : LC m) (N : ℕ), elMWFast Fc ks lv m q N = some none →
      ¬HasElementaryIntegral (T.ev m q)
  | 0, hmn, q, N, h => by
    rw [elMWFast] at h
    obtain ⟨T0, hT0n, hT0ev, hT0gen, -⟩ := T.exists_sub 0 (by omega)
    have hc0 : certC Fc ks lv 0 = true := certC_le hc 0 hmn
    have hnone := T0.elMWF_none hmon hdeg hsh 0 hT0n hc0 hT0gen (redFastL0 Fc ks 0 q) N h
    have hE : IsElementaryExtension (T.F 0) L := T.isElementary_F hmon hdeg n hn hc hgen 0 hmn
    have hTr0 : T.Tr 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
    intro hf
    rw [← T.ev_redFastL0 0 hTr0 q, ← hT0ev 0 le_rfl] at hf
    exact hnone (hf.of_extension hE)
  | m + 1, hmn, q, N, h => by
    have hc1 := certC_le hc (m + 1) hmn
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg lv (m + 1) (by omega) hc1).hyp.tr
    have hev := T.ev_redFast m hTr q
    rw [elMWFast] at h
    rcases hs : stepMWFast Fc ks lv m (redFast Fc ks m q) with r0 | ⟨c, lw⟩
    · rw [hs] at h
      dsimp only at h
      subst h
      obtain ⟨Tm1, hTm1n, hTm1ev, hTm1gen, -⟩ := T.exists_sub (m + 1) (by omega)
      have hnone := Tm1.stepMWFast_none_top hmon hdeg hsh m hTm1n hc1 hTm1gen _ hs
      have hE : IsElementaryExtension (T.F (m + 1)) L :=
        T.isElementary_F hmon hdeg n hn hc hgen (m + 1) hmn
      intro hf
      rw [← hev, ← hTm1ev (m + 1) le_rfl] at hf
      exact hnone (hf.of_extension hE)
    · rw [hs] at h
      dsimp only at h
      obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h
      cases o with
      | some w0 => simp at hoe
      | none =>
        have hL := T.stepMWFast_levelOK hmon hdeg m (by omega) hc1 _ c lw hs
        have hΔ := T.hei_sub hL hTr.of_succ (by omega)
        have hih := elMWFast_none_le hmon hdeg hsh n hn hc hgen m (by omega) c N ho
        intro hf
        rw [← hev] at hf
        have hsub : T.ev m c = T.ev (m + 1) (redFast Fc ks m q) -
            (T.ev (m + 1) (redFast Fc ks m q) - T.ev m c) := by ring
        have hc_el : HasElementaryIntegral (T.ev m c) := by
          rw [hsub]; exact hf.sub_in hΔ
        exact hih hc_el

theorem elMWFast_none (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (n : ℕ) (hn : T.n = n)
    (hc : certC Fc ks lv n = true) (hgen : ∀ z : L, z ∈ T.F n) (q : LC n) (N : ℕ)
    (h : elMWFast Fc ks lv n q N = some none) : ¬HasElementaryIntegral (T.ev n q) :=
  T.elMWFast_none_le hmon hdeg hsh n hn hc hgen n le_rfl q N h

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup EE

variable (Fc : BPoly ℚ)

/-- **Fast front end with antiderivative witnesses**, using reduced kinds and fast intra-level
solvers (`elMWFast`). -/
def frontIntegrateFast (e : EE) (N : ℕ) : Option (Option (ADW e.nodesOf.length)) :=
  let n := e.nodesOf.length
  let ks := memoFn (memoTbl n (ksOf Fc e)) (ksOf Fc e)
  let lv := memoFn (memoTbl n (lvOf Fc e)) (lvOf Fc e)
  let ksR := memoFn (memoTbl n (redKinds Fc ks)) (redKinds Fc ks)
  if curveShape Fc && certC Fc ks lv n then
    (comp Fc e.nodesOf ks n e).bind fun q ↦
      if certC Fc ksR lv n then elMWFast Fc ksR lv n q N else elMWFast Fc ks lv n q N
  else none

lemma frontIntegrateFast_eq (e : EE) (N : ℕ) : frontIntegrateFast Fc e N =
    if curveShape Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length then
      (comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e).bind fun q ↦
        if certC Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length then
          elMWFast Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length q N
        else elMWFast Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length q N
    else none := by
  unfold frontIntegrateFast
  simp only [memoFn_memoTbl]

/-- **Integrate and print**, via the fast intra-level reduced RDE route. -/
def integrateShowFast (e : EE) (N : ℕ) : List String :=
  match frontIntegrateFast Fc e N with
  | none => ["no answer at this bound"]
  | some none => ["not elementary"]
  | some (some w) => "elementary; tower:" :: nodesRender e ++
      "antiderivative = sum of the pieces:" :: ADW.render Fc (ksOf Fc e) N _ w

universe u

variable {Fc} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma frontIntegrateFast_cases (e : EE) (N : ℕ) (r : Option (ADW e.nodesOf.length))
    (h : frontIntegrateFast Fc e N = some r) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length = true ∧
      ∃ q, comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e = some q ∧
        ((certC Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length = true ∧
          elMWFast Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length q N = some r) ∨
         elMWFast Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length q N = some r) := by
  rw [frontIntegrateFast_eq] at h
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length) = true
  swap
  · rw [if_neg hcs] at h; cases h
  rw [if_pos hcs] at h
  simp only [Bool.and_eq_true] at hcs
  obtain ⟨hsh, hc⟩ := hcs
  obtain ⟨q, hq, hw⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨hsh, hc, q, hq, ?_⟩
  by_cases hcR : certC Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length = true
  · rw [if_pos hcR] at hw; exact Or.inl ⟨hcR, hw⟩
  · rw [if_neg hcR] at hw; exact Or.inr hw

/-- **Every antiderivative returned by `frontIntegrateFast` is valid.** -/
theorem frontIntegrateFast_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (e : EE) (N : ℕ) (w : ADW e.nodesOf.length) (h : frontIntegrateFast Fc e N = some (some w))
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ∃ q, T.ev e.nodesOf.length q = evE Fc T e.nodesOf e ∧
      T.ValidW e.nodesOf.length q w := by
  obtain ⟨hsh, hc, q, hq, hw⟩ := frontIntegrateFast_cases e N _ h
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs hmon hdeg (lvOf Fc e) e.nodesOf.length (by omega) hc).hyp.tr
  refine ⟨q, comp_spec Fc T e.nodesOf e.nodesOf.length hTr e q hq, ?_⟩
  rcases hw with ⟨hcR, hw⟩ | hw
  · have hK := T.kindsEqv_redKinds (hn ▸ hTr)
    have hV := (T.reKind _ hK).elMWFast_valid hmon hdeg hsh e.nodesOf.length hn hcR
      (fun z ↦ by rw [MTower.reKind_F]; exact hgen z) e.nodesOf.length le_rfl q N w hw
    exact T.reKind_validW hK _ (by omega) q w hV
  · exact T.elMWFast_valid hmon hdeg hsh e.nodesOf.length hn hc hgen e.nodesOf.length le_rfl q N w
      hw

/-- **The answer "not elementary" of `frontIntegrateFast` is correct.** -/
theorem frontIntegrateFast_none (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (e : EE) (N : ℕ) (h : frontIntegrateFast Fc e N = some none)
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  obtain ⟨hsh, hc, q, hq, hw⟩ := frontIntegrateFast_cases e N _ h
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs hmon hdeg (lvOf Fc e) e.nodesOf.length (by omega) hc).hyp.tr
  rw [← comp_spec Fc T e.nodesOf e.nodesOf.length hTr e q hq]
  rcases hw with ⟨hcR, hw⟩ | hw
  · have hK := T.kindsEqv_redKinds (hn ▸ hTr)
    exact (T.reKind _ hK).elMWFast_none hmon hdeg hsh e.nodesOf.length hn hcR
      (fun z ↦ by rw [MTower.reKind_F]; exact hgen z) q N hw
  · exact T.elMWFast_none hmon hdeg hsh e.nodesOf.length hn hc hgen q N hw

/-- **The answer "elementary" of `frontIntegrateFast` is correct.** -/
theorem frontIntegrateFast_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (e : EE) (N : ℕ) (w : ADW e.nodesOf.length) (h : frontIntegrateFast Fc e N = some (some w))
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  obtain ⟨hsh, hc, q, hq, hw⟩ := frontIntegrateFast_cases e N _ h
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs hmon hdeg (lvOf Fc e) e.nodesOf.length (by omega) hc).hyp.tr
  rw [← comp_spec Fc T e.nodesOf e.nodesOf.length hTr e q hq]
  rcases hw with ⟨hcR, hw⟩ | hw
  · have hK := T.kindsEqv_redKinds (hn ▸ hTr)
    exact (T.reKind _ hK).elMWFast_elementary hmon hdeg hsh e.nodesOf.length hn hcR
      (fun z ↦ by rw [MTower.reKind_F]; exact hgen z) q N w hw
  · exact T.elMWFast_elementary hmon hdeg hsh e.nodesOf.length hn hc hgen q N w hw

end Curves.MT.Front

namespace Uni

/-- **Fast unified-expression decider for deep `exp`/`log` towers over `ℚ(x)`**, routing through
`frontIntegrateFast` (`elMWFast`, `prdeFastC`, `paramLimFastC`, `curveRdeFastL`, and single-call
`residuePolyFast`). -/
def uDecideMTRdeFast (e : UE) : Option Bool :=
  (UE.toEEt e).bind fun t ↦
    if Curves.MT.Front.frontOK [0, -1] t && UE.lineOK e t then
      (Curves.MT.Front.frontIntegrateFast (Curves.lineC [0, -1]) t 3).map Option.isSome
    else none

/-- **`uDecideMTRdeFast` is a certified `UOK` decider.** -/
theorem uDecideMTRdeFast_ok : UOK uDecideMTRdeFast := by
  intro e₀ ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold uDecideMTRdeFast at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hF, hL⟩ := hok
  have hno : Curves.MT.Front.nodesOK [0, -1] t = true := by
    simp only [UE.lineOK, Bool.and_eq_true] at hL; exact hL.1.1
  obtain ⟨ts, hval, hexp, hlog, hgen⟩ := line_nat e₀ t ht hL hC x ρ hR hG
  obtain ⟨T, hTn, hgenT, hvalT⟩ :=
    Curves.MT.Front.natTower [0, -1] t x ts hx hF hno hexp hlog hgen
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← hval, ← hvalT]
  cases o with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact Curves.MT.Front.frontIntegrateFast_none (Curves.lineC_monic [0, -1])
      (Curves.lineC_deg [0, -1]) t 3 ho T hTn hgenT
  | some w =>
    simp only [Option.isSome_some, true_iff]
    exact Curves.MT.Front.frontIntegrateFast_elementary (Curves.lineC_monic [0, -1])
      (Curves.lineC_deg [0, -1]) t 3 w ho T hTn hgenT

end Uni
