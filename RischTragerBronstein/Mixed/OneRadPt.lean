import RischTragerBronstein.Mixed.UnifiedBiquadU

/-!
# A square root of a quartic with a rational point: the cubic model, one pole at a time (a143)

`1/(√p + √q)` with `q` a quartic (survey a120, group A of a129) splits over the three quadratic
subfields (`runBiquadU`); the part `√q/(p − q)` has its poles at the roots of the quartic
`p − q`, over a field of degree `4` (degree `8` with the ordinates), where the full decision
(`uDecideQ4E`) and the torsion search do not end. When the quartic has a rational point `(s₀, β)`
(a rational root, or `q(s₀)` a rational square), a83's cubic model from that point
(`quartAtRun`, checked by `biratRun`) turns the integrand into one on `w² = cubic`, where a105's
`uDecideSHP` decides it one pole at a time over the field of that pole (certificate prime,
torsion oracle): `1/(√(−3x² + 3x) + √(−3x⁴ − 2x³ − 3x² + x))` *not elementary* in milliseconds.

* `OneRad.ptsQ` (untrusted): the abscissae `s₀ ∈ {0, ±1, ±2, ±3, ±1/2, …}` with `q(s₀)` a
  rational square (roots first).
* **`quartPtD_ok : UOK quartPtD`** (`quartAtRun_ok`, `SHP_ok`). It can take seconds on an
  elementary part (`√((x² − x)(x² − 2x + 2))` in a derivative), so `bqPartP` asks `uDecideKA`
  first (**`bqPartP_ok`**).
-/

namespace Uni

open UE CPoly

namespace OneRad

/-- Small rational abscissae (untrusted). -/
def smallQ : List ℚ :=
  let ns : List ℤ := [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6]
  let ds : List ℕ := [1, 2, 3, 4]
  (ds.flatMap fun d ↦ ns.map fun n ↦ (n : ℚ) / (d : ℚ)).eraseDups

/-- The abscissae of rational points of `y² = q` among `smallQ`, roots first (untrusted). -/
def ptsQ (q : CPoly ℚ) : List ℚ :=
  let vs := smallQ.filter fun s ↦ (EllAlgo.qsqrt (Kron.evalC q s)).isSome
  (vs.filter fun s ↦ Kron.evalC q s = 0) ++ (vs.filter fun s ↦ Kron.evalC q s ≠ 0)

end OneRad

/-- **A square root of a squarefree quartic with a rational point**: a83's cubic model from the
point (`quartAtRun`), then `uDecideSHP` (one pole at a time); at most three points tried. -/
def quartPtD (e : UE) : Option Bool :=
  match OneRad.info e with
  | some (2, p) =>
    if p.length = 5 ∧ squarefreeCheck p then
      ((OneRad.ptsQ p).take 3).findSome? fun s0 ↦ quartAtRun uDecideSHP s0 e
    else none
  | _ => none

theorem quartPtD_ok : UOK quartPtD := by
  intro e ans h
  unfold quartPtD at h
  split at h
  · split_ifs at h
    obtain ⟨s0, -, h⟩ := List.exists_of_findSome?_eq_some h
    exact quartAtRun_ok uDecideSHP SHP_ok s0 e ans h
  · cases h

/-- The parts of the biquadratic split: `uDecideKA` (an antiderivative checked on the curve: fast
on elementary parts, where `quartPtD` can take seconds), then `quartPtD`, then `uDecideORX`. -/
def bqPartP : UE → Option Bool := orD uDecideKA (orD quartPtD uDecideORX)

theorem bqPartP_ok : UOK bqPartP := orD_ok uDecideKA_ok (orD_ok quartPtD_ok uDecideORX_ok)

end Uni
