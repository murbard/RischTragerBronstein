import RischTragerBronstein.Mixed.UnifiedKumExact
import RischTragerBronstein.Mixed.UnifiedConstCurve
import RischTragerBronstein.Computable.HexpDegenerate

/-!
# Pseudo-elliptic integrals: a unit `y − p` supported on the poles

On `yⁿ = B(x)` let `p ∈ ℚ[x]` with `N = B − pⁿ` vanishing only at the poles of the integrand. Then
`∏_{aⁿ = 1} (y − a p) = N`, so the conjugates of `y − p` are units supported on the poles, and
with `W = p N′ − n N p′`

  `∑_{aⁿ=1} c(a) (y − a p)′/(y − a p) = m₀ N′/(n N) + ∑_{j=1}^{n−1} m_{n−j} p^{n−1−j} W/(n B N) yʲ`

where `m_k = ∑_a c(a) a^k`. An integrand `∑ⱼ Rⱼ yʲ` whose components `j ≥ 1` are constant
multiples `m_{n−j}` of `Gⱼ = p^{n−1−j} W/(n B N)` is therefore elementary: with `m₀ = 0`,
`c(a) = (1/n) ∑_k m_k a^{−k}` and `U = y/p`,

  `∫ = ∫ R₀ + ∑_{aⁿ = 1} R(a)/(n a^{n−1}) log(U − a)`, `R(a) = ∑_{k ≥ 1} m_k a^{n−1−k}`

(`∑_a c(a) = m₀ = 0`, so `log p` drops out). This is the pattern of
`∫ (eˣ+1)(5eˣ−1) ∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1)) dx` (with `t = eˣ`, `p = 1 + t`,
`N = −t (t − 1)²`).

`PS.pseudoCand n B t` proposes such a candidate (untrusted): `p` by Hermite interpolation of the
branches of `B^{1/n}` at the rational poles of the components `j ≥ 1` (and at infinity), the
orders `k_α` of `N` enumerated, then the ratios `Rⱼ/Gⱼ` tested to be constant; `R₀` is integrated
as a rational function (`KX.ratCandL`). The candidate is checked by the certificate
`KumCert.antiR` (`antiCheckR`, `certRN`): nothing about the search is used.

* `antiCN cand`, **`rawSoundN_antiCN`**: any candidate generator, run as the certificate `antiR`;
* `Uni.uDecidePC cand`, **`uDecidePC_spec`**: one radical of a polynomial over `x`
  (`Prep.rad`), in the shape of `uDecideS_spec` (answers *elementary* only);
* `Uni.uDecidePCE cand`, **`uDecidePCE_spec`**: `g(exp x)` read as `g(v)/v` (`uDecideE0G`), then
  `uDecidePC cand`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

namespace PS

/-- `p(α + h)` as a polynomial in `h`. -/
def taylorAt (p : CPoly ℚ) (α : ℚ) : CPoly ℚ :=
  p.foldr (fun c acc ↦ CPoly.add [c] (CPoly.mul [α, 1] acc)) []

/-- **The first `K` coefficients of `b^{1/n}`** (`b₀ = βⁿ`, the branch `s₀ = β`), by Miller's
recurrence `sₖ = 1/(k b₀) ∑_{i=1}^{k} ((1/n + 1) i − k) bᵢ s_{k−i}`. -/
def rootSeries (n : ℕ) (b : CPoly ℚ) (β : ℚ) (K : ℕ) : List ℚ :=
  let b0 := b.getD 0 0
  let r : ℚ := 1 / (n : ℚ)
  (List.range K).foldl (fun (s : List ℚ) (k : ℕ) ↦
    if k = 0 then [β] else
      let acc := (List.range k).foldl (fun (a : ℚ) (i0 : ℕ) ↦
        let i := i0 + 1
        a + ((r + 1) * (i : ℚ) - (k : ℚ)) * b.getD i 0 * s.getD (k - i) 0) 0
      s ++ [acc / ((k : ℚ) * b0)]) []

/-- The real `n`-th roots of a rational number (both signs for an even `n`). -/
def branches (n : ℕ) (c : ℚ) : List ℚ :=
  match KS.qroot? n c with
  | some r => if r = 0 then [] else if n % 2 = 0 then [r, -r] else [r]
  | none => []

/-- The compositions of `K` into `m` positive parts. -/
def comps : ℕ → ℕ → List (List ℕ)
  | 0, K => if K = 0 then [[]] else []
  | m + 1, K =>
    (List.range K).flatMap fun i ↦
      if i + 1 ≤ K then (comps m (K - (i + 1))).map ((i + 1) :: ·) else []

/-- The rows `∑_m c_m C(m, i) α^{m−i} = sᵢ` (`i < k`) of the Hermite conditions at `α`. -/
def rowsAt (d : ℕ) (α : ℚ) (s : List ℚ) (k : ℕ) : List (List ℚ) :=
  (List.range k).map fun i ↦
    ((List.range (d + 1)).map fun m ↦
      if i ≤ m then ((m.choose i : ℕ) : ℚ) * α ^ (m - i) else 0) ++ [s.getD i 0]

/-- The rows `c_{d−i} = sᵢ` (`i < k`) of the conditions at infinity. -/
def rowsInf (d : ℕ) (s : List ℚ) (k : ℕ) : List (List ℚ) :=
  (List.range k).map fun i ↦
    ((List.range (d + 1)).map fun m ↦ if m + i = d then (1 : ℚ) else 0) ++ [s.getD i 0]

/-- `xᵏ`. -/
def pw (p : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => trim (CPoly.mul (pw p k) p)

/-- **The components `Gⱼ = p^{n−1−j} (p N′ − n N p′)/(n B N)`** (`j = 1, …, n − 1`). -/
def gComp (n : ℕ) (B p : CPoly ℚ) (j : ℕ) : KS.RF :=
  let N := trim (CPoly.sub B (pw p n))
  let W := trim (CPoly.sub (CPoly.mul p (CPoly.deriv N))
    (CPoly.smul (n : ℚ) (CPoly.mul N (CPoly.deriv p))))
  KS.RF.mk' (CPoly.mul (pw p (n - 1 - j)) W) (CPoly.smul (n : ℚ) (CPoly.mul B N))

/-- `r` is a constant (possibly zero): its value. -/
def constOf (r : KS.RF) : Option ℚ :=
  if r.isZ then some 0
  else if trim r.den = [1] ∧ (trim r.num).length ≤ 1 then some ((trim r.num).headD 0)
  else none

/-- **The moments** `m_{n−j} = Rⱼ/Gⱼ` for the polynomial `p`, if they are all constant and not
all zero: the list `[m₁, …, m_{n−1}]`. -/
def moments (n : ℕ) (B p : CPoly ℚ) (v : KS.RVec) : Option (List ℚ) := do
  let N := trim (CPoly.sub B (pw p n))
  if N.isEmpty ∨ (trim p).isEmpty then none
  -- `m_k` for `k = 1, …, n − 1` (component `j = n − k`)
  let ms ← (List.range (n - 1)).mapM fun k0 ↦ do
    let k := k0 + 1
    let j := n - k
    let R := KS.rvGet v j
    if R.isZ then pure 0
    else
      let G := gComp n B p j
      if G.isZ then none
      constOf (KS.RF.mul R G.inv)
  if ms.all (· = 0) then none
  pure ms

/-- The rational poles of the components `j ≥ 1` where `B` is a nonzero `n`-th power, with their
branches. -/
def polePts (n : ℕ) (B : CPoly ℚ) (v : KS.RVec) : List (ℚ × List ℚ) :=
  let dens := ((List.range n).drop 1).map fun j ↦ (KS.rvGet v j).den
  let rts := (dens.flatMap fun (d : CPoly ℚ) ↦
    if (trim d).length ≤ 1 then [] else CPoly.ratRootsF (trim d)).dedup
  (rts.map fun (α : ℚ) ↦ (α, branches n (Kron.evalC B α))).filter fun (ab : ℚ × List ℚ) ↦
    !ab.2.isEmpty

/-- All the choices of one branch per point (the first point: its first branch only, `p` and
`−p` giving the same `N` for an even `n`). -/
def choices : List (List ℚ) → List (List ℚ)
  | [] => [[]]
  | bs :: rest => bs.flatMap fun b ↦ (choices rest).map (b :: ·)

/-- **The search for `p`**: degrees `d ≤ ⌈deg B / n⌉ + 1`, the orders of `N` at the poles (and
at infinity when `n d = deg B`), the Hermite system solved over `ℚ`; the first `p` whose
moments are constant. Untrusted. -/
def findP (n : ℕ) (B : CPoly ℚ) (v : KS.RVec) : Option (CPoly ℚ × List ℚ) :=
  let B := trim B
  let D := B.length - 1
  let pts := (polePts n B v).take 4
  if pts.isEmpty then none else
  let dmax := (D + n - 1) / n + 1
  -- the branches at infinity (`n d = deg B`, the leading coefficient an `n`-th power)
  let binf : List ℚ := branches n (lead B)
  let revB : CPoly ℚ := B.reverse
  (List.range (dmax + 1)).findSome? fun d ↦
    let top := max D (n * d)
    -- `(orders at infinity, total of the finite orders)`
    let infOpts : List ℕ :=
      if n * d = D ∧ !binf.isEmpty then (List.range (D + 1)) else [0]
    infOpts.findSome? fun kinf ↦
      if top < kinf + pts.length then none else
      let K := top - kinf
      if K > 12 then none else
      (comps pts.length K).findSome? fun ks ↦
        -- the branch choices: the first point fixed when `n` is even and there is no infinity
        let brs : List (List ℚ) :=
          (pts.zipIdx.map fun (ab : (ℚ × List ℚ) × ℕ) ↦
            if ab.2 = 0 ∧ kinf = 0 then ab.1.2.take 1 else ab.1.2) ++
          (if kinf = 0 then [] else [if n % 2 = 0 then binf.take 1 else binf])
        (choices brs).findSome? fun ch ↦
          let rowsF := (List.zip pts (List.zip ks ch)).flatMap
            fun (t : (ℚ × List ℚ) × ℕ × ℚ) ↦
              let α := t.1.1
              let k := t.2.1
              let β := t.2.2
              rowsAt d α (rootSeries n (taylorAt B α) β k) k
          let rowsI := if kinf = 0 then [] else
            rowsInf d (rootSeries n (revB.take (kinf + 1)) (ch.getLastD 0) kinf) kinf
          match KX.solveLin (d + 1) (rowsF ++ rowsI) with
          | none => none
          | some cs =>
            let p := trim cs
            if p.isEmpty then none else
            (moments n B p v).map fun ms ↦ (p, ms)

/-- **The candidate**: `R₀` integrated as a rational function, and
`∑_{aⁿ = 1} R(a)/(n a^{n−1}) log(y/p − a)` with `R(a) = ∑_k m_k a^{n−1−k}`. Untrusted. -/
def pseudoCand (n : ℕ) (B : CPoly ℚ) (t : EE) : Option KAntiR := do
  if n < 2 ∨ n > 6 then none
  if (trim B).length > 9 then none
  let v ← KS.PE.canon n B (KS.eeToPE n B t)
  if (v.drop 1).all KS.RF.isZ then none
  let (p, ms) ← findP n B v
  let R0 := KS.rvGet v 0
  let c0 : KAntiR := if R0.isZ then ⟨EE.cst 0, [], []⟩ else KX.ratCandL R0.num R0.den
  -- `R(a)`: the coefficient of `a^{n−1−k}` is `m_k`
  let Ra : CPoly ℚ := trim ((List.range n).map fun i ↦ if i + 1 < n then ms.getD (n - 2 - i) 0
    else 0)
  let P : CPoly ℚ := (-1 : ℚ) :: (List.replicate (n - 1) 0 ++ [1])
  let U : EE := EE.mul EE.y (EE.inv (polyE p))
  pure ⟨c0.v, c0.logs, c0.rs ++ [(Ra, P, U)]⟩

/-- The data `(p, [m₁, …, m_{n−1}])` of the candidate (for the display of the real form). -/
def pseudoData (n : ℕ) (B : CPoly ℚ) (t : EE) : Option (CPoly ℚ × List ℚ) := do
  if n < 2 ∨ n > 6 then none
  if (trim B).length > 9 then none
  let v ← KS.PE.canon n B (KS.eeToPE n B t)
  if (v.drop 1).all KS.RF.isZ then none
  findP n B v

end PS

/-- **A candidate generator run as the certificate `antiR`** (answers *elementary* only). -/
def antiCN (cand : ℕ → CPoly ℚ → EE → Option KAntiR) (n : ℕ) (p : CPoly ℚ) (t : EE) :
    Option Bool :=
  (cand n p t).bind fun A ↦ certRN (.antiR A) n p t

universe u

/-- **`antiCN` is sound**, whatever the generator. -/
theorem rawSoundN_antiCN (cand : ℕ → CPoly ℚ → EE → Option KAntiR) :
    RawSoundN.{u} (antiCN cand) := by
  intro n p t d h
  unfold antiCN at h
  obtain ⟨A, -, hA⟩ := Option.bind_eq_some_iff.mp h
  exact rawSoundN_cert (.antiR A) n p t d hA

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **One radical of a polynomial, a candidate checked as the certificate `antiR`** (any
generator; answers *elementary* only). -/
def uDecidePC (cand : ℕ → CPoly ℚ → EE → Option KAntiR) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (antiCN cand) e
  | _ => none

universe u

/-- **`uDecidePC` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecidePC_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (cand : ℕ → CPoly ℚ → EE → Option KAntiR)
    (e : UE) (ans : Bool) (h : uDecidePC cand e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecidePC at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_antiCN cand) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`g(exp x)` as `g(v)/v`, then `uDecidePC`.** -/
def uDecidePCE (cand : ℕ → CPoly ℚ → EE → Option KAntiR) (e : UE) : Option Bool :=
  uDecideE0G (uDecidePC cand) e

/-- **`uDecidePCE` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecidePCE_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (cand : ℕ → CPoly ℚ → EE → Option KAntiR)
    (e : UE) (ans : Bool) (h : uDecidePCE cand e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  uDecideE0G_spec (uDecidePC cand)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecidePC_spec cand e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
