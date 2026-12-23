import RischTragerBronstein.Mixed.TorsCantor
import RischTragerBronstein.Mixed.TorsNegProp
import RischTragerBronstein.Mixed.TorsChainZeta

/-!
# Non-torsion on `yⁿ = f` by relations among rational points modulo primes (a207)

a192's `torsOracleNT` (`Mixed/TorsNeg.lean`, every `n`) proves that a residue divisor `Γ` over a
field `K` is not torsion from three reductions: chain certificates (`ChainCert`: effective
divisors `R_k` on rational points of the reduced curve, each principal by one checked relation,
and integers `z_k` with `∑ z_k R_k = N Γ̄`) for multiples `N_p`, `N_q` of the orders modulo two
primes, and a negative certificate for `t = gcd(N_p p^e, N_q q^e)` modulo a third prime. Its
proposals so far were the group law in genus 1 and a191's directed chains in genus `2` to `5`
(`deg f ≤ 6`, about `g!` residual divisors per step).

Here the proposal is **index calculus** (untrusted): on `yⁿ = f̄` over `𝔽_p` the functions
`a(x) + b(x) y` through `A + B + 1` random rational points (`IC.fams`: the shapes `(A, B)` of
least residual degree `max(n A, n B + d) − A − B − 1`, and one more), whose other zeros are all
rational, and the fibres `x − a` with `n` rational points, are relations among the rational
points `V`; once there are about `|V|` of them, the exact solution of `∑ z_k R_k = Γ̄`
(fraction-free elimination over `ℤ`, twice, the two multiples combined by Bézout) gives a
multiple `N` of the order of `Γ̄` in `Jac(𝔽_p)` and integers `N z_k`. No point count, no group
law; the Weierstrass points are simply not in `V` (the relations through them are dropped), and
`IC.poolOK` skips the primes too small for enough relations. The negative certificate for a
small `t` is `t Γ̄` itself, tested not principal exactly.

* `torsDecideNTF`, **`torsDecideNTF_spec`**: `torsDecideNT` with `t` by `tFast` (the powers
  `p^(N_p + N_q)` are not computed);
* `torsOracleNTF`, **`torsOracleNTF_spec`**: `TorsSpecN`, whatever the proposal;
* `IC.hintI` (untrusted): the proposal;
* `torsIdxNF`, **`torsIdxNF_spec`**, `supPtsFrontI`, **`supPtsFrontI_specI`**, `kumSupPtsCI`,
  **`kumSupPtsCI_spec`**, `fieldI`, `certRNI`, **`rawSoundN_certI`**, `Uni.uDecideIdx`,
  **`Uni.uDecideIdx_spec`**, `Uni.uDecideIdx_ok`.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup


/-! ### The decision with `tFast` -/

section Decide

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K]

/-- **`torsDecideNT` with the multiple `t` computed by `tFast`.** -/
def torsDecideNTF {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime] (Rp : RedFns p K) (Rq : RedFns q K)
    (Rl : RedFns ℓ K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (cp cq cn : ChainCert) (D : List ℕ) : Option (Option ℕ) :=
  if 1 ≤ cp.N ∧ 1 ≤ cq.N ∧ chainTestR Rp fK n α β mu cp = true ∧
      chainTestR Rq fK n α β mu cq = true ∧ cn.N = tFast p q cp.N cq.N ∧
      chainNegR Rl fK n α β mu cn D = true then
    some none
  else none

/-- `torsDecideNTF = torsDecideNT` at two distinct primes. -/
lemma torsDecideNTF_eq {q ℓ : ℕ} [hq : Fact q.Prime] [Fact ℓ.Prime] (hpq : p ≠ q)
    (Rp : RedFns p K) (Rq : RedFns q K) (Rl : RedFns ℓ K) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (cp cq cn : ChainCert) (D : List ℕ) :
    torsDecideNTF Rp Rq Rl fK n α β mu cp cq cn D = torsDecideNT Rp Rq Rl fK n α β mu cp cq cn D := by
  unfold torsDecideNTF torsDecideNT
  refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, ?_, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, ?_, h6⟩⟩ rfl rfl
  · rw [h5, tFast_eq hp.out hq.out hpq h1 h2]
  · rw [h5, tFast_eq hp.out hq.out hpq h1 h2]

/-- **Correctness of the non-torsion decision with `tFast`** (the statement of
`torsDecideNT_spec`). -/
theorem torsDecideNTF_spec [CharZero K] {q ℓ : ℕ} [hq : Fact q.Prime] [hl : Fact ℓ.Prime]
    (hpq : p ≠ q)
    (Rp : RedFns p K) (φp : K →+* ℚ_[p]) (hRp : RedValid p Rp φp)
    (Rq : RedFns q K) (φq : K →+* ℚ_[q]) (hRq : RedValid q Rq φq)
    (Rl : RedFns ℓ K) (φl : K →+* ℚ_[ℓ]) (hRl : RedValid ℓ Rl φl)
    {fK : CPoly K} {n : ℕ} (hsqK : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) {r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ)
    (hP : Function.Injective fun i ↦ (α i, β i))
    (hv : ∀ i, β i ≠ 0 ∧ β i ^ n = (CPoly.toPoly fK).eval (α i)) (cp cq cn : ChainCert)
    (D : List ℕ)
    {gp : ℕ} {xsp ysp : List (ZMod p)} {ζp : ZMod p} {lamp : List (List (ZMod p))}
    (hgp : supCheckR p Rp fK n gp α β xsp ysp ζp lamp)
    {gq : ℕ} {xsq ysq : List (ZMod q)} {ζq : ZMod q} {lamq : List (List (ZMod q))}
    (hgq : supCheckR q Rq fK n gq α β xsq ysq ζq lamq)
    {gl : ℕ} {xsl ysl : List (ZMod ℓ)} {ζl : ZMod ℓ} {laml : List (List (ZMod ℓ))}
    (hgl : supCheckR ℓ Rl fK n gl α β xsl ysl ζl laml) :
    (∀ N, torsDecideNTF Rp Rq Rl fK n α β mu cp cq cn D = some (some N) →
      1 ≤ N ∧ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) ∧
    (torsDecideNTF Rp Rq Rl fK n α β mu cp cq cn D = some none →
      ∀ N, 1 ≤ N → ¬ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) := by
  rw [torsDecideNTF_eq hpq]
  exact torsDecideNT_spec hpq Rp φp hRp Rq φq hRq Rl φl hRl hsqK hcop mu hP hv cp cq cn D hgp hgq
    hgl

end Decide

/-! ### The oracle -/

section Oracle

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cp : CertProv K)

/-- The decision at three given primes. -/
def torsWithNTF (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ) (p q ℓ : ℕ)
    (c₁ c₂ c₃ : ChainCert) (D : List ℕ) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      if hl : ℓ.Prime then
        haveI : Fact p.Prime := ⟨hp⟩
        haveI : Fact q.Prime := ⟨hq⟩
        haveI : Fact ℓ.Prime := ⟨hl⟩
        match redAt p, redAt q, redAt ℓ with
        | some Rp, some Rq, some Rl => torsDecideNTF Rp Rq Rl fK n α β mu c₁ c₂ c₃ D
        | _, _, _ => none
      else none
    else none
  else none

/-- **The non-torsion oracle with `tFast`**: `hint l = (p, q, ℓ, c_p, c_q, c_ℓ, D)`, the primes
checked of good reduction (`goodPrime`), the certificates checked by `torsDecideNTF`. -/
def torsOracleNTF
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ChainCert × ChainCert × ChainCert × List ℕ))
    (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, ℓ, c₁, c₂, c₃, D) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true ∧
        goodPrime redAt cp fK n α β ℓ = true then
      torsWithNTF redAt fK n α β mu p q ℓ c₁ c₂ c₃ D
    else none

set_option maxHeartbeats 1600000 in
-- as `torsOracleNT_spec`
/-- **The non-torsion oracle with `tFast` is correct**, whatever the proposal. -/
theorem torsOracleNTF_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ChainCert × ChainCert × ChainCert × List ℕ))
    {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleNTF redAt cp hint fK n) := by
  intro r α β mq hv hinj
  set l := gammaL α β mq 1 with hl
  have hlen : l.length = r := by simp [hl, gammaL]
  set e : Fin l.length ≃ Fin r := finCongr hlen with he
  have hget : ∀ q : Fin l.length, l.get q = (α (e q), β (e q), 1 * mq (e q)) := by
    intro q
    simp [hl, gammaL, he]
    exact ⟨rfl, rfl, rfl⟩
  set α' : Fin l.length → K := fun q ↦ (l.get q).1 with hα'
  set β' : Fin l.length → K := fun q ↦ (l.get q).2.1 with hβ'
  set mu' : Fin l.length → ℕ := fun q ↦ (l.get q).2.2 with hmu'
  have eα : α' = fun q ↦ α (e q) := funext fun q ↦ by simp only [hα', hget]
  have eβ : β' = fun q ↦ β (e q) := funext fun q ↦ by simp only [hβ', hget]
  have eμ : mu' = fun q ↦ mq (e q) := funext fun q ↦ by simp only [hmu', hget, one_mul]
  have hiff : ∀ N, PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α' β' mu' N ↔
      PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mq N := fun N ↦ by
    rw [eα, eβ, eμ]; exact principalMulN_reindex _ _ _ e α β mq N
  have hv' : ∀ i, β' i ≠ 0 ∧ β' i ^ n = (CPoly.toPoly fK).eval (α' i) := fun i ↦ by
    rw [eα, eβ]; exact hv (e i)
  have hinj' : Function.Injective fun i ↦ (α' i, β' i) := by
    intro i j h
    rw [eα, eβ] at h
    exact e.injective (hinj h)
  show (∀ N, torsOracleNTF redAt cp hint fK n l = some (some N) → _) ∧
    (torsOracleNTF redAt cp hint fK n l = some none → _)
  unfold torsOracleNTF
  simp only []
  rcases hint l with _ | ⟨p, q, ℓ, c₁, c₂, c₃, D⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩
  simp only []
  split_ifs with hc
  · obtain ⟨hqp, hgp, hgq, hgl⟩ := hc
    obtain ⟨hpr, Rp, hRp, gp, xsp, ysp, ζp, lamp, hcp⟩ := goodPrime_spec redAt cp hgp
    obtain ⟨hqr, Rq, hRq, gq, xsq, ysq, ζq, lamq, hcq⟩ := goodPrime_spec redAt cp hgq
    obtain ⟨hlr, Rl, hRl, gl, xsl, ysl, ζl, laml, hcl⟩ := goodPrime_spec redAt cp hgl
    haveI : Fact p.Prime := ⟨hpr⟩
    haveI : Fact q.Prime := ⟨hqr⟩
    haveI : Fact ℓ.Prime := ⟨hlr⟩
    obtain ⟨φp, hφp⟩ := hred p Rp hRp
    obtain ⟨φq, hφq⟩ := hred q Rq hRq
    obtain ⟨φl, hφl⟩ := hred ℓ Rl hRl
    have hspec := torsDecideNTF_spec (Ne.symm hqp) Rp φp hφp Rq φq hφq Rl φl hφl hsq hcop mu'
      hinj' hv' c₁ c₂ c₃ D hcp hcq hcl
    unfold torsWithNTF
    rw [dif_pos hpr, dif_pos hqr, dif_pos hlr]
    simp only [hRp, hRq, hRl]
    refine ⟨fun N hN ↦ ?_, fun h N hN hP ↦ hspec.2 h N hN ((hiff N).mpr hP)⟩
    obtain ⟨h1, h2⟩ := hspec.1 N hN
    exact ⟨h1, (hiff N).mp h2⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩

end Oracle

/-! ### The proposal (untrusted) -/

namespace IC

open ChainProp ChainZ

/-- Trailing zeros dropped. -/
def pTrim (a : Array ℕ) : Array ℕ := Id.run do
  let mut r := a
  for _ in [0:a.size] do
    if r.size > 0 && r.back! == 0 then r := r.pop else break
  return r

/-- The product modulo `p`. -/
def pMul (p : ℕ) (a b : Array ℕ) : Array ℕ := Id.run do
  if a.size == 0 || b.size == 0 then return #[]
  let mut r : Array ℕ := Array.replicate (a.size + b.size - 1) 0
  for i in [0:a.size] do
    let x := a[i]!
    if x != 0 then
      for j in [0:b.size] do
        r := r.modify (i + j) fun v ↦ (v + x * b[j]!) % p
  return r

/-- `a − b` modulo `p`. -/
def pSub (p : ℕ) (a b : Array ℕ) : Array ℕ :=
  pTrim <| (Array.range (max a.size b.size)).map fun i ↦ (a.getD i 0 + p - b.getD i 0 % p) % p

/-- The value at `x` modulo `p`. -/
def pEval (p : ℕ) (a : Array ℕ) (x : ℕ) : ℕ := a.foldr (fun c acc ↦ (c + x * acc) % p) 0

/-- Quotient and remainder of `a` by `X − r` modulo `p`. -/
def pDivLin (p : ℕ) (a : Array ℕ) (r : ℕ) : Array ℕ × ℕ := Id.run do
  if a.size == 0 then return (#[], 0)
  let d := a.size - 1
  let mut q : Array ℕ := Array.replicate d 0
  let mut c := a[d]!
  for ii in [0:d] do
    let i := d - 1 - ii
    q := q.set! i c
    c := (a[i]! + r * c) % p
  return (q, c)

/-- The interpolation polynomial of `(xᵢ, yᵢ)` (distinct `xᵢ`) modulo `p`. -/
def interp (p : ℕ) (xs ys : Array ℕ) : Array ℕ := Id.run do
  let mut P : Array ℕ := #[1]
  for x in xs do P := pMul p P #[(p - x % p) % p, 1]
  let mut c : Array ℕ := Array.replicate xs.size 0
  for i in [0:xs.size] do
    let (L, _) := pDivLin p P xs[i]!
    let den := pEval p L xs[i]!
    let s := ys[i]! * Cantor.powMod p den (p - 2) % p
    for j in [0:L.size] do
      c := c.modify j fun v ↦ (v + s * L[j]!) % p
  return pTrim c

/-- `aⁿ` modulo `p`. -/
def pPow (p : ℕ) (a : Array ℕ) (n : ℕ) : Array ℕ := Id.run do
  let mut r : Array ℕ := #[1]
  for _ in [0:n] do r := pMul p r a
  return r

/-- The roots with multiplicities of `a` modulo `p` when it splits (`none` otherwise). -/
def splitRoots (p : ℕ) (a : Array ℕ) : Option (Array (ℕ × ℕ)) := Id.run do
  let mut q := pTrim a
  if q.size == 0 then return none
  let mut out : Array (ℕ × ℕ) := #[]
  for x in [0:p] do
    if q.size ≤ 1 then break
    let mut m := 0
    for _ in [0:q.size] do
      let (q', r) := pDivLin p q x
      if r != 0 then break
      q := q'
      m := m + 1
    if m != 0 then out := out.push (x, m)
  if q.size ≤ 1 then return some out else return none

/-- The pseudo-random step. -/
def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- **A relation from a function `a(x) + b(x) y`** (`deg a ≤ A`, `deg b ≤ B`) through the
points `idx` of `V` (distinct `x`, `A + B + 1` of them; the function by a kernel vector modulo
`p`): the divisor of its zeros on `V` when they are all rational with `y ≠ 0` and `b ≠ 0` there
(its norm is `aⁿ − (−b)ⁿ f`). `tbl[x p + y]` is the index of `(x, y)` in `V` plus one (`0`: not
a point). -/
def relAB (p n : ℕ) (f : Array ℕ) (V : Array (ℕ × ℕ)) (tbl : Array ℕ) (A B : ℕ)
    (idx : Array ℕ) : Option (Array (ℕ × ℕ)) := do
  let xs := idx.map fun i ↦ V[i]!.1
  let ys := idx.map fun i ↦ V[i]!.2
  let (a, b) ← if B == 0 then pure (pSub p #[] (interp p xs ys), #[1]) else do
    let cols : List (List ℕ) :=
      ((List.range (A + 1)).map fun j ↦ xs.toList.map fun x ↦ Cantor.powMod p x j) ++
      (List.range (B + 1)).map fun j ↦
        (List.range xs.size).map fun i ↦ ys[i]! * Cantor.powMod p xs[i]! j % p
    let w ← KerP.kerModP p cols
    let wa := w.toArray
    pure (pTrim (wa.extract 0 (A + 1)), pTrim (wa.extract (A + 1) (A + B + 2)))
  if b.size == 0 then failure
  let bn := pPow p b n
  let mut r := pSub p (pPow p a n) (if n % 2 == 0 then pMul p bn f else pSub p #[] (pMul p bn f))
  for x in xs do
    if pEval p b x == 0 then failure
    let (q, rem) := pDivLin p r x
    if rem != 0 then failure
    r := q
  let rts ← splitRoots p r
  let mut D : Array (ℕ × ℕ) := idx.map fun i ↦ (i, 1)
  for (x0, m) in rts do
    let bx := pEval p b x0
    if bx == 0 then failure
    let y0 := (p - pEval p a x0) % p * Cantor.powMod p bx (p - 2) % p
    if y0 == 0 then failure
    let j := tbl.getD (x0 * p + y0) 0
    if j == 0 then failure
    D := D.push (j - 1, m)
  pure (dAdd V.size D #[])

/-- **The families of functions** `a + b y` (`deg a ≤ A`, `deg b ≤ B ≤ 2`) whose zeros through
`A + B + 1` given points leave a residual of degree at most one more than the least: `(A, B)`,
by increasing residual degree `max(n A, n B + d) − A − B − 1`. -/
def fams (n d : ℕ) : List (ℕ × ℕ) :=
  let all := (List.range 3).flatMap fun B ↦ (List.range 10).filterMap fun A ↦
    let D := max (n * A) (n * B + d)
    if A + B + 1 ≤ D ∧ n * A ≠ n * B + d ∧ (B = 0 ∨ 1 ≤ A) then
      some (D - (A + B + 1), A, B) else none
  let rmin := all.foldl (fun m x ↦ min m x.1) 1000
  ((all.filter fun x ↦ x.1 ≤ rmin + 1).mergeSort fun x y ↦ x.1 ≤ y.1).map fun x ↦ x.2

/-- The state of the search for relations: the relations, those seen, the random state. -/
structure RelSt where
  rels : Array (Array (ℕ × ℕ))
  seen : Std.HashSet (Array (ℕ × ℕ))
  s : ℕ
  t : ℕ
  fi : ℕ := 0
  last : ℕ := 0

/-- The table `tbl[x p + y] = 1 + ` the index of `(x, y)` in `V` (`0`: not a point). -/
def ptTable (p : ℕ) (V : Array (ℕ × ℕ)) : Array ℕ := Id.run do
  let mut tbl : Array ℕ := Array.replicate (p * p) 0
  for i in [0:V.size] do
    tbl := tbl.set! (V[i]!.1 * p + V[i]!.2) (i + 1)
  return tbl

/-- The fibres with `n` rational points. -/
def fibreRels (p n : ℕ) (V : Array (ℕ × ℕ)) : Array (Array (ℕ × ℕ)) := Id.run do
  let mut rels : Array (Array (ℕ × ℕ)) := #[]
  let mut byX : Array (Array ℕ) := Array.replicate p #[]
  for i in [0:V.size] do
    byX := byX.modify V[i]!.1 (·.push i)
  for x in [0:p] do
    if byX[x]!.size == n then rels := rels.push (byX[x]!.map fun i ↦ (i, 1))
  return rels

/-- **More relations** through random points (at most `trials` attempts, until `want`
relations), the families of `fams` in turn (the next one after `stall` attempts without a new
relation), the first attempts through the points of `G0`. -/
def moreRels (p n : ℕ) (f : Array ℕ) (V : Array (ℕ × ℕ)) (tbl : Array ℕ) (G0 : Array ℕ)
    (want trials stall : ℕ) (st : RelSt) : RelSt := Id.run do
  let fs := (fams n (f.size - 1)).toArray
  let mut rels := st.rels
  let mut seen := st.seen
  let mut s := st.s
  let mut t := st.t
  let mut fi := st.fi
  let mut last := st.last
  for _ in [0:trials] do
    if rels.size ≥ want || fi ≥ fs.size then break
    if t - last > stall then
      fi := fi + 1
      last := t
      continue
    t := t + 1
    let (A, B) := fs[fi]!
    let m := A + B + 1
    -- `m` points with distinct `x`, the first one in `G0` for the first trials
    let mut idx : Array ℕ := #[]
    let mut xs : Array ℕ := #[]
    for _ in [0:4 * m] do
      if idx.size ≥ m then break
      s := lcg s
      let i := if idx.size == 0 && t < 40 * G0.size && G0.size > 0 then G0[(s >>> 33) % G0.size]!
        else (s >>> 33) % V.size
      if !xs.contains V[i]!.1 then
        idx := idx.push i
        xs := xs.push V[i]!.1
    if idx.size < m then continue
    match relAB p n f V tbl A B idx with
    | some D =>
      if !seen.contains D then
        seen := seen.insert D
        rels := rels.push D
        last := t
    | none => pure ()
  return { rels, seen, s, t, fi, last }

/-- The points of `Γ` in the table `V` of the affine points (`none` if one is missing). -/
def gammaIdx {p : ℕ} (V : Array (ℕ × ℕ)) (Γ : List (ZMod p × ZMod p × ℕ)) :
    Option (Array (ℕ × ℕ)) := Id.run do
  let mut G0 : Array (ℕ × ℕ) := #[]
  for q in Γ do
    if q.2.2 != 0 then
      match V.findIdx? fun P ↦ P.1 == q.1.val && P.2 == q.2.1.val with
      | none => return none
      | some i =>
        if G0.any fun x ↦ x.1 == i then return none
        G0 := G0.push (i, q.2.2)
  return some G0

/-- The certificate from the relations `rels` with coefficients `z` (those with `z ≠ 0`), the
points used (those of `Γ` first, then those of the relations and of `extra`). -/
def packCert (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ) (V : Array (ℕ × ℕ))
    (G0 : Array (ℕ × ℕ)) (rels : Array (Array (ℕ × ℕ))) (z : Array ℤ) (extra : Array (ℕ × ℕ))
    (N : ℕ) : Option ChainCert := Id.run do
  let G := dAdd V.size G0 #[]
  let mut used : Array Bool := Array.replicate V.size false
  for k in [0:rels.size] do
    if z.getD k 0 != 0 then
      for x in rels[k]! do used := used.set! x.1 true
  for x in extra do used := used.set! x.1 true
  for x in G0 do used := used.set! x.1 false
  let mut Vc : List (ℕ × ℕ × ℕ) := []
  for ii in [0:V.size] do
    let i := V.size - 1 - ii
    if used[i]! then Vc := (V[i]!.1, V[i]!.2, i) :: Vc
  Vc := (G0.toList.map fun x ↦ (V[x.1]!.1, V[x.1]!.2, x.1)) ++ Vc
  let Vz : List (ZMod p × ZMod p × ℕ) := Vc.map fun v ↦ ((v.1 : ZMod p), (v.2.1 : ZMod p), v.2.2)
  let mut out : List (List ℕ × ℤ × List ℕ) := []
  for k in [0:rels.size] do
    if z.getD k 0 != 0 then
      let R := dense V.size rels[k]!
      match prinKer p f n Vz R with
      | none => return none
      | some cs => out := (R, z.getD k 0, cs) :: out
  return some { V := Vc, m := dense V.size G, rels := out, N := N }

/-- **The exact solution of `∑ z_k R_k = γ`** (fraction-free elimination over `ℤ`, the relations
as columns): `(N, z)` with `∑ z_k R_k = N γ`, `N ≥ 1` least for the relations kept. -/
def solveZ (nV : ℕ) (rels : Array (Array (ℕ × ℕ))) (γ : Array ℤ) : Option (ℕ × Array ℤ) := Id.run do
  -- the points used
  let mut used : Array Bool := Array.replicate nV false
  for R in rels do
    for x in R do used := used.set! x.1 true
  for i in [0:nV] do
    if γ.getD i 0 != 0 then used := used.set! i true
  let pts := (Array.range nV).filter fun i ↦ used[i]!
  let pos : Array ℕ := Id.run do
    let mut a := Array.replicate nV 0
    for j in [0:pts.size] do a := a.set! pts[j]! j
    return a
  let m := rels.size
  let rows := pts.size
  -- the matrix `[R | γ]`, rows the points
  let mut M : Array (Array ℤ) := Array.replicate rows (Array.replicate (m + 1) 0)
  for k in [0:m] do
    for x in rels[k]! do
      M := M.modify pos[x.1]! fun row ↦ row.set! k (x.2 : ℤ)
  for j in [0:rows] do
    M := M.modify j fun row ↦ row.set! m (γ.getD pts[j]! 0)
  let mut prev : ℤ := 1
  let mut r := 0
  let mut piv : Array ℕ := #[]
  for c in [0:m] do
    if r ≥ rows then break
    let mut k := rows
    for i in [r:rows] do
      if (M[i]!)[c]! != 0 then
        k := i
        break
    if k == rows then continue
    if k != r then
      let a := M[k]!
      M := M.set! k M[r]!
      M := M.set! r a
    let pr := M[r]!
    let pv := pr[c]!
    for i in [r + 1:rows] do
      let row := M[i]!
      let a := row[c]!
      let mut nrow := row
      for j in [c:m + 1] do
        nrow := nrow.set! j ((pv * row[j]! - a * pr[j]!) / prev)
      M := M.set! i nrow
    prev := pv
    piv := piv.push c
    r := r + 1
  -- consistency
  for i in [r:rows] do
    if (M[i]!)[m]! != 0 then return none
  if r == 0 then return none
  let D := prev
  -- back substitution: `x_i = D z_i`
  let mut x : Array ℤ := Array.replicate r 0
  for ii in [0:r] do
    let i := r - 1 - ii
    let mut num := D * (M[i]!)[m]!
    for jj in [i + 1:r] do
      num := num - (M[i]!)[piv[jj]!]! * x[jj]!
    let d := (M[i]!)[piv[i]!]!
    if num % d != 0 then return none
    x := x.set! i (num / d)
  let G := x.foldl (fun g v ↦ Nat.gcd g v.natAbs) D.natAbs
  let N := D.natAbs / G
  let sgn : ℤ := if D < 0 then -1 else 1
  let mut z : Array ℤ := Array.replicate m 0
  for i in [0:r] do
    z := z.set! piv[i]! (sgn * (x[i]! / (G : ℤ)))
  return some (N, z)

/-- Two solutions combined: `gcd(N₁, N₂) γ = a N₁ γ + b N₂ γ` (Bézout). -/
def combineZ (s1 s2 : ℕ × Array ℤ) : ℕ × Array ℤ :=
  let g := Nat.gcd s1.1 s2.1
  let a := Nat.gcdA s1.1 s2.1
  let b := Nat.gcdB s1.1 s2.1
  (g, (Array.range (max s1.2.size s2.2.size)).map fun i ↦ a * s1.2.getD i 0 + b * s2.2.getD i 0)

/-- `solveZ` on the relations in two orders, combined (a smaller multiple of the order). -/
def solveZ2 (nV : ℕ) (rels : Array (Array (ℕ × ℕ))) (γ : Array ℤ) : Option (ℕ × Array ℤ) :=
  match solveZ nV rels γ with
  | none => none
  | some s1 =>
    match solveZ nV rels.reverse γ with
    | none => some s1
    | some (N2, z2) => some (combineZ s1 (N2, z2.reverse))

/-- **The positive certificate at `p`** (`N Γ̄ ∼ 0`): relations in rounds (`|V| + 5`, then
`15` more each round, `trials` attempts in all), the exact solution after each round. -/
def certPosI (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ)
    (Γ : List (ZMod p × ZMod p × ℕ)) (rounds trials : ℕ) : Option ChainCert := Id.run do
  let fN : Array ℕ := (f.map ZMod.val).toArray
  let V := points p n fN
  let some G0 := gammaIdx V Γ | return none
  if G0.isEmpty then return none
  let tbl := ptTable p V
  let γ : Array ℤ := (Array.range V.size).map fun i ↦
    ((G0.find? fun x ↦ x.1 == i).map fun x ↦ (x.2 : ℤ)).getD 0
  let mut st : RelSt := { rels := fibreRels p n V, seen := {}, s := p * 7919 + 17, t := 0 }
  for r in [0:rounds] do
    let want := V.size + 5 + 15 * r
    let st' := moreRels p n fN V tbl (G0.map (·.1)) want (trials / rounds) 4000 st
    let grew := st'.rels.size > st.rels.size
    st := st'
    if st.rels.size < V.size / 2 then continue
    if r > 0 && !grew then return none
    match solveZ2 V.size st.rels γ with
    | none => pure ()
    | some (N, z) =>
      if N == 0 then continue
      -- `∑ z_k R_k = N γ` (checked again by the checker)
      let mut tot : Array ℤ := Array.replicate V.size 0
      for k in [0:st.rels.size] do
        if z[k]! != 0 then
          for x in st.rels[k]! do tot := tot.modify x.1 (· + z[k]! * (x.2 : ℤ))
      if (Array.range V.size).any fun i ↦ tot[i]! != (N : ℤ) * γ[i]! then continue
      return packCert p f n V G0 st.rels z #[] N
  return none

/-- **The negative certificate at `ℓ` for a small `t`**: `t Γ̄` itself, not principal (tested
here; the checker tests it again). `none` when `t · deg Γ > cap`. -/
def certNegI (p : ℕ) [Fact p.Prime] (f : CPoly (ZMod p)) (n : ℕ)
    (Γ : List (ZMod p × ZMod p × ℕ)) (t cap : ℕ) : Option (ChainCert × List ℕ) := do
  let fN : Array ℕ := (f.map ZMod.val).toArray
  let V := points p n fN
  let G0 ← gammaIdx V Γ
  if G0.isEmpty || t * (G0.foldl (fun s x ↦ s + x.2) 0) > cap then failure
  let A : Array (ℕ × ℕ) := G0.map fun x ↦ (x.1, t * x.2)
  let Vz : List (ZMod p × ZMod p × ℕ) :=
    (List.range V.size).map fun i ↦ ((V[i]!.1 : ZMod p), (V[i]!.2 : ZMod p), i)
  if (prinKer p f n Vz (dense V.size A)).isSome then failure
  let c ← packCert p f n V G0 #[] #[] A t
  pure (c, dense V.size A)

variable {K : Type*} [Field K] [DecidableEq K]
variable (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)

/-- The reduced family at `p`. -/
def redL {p : ℕ} (R : RedFns p K) (l : List (K × K × ℕ)) : List (ZMod p × ZMod p × ℕ) :=
  l.map fun q ↦ (R.red q.1, R.red q.2.1, q.2.2)

/-- The positive certificate at `p`. -/
def posI (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (rounds trials p : ℕ) :
    Option (ℕ × ChainCert) :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R => (certPosI p (fK.map R.red) n (redL R l) rounds trials).map fun c ↦ (p, c)
    | none => none
  else none

/-- The negative certificate at `p` for `t`. -/
def negI (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (t cap p : ℕ) :
    Option (ℕ × ChainCert × List ℕ) :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R => (certNegI p (fK.map R.red) n (redL R l) t cap).map fun c ↦ (p, c)
    | none => none
  else none

/-- A cheap test of good reduction for the proposal (the oracle checks `goodPrime` itself):
`f̄` of the same degree, squarefree, the reduced points distinct, on the curve, `y ≠ 0`. -/
def quickGood (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (p : ℕ) : Bool :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R =>
      let fr := fK.map R.red
      let L := redL R l
      fr.getD (fr.length - 1) 0 != 0 && (trim (CPoly.gcd fr (CPoly.deriv fr))).length == 1 &&
        (L.map fun q ↦ (q.1, q.2.1)).Nodup &&
        L.all fun q ↦ q.2.1 != 0 && q.2.1 ^ n == evalC fr q.1
    | none => false
  else false

/-- The expected number of relations at `p` (the families of `fams`: `p^(A+B+1)/D!` functions
with all `D` zeros rational, and the fibres, `p/n`), against the `≈ p` points: is `p` large
enough? -/
def poolOK (n d p : ℕ) : Bool :=
  let est := (fams n d).foldl (fun s ab ↦
    let D := max (n * ab.1) (n * ab.2 + d)
    s + p ^ (ab.1 + ab.2 + 1) / Nat.factorial D) 0
  2 * (est + p / n) ≥ 3 * p

/-- **The proposal** (untrusted): the first `np` primes of `ps` (`p ≡ 1 (mod n)`) of checked
good reduction; positive certificates at them one at a time; after each, the pairs with it by
increasing `t = tFast p q N_p N_q`, and for the first `t` with `t · deg Γ ≤ cap` a prime where
`t Γ̄` is not principal (`none` if there is none: the class is then most likely torsion). -/
def hintI (ps : List ℕ) (np rounds trials cap : ℕ) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (ℕ × ℕ × ℕ × ChainCert × ChainCert × ChainCert × List ℕ) :=
  Id.run do
  let dg := (l.map fun q ↦ q.2.2).sum
  if dg = 0 then return none
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  -- `quickGood` first (cheap), then the check of the oracle
  let good := firstGood (fun p ↦ quickGood redAt fK n l p && goodPrime redAt cp fK n α β p) np
    (ps.filter fun p ↦ decide (p % n = 1) && poolOK n (fK.length - 1) p)
  let tOf : (ℕ × ChainCert) → (ℕ × ChainCert) → ℕ := fun a b ↦ tFast a.1 b.1 a.2.N b.2.N
  let mut pos : List (ℕ × ChainCert) := []
  for p in good do
    match posI redAt fK n l rounds trials p with
    | none => pure ()
    | some a =>
      let ts := (pos.map fun b ↦ (tOf b a, b)).mergeSort fun x y ↦ x.1 ≤ y.1
      for (t, b) in ts do
        if t * dg > cap then break
        match good.findSome? (negI redAt fK n l t cap) with
        | some (ℓ, cn, D) => return some (b.1, a.1, ℓ, b.2, a.2, cn, D)
        -- `t Γ̄ ∼ 0` at every good prime: most likely a torsion class
        | none => return none
      pos := pos ++ [a]
  return none

end IC

/-! ### The oracle over a number field and the front end -/

/-- The primes of the proposal. -/
def idxPs : List ℕ := (List.range 700).filter fun p ↦ decide p.Prime && decide (5 ≤ p)

/-- **The non-torsion oracle over a number field by index calculus**: `torsOracleNTF` on the
proposal `IC.hintI`. -/
def torsIdxNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (fK : CPoly (NFC.NF M)) (n : ℕ)
    (l : List (NFC.NF M × NFC.NF M × ℕ)) : Option (Option ℕ) :=
  if M.all (fun q ↦ decide (q.den = 1)) then
    torsOracleNTF (nfRedAt (M := M) (M.map Rat.num)) (searchCert fK n)
      (IC.hintI (nfRedAt (M := M) (M.map Rat.num)) (searchCert fK n) idxPs 6 6 60000 120 fK n
        ∘ TC.nzPts) fK n l
  else none

theorem torsIdxNF_spec (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (fK : CPoly (NFC.NF M))
    (n : ℕ) (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsIdxNF M fK n) := by
  unfold torsIdxNF
  split_ifs with hM
  · have hint : ∀ q ∈ M, q.den = 1 := fun q hq ↦ by
      simpa using List.all_eq_true.mp hM q hq
    have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
      (Kron.polyZ_map M hint).symm
    exact torsOracleNTF_spec _ _ (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ hsq hcop
  · exact torsSpecN_none fK n

open EllAlgo EllQuad Jac NFC

/-- **`yⁿ = f(x)`, `gcd(n, deg f) = 1`, with poles, over `ℚ[θ]/(M)`: the index-calculus oracle
only.** (`supPtsFrontMC` with `torsIdxNF`.) -/
def supPtsFrontI (M f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) : Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])
    letI : EllQuad.QCoords (NFC.NF M) := coordsOf M TU.1 TU.2
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        superFrontPtsK2 (Sup.KerNF.kerNF M) (liftK (K := NFC.NF M) f) n ζ
          (torsIdxNF M (liftK (K := NFC.NF M) f) n)
          (nfRoots M) (nfNth M n) (A.map (liftK (K := NFC.NF M))) (liftK (K := NFC.NF M) D)
      else none
    | none => none
  else none

section Spec

open Differential IntermediateField

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `supPtsFrontI`**: every answer is correct. -/
theorem supPtsFrontI_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NFC.NF M →+* Kc) (ans : Bool)
    (h : supPtsFrontI M f n A D = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsFrontI at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : EllQuad.QCoords (NFC.NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).2
  split at h
  swap
  · cases h
  split_ifs at h with hz
  obtain ⟨hn, hζ⟩ := hz
  let ι : NFC.NF M →+* Kc := ι0
  have hyK : y ^ n = aeval x ((toPoly (liftK (K := NFC.NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hspec := superFrontPtsK2_spec (Sup.KerNF.kerNF M) hC x y hx ι (liftK (K := NFC.NF M) f) hn
    hyK hgen (isPrimRoot_spec hn hζ) _
    (fun hsq hcop ↦ torsIdxNF_spec M (liftK (K := NFC.NF M) f) n hsq hcop) _ _ _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NFC.NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NFC.NF M)) = liftK (K := NFC.NF M) [] from rfl, List.getD_map,
      map_liftK_comp]
  simp only [hA, map_liftK_comp]

end Spec

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

open Polynomial Differential IntermediateField

universe u

/-- The front end `supPtsFrontI` on the expression tree. -/
def kumSupPtsCI (M p : CPoly ℚ) (n : ℕ) (e : EE) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supPtsFrontI M p n AD.1 AD.2

theorem kumSupPtsCI_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (M p : CPoly ℚ) (n : ℕ) (e : EE) (ans : Bool)
    (h : kumSupPtsCI M p n e = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  have hM : Irreducible (toPoly M) := by unfold supPtsFrontI at hf; exact irred_of_dite hf
  exact kum_transfer n p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsFrontI_specI hC x y hx M p n hy hg A D (@ι0) ans hf) T hn hgen

/-- The cyclotomic polynomial of the front ends for `n ∈ {2, 3, 4}`. -/
def cycM0 (n : ℕ) : Option (CPoly ℚ) :=
  if n = 2 then some [0, 1] else if n = 3 then some [1, 1, 1] else if n = 4 then some [1, 0, 1]
  else none

/-- The field of the poles and their ordinates (untrusted; the front end re-checks the
irreducibility), as `KS.frontStages` builds it for `supPts`; `none` without poles outside the
branch points. Irrational poles (outside the branch points, of total degree at most `irr`) only
for `n = 2`, `deg f ≥ 9` (genus at least 4: below, a191/a192 and the other routes decide, and the
root finding of the front end over some of these fields of degree 8 does not end, e.g. on
`x √(−x⁵ − 2x⁴ − 2x³ + 4x² + 5)/(x² − x + 2)`), and when the field `ℚ(α, √f(α), √f(ᾱ), …)`
built by `KS.extFieldP` has degree at most `8`. Rational poles only while the field of their
ordinates has degree at most `12` by a count made before it is built. -/
def fieldI (irr n : ℕ) (p : CPoly ℚ) (t : EE) : Option (CPoly ℚ) :=
  (kumData n p t).bind fun AD ↦
    let D := AD.2
    let rD := CPoly.div (trim D) (CPoly.gcd (trim D) (CPoly.deriv (trim D)))
    let need := (trim rD).length - (CPoly.gcd rD (trim p)).length
    let nb := (KS.ptCands.filter fun c ↦ Kron.evalC rD c = 0 ∧ Kron.evalC p c ≠ 0).dedup.length
    if need = 0 ∨ nb > need ∨ need - nb > irr ∨ (nb ≠ need ∧ (n ≠ 2 ∨ (trim p).length < 10)) then
      none
    else
      let vals0 := ((KS.ptCands.filter fun c ↦ Kron.evalC D c = 0 ∧ Kron.evalC p c ≠ 0).dedup.map
        (Kron.evalC p)).dedup
      -- a bound for the degree of the field before it is built: `φ(n)` times `n` for each
      -- ordinate that is not visibly an `n`-th power (building `ℚ(ζ₃, ∛2, ∛(17/32))`, of degree
      -- 18, does not end in reasonable time: the irreducibility proofs of `NFC.extStep`)
      let isPow : ℚ → Bool := fun v ↦
        let pw : ℕ → Bool := fun m ↦ m ≤ 1000000 && (List.range 1001).any fun k ↦ k ^ n == m
        pw v.num.natAbs && pw v.den && (n % 2 == 1 || decide (0 ≤ v))
      let k := (vals0.filter fun v ↦ !isPow v).length
      if 12 < (if n = 2 then 1 else 2) * n ^ k then none else
      (cycM0 n).bind fun M0 ↦
        let M := KS.cycField n vals0 p D M0
        -- irrational poles: only in a field of degree at most `8`
        if nb ≠ need ∧ 8 < Kron.degC M then none else some M

/-- The genus of `yⁿ = f`, `deg f = d`, `gcd(n, d) = 1`. -/
def genusND (n d : ℕ) : ℕ := (n - 1) * (d - 1) / 2

/-- **The raw run**: an `n`-th root (`n ∈ {2, 3, 4}`) of a squarefree polynomial of degree prime
to `n`, of genus at least `2`; the front end over the field of the poles with the
index-calculus oracle. -/
def certRNI (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (2 ≤ n ∧ n ≤ 4) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide (Nat.Coprime n ((trim p).length - 1)) &&
      decide (2 ≤ genusND n ((trim p).length - 1)) then
    (fieldI 2 n p t).bind fun M ↦ kumSupPtsCI M p n t
  else none

theorem rawSoundN_certI : RawSoundN.{u} certRNI := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNI at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩, -⟩ := hok
  obtain ⟨M, -, hM⟩ := Option.bind_eq_some_iff.mp h
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree n (by omega) p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsCI_spec M p n t d hM T hn' hg') hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front Differential

/-- **One radical `ⁿ√f` (`n ∈ {2, 3, 4}`, `gcd(n, deg f) = 1`, genus `≥ 2`) over `ℚ(x)`, with
poles**: the cyclotomic front end over the field of the poles, every residue divisor proved of
infinite order by relations among rational points modulo three primes
(`Sup.torsOracleNTF`, proposal `Sup.IC.hintI`). -/
def uDecideIdx (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run certRNI e
  | _ => none

universe u

/-- **`uDecideIdx` is correct.** -/
theorem uDecideIdx_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideIdx e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideIdx at h
  split at h
  · exact Prep.run_spec _ rawSoundN_certI _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem uDecideIdx_ok : UOK uDecideIdx :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideIdx_spec e ans h hC hconst x ρ hx hR hG

end Uni
