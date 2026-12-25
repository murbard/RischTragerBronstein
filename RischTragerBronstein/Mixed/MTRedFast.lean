import RischTragerBronstein.Mixed.MTRed

/-!
# Mixed towers: fast reduction of codes, checked

The codes of the tower `ℚ(x)(t₀)…(tₘ₋₁)` (`LC m`) are nested fractions, and the operations `MO`
do not reduce them; the reduction `redL` by the executable Euclid over these nested fractions is
itself subject to the coefficient explosion it is meant to prevent. Here:

* `RFP` (untrusted, not used in any statement): dense recursive multivariate polynomials over `ℚ`
  in `x, t₀, …`, with an exact division and a gcd by primitive pseudo-remainder sequences;
  `RFP.toRF` reads a code as one fraction `N / D` of such polynomials, reduced by their gcd, and
  `RFP.fromRF` writes it back as a code in the form of `redL` (the denominator monic in the last
  generator, the coefficients such codes one level down: the form on which Hermite reduction is
  fast; a common denominator with polynomial coefficients is not);
* `redFast Fc ks m q`: the candidate of `RFP` at level `m + 1` (`q = A / B` over level `m`), taken
  only when it is **checked**: `A' B = A B'` and `B, B' ≠ 0` by the exact zero test of `MO`; else
  `q` itself. `MTower.ev_redFast`, `MTower.ev_redFastL`: the value is kept.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT

/-! ### Untrusted multivariate arithmetic -/

/-- Dense recursive multivariate polynomials over `ℚ`: a constant, or a polynomial (coefficient
list, constant term first, no trailing zeros) in the variable of its depth. -/
inductive RFP where
  | c (q : ℚ)
  | p (cs : List RFP)
  deriving Inhabited

namespace RFP

def isZ : RFP → Bool
  | c q => q == 0
  | p cs => cs.isEmpty

/-- Drop trailing zeros. -/
def mkP (cs : List RFP) : RFP := p (cs.reverse.dropWhile isZ).reverse

def coeffs : RFP → List RFP
  | c _ => []
  | p cs => cs

/-- Zero at depth `d` (`0`: a constant). -/
def zeroD : ℕ → RFP
  | 0 => c 0
  | _ + 1 => p []

def oneD : ℕ → RFP
  | 0 => c 1
  | d + 1 => p [oneD d]

/-- A polynomial of depth `d` as a constant of depth `d + 1`. -/
def lift (a : RFP) : RFP := if a.isZ then p [] else p [a]

partial def add : RFP → RFP → RFP
  | c a, c b => c (a + b)
  | p xs, p ys => mkP (go xs ys)
  | a, _ => a
where
  go : List RFP → List RFP → List RFP
    | [], ys => ys
    | xs, [] => xs
    | x :: xs, y :: ys => add x y :: go xs ys

partial def neg : RFP → RFP
  | c a => c (-a)
  | p xs => p (xs.map neg)

def sub (a b : RFP) : RFP := add a (neg b)

partial def scale (k : ℚ) : RFP → RFP
  | c a => c (k * a)
  | p xs => if k == 0 then p [] else p (xs.map (scale k))

partial def mul : RFP → RFP → RFP
  | c a, c b => c (a * b)
  | p [], _ => p []
  | _, p [] => p []
  | p xs, p ys =>
    let zero := zeroOf (xs.headD (c 0))
    mkP (xs.foldr (fun x acc ↦ addL (ys.map (mul x)) (zero :: acc)) [])
  | a, _ => a
where
  zeroOf : RFP → RFP
    | c _ => c 0
    | p _ => p []
  addL : List RFP → List RFP → List RFP
    | [], ys => ys
    | xs, [] => xs
    | x :: xs, y :: ys => add x y :: addL xs ys

def deg (a : RFP) : ℕ := a.coeffs.length - 1

def lead (a : RFP) : RFP := a.coeffs.getLastD (c 0)

/-- `a · Xᵏ` at depth `d + 1`, `a` of depth `d`. -/
def monoX (k : ℕ) (a : RFP) : RFP := mkP (List.replicate k (zeroOfD a) ++ [a])
where
  zeroOfD : RFP → RFP
    | c _ => c 0
    | p _ => p []

/-- The rational leading coefficient (innermost). -/
partial def leafLead : RFP → ℚ
  | c a => a
  | p cs => leafLead (cs.getLastD (c 0))

/-- Exact division (`none` when not exact). -/
partial def divE : RFP → RFP → Option RFP
  | c a, c b => if b == 0 then none else some (c (a / b))
  | p xs, p ys =>
    if ys.isEmpty then none
    else if xs.isEmpty then some (p [])
    else
      let lb := ys.getLastD (c 0)
      let rec loop (fuel : ℕ) (r : RFP) (acc : RFP) : Option RFP :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          if r.isZ then some acc
          else if r.coeffs.length < ys.length then none
          else do
            let qc ← divE (lead r) lb
            let m := monoX (r.coeffs.length - ys.length) qc
            loop fuel (sub r (mul m (p ys))) (add acc m)
      loop (xs.length + 1) (p xs) (p [])
  | _, _ => none

/-- Positive rational gcd. -/
def ratGcd (a b : ℚ) : ℚ :=
  if a == 0 then |b| else if b == 0 then |a| else
  mkRat (Nat.gcd a.num.natAbs b.num.natAbs) (Nat.lcm a.den b.den)

mutual
/-- The gcd of the coefficients. -/
partial def content (a : RFP) : RFP :=
  match a with
  | c q => c q
  | p cs => cs.foldl (fun g x ↦ gcd g x) (zeroOf cs)
where
  zeroOf : List RFP → RFP
    | [] => c 0
    | (c _) :: _ => c 0
    | (p _) :: _ => p []

/-- A gcd (up to units of `ℚ`). -/
partial def gcd (a b : RFP) : RFP :=
  match a, b with
  | c x, c y => c (ratGcd x y)
  | p _, p _ =>
    if a.isZ then b else if b.isZ then a else
    let ca := content a
    let cb := content b
    let g0 := gcd ca cb
    let pa := ((divE a (lift ca)).getD a)
    let pb := ((divE b (lift cb)).getD b)
    let rec prs (fuel : ℕ) (u v : RFP) : RFP :=
      match fuel with
      | 0 => u
      | fuel + 1 =>
        if v.isZ then u
        else if v.coeffs.length = 1 then v
        else prs fuel v (pp (prem u v))
    let r := if pa.coeffs.length ≥ pb.coeffs.length then prs 1000 pa pb else prs 1000 pb pa
    let r := if r.coeffs.length = 1 then oneOf r else pp r
    mul (lift g0) r
  | x, _ => x
where
  oneOf : RFP → RFP
    | c _ => c 1
    | p (x :: _) => p [oneDOf x]
    | p [] => p []
  oneDOf : RFP → RFP
    | c _ => c 1
    | p (x :: _) => p [oneDOf x]
    | p [] => p []

/-- Primitive part. -/
partial def pp (a : RFP) : RFP :=
  match a with
  | c _ => a
  | p [] => a
  | p _ => (divE a (lift (content a))).getD a

/-- Pseudo-remainder of `u` by `v` (`deg u ≥ deg v`). -/
partial def prem (u v : RFP) : RFP :=
  let lv := lead v
  let rec go (fuel : ℕ) (r : RFP) : RFP :=
    match fuel with
    | 0 => r
    | fuel + 1 =>
      if r.isZ || r.coeffs.length < v.coeffs.length then r
      else
        let m := monoX (r.coeffs.length - v.coeffs.length) (lead r)
        go fuel (sub (mul (lift lv) r) (mul m v))
  go (u.coeffs.length + 1) u
end

/-- The polynomial `1` of the depth of `d ≠ 0`, read along the **leading** coefficients (which
are non-zero; (a237) the constant coefficients, read before, may be the zero `p []` of any depth,
and `0 / B` with `B(0) = 0` then got a zero denominator). -/
partial def oneLike : RFP → RFP
  | c _ => c 1
  | p cs =>
    match cs.getLast? with
    | some x => p [oneLike x]
    | none => p []

/-- Reduce `n / d` by the gcd, and scale the leading rational coefficient of `d` to `1`. -/
def reduce (n d : RFP) : RFP × RFP :=
  if n.isZ then (n, oneLike d) else
  let g := gcd n d
  match divE n g, divE d g with
  | some n', some d' =>
    let k := leafLead d'
    if k == 0 then (n, d) else (scale k⁻¹ n', scale k⁻¹ d')
  | _, _ => (n, d)

/-- `lcm` up to a rational unit. -/
def lcm (a b : RFP) : RFP :=
  if a.isZ then b else if b.isZ then a else
  match divE (mul a b) (gcd a b) with
  | some l => l
  | none => mul a b

/-- Combine fractions `nᵢ / dᵢ` (depth `d`) into the coefficients of one polynomial in the next
variable over a common denominator: `(N, L)`, `N` of depth `d + 1`, `L` of depth `d`. -/
def common (one : RFP) (fs : List (RFP × RFP)) : Option (RFP × RFP) := do
  let L := fs.foldl (fun l f ↦ if f.1.isZ then l else lcm l f.2) one
  let cs ← fs.mapM fun f ↦ if f.1.isZ then some (zeroLike one) else
    (divE L f.2).map fun k ↦ mul f.1 k
  pure (mkP cs, L)
where
  zeroLike : RFP → RFP
    | c _ => c 0
    | p _ => p []

/-- A code of level `m` as a reduced fraction of polynomials in `x, t₀, …, tₘ₋₁` (depth `m + 1`);
`none` outside the line codes (`y` occurring). -/
def toRF : (m : ℕ) → LC m → Option (RFP × RFP)
  | 0, q =>
    match (q : GPoly (GFrac ℚ)) with
    | [] => some (p [], p [c 1])
    | f :: rest =>
      if rest.all fun g ↦ g.1.all (· == 0) then
        if f.2.all (· == 0) then none
        else some (reduce (mkP (f.1.map c)) (mkP (f.2.map c)))
      else none
  | m + 1, q => do
    let one := oneD (m + 1)
    let ns ← (q : GFrac (LC m)).1.mapM (toRF m)
    let ds ← (q : GFrac (LC m)).2.mapM (toRF m)
    let (N1, L1) ← common one ns
    let (N2, L2) ← common one ds
    if N2.isZ then none
    else pure (reduce (mul N1 (lift L2)) (mul N2 (lift L1)))

/-- The rational coefficients of a polynomial in `x` (depth `1`). -/
def leafs (a : RFP) : List ℚ := a.coeffs.map fun x ↦ match x with | c q => q | p _ => 0

/-- A fraction `N / D` of depth `m + 1` as a code of level `m`, in the form of `redL`: the
denominator monic in the last variable, the coefficients such codes, recursively. -/
def fromRF (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) : (m : ℕ) → RFP × RFP → LC m
  | 0, (N, D) =>
    if N.isZ then ([] : GPoly (GFrac ℚ)) else ([(N.leafs, D.leafs)] : GPoly (GFrac ℚ))
  | m + 1, (N, D) =>
    let l := D.lead
    ((N.coeffs.map fun a ↦ fromRF Fc ks m (reduce a l),
      D.coeffs.map fun a ↦ fromRF Fc ks m (reduce a l)) : GFrac (LC m))

end RFP

/-! ### The checked reduction -/

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- The untrusted candidate for a code of level `m + 1`. -/
def redFastCand (m : ℕ) (q : LC (m + 1)) : LC (m + 1) :=
  match RFP.toRF (m + 1) q with
  | some ND => RFP.fromRF Fc ks (m + 1) ND
  | none => q

/-- The check of the candidate: `A' B = A B'`, `B ≠ 0`, `B' ≠ 0`. -/
def redFastOK (m : ℕ) (q : LC (m + 1)) : Bool :=
  let O := MO Fc ks m
  let q' : GFrac (LC m) := q
  let r : GFrac (LC m) := redFastCand Fc ks m q
  !GPoly.isZero O q'.2 && !GPoly.isZero O r.2 &&
    GPoly.isZero O (GPoly.sub O (GPoly.mul O r.1 q'.2) (GPoly.mul O q'.1 r.2))

/-- **The checked fast reduction** at level `m + 1`: the candidate `A' / B'` replaces `A / B` when
`A' B = A B'` and `B, B' ≠ 0` (exact zero tests of `MO m`). -/
def redFast (m : ℕ) (q : LC (m + 1)) : LC (m + 1) :=
  if redFastOK Fc ks m q then redFastCand Fc ks m q else q

/-- The reduction at any level (`0`: the codes are reduced by the operations of `ℚ(x)`). -/
def redFastL : (m : ℕ) → LC m → LC m
  | 0, q => q
  | m + 1, q => redFast Fc ks m q

universe u

variable {Fc ks} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **The checked fast reduction keeps the value.** -/
theorem ev_redFast (m : ℕ) (h : T.Tr (m + 1)) (q : LC (m + 1)) :
    T.ev (m + 1) (redFast Fc ks m q) = T.ev (m + 1) q := by
  have hm : T.Tr m := h.of_succ
  unfold redFast
  by_cases hc : redFastOK Fc ks m q = true
  · simp only [hc, ↓reduceIte]
    simp only [redFastOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hq2, hr2⟩, hz⟩ := hc
    set M := T.MP m hm
    set r : GFrac (LC m) := redFastCand Fc ks m q with hr
    have hz' := (GPoly.isZero_iff M _).mp hz
    rw [GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_mul, sub_eq_zero] at hz'
    have hq2' : GPoly.toPoly M (q : GFrac (LC m)).2 ≠ 0 := fun h0 ↦ by
      rw [(GPoly.isZero_iff M _).mpr h0] at hq2; exact Bool.noConfusion hq2
    have hr2' : GPoly.toPoly M r.2 ≠ 0 := fun h0 ↦ by
      rw [(GPoly.isZero_iff M _).mpr h0] at hr2; exact Bool.noConfusion hr2
    have hne : ∀ Q : (T.F m)[X], Q ≠ 0 → aeval (T.ts m) Q ≠ 0 := fun Q hQ h0 ↦
      (h m (Nat.lt_succ_self m)) ⟨Q, hQ, h0⟩
    have haev : ∀ p, aeval (T.ts m) (GPoly.toPoly M p) = T.evP m p :=
      T.aeval_toPoly M (T.sem_MP m hm)
    have h1' := congrArg (aeval (T.ts m)) hz'
    rw [map_mul, map_mul, haev, haev, haev, haev] at h1'
    show T.evP m r.1 / T.evP m r.2 = T.evP m (q : GFrac (LC m)).1 / T.evP m (q : GFrac (LC m)).2
    rw [div_eq_div_iff (by rw [← haev]; exact hne _ hr2') (by rw [← haev]; exact hne _ hq2')]
    linear_combination h1'
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem ev_redFastL (m : ℕ) (h : T.Tr m) (q : LC m) :
    T.ev m (redFastL Fc ks m q) = T.ev m q := by
  cases m with
  | zero => rfl
  | succ m => exact T.ev_redFast m h q

end MTower

end Curves.MT
