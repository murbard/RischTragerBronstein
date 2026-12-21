import RischTragerBronstein.Mixed.FrontNKR189
import RischTragerBronstein.Computable.RatRoots

/-!
# Proposals for the logarithmic and polar parts at the finite poles of a where-curve (a193)

Unverified code: for `∫ Nu(θ)/De(θ)`, `θ` a root of `P(t, Y)` over a level `Fₘ(t)` with `t′ = η`,
and a rational root `a` of `De` such that `P(t, a)` has degree one in `t` (a place `(t₀, a)`
rational over `Fₘ`), `propRoot` expands the integrand in the local parameter `s = t − t₀`
(coefficients in `Fₘ`, `s′ = η − t₀′`), and returns

* the coefficients `eⱼ ∈ Fₘ` of a polar part `∑ⱼ eⱼ/(θ − a)ʲ` (Hermite reduction at the place),
* the residue `c ∈ ℚ` of what is left, the coefficient of `log(θ − a)`,

so that `Nu/De − (∑ eⱼ/(θ − a)ʲ)′ − c (θ − a)′/(θ − a)` has no pole at the place. Nothing is
proved here: `Mixed/FrontNKP193.lean` subtracts whatever is proposed and decides what is left with
the checked front end of a189 (`nkRChk`, `nk_iffTVR`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT.P193

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Series

variable {α : Type} (O : COps α)

/-- The code of a rational number. -/
def qC (q : ℚ) : α := O.mul (intC O q.num) (O.inv (O.natCast q.den))

/-- The product of two series, `K` terms. -/
def sMul (K : ℕ) (a b : List α) : List α := (GPoly.mul O (a.take K) (b.take K)).take K

/-- The inverse of a series with an invertible constant term, `K` terms. -/
def sInv (K : ℕ) (a : List α) : List α :=
  let a0 := O.inv (a.getD 0 O.zero)
  (List.range K).foldl (fun b n ↦ b ++ [if n = 0 then a0 else
    O.mul (O.neg a0) (lsumC O ((List.range n).map fun i ↦
      O.mul (a.getD (i + 1) O.zero) (b.getD (n - 1 - i) O.zero)))]) []

/-- `p(t₀ + s)` as a polynomial in `s`. -/
def tShift (t0 : α) (p : GPoly α) : List α :=
  p.foldr (fun c acc ↦ GPoly.add O [c] (GPoly.mul O acc [t0, O.one])) []

/-- The sum of two polynomials with series coefficients. -/
def pAdd : List (List α) → List (List α) → List (List α)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => GPoly.add O a b :: pAdd p q

/-- A Laurent series `s^v · a`, leading zeros removed. -/
def lNorm (x : ℤ × List α) : ℤ × List α :=
  let z := (x.2.takeWhile O.isZero).length
  (x.1 + z, x.2.drop z)

/-- The coefficient of `s^p`. -/
def lCoef (x : ℤ × List α) (p : ℤ) : α :=
  if p < x.1 then O.zero else x.2.getD (p - x.1).toNat O.zero

def lMul (K : ℕ) (x y : ℤ × List α) : ℤ × List α := (x.1 + y.1, sMul O K x.2 y.2)

def lInv (K : ℕ) (x : ℤ × List α) : ℤ × List α :=
  let x' := lNorm O x
  (-x'.1, sInv O K x'.2)

def lScale (c : α) (x : ℤ × List α) : ℤ × List α := (x.1, x.2.map (O.mul c))

def lSub (K : ℕ) (x y : ℤ × List α) : ℤ × List α :=
  let v := min x.1 y.1
  (v, (List.range K).map fun i ↦ O.add (lCoef O x (v + i)) (O.neg (lCoef O y (v + i))))

def lPow (K : ℕ) (x : ℤ × List α) : ℕ → ℤ × List α
  | 0 => (0, [O.one])
  | j + 1 => lMul O K x (lPow K x j)

/-- The derivation: `(∑ aᵢ s^{v+i})′ = ∑ aᵢ′ s^{v+i} + (v + i) aᵢ σ s^{v+i−1}`, `σ = s′`. -/
def lD (σ : α) (x : ℤ × List α) : ℤ × List α :=
  (x.1 - 1, (List.range (x.2.length + 1)).map fun (j : ℕ) ↦
    O.add (O.mul (O.mul (intC O (x.1 + (j : ℤ))) (x.2.getD j O.zero)) σ)
      (if j = 0 then O.zero else O.deriv (x.2.getD (j - 1) O.zero)))

/-- A rational function of `t` as a series in `s = t − t₀` (`none` at a pole). -/
def cSer (K : ℕ) (t0 : α) (q : GPoly α × GPoly α) : Option (List α) :=
  let d := tShift O t0 q.2
  if O.isZero (d.getD 0 O.zero) then none else some (sMul O K (tShift O t0 q.1) (sInv O K d))

/-- A polynomial with series coefficients at a series. -/
def evS (K : ℕ) (θs : List α) (p : List (List α)) : List α :=
  p.foldr (fun c acc ↦ GPoly.add O c (sMul O K acc θs)) []

end Series

/-- The rational number of a reduced code, if it is one. -/
def ratOfLC : (m : ℕ) → LC m → Option ℚ
  | 0, q =>
    match (q : GPoly (GFrac ℚ)) with
    | [] => some 0
    | [(n, d)] =>
      match n, d with
      | [], _ => some 0
      | [a], [b] => if b = 0 then none else some (a / b)
      | _, _ => none
    | _ => none
  | m + 1, q =>
    match (q : GFrac (LC m)).1, (q : GFrac (LC m)).2 with
    | [], _ => some 0
    | [a], [b] => do
      let x ← ratOfLC m a
      let y ← ratOfLC m b
      if y = 0 then none else some (x / y)
    | _, _ => none

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- The proposal at the rational root `a` of the denominator: the residue and the polar
coefficients `(eⱼ, j)`. -/
def propRoot (m : ℕ) (η : LC m) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1)))
    (a : ℚ) (K : ℕ) : Option (ℚ × List (LC m × ℕ)) :=
  let O := MOr Fc ks m
  let ac := qC O a
  let pa := GPoly.trim O ((List.range Pp.length).foldr (fun i acc ↦
    GPoly.add O (GPoly.smul O (qC O (a ^ i)) (Pp.getD i [])) acc) [qC O (a ^ Pp.length)])
  if pa.length ≠ 2 then none else
  let t0 := O.neg (O.mul (pa.getD 0 O.zero) (O.inv (pa.getD 1 O.one)))
  let σ := O.add η (O.neg (O.deriv t0))
  if O.isZero σ then none else
  let A : List (List (LC m)) := Pp.map (tShift O t0) ++ [[O.one]]
  let B : List (List (LC m)) := A.foldr (fun c acc ↦
    pAdd O [c] (pAdd O ([] :: acc) (acc.map fun l ↦ l.map (O.mul ac)))) []
  let B1 := B.getD 1 []
  if O.isZero (B1.getD 0 O.zero) then none else
  let B1i := sInv O K B1
  let Y := (List.range K).foldl (fun (Y : List (LC m)) _ ↦
    let r := (List.range B.length).foldl (fun (acc : List (LC m) × List (LC m)) j ↦
      (if j = 1 then acc.1 else GPoly.add O acc.1 (sMul O K (B.getD j []) acc.2),
        sMul O K acc.2 Y)) ([], [O.one])
    sMul O K (GPoly.neg O r.1) B1i) []
  let θs := GPoly.add O [ac] Y
  match Front.allSomeL (Nu.map fun q ↦ cSer O K t0 (redL Fc ks (m + 1) q)),
    Front.allSomeL (De.map fun q ↦ cSer O K t0 (redL Fc ks (m + 1) q)) with
  | some Nc, some Dc =>
    let Ds := lNorm O (0, evS O K θs Dc)
    if Ds.2.isEmpty then none else
    let fL := lNorm O (lMul O K (0, evS O K θs Nc) (lInv O K Ds))
    let UL := lNorm O (0, Y)
    if UL.2.isEmpty then none else
    let k := (-fL.1).toNat
    if fL.2.isEmpty || k = 0 then some (0, []) else
    let rd := (List.range (k - 1)).foldl (fun (rd : (ℤ × List (LC m)) × List (LC m × ℕ)) i ↦
      let j := k - 1 - i
      let W := lInv O K (lPow O K UL j)
      let dW := lD O σ W
      let p : ℤ := -(j : ℤ) - 1
      let e := O.mul (lCoef O rd.1 p) (O.inv (lCoef O dW p))
      (lSub O K rd.1 (lD O σ (lScale O e W)), (e, j) :: rd.2)) (fL, [])
    let Λ := lMul O K (lD O σ UL) (lInv O K UL)
    let cc := O.mul (lCoef O rd.1 (-1)) (O.inv (lCoef O Λ (-1)))
    (ratOfLC m cc).map fun c ↦ (c, rd.2.filter fun ej ↦ !(O.isZero ej.1))
  | _, _ => none

/-- **The proposal** (unverified): logarithms `(c, U)` and polar parts `(Wn, Wd)` (for
`(Wn/Wd)′`), at the rational roots of the denominator made monic (its coefficients divided by the
leading one must be rational numbers). -/
def nkProp (m : ℕ) (η : LC m) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) :
    List (ℚ × GPoly (LC (m + 1))) × List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))) :=
  let O1 := MOr Fc ks (m + 1)
  let Dt := GPoly.trim O1 De
  let lci := O1.inv (Dt.getLastD O1.one)
  match Front.allSomeL (Dt.map fun q ↦ ratOfLC (m + 1) (O1.mul q lci)) with
  | none => ([], [])
  | some Dq =>
    let Dq : List ℚ := (Dq.reverse.dropWhile (· = 0)).reverse
    if Dq.length < 2 then ([], []) else
    let roots : List ℚ := ((ratRootsQ Dq).eraseDups).filter fun a ↦
      Dq.foldr (fun c acc ↦ c + a * acc) 0 = 0
    let K := 2 * Dq.length + 2
    roots.foldl (fun (acc : List (ℚ × GPoly (LC (m + 1))) × List (GPoly (LC (m + 1)) × GPoly (LC (m + 1)))) a ↦
      match propRoot Fc ks m η Pp Nu De a K with
      | none => acc
      | some cd =>
        let c : ℚ := cd.1
        let ders : List (LC m × ℕ) := cd.2
        let U : GPoly (LC (m + 1)) := [qC O1 (-a), O1.one]
        ((if c = 0 then acc.1 else acc.1 ++ [(c, U)]),
          acc.2 ++ ders.map fun (ej : LC m × ℕ) ↦
            ([polyCode Fc ks m [ej.1]], sysPowC O1 U ej.2))) ([], [])

end Curves.MT.P193
