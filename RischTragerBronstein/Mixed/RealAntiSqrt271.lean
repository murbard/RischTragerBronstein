import RischTragerBronstein.Mixed.RealAnti271
import RischTragerBronstein.Mixed.UnifiedConst

/-!
# Real antiderivatives with constants in a number field, in particular `ℚ(√d)` (a271, G9)

`integrateRealNF f r` is `RA271.integrateRationalReal` with constants in `ℚ[k]/(f)`
(`NFC.NF f`), an element `∑ cᵢ kⁱ` being written as the expression `∑ cᵢ rⁱ` in a given
expression `r` (`nfUE`).  `integrateRealNF_spec`: `(val F)′ = A/D` when the value of `r` is a
root of `f` and a constant.

`integrateRealSqrt d` is the case `f = k² − d`, `r = root 2 (cst d)`; the irreducibility of
`k² − d` is checked (`Kron.irredQ`).  `integrateRealSqrt_spec` asks, besides `Realizes`, that the
value of the node `√d` has square `d` (part of `Realizes` when the node occurs in the answer).

`render`: a printer of the data of an answer.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Uni

namespace RA271

open CPoly CPoly.LTA UE

/-- `∑ cᵢ rⁱ` as an expression. -/
def nfPolyUE (r : UE) : CPoly ℚ → UE
  | [] => .cst 0
  | c :: p => .add (.cst c) (.mul r (nfPolyUE r p))

/-- An element of `ℚ[k]/(f)` as an expression in `r`. -/
def nfUE (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (r : UE) (k : NFC.NF f) : UE :=
  nfPolyUE r k.1

/-- The real antiderivative with constants in `ℚ[k]/(f)`, `k` written `r`. -/
def integrateRealNF (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (r : UE) (A D : CPoly ℚ)
    (lc : NFC.NF f) (as : List (NFC.NF f)) (uvs : List (NFC.NF f × NFC.NF f)) : Option UE :=
  integrateRationalReal (nfUE f r) A D lc as uvs

section Sem

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

lemma val_nfPolyUE (r : UE) (p : CPoly ℚ) :
    val x ρ (nfPolyUE r p) = aeval (val x ρ r) (toPoly p) := by
  induction p with
  | nil => simp [nfPolyUE, val]
  | cons c p ih => simp [nfPolyUE, val, ih]

/-- The real antiderivative over a number field is an antiderivative, under `LA` only. -/
theorem integrateRealNF_specLA (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] {r : UE}
    {A D : CPoly ℚ} {lc : NFC.NF f} {as : List (NFC.NF f)} {uvs : List (NFC.NF f × NFC.NF f)}
    {F : UE} (h : integrateRealNF f r A D lc as uvs = some F)
    (hx : x′ = 1) (hLA : LA x ρ F.nodes) (hroot : aeval (val x ρ r) (toPoly f) = 0)
    (hconst : (val x ρ r)′ = 0) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) :=
  integrateRationalReal_specLA x ρ (nfUE f r) (nfHom f (val x ρ r) hroot) h hx hLA
    (fun k ↦ by rw [nfUE, val_nfPolyUE, nfHom_apply])
    (fun k ↦ nfHom_deriv f _ hroot hconst k)

/-- **The real antiderivative over a number field is an antiderivative.** -/
theorem integrateRealNF_spec (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] {r : UE}
    {A D : CPoly ℚ} {lc : NFC.NF f} {as : List (NFC.NF f)} {uvs : List (NFC.NF f × NFC.NF f)}
    {F : UE} (h : integrateRealNF f r A D lc as uvs = some F)
    (hx : x′ = 1) (hR : Realizes x ρ F) (hroot : aeval (val x ρ r) (toPoly f) = 0)
    (hconst : (val x ρ r)′ = 0) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) :=
  integrateRealNF_specLA x ρ f h hx (LA_of_realizes x ρ hR) hroot hconst

end Sem

/-- **The real antiderivative with constants in `ℚ(√d)`**; an element `a + b√d` is given by the
list `[a, b]`. -/
def integrateRealSqrt (d : ℚ) (A D : CPoly ℚ) (lc : CPoly ℚ) (as : List (CPoly ℚ))
    (uvs : List (CPoly ℚ × CPoly ℚ)) : Option UE :=
  if h : Kron.irredQ [-d, 0, 1] = true then
    haveI : Fact (Irreducible (toPoly ([-d, 0, 1] : CPoly ℚ))) := ⟨Kron.irredQ_sound _ h⟩
    integrateRealNF [-d, 0, 1] (.root 2 (.cst d)) A D (NFC.mk _ lc) (as.map (NFC.mk _))
      (uvs.map fun p ↦ (NFC.mk _ p.1, NFC.mk _ p.2))
  else none

/-- The real antiderivative over `ℚ(√d)` is an antiderivative, under `LA` only. -/
theorem integrateRealSqrt_specLA {d : ℚ} {A D lc : CPoly ℚ} {as : List (CPoly ℚ)}
    {uvs : List (CPoly ℚ × CPoly ℚ)} {F : UE} (h : integrateRealSqrt d A D lc as uvs = some F)
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hLA : LA x ρ F.nodes) (hroot : ρ (.root 2 (.cst d)) ^ 2 = (d : E)) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) := by
  unfold integrateRealSqrt at h
  split_ifs at h with hirr
  have : Fact (Irreducible (toPoly ([-d, 0, 1] : CPoly ℚ))) := ⟨Kron.irredQ_sound _ hirr⟩
  set θ := ρ (.root 2 (.cst d)) with hθ
  have h1 : aeval (val x ρ (.root 2 (.cst d))) (toPoly ([-d, 0, 1] : CPoly ℚ)) = 0 := by
    simp only [val, ← hθ]
    simp [toPoly]
    linear_combination hroot
  have h2 : (val x ρ (.root 2 (.cst d)))′ = 0 := by
    simp only [val, ← hθ]
    by_cases h0 : θ = 0
    · rw [h0, map_zero]
    · have hd := congrArg (fun y : E ↦ y′) hroot
      simp only [pow_two, Derivation.leibniz, smul_eq_mul, deriv_ratCast_L] at hd
      have h3 : (2 : E) * θ * θ′ = 0 := by linear_combination hd
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero two_ne_zero h0)
      · exact h4
  exact integrateRealNF_specLA x ρ _ h hx hLA h1 h2

/-- **The real antiderivative over `ℚ(√d)` is an antiderivative.** -/
theorem integrateRealSqrt_spec {d : ℚ} {A D lc : CPoly ℚ} {as : List (CPoly ℚ)}
    {uvs : List (CPoly ℚ × CPoly ℚ)} {F : UE} (h : integrateRealSqrt d A D lc as uvs = some F)
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ F) (hroot : ρ (.root 2 (.cst d)) ^ 2 = (d : E)) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) :=
  integrateRealSqrt_specLA h x ρ hx (LA_of_realizes x ρ hR) hroot

/-! ### A printer of the data -/

/-- A rational number. -/
def qS (q : ℚ) : String :=
  if q.den = 1 then (if q.num < 0 then s!"({q.num})" else toString q.num)
  else if q.num < 0 then s!"({q.num}/{q.den})" else s!"{q.num}/{q.den}"

/-- `a + b√d` given as `[a, b]`. -/
def sqS (d : ℚ) (l : CPoly ℚ) : String :=
  match trim l with
  | [] => "0"
  | [a] => qS a
  | [a, b] => if a = 0 then s!"{qS b}*sqrt({qS d})" else s!"({qS a} + {qS b}*sqrt({qS d}))"
  | l => toString (repr l)

/-- A polynomial in `x`, the coefficients printed by `sh`. -/
def polyS {K : Type*} [Zero K] [One K] [DecidableEq K] (sh : K → String) (p : CPoly K) : String :=
  let ts := (p.zipIdx.filter fun ci ↦ ci.1 ≠ 0).map fun ci ↦
    if ci.2 = 0 then sh ci.1
    else (if ci.1 = 1 then "" else sh ci.1 ++ "*") ++ (if ci.2 = 1 then "x" else s!"x^{ci.2}")
  if ts = [] then "0" else " + ".intercalate ts.reverse

/-- The answer `gn/gd + Q + ∑ c log S + ∑ (U log N + V ∑ 2 atan w)`. -/
def render {K : Type*} [Zero K] [One K] [DecidableEq K] (sh : K → String)
    (R : RationalIntegral ℚ × RealLog K) : String :=
  let rat := (if isZero R.1.gn then [] else [s!"({polyS qS R.1.gn})/({polyS qS R.1.gd})"]) ++
    (if isZero R.1.Q then [] else [polyS qS R.1.Q])
  let logs := (R.2.logs.filter fun l ↦ l.1 ≠ 0).map fun l ↦ s!"{sh l.1}*log({polyS sh l.2})"
  let pairs := R.2.pairs.flatMap fun p ↦
    (if p.U = 0 then [] else [s!"{sh p.U}*log({polyS sh p.N})"]) ++
    (if p.V = 0 then [] else p.ws.map fun w ↦ s!"2*{sh p.V}*atan({polyS sh w})")
  let ts := rat ++ logs ++ pairs
  if ts = [] then "0" else " + ".intercalate ts

/-- The printed real antiderivative over `ℚ`. -/
def showRealQ (A D : CPoly ℚ) (lc : ℚ) (as : List ℚ) (uvs : List (ℚ × ℚ)) : Option String :=
  (integrateRationalRealData A D lc as uvs).map (render qS)

/-- The printed real antiderivative over `ℚ(√d)`. -/
def showRealSqrt (d : ℚ) (A D : CPoly ℚ) (lc : CPoly ℚ) (as : List (CPoly ℚ))
    (uvs : List (CPoly ℚ × CPoly ℚ)) : Option String :=
  if h : Kron.irredQ [-d, 0, 1] = true then
    haveI : Fact (Irreducible (toPoly ([-d, 0, 1] : CPoly ℚ))) := ⟨Kron.irredQ_sound _ h⟩
    (integrateRationalRealData (K := NFC.NF [-d, 0, 1]) A D (NFC.mk _ lc) (as.map (NFC.mk _))
      (uvs.map fun p ↦ (NFC.mk _ p.1, NFC.mk _ p.2))).map (render fun k ↦ sqS d k.1)
  else none

/-- A term over `ℚ` read over `K`. -/
def castTerm {K : Type*} [RatCast K] (T : LogTerm ℚ) : LogTerm K :=
  ⟨castK T.Q, castK T.cn, castK T.cd, T.S.map castK⟩

/-- The printed real form of a logarithmic part given as terms `(Q, c, S)` over `ℚ` with the
roots of the `Q` in `ℚ(√d)` (leading coefficient, roots, pairs): the data of `realOfCert`. -/
def showCertSqrt (d : ℚ) (A D : CPoly ℚ)
    (items : List (LogTerm ℚ × CPoly ℚ × List (CPoly ℚ) × List (CPoly ℚ × CPoly ℚ))) :
    Option String :=
  if h : Kron.irredQ [-d, 0, 1] = true then
    haveI : Fact (Irreducible (toPoly ([-d, 0, 1] : CPoly ℚ))) := ⟨Kron.irredQ_sound _ h⟩
    let its : List (RTItem (NFC.NF [-d, 0, 1])) := items.map fun it ↦
      ⟨castTerm it.1, NFC.mk _ it.2.1, it.2.2.1.map (NFC.mk _),
        it.2.2.2.map fun p ↦ (NFC.mk _ p.1, NFC.mk _ p.2)⟩
    if (its.all fun it ↦ facCheck it.T.Q it.lc it.as it.uvs) = true then
      (logToRealList its).map fun Ls ↦
        render (fun k ↦ sqS d k.1)
          (integrateRational A D, ⟨Ls.flatMap (·.logs), Ls.flatMap (·.pairs)⟩)
    else none
  else none

end RA271

end Uni

open Uni.RA271 in
#eval showRealQ [1] [1, 0, 1] 1 [] [(0, -1)]
open Uni.RA271 in
#eval (integrateRealQ [1] [1, 0, 1] 1 [] [(0, -1)]).isSome
-- 1/(x³+1)
open Uni.RA271 in
#eval showRealSqrt 3 [1] [1, 0, 0, 1] [1] [[-1]] [([1/2], [0, -1/2])]
open Uni.RA271 in
#eval (integrateRealSqrt 3 [1] [1, 0, 0, 1] [1] [[-1]] [([1/2], [0, -1/2])]).isSome
-- 1/(x⁴+1)
open Uni.RA271 in
#eval showRealSqrt 2 [1] [1, 0, 0, 0, 1] [1] [] [([0, 1/2], [0, -1/2]), ([0, -1/2], [0, -1/2])]
-- x/(x⁴+x²+1)
open Uni.RA271 in
#eval showRealSqrt 3 [0, 1] [1, 0, 1, 0, 1] [1] [] [([-1/2], [0, -1/2]), ([1/2], [0, -1/2])]
-- 1/(x⁶+1)
open Uni.RA271 in
#eval showRealSqrt 3 [1] [1, 0, 0, 0, 0, 0, 1] [1] []
  [([0], [-1]), ([0, 1/2], [-1/2]), ([0, -1/2], [-1/2])]
-- (x²+1)/(x⁴+3x²+1)
open Uni.RA271 in
#eval showRealSqrt 5 [1, 0, 1] [1, 0, 3, 0, 1] [1] []
  [([0], [-1/2, -1/2]), ([0], [1/2, -1/2])]
open Uni.RA271 in
#eval (integrateRealSqrt 5 [1, 0, 1] [1, 0, 3, 0, 1] [1] [] [([0], [-1/2, -1/2]), ([0], [1/2, -1/2])]).isSome
-- (x²+1)/(x⁴+3x²+1) in Rothstein–Trager form: Q = 20z² + 1, S = x² + 10 z x − 1
-- (the answer of `realOfCert`; its theorem `realOfCert_spec` needs the certificate's soundness)
open Uni.RA271 CPoly.LTA in
#eval showCertSqrt 5 [1, 0, 1] [1, 0, 3, 0, 1]
  [(⟨[1, 0, 20], [0, 1], [1], [[-1], [0, 10], [1]]⟩, [20], [], [([0], [0, -1/10])])]
-- 1/(x²+1) in Rothstein–Trager form: Q = 4z² + 1, S = x + 2 z
open Uni.RA271 CPoly.LTA in
#eval showCertSqrt 5 [1] [1, 0, 1]
  [(⟨[1, 0, 4], [0, 1], [1], [[0, 2], [1]]⟩, [4], [], [([0], [1/2])])]
