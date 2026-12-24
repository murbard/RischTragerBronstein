import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.LogLin231b

/-!
# (a231b) Two readings for inputs left undecided

* `a231LogLinText` (t018, `tanh(log x + 1) tanh(2 log x + 2)/x`): the parsed expression (the
  hyperbolic functions written with exponentials by the parser) as an expression of `Uni.UE`,
  then `Uni.llDecide` (`Uni.llDecide_spec`, `Uni.llDecide_ok`): every node is a constant
  expression or an exponential of `k log x + c`, `k` an integer; *elementary* only.
* `a231TrigMultText` (r4004, `cos(3x + 2)³/sin(6x + 4)^(11/2)`): the arguments of the sines and
  the cosines are integer multiples `k b` of one polynomial `b` (`polyBase`: `6x + 4 = 2(3x + 2)`;
  the routes of the chain know the multiples `k x` only, `PE.xMult?`, or one argument,
  `PE.toTEb`); `sin(k b)`, `cos(k b)` written in `S = sin b`, `C = cos b` by the addition
  formulas (`csT`, as `PE.toTE` does for `k x`; `csT_val`: the value of that expression is
  `Uni.UT.csK S C k`, the value of `Uni.UT.sinK k`, `Uni.UT.cosK k`), then the decider of the
  chain for one argument, `Uni.subTXG` (`Uni.subTXG_spec`).
* `a231Text`: the first of the two that answers.

Tried only on an input that the other routes leave undecided (`Main.lean`), in every mode. The
gates: `a231LogLinText` is a syntactic test (linear in the size of the input);
`a231TrigMultText` runs `Uni.subTXG` only when the input has at least two different
arguments of sines and cosines, all polynomials proportional to one another.
-/

namespace RTB.CLI

open Uni

/-- (a231b) **Exponentials of `k log x + c`** (t018): `Uni.llDecide` on the parsed expression. -/
def a231LogLinText (p : PE) : Option (List String) := do
  if !p.trigArgsAll.isEmpty then none
  let ue ← p.toUE
  -- (only inputs with a logarithm under an exponential: the others have their own routes)
  if !(ue.nodes.any fun (n : Uni.UE) ↦ match n with
      | .exp a => !Uni.akcC a
      | _ => false) then none
  let b ← Uni.llDecide ue
  if !b then none
  pure ["integrand = " ++ p.str ++ ", every exponential exp(k*log(x) + c) with k an integer " ++
      "and c without x: a rational function of x with constant coefficients",
    "elementary",
    "[certified decision: the value of Uni.llDecide on the parsed expression " ++
      "(Uni.llDecide_spec, Uni.llDecide_ok: in every differential field where the nodes are " ++
      "realized, an exponential t of k*log(x) + c has t' = (k/x) t, so t/x^k is a constant; " ++
      "the nodes without x are constants; the value lies in C(x), C the constants, and has " ++
      "an elementary integral, hei_of_mem_adjoin_x): elementary only]"]

/-- (a231b) The value of the expression `csT k` of the parser is the pair of
`Uni.UT.csK S C k`: `cos(k b)`, `sin(k b)` from `C = cos b`, `S = sin b` by the addition
formulas, as `Uni.UT.sinK k`, `Uni.UT.cosK k` are read. -/
theorem csT_val {E : Type*} [Field E] (x S C : E) (ρ : Uni.TE → E) : ∀ k : ℕ,
    (Uni.TE.val x S C ρ (csT k).1, Uni.TE.val x S C ρ (csT k).2) = Uni.UT.csK S C k
  | 0 => by simp [csT, Uni.TE.val, Uni.UT.csK]
  | 1 => by simp [csT, Uni.TE.val, Uni.UT.csK]
  | k + 2 => by
    have h := csT_val x S C ρ (k + 1)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [Uni.UT.csK, ← h1, ← h2]
    simp only [csT, Uni.TE.val]
    rw [sub_eq_add_neg]

/-- (a231b) The base of the arguments of the sines and the cosines: at least two arguments,
all polynomials proportional to one another; the base `b` (the argument of the input equal to
it, when there is one) and the integer `k` of an argument `k b`. -/
def a231Base (p : PE) : Option (PE × (PE → Option ℤ)) := do
  let args := p.trigArgs
  if args.length < 2 then none
  let ts ← args.mapM PE.polyArgC?
  let bT ← polyBase ts
  let b0 := (args.find? fun (a : PE) ↦ a.polyArgC?.bind (polyRatio bT) == some 1).getD
    (PE.ofPoly bT)
  pure (b0, fun (e : PE) ↦ (e.polyArgC?.bind (polyRatio bT)).bind fun (k : ℚ) ↦
    if k.den = 1 then some k.num else none)

/-- (a231b) `PE.toTEb` with the multiples `k b` of the argument (`kT`) by the addition
formulas (`csT`). -/
def PE.a231TE (kT : PE → Option ℤ) (b0 : PE) (bT : Uni.TE) : PE → Option Uni.TE
  | .x => some .x
  | .num q => some (.cst q)
  | .add a c =>
    if PE.add a c = b0 then some bT
    else do pure (.add (← PE.a231TE kT b0 bT a) (← PE.a231TE kT b0 bT c))
  | .mul a c =>
    if PE.mul a c = b0 then some bT
    else do pure (.mul (← PE.a231TE kT b0 bT a) (← PE.a231TE kT b0 bT c))
  | .neg a => if PE.neg a = b0 then some bT else do pure (.neg (← PE.a231TE kT b0 bT a))
  | .inv a => if PE.inv a = b0 then some bT else do pure (.inv (← PE.a231TE kT b0 bT a))
  | .sin a => do
    let k ← kT a
    if k = 0 then none
    else if 0 < k then pure (csT k.toNat).2 else pure (.neg (csT (-k).toNat).2)
  | .cos a => do
    let k ← kT a
    if k = 0 then none else pure (csT k.natAbs).1
  | .root n a =>
    if PE.root n a = b0 then some bT else do pure (.root n (← PE.a231TE kT b0 bT a))
  | .exp a => if PE.exp a = b0 then some bT else do pure (.exp (← PE.a231TE kT b0 bT a))
  | .log a => if PE.log a = b0 then some bT else do pure (.log (← PE.a231TE kT b0 bT a))
  | .atan a => if PE.atan a = b0 then some bT else do pure (.atan (← PE.a231TE kT b0 bT a))

/-- (a231b) **Sines and cosines of integer multiples of one polynomial argument** (r4004):
`Uni.subTXG` (`Uni.subTXG_spec`) on the expression in `S = sin b`, `C = cos b`. -/
def a231TrigMultText (p : PE) (search cert : Bool) : Option (List String) := do
  let (b0, kT) ← a231Base p
  let (k, xs) ← subKOf? b0
  let te ← PE.a231TE kT b0 k.b p
  -- (as `refTextE`: without `cert`, the library's copy of the radical normalisation)
  let radC : Uni.UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × Uni.UE) :=
    if cert then radCert else Uni.radCertL
  let b ← Uni.subTXG (uSearchU search) radC k te
  let ms := ", ".intercalate (p.trigArgs.filterMap fun (a : PE) ↦
    (kT a).map fun (j : ℤ) ↦ s!"{a.str} = ({j})*u")
  pure [s!"integrand = {p.str}, read with u = {b0.str}: x = {xs}, {ms}, S = sin u, C = cos u, " ++
      "sin(k u) and cos(k u) written in S, C by the addition formulas, then t = tan(u/2)",
    if b then "elementary" else "not elementary",
    "[certified decision: the value of subTXG on the parsed expression, the sines and cosines " ++
      "of the multiples k u read as the polynomials in S, C of the addition formulas (csT_val: " ++
      "their values are those of Uni.UT.sinK k, Uni.UT.cosK k) (subTXG_spec: in every " ++
      "differential field with S' = b'C, C' = -b'S, S^2 + C^2 = 1, b the argument; the " ++
      "change of variable u = b with the derivation (b')^(-1) d/dx, x and the nodes read in " ++
      "u; then t = tan(u/2) and uDecideX, uDecide0, hexpDecide, epDecide, ldDecide or " ++
      "exDecideG (exDecide with a size bound on its linear system), the nodes of x put " ++
      "back by subG_spec)]"]

/-- (a231b) The two readings on the input as typed: `none` on a parse error or without a
decision. -/
def a231Text (s : String) (search cert : Bool) : Option (List String) :=
  match parse s with
  | .ok p => (a231LogLinText p).orElse fun _ ↦ a231TrigMultText p search cert
  | .error _ => none

end RTB.CLI
