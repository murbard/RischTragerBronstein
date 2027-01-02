import RischTragerBronstein.CLI.Anti293
import RischTragerBronstein.CLI.Read294
import RischTragerBronstein.CLI.Grade291
import RischTragerBronstein.Mixed.RatGen297
import RischTragerBronstein.Computable.LogPartPropose

/-!
# (a297, round 19) Antiderivatives by theorem for the routes that change the variable

An answer "elementary" of a route that returns only a Boolean has no antiderivative. Many of
these routes decide after a change of variable that makes the integrand `R(w) w′`, `R` a
rational function over `ℚ`, `w` an element of the field of the integrand. `a297Hook` gives such
an answer its antiderivative with a theorem, in the four modes:

1. **a reading** `⟦e⟧ = q (A/D)(⟦w⟧) ⟦w⟧′` of the parsed expression `e` (`Uni.A297.RatRd`):
   * by theorem, without any check, for a rational function of `x` (`a297_x_rd`), one radical
     of a Möbius transformation of `x` (`Uni.A297.mob_rd`, the route of a293) and a Chebyshev
     binomial (`Uni.A297.cheb_rd`);
   * by the checked certificate `Uni.A297.genChk e w Rx` (`genChk_rd`) for a pair `(w, Rx)`
     proposed by unverified code (`a297Props`): `w` a node of `e` (an exponential, a logarithm, an
     arctangent, a radical; the other atoms are given rational values in the proposal), two
     radicals of one radicand with coprime indices (`w = r₁^a r₂^b`), Euler's substitutions for
     `sqrt(a x² + b x + c)` with a rational point, a root of `l₀ + l₁ x + c sqrt(q)` with
     `l₁² = c² a₂` (the case `x = C(w)/B(w)` of `nqDecide`). A wrong proposal is rejected by the
     check; it cannot give a wrong answer.
   The readings are tried in this order (`a297Rds`); the first whose residues are all rational
   gives the answer.
2. **the antiderivative** by the rational integrator of the library read at `w`
   (`Uni.A297.ratGen_anti`: Hermite's reduction `Mob293.ratVar_anti`, and
   `CPoly.logPartCheck_sound` for the logarithms when every residue is rational). When a residue
   is not rational nothing is printed here. A logarithm with coefficient zero is not written
   (`a297_nz`: the statement without these terms).
3. **the text printed is read back**: the line is written from lists of coefficients
   (`polyStr`), then **parsed by the parser of the tool** (`parse`, the definition of the input
   language) into trees `Fg`, `Fs`; `Uni.A297.antiChk` checks, by the verified reading
   `Uni.UE.ratOf` and a cross multiplication, that these trees are `gn/gd + Q` and the logands of
   the theorem. The theorem `Uni.A297.ratAnti_ok` is then about the trees of the printed text
   (with `w` for the variable), not about a value that a printer is trusted to render. The text
   of `w` is parsed back and compared with the tree of `w` (`a297WStr`: the text of the printer
   of the tool, or the delimited text `a297Show` when the parser does not read the first back
   as `w`).
4. **for the function typed**: when `a290Point` finds a rational point,
   `Uni.R294.anti_real` (`a297_spec`) states the identity for the germ of the function of the
   typed tree; otherwise the tag states it in every differential field realizing the nodes of
   the parsed expression (`a297_abs`).

`RTB_A297=0` switches the hook off; `RTB_MS297` (2000) is its clock in milliseconds.
-/

open Filter Topology Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open Uni CPoly

/-! ### Theorems cited by the tags -/

/-- **A rational function of `x`**: `⟦e⟧ = (A/D)(x) x′` for `Uni.UE.ratOf e = some (A, D)`. -/
theorem a297_x_rd (e : UE) (A D : CPoly ℚ) (h : Uni.UE.ratOf e = some (A, D)) :
    A297.RatRd e .x 1 A D := fun x ρ hx _ ↦ by
  have hw : (UE.val x ρ UE.x)′ ≠ 0 := by
    show x′ ≠ 0
    rw [hx]
    exact one_ne_zero
  refine ⟨?_, hw⟩
  have hv := Uni.UE.ratOf_val x ρ (Mob293.P_ne_of_deriv x (by rw [hx]; exact one_ne_zero)) e (A, D) h
  show UE.val x ρ e = ((1 : ℚ) : _) * (Biquad.P x A / Biquad.P x D * x′)
  rw [hv, hx, Rat.cast_one, one_mul, mul_one]

/-- **The statement in every differential field** (no point needed): the trees of the printed
text are an antiderivative of the parsed expression. -/
theorem a297_abs {e w : UE} {q : ℚ} {A D : CPoly ℚ} (hrd : A297.RatRd e w q A D)
    {Lc : List (ℚ × List (CPoly ℚ))} {Fg : UE} {Fs : List UE}
    (h : A297.antiChk A D Lc Fg Fs = true) : R294.AntiOK e (A297.ratAnti w q Lc Fg Fs) :=
  A297.ratAnti_ok e w q A D hrd Lc Fg Fs h

/-- The logarithms with coefficient zero left out. -/
def a297NZ (A : RA232.Anti) : RA232.Anti := (A.1, A.2.filter fun p ↦ decide (p.1 ≠ 0))

/-- **The terms with coefficient zero are not printed**: the statement without them. -/
theorem a297_nz {e : UE} {A : RA232.Anti} (h : R294.AntiOK e A) : R294.AntiOK e (a297NZ A) := by
  intro E _ _ _ x ρ hx hR
  rw [h x ρ hx hR]
  congr 1
  show _ = ((A.2.filter fun p ↦ decide (p.1 ≠ 0)).map _).sum
  induction A.2 with
  | nil => rfl
  | cons p L ih =>
    by_cases hp : p.1 = 0
    · rw [List.filter_cons_of_neg (by simpa using hp), List.map_cons, List.sum_cons, ih, hp]
      simp
    · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih]

/-- **The statement for the function typed**, as germs at the point `t` of `a290Point`. -/
theorem a297_spec {a : RM.UET} {e w : UE} {q : ℚ} {A D : CPoly ℚ} (hrd : A297.RatRd e w q A D)
    {Lc : List (ℚ × List (CPoly ℚ))} {Fg : UE} {Fs : List UE}
    (h : A297.antiChk A D Lc Fg Fs = true) {t : ℚ} (hp : a290Point a e = some t)
    (hs : R294.antiSub e (a297NZ (A297.ratAnti w q Lc Fg Fs)) = true) :
    R294.AntiAt a t (a297NZ (A297.ratAnti w q Lc Fg Fs)) :=
  a294Anti_spec (a297_nz (a297_abs hrd h)) hp hs

/-! ### Proposals (unverified code: every proposal is checked by `Uni.A297.genChk`) -/

/-- A list of coefficients as a tree in `x` (Horner). -/
def a297Poly : CPoly ℚ → UE
  | [] => .cst 0
  | [a] => .cst a
  | a :: b :: p => .add (.cst a) (.mul .x (a297Poly (b :: p)))

/-- `n/d` as a tree. -/
def a297Frac (n d : CPoly ℚ) : UE :=
  if CPoly.trim d == [1] then a297Poly (CPoly.trim n)
  else .mul (a297Poly (CPoly.trim n)) (.inv (a297Poly (CPoly.trim d)))

/-- The subtrees of `σ` replaced (from the top), the variable by `X`. -/
def a297Sub (σ : List (UE × UE)) (X : UE) : UE → UE
  | .x => (σ.lookup .x).getD X
  | .cst q => .cst q
  | .add a b => (σ.lookup (.add a b)).getD (.add (a297Sub σ X a) (a297Sub σ X b))
  | .mul a b => (σ.lookup (.mul a b)).getD (.mul (a297Sub σ X a) (a297Sub σ X b))
  | .neg a => (σ.lookup (.neg a)).getD (.neg (a297Sub σ X a))
  | .inv a => (σ.lookup (.inv a)).getD (.inv (a297Sub σ X a))
  | .root n a => (σ.lookup (.root n a)).getD (.root n (a297Sub σ X a))
  | .exp a => (σ.lookup (.exp a)).getD (.exp (a297Sub σ X a))
  | .log a => (σ.lookup (.log a)).getD (.log (a297Sub σ X a))
  | .atan a => (σ.lookup (.atan a)).getD (.atan (a297Sub σ X a))

/-- A tree without node in lowest terms (`Uni.UE.ratOf`, the gcd divided out). -/
def a297Canon (R : UE) : Option UE :=
  (Uni.UE.ratOf R).bind fun (nd : CPoly ℚ × CPoly ℚ) ↦
    if CPoly.isZero nd.1 then none else
    let l := a293Low nd.1 nd.2
    some (a297Frac l.1 l.2)

/-- The derivative of a rational function given as a tree without node. -/
def a297DRat (X : UE) : Option UE :=
  (Uni.UE.ratOf X).map fun (nd : CPoly ℚ × CPoly ℚ) ↦
    a297Frac (CPoly.add (CPoly.mul (CPoly.deriv nd.1) nd.2)
      (CPoly.mul (nd.1.map fun (c : ℚ) ↦ -c) (CPoly.deriv nd.2))) (CPoly.mul nd.2 nd.2)

/-- Two trees without node with the same rational function. -/
def a297RatEq (X Y : UE) : Bool :=
  match Uni.UE.ratOf X, Uni.UE.ratOf Y with
  | some p, some q => CPoly.trim (CPoly.mul p.1 q.2) == CPoly.trim (CPoly.mul q.1 p.2)
  | _, _ => false

/-- The rational values given to the atoms that are not the new variable. -/
def a297Consts : List ℚ := [5/2, 7/3, 11/5, 13/7, 17/11, 19/13, 23/17, 29/19]

/-- `a` as a Möbius function `(α n + β)/(γ n + δ)` of the atom `n` alone: the inverse at `T`,
`n = (δ T − β)/(α − γ T)`. -/
def a297MobInv (a n T : UE) : Option (UE × UE) :=
  let rd := fun (c : ℚ) ↦ Uni.UE.ratOf (a297Sub [(n, .x)] (.cst c) a)
  match rd 7, rd 9 with
  | some p, some p' =>
    let N := CPoly.trim p.1
    let D := CPoly.trim p.2
    if N.length ≤ 2 ∧ D.length ≤ 2 ∧ (n == UE.x ∨ (CPoly.trim p'.1 == N ∧ CPoly.trim p'.2 == D)) then
      let α := N.getD 1 0
      let β := N.getD 0 0
      let γ := D.getD 1 0
      let δ := D.getD 0 0
      if α * δ - β * γ = 0 then none
      else some (n, UE.mul (.add (.mul (.cst δ) T) (.cst (-β)))
        (.inv (.add (.cst α) (.mul (.cst (-γ)) T))))
    else none
  | _, _ => none

/-- `e / w′` with `w` the variable, the relations `rel` of `w` and the other nodes at rational
values (`x` at `x0`). -/
def a297Quot (e w : UE) (rel : List (UE × UE)) (x0 : ℚ) : Option UE :=
  (Uni.dUE w).bind fun (dw : UE) ↦
    let nodes := e.nodes.eraseDups
    let rest := nodes.filter fun (n : UE) ↦ !(rel.any fun (p : UE × UE) ↦ p.1 == n)
    let σ := rel ++ List.zipWith (fun (n : UE) (c : ℚ) ↦ (n, UE.cst c)) rest a297Consts
    let R := a297Sub σ (.cst x0) (.mul e (.inv dw))
    if R.nodes.isEmpty then some R else none

/-- The proposal of `a297Quot` at two values of `x`: the same rational function. -/
def a297Quot2 (e w : UE) (rel : List (UE × UE)) : Option UE :=
  match a297Quot e w rel 2, a297Quot e w rel 3 with
  | some R, some R' => if a297RatEq R R' then a297Canon R else none
  | _, _ => none

/-- **A node as the variable.** For a radical `w = root(a, k)`: `a = T^k`, and when `a` is a
Möbius function of one other atom, that atom is its inverse at `T^k`. -/
def a297Node (e w : UE) : Option (UE × UE) :=
  let rel : List (UE × UE) := match w with
    | .root k a =>
      let Tk := UE.pw .x k
      let others := (e.nodes.eraseDups.filter fun (n : UE) ↦ n != w) ++ [UE.x]
      (w, UE.x) :: (a, Tk) :: (others.findSome? fun (n : UE) ↦ a297MobInv a n Tk).toList
    | _ => [(w, UE.x)]
  (a297Quot2 e w rel).map fun (R : UE) ↦ (w, R)

/-- **Two radicals of one radicand with coprime indices**: `w = r₁^c₁ r₂^c₂` with
`c₁ n/k₁ + c₂ n/k₂ = 1`, `n = k₁ k₂`; then `r₁ = w^(n/k₁)`, `r₂ = w^(n/k₂)`, `a = w^n`. -/
def a297Two (e : UE) : Option (UE × UE) :=
  match e.nodes.eraseDups with
  | [.root k₁ a, .root k₂ b] =>
    if a == b ∧ 0 < k₁ ∧ 0 < k₂ ∧ Nat.gcd k₁ k₂ = 1 then
      -- c₁ k₂ + c₂ k₁ = 1
      ((List.range k₁).find? fun (c : ℕ) ↦ (c * k₂) % k₁ = 1 % k₁).bind fun (c₁ : ℕ) ↦
        let c₂ : ℤ := (1 - (c₁ : ℤ) * k₂) / k₁
        let r₁ := UE.root k₁ a
        let r₂ := UE.root k₂ a
        let w := UE.mul (UE.pw r₁ c₁) (Uni.zpU r₂ c₂)
        let n := k₁ * k₂
        let Tn := UE.pw .x n
        let rel : List (UE × UE) := (r₁, UE.pw .x k₂) :: (r₂, UE.pw .x k₁) :: (a, Tn) ::
          (a297MobInv a .x Tn).toList
        (a297Quot2 e w rel).map fun (R : UE) ↦ (w, R)
    else none
  | _ => none

/-- The rational square root of a rational number. -/
def a297Sqrt (q : ℚ) : Option ℚ :=
  if q < 0 then none else
  let n := q.num.toNat
  let d := q.den
  if Nat.sqrt n * Nat.sqrt n = n ∧ Nat.sqrt d * Nat.sqrt d = d then
    some ((Nat.sqrt n : ℚ) / (Nat.sqrt d : ℚ))
  else none

/-- `e(X(T), Y(T)) X′(T)` for the one radical `y` of `e`. -/
def a297Par (e y X Y : UE) : Option UE :=
  (a297DRat X).bind fun (dX : UE) ↦
    let R := UE.mul (a297Sub [(y, Y)] X e) dX
    if R.nodes.isEmpty then a297Canon R else none

/-- **Euler's substitutions** for `y = sqrt(a x² + b x + c)`, the only node: `a = s²`
(`T = y − s x`), `c = t²` (`T = (y − t)/x`), a rational root `r` (`T = y/(x − r)`). -/
def a297Euler (e : UE) : List (Unit → Option (UE × UE)) :=
  match e.nodes.eraseDups with
  | [.root 2 qe] =>
    match (Uni.UE.polyOf qe).map CPoly.trim with
    | some [c, b, a] =>
      let y := UE.root 2 qe
      let T := UE.x
      let T2 := UE.mul T T
      [fun _ ↦ (a297Sqrt a).bind fun (s : ℚ) ↦
          let X := UE.mul (.add (.cst c) (.neg T2)) (.inv (.add (.mul (.cst (2 * s)) T) (.cst (-b))))
          let Y := UE.add T (.mul (.cst s) X)
          (a297Par e y X Y).map fun (R : UE) ↦ (UE.add y (.neg (.mul (.cst s) .x)), R),
       fun _ ↦ (a297Sqrt c).bind fun (t : ℚ) ↦
          let X := UE.mul (.add (.cst b) (.mul (.cst (-2 * t)) T)) (.inv (.add T2 (.cst (-a))))
          let Y := UE.add (.cst t) (.mul X T)
          (a297Par e y X Y).map fun (R : UE) ↦ (UE.mul (.add y (.cst (-t))) (.inv .x), R),
       fun _ ↦ (a297Sqrt (b * b - 4 * a * c)).bind fun (d : ℚ) ↦
          let r := (-b + d) / (2 * a)
          let r₂ := (-b - d) / (2 * a)
          let X := UE.mul (.add (.mul (.cst r) T2) (.cst (-a * r₂))) (.inv (.add T2 (.cst (-a))))
          let Y := UE.mul T (.add X (.cst (-r)))
          (a297Par e y X Y).map fun (R : UE) ↦ (UE.mul y (.inv (.add .x (.cst (-r)))), R)]
    | _ => []
  | _ => []

/-- **A root of `l₀ + l₁ x + c sqrt(q)`**, `q = a₂ x² + a₁ x + a₀`, `l₁² = c² a₂`: with
`U = wⁿ − l₀`, `x = (U² − c² a₀)/(2 l₁ U + c² a₁)` and `sqrt(q) = (U − l₁ x)/c`. -/
def a297Nest (e : UE) : Option (UE × UE) :=
  let go := fun (y z : UE) ↦
    match y, z with
    | .root 2 qe, .root n r =>
      match (Uni.UE.polyOf qe).map CPoly.trim with
      | some [a0, a1, a2] =>
        let ev := fun (x0 y0 : ℚ) ↦ Uni.CF.ratOf (a297Sub [(y, .cst y0)] (.cst x0) r)
        match ev 0 0, ev 1 0, ev 0 1, ev 2 3 with
        | some v00, some v10, some v01, some v23 =>
          let l0 := v00
          let l1 := v10 - v00
          let c := v01 - v00
          if v23 = l0 + 2 * l1 + 3 * c ∧ c ≠ 0 ∧ l1 ≠ 0 ∧ l1 * l1 = c * c * a2 ∧ 0 < n then
            let U := UE.add (UE.pw .x n) (.cst (-l0))
            let X := UE.mul (.add (.mul U U) (.cst (-(c * c * a0))))
              (.inv (.add (.mul (.cst (2 * l1)) U) (.cst (c * c * a1))))
            let Y := UE.mul (.add U (.neg (.mul (.cst l1) X))) (.cst c⁻¹)
            (a297DRat X).bind fun (dX : UE) ↦
              let R := UE.mul (a297Sub [(z, .x), (y, Y)] X e) dX
              if R.nodes.isEmpty then (a297Canon R).map fun (R' : UE) ↦ (z, R') else none
          else none
        | _, _, _, _ => none
      | _ => none
    | _, _ => none
  match e.nodes.eraseDups with
  | [y, z] => (go y z).orElse fun _ ↦ go z y
  | _ => none

/-- The proposals `(w, Rx)` for the expression `e`, in order. -/
def a297Props (e : UE) : List (Unit → Option (UE × UE)) :=
  [fun _ ↦ a297Nest e, fun _ ↦ a297Two e] ++ a297Euler e ++
    (e.nodes.eraseDups.reverse.map fun (w : UE) ↦ fun _ ↦ a297Node e w)

/-! ### The text, read back -/

/-- A rational number as the parser reads it. -/
def a297Q (q : ℚ) : String :=
  if q.den = 1 then (if q.num < 0 then "(" ++ toString q.num ++ ")" else toString q.num)
  else "(" ++ toString q.num ++ "/" ++ toString q.den ++ ")"

/-- The text of a list of coefficients, in the letter `x`, in the input language. -/
def a297PStr (p : CPoly ℚ) : String :=
  let ts := ((CPoly.trim p).zipIdx.filter fun (ci : ℚ × ℕ) ↦ ci.1 ≠ 0).map fun (ci : ℚ × ℕ) ↦
    let m := if ci.2 = 1 then "x" else s!"x^{ci.2}"
    if ci.2 = 0 then a297Q ci.1 else if ci.1 = 1 then m else a297Q ci.1 ++ "*" ++ m
  if ts.isEmpty then "0" else " + ".intercalate ts

/-- The tree of a text of the input language (`parse`, then `PE.toUE`). -/
def a297Tree (s : String) : Option UE := (parse s).toOption.bind PE.toUE

/-- A text of a tree with every operand delimited, in the shapes that the parser gives back:
`A/B` is not used (`(B)^(-1)` is read `inv`), `-(A)` is read `neg`. A constant that is not a
natural number has no such text here (the parser reads `-3` as `neg 3` and `2/3` as a product);
the comparison of `a297WStr` then rejects it. -/
def a297Show : UE → String
  | .x => "x"
  | .cst q => a297Q q
  | .add a b => "(" ++ a297Show a ++ " + " ++ a297Show b ++ ")"
  | .mul a b => a297ShowF a ++ "*" ++ a297ShowF b
  | .neg a => "(-" ++ a297ShowF a ++ ")"
  | .inv a => a297ShowF a ++ "^(-1)"
  | .root n a => "root(" ++ a297Show a ++ s!", {n})"
  | .exp a => "exp(" ++ a297Show a ++ ")"
  | .log a => "log(" ++ a297Show a ++ ")"
  | .atan a => "atan(" ++ a297Show a ++ ")"
where
  /-- an operand: delimited unless it is an atom, a sum or a function -/
  a297ShowF : UE → String
    | .mul a b => "(" ++ a297ShowF a ++ "*" ++ a297ShowF b ++ ")"
    | .inv a => "(" ++ a297ShowF a ++ "^(-1))"
    | .cst q => if q.den = 1 ∧ 0 ≤ q.num then a297Q q else "(" ++ a297Q q ++ ")"
    | e => a297Show e

/-- **The text of `w`**: the first of the printer of the tool and of `a297Show` that the parser
reads back as the tree `w` itself. -/
def a297WStr (w : UE) : Option String :=
  [(ueToPE w).str, a297Show w].find? fun (t : String) ↦ a297Tree t == some w

/-- The tree `w` has a text that the parser reads back as `w`. -/
def a297WOK (w : UE) : Bool := (a297WStr w).isSome

/-- `w` itself when it has such a text, else the tree read from its printed text (another tree
of the same value when the printer is right; the check `Uni.A297.genChk` is then made for the
tree read, whatever the printer did). -/
def a297Norm (w : UE) : Option UE :=
  if a297WOK w then some w else a297Tree (ueToPE w).str

/-! ### The reading found -/

/-- A reading `⟦e⟧ = q (A/D)(⟦w⟧) ⟦w⟧′` with the theorem that proves it. -/
structure A297Rd where
  w : UE
  q : ℚ
  A : CPoly ℚ
  D : CPoly ℚ
  thm : String
  how : String

/-- **The readings of `e`**, in the order tried: by the three theorems without check, then the
proposals that `Uni.A297.genChk` accepts. Each is a reading with its theorem; the first whose
residues are rational is used (`a297Run`). -/
def a297Rds (e : UE) : List (Unit → Option A297Rd) :=
  match Uni.UE.ratOf e with
  | some AD => [fun _ ↦ some ⟨.x, 1, AD.1, AD.2, "RTB.CLI.a297_x_rd",
      "a rational function of x read by Uni.UE.ratOf"⟩]
  | none =>
    (e.nodes.eraseDups.map fun (n : UE) ↦ fun (_ : Unit) ↦
      match n with
      | .root k a₀ => (Mob293.mobRatCert k a₀ e).map fun (AD : CPoly ℚ × CPoly ℚ) ↦
          (⟨n, 1, AD.1, AD.2, "Uni.A297.mob_rd (Uni.Mob293.mobRat_reading)",
            "the radical w of a Moebius transformation of x as the variable, by the reading " ++
              "of the route uDecideMob, no check"⟩ : A297Rd)
      | _ => none) ++
    [fun _ ↦ (Cheb293.chebRatCert e).bind fun r ↦
        if a297WOK (A297.chebW r.1) then some ⟨A297.chebW r.1, 1, r.2.1, r.2.2,
          "Uni.A297.cheb_rd (Uni.Cheb293.chebRat_reading)",
          "a Chebyshev binomial read in u = x^n, then in the radical of a Moebius " ++
            "transformation of u, by the reading of the route chebDecide, no check"⟩
        else
          -- the text of `w = x^g r` is read by the parser as another tree of the same value:
          -- the reading of the route is checked for that tree
          (a297Norm (A297.chebW r.1)).bind fun (w : UE) ↦
            (A297.genChk e w (a297Frac r.2.1 r.2.2)).map fun (c : ℚ × CPoly ℚ × CPoly ℚ) ↦
              (⟨w, c.1, c.2.1, c.2.2, "Uni.A297.genChk_rd",
                "a Chebyshev binomial, w and R proposed by the reading of the route " ++
                  "chebDecide (Uni.Cheb293.chebRatCert) and checked: the derivative of w is " ++
                  "not zero in normal form (Uni.A297.wNZ) and e/R(w) = (q w)' by the check " ++
                  "REL.exactKQ of the relation routes (exactKQ_eq), R read by Uni.UE.ratOf"⟩ :
                A297Rd)] ++
    (a297Props e).map fun (f : Unit → Option (UE × UE)) ↦ fun (_ : Unit) ↦
      (f ()).bind fun (wR : UE × UE) ↦
        -- the tree of `w` is the one the parser reads from its printed text
        (a297Norm wR.1).bind fun (w : UE) ↦
        (A297.genChk e w wR.2).map fun (r : ℚ × CPoly ℚ × CPoly ℚ) ↦
          (⟨w, r.1, r.2.1, r.2.2, "Uni.A297.genChk_rd",
            "a change of variable proposed by the tool and checked: the derivative of w " ++
              "is not zero in normal form (Uni.A297.wNZ) and e/R(w) = (q w)' by the " ++
              "check REL.exactKQ of the relation routes (exactKQ_eq), R read by " ++
              "Uni.UE.ratOf"⟩ : A297Rd)

/-- The answer: the lines of the antiderivative and the end of its tag. -/
structure A297Ans where
  lines : List String
  tag : String
  /-- the theorem is applied to the expression with `exp(k b)` the `k`-th power of `exp(b)`,
  related to the typed tree at the point of the tag -/
  read : Bool := false

/-- **The lines of the antiderivative for a reading**, when every residue is rational and the
text read back passes `Uni.A297.antiChk`. `a`: the typed tree (for the point). -/
def a297Ans (a : RM.UET) (e : UE) (c : A297Rd) (read : Bool := false) : Option A297Ans := do
  let I := CPoly.integrateRational c.A c.D
  let Lc : List (ℚ × List (CPoly ℚ)) ←
    if CPoly.isZero I.r then some [] else
      (CPoly.logPartPropose I.r I.s 12).bind fun (Lg : List (CPoly.LogTerm ℚ)) ↦
        Lg.mapM fun (U : CPoly.LogTerm ℚ) ↦
          match CPoly.trim U.Q with
          | [p, q] => some (-p / q, U.S)
          | _ => none
  let g₀ := a293Low (CPoly.add I.gn (CPoly.mul I.Q I.gd)) I.gd
  -- the fraction shown: denominator monic, `0` for a zero numerator (any fraction is accepted
  -- or rejected by the cross multiplication of `antiChk`)
  let lc := (CPoly.trim g₀.2).getLastD 1
  let g : CPoly ℚ × CPoly ℚ :=
    if CPoly.isZero g₀.1 then ([], [1])
    else if lc = 0 then g₀ else (g₀.1.map (· / lc), g₀.2.map (· / lc))
  let gtxt := if CPoly.trim g.2 == [1] then a297PStr g.1
    else "(" ++ a297PStr g.1 ++ ")/(" ++ a297PStr g.2 ++ ")"
  let stxts := Lc.map fun (p : ℚ × List (CPoly ℚ)) ↦ a297PStr (A297.sP p.1 p.2)
  let Fg ← a297Tree gtxt
  let Fs ← stxts.mapM a297Tree
  if !A297.antiChk c.A c.D Lc Fg Fs then none
  let An := a297NZ (A297.ratAnti c.w c.q Lc Fg Fs)
  if !R294.antiSub e An then none
  let isX := c.w == UE.x
  if !isX && !a297WOK c.w then none
  -- the line shown: the texts read back, the letter `x` written `w`
  let v := fun (s : String) ↦ if isX then s else s.replace "x" "w"
  let gpart := if c.q = 1 then v gtxt else a297Q c.q ++ "*(" ++ v gtxt ++ ")"
  let lparts := ((List.zip Lc stxts).filter fun (t : (ℚ × List (CPoly ℚ)) × String) ↦
      decide (c.q * t.1.1 ≠ 0)).map fun (t : (ℚ × List (CPoly ℚ)) × String) ↦
    (if c.q * t.1.1 = 1 then "" else a297Q (c.q * t.1.1) ++ "*") ++ "log(" ++ v t.2 ++ ")"
  let body := " + ".intercalate ((if gtxt == "0" then [] else [gpart]) ++ lparts)
  let head := if isX then "antiderivative:" else
    "antiderivative, with w = " ++ (a297WStr c.w).getD "" ++ ":"
  if read && (a290Point a e).isNone then none
  let pt := match a290Point a e with
    | some t =>
      "; for the functions near z0 = " ++ a290Q t ++ ": " ++
        (if read then "the read expression is, on a neighbourhood of z0, the function of " ++
          "the integrand printed above (Uni.R290.rd, rd_spec: exp(k b) against a power of " ++
          "exp(b) by a polynomial identity of the arguments), and " else "") ++
        "the germ at z0 of the function of " ++
        "the integrand printed above (Uni.RM.UET.fv of its tree, principal branches) is " ++
        "g' + sum c d'/d, g and d the germs at z0 of the complex functions of G and of the " ++
        "D (Uni.R294.anti_real, RTB.CLI.a297_spec; checks at z0: Uni.R290.rd, Uni.HR.goodW, " ++
        "no logarithm of a constant, so that no transcendence statement is used)"
    | none => "; no point z0 was found at which the statement for the germs of the function " ++
        "typed follows (a290Point): the statement made is the one above, in differential " ++
        "fields, for the parsed expression"
  some ⟨[head, "  " ++ (if body.isEmpty then "0" else body)],
    "the integrand is q (A/D)(w) w' (" ++ c.how ++ ": " ++ c.thm ++ "), and equals G' + sum " ++
      "c D'/D in every differential field of characteristic zero with x' = 1 realizing its " ++
      "nodes, any choice of the roots, for G + sum c log(D) the trees of the line above: " ++
      "A/D = (gn/gd + Q)' + r/s by Hermite's reduction (CPoly.integrateRational, " ++
      "Uni.Mob293.ratVar_anti), the logarithms with rational residues by " ++
      "CPoly.logPartCheck_sound for the derivation rescaled by 1/w' (Uni.A297.ratGen_anti); " ++
      "the line above was read back by the parser of the tool" ++
      (if isX then "" else ", w for the variable and the text of w apart,") ++
      " and the trees read are those of the theorem (Uni.A297.antiChk: Uni.UE.ratOf and a " ++
      "cross multiplication; Uni.A297.ratAnti_ok, RTB.CLI.a297_abs; a logarithm with " ++
      "coefficient zero is not written, RTB.CLI.a297_nz); nothing is " ++
      "differentiated and compared with the integrand" ++ pt ++ "]", read⟩

/-- The expression with `exp(k b)` the `k`-th power of `exp(b)` (`PE.toUP`, as in `relPE`),
when it is not the structural image of the input. -/
def a297ReadE (p : PE) : Option UE := do
  if !p.trigArgs.isEmpty then none
  let es ← p.expArgs.mapM PE.polyArg?
  if es.dedup.length < 2 then none
  let bE ← polyBase es
  let kE : PE → Option ℚ := fun (e : PE) ↦ do polyRatio bE (← e.polyArg?)
  let bU ← (PE.ofPoly bE).toUE
  let up ← p.toUP kE
  let u := up.read bU
  if some u == p.toUE then none else some u

/-- The whole computation on a parsed input: on its structural image `PE.toUE`, else on the
expression with `exp(k b)` the `k`-th power of `exp(b)` (then only with a point at which that
reading is proved). -/
def a297Run (p : PE) : Option A297Ans :=
  let direct : Option A297Ans := do
    let e ← p.toUE
    if e.nodes.length > 40 then none
    (a297Rds e).findSome? fun (f : Unit → Option A297Rd) ↦
      (f ()).bind fun (c : A297Rd) ↦ a297Ans p.toUET e c
  direct.orElse fun _ ↦ do
    let e ← a297ReadE p
    if e.nodes.length > 40 then none
    (a297Rds e).findSome? fun (f : Unit → Option A297Rd) ↦
      (f ()).bind fun (c : A297Rd) ↦ a297Ans p.toUET e c true

/-- The opening of the tag. -/
def a297TagA (read : Bool) : String :=
  if read then "[certified antiderivative: Uni.A297.ratAnti_ok on the expression with " ++
    "exp(k*b) the k-th power of exp(b): "
  else "[certified antiderivative: Uni.A297.ratAnti_ok on the parsed expression: "

/-- `ADW.render` (`Mixed/FrontIntegrate.lean`, and `MTK.Front` the same) writes the polynomial
of a sum over the roots of the base line in the variable of the line ("sum over the roots a of
1 + 1*x^2 of (1)/(2*a) * log(x - a)"), although the sum is over `a`. Here that polynomial is
written in `a`, for every line "base (rational in V): …" of an answer, whatever the route and
the variable `V` (a display block renames it). Text only; the library is not changed. -/
def a297FixRoots (l : String) : String :=
  match l.splitOn "base (rational in " with
  | [pre, post] =>
    if !pre.all (· == ' ') then l else
    let V := (post.splitOn "):").headD ""
    if V.isEmpty || V == "a" || V.length > 3 then l else
    match l.splitOn "sum over the roots a of " with
    | [] => l
    | h :: rest => "sum over the roots a of ".intercalate (h :: rest.map fun (c : String) ↦
        if (c.splitOn (") * log(" ++ V ++ " - a)")).length < 2 then c else
        match c.splitOn " of (" with
        | [] => c
        | hd :: tl => " of (".intercalate (hd.replace V "a" :: tl))
  | _ => l

/-! ### The hook -/

/-- The lines that a293's hook appended (its antiderivative and its tag), removed when this
hook gives the antiderivative of the same reading with its proved text. -/
def a297Drop293 (lines : List String) : List String :=
  let isTag := fun (l : String) ↦
    l.startsWith "[certified antiderivative: Uni.Mob293.mobRat_anti on the parsed" ||
    l.startsWith "[certified antiderivative: Uni.Cheb293.chebRat_anti on the parsed" ||
    l.startsWith ("[certified antiderivative: the total integrator integrateTF on the " ++
      "parsed expression (integrateTF_some_nat; no search; the printing")
  if !lines.any isTag then lines else
  -- a293's block: from its head line to its tag
  let isHead := fun (l : String) ↦
    l.startsWith "antiderivative, with w = " || l == "tower of the parsed expression:"
  (lines.foldl (fun (st : List String × Bool) (l : String) ↦
    if isHead l then (st.1, true)
    else if isTag l then (st.1, false)
    else if st.2 then st else (l :: st.1, false)) ([], false)).1.reverse

/-- The state of the answer: `true` when it is one verdict "elementary" whose grade would rise
with an antiderivative certified for the input: grade B, or grade D for the only reason that a
tag of a293 says that its printing is not proved. -/
def a297Wants (lines : List String) : Bool :=
  let r := a273Lines lines
  match r.filter a259IsVerdict with
  | [v] =>
    if v.startsWith "not elementary" then false else
    match a291Grade r with
    | some g =>
      g.grade == .B ||
        (g.grade == .D && g.reasons.all fun (s : String) ↦ s == "gap:value-not-proved")
    | none => false
  | _ => false

/-- **The hook** (`Main.lean`, `answer`, after `a293Hook`): the lines of the answer, and `true`
when the computation was abandoned and still runs in its thread. -/
def a297Hook (limit : Bool) (s : String) (lines : List String) : IO (List String × Bool) := do
  if (← IO.getEnv "RTB_A297") == some "0" then return (lines, false)
  if (s.splitOn " where ").length != 1 then return (lines, false)
  if !a297Wants lines then return (lines, false)
  match parse s with
  | .error _ => return (lines, false)
  | .ok p =>
    let ms := ((← IO.getEnv "RTB_MS297").bind String.toNat?).getD 2000
    let r ← if limit then a288Limit ms (fun _ ↦ a297Run p) else pure (some (a297Run p))
    match r with
    | none => return (lines, true)
    | some none => return (lines, false)
    | some (some ans) => return (a297Drop293 lines ++ ans.lines ++ [a297TagA ans.read ++ ans.tag], false)

/-! ### Checks (evaluated at compile time) -/

#guard a297FixRoots ("base (rational in x): (1*x) + sum over the roots a of 1 + 1*x^2 of (1)/" ++
    "(2*a) * log(x - a)") == "base (rational in x): (1*x) + sum over the roots a of 1 + 1*a^2 " ++
    "of (1)/(2*a) * log(x - a)"
#guard a297FixRoots ("    base (rational in v): sum over the roots a of 2 + 1*v^2 of (1)/" ++
    "(2*a) * log(v - a)") == "    base (rational in v): sum over the roots a of 2 + 1*a^2 " ++
    "of (1)/(2*a) * log(v - a)"
-- a sum already in `a` (`ADW.renderL`) and the upper levels are left as they are
#guard a297FixRoots ("base (rational in x): sum over the roots a of 1 + 1*a^2 of a*log((1*a) " ++
    "+ 1*x)") == "base (rational in x): sum over the roots a of 1 + 1*a^2 of a*log((1*a) + 1*x)"
#guard a297FixRoots "level t0: sum over the roots a of (1) + (1)*t0^2 (as a polynomial in t0) of x" ==
  "level t0: sum over the roots a of (1) + (1)*t0^2 (as a polynomial in t0) of x"
-- the readings: theorem without check, and checked proposals
#guard ((parse "1/((x-1)^2*(x+2))").toOption.bind a297Run).isSome
#guard ((parse "sqrt(x)").toOption.bind a297Run).isSome
#guard ((parse "sqrt(x+sqrt(x^2+1))").toOption.bind a297Run).isSome
#guard ((parse "(3x^2+1)/sqrt(x^3+x+1)").toOption.bind a297Run).isSome
#guard ((parse "exp(x) sqrt(exp(x)+1)").toOption.bind a297Run).isSome
#guard ((parse "1/(x log(x))").toOption.bind a297Run).isSome
-- a residue that is not rational: nothing is printed
#guard ((parse "1/sqrt(x^2+1)").toOption.bind a297Run).isSome
#guard ((parse "-3/(2*sqrt(3 - 3*x))").toOption.bind a297Run).isSome
#guard ((parse "sqrt(9+x^2)").toOption.bind a297Run).isSome
#guard ((parse "1/(x^2+2)").toOption.bind a297Run).isNone
-- not a rational function of one element
#guard ((parse "sqrt(x^3+1)").toOption.bind a297Run).isNone
#guard ((parse "exp(x)/x").toOption.bind a297Run).isNone
-- the text printed for 1/((x-1)^2 (x+2)) is the one read back
#guard (((parse "x^3 - 2x + 5").toOption.bind a297Run).map (·.lines)) ==
  some ["antiderivative:", "  5*x + (-1)*x^2 + (1/4)*x^4"]
-- the grades: an answer of grade B with the tag is of grade A; a tag of a293 that says its
-- printing is not proved is dropped with its lines
#guard (a291Grade ["integrand = x", "elementary",
    "[certified decision: the value of uDecideS on the parsed expression (uDecideS_spec)]",
    "antiderivative:", "  (1/2)*x^2", a297TagA false ++ "T]"]).map (·.grade) == some .A
#guard a297Wants ["integrand = x", "elementary",
    "[certified decision: the value of uDecideS on the parsed expression (uDecideS_spec)]"]
#guard a297Wants ["integrand = x", "elementary",
    "[certified decision: the value of uDecideS on the parsed expression (uDecideS_spec)]",
    "tower of the parsed expression:", "antiderivative = sum of the pieces:",
    "base (rational in x): ((1/2)*x^2)",
    "[certified antiderivative: the total integrator integrateTF on the parsed " ++
      "expression (integrateTF_some_nat; no search; the printing of the pieces is not " ++
      "proved)]"]
#guard a297Drop293 ["integrand = x", "elementary",
    "[certified decision: the value of uDecideS on the parsed expression (uDecideS_spec)]",
    "tower of the parsed expression:", "antiderivative = sum of the pieces:",
    "base (rational in x): ((1/2)*x^2)",
    "[certified antiderivative: the total integrator integrateTF on the parsed " ++
      "expression (integrateTF_some_nat; no search; the printing of the pieces is not " ++
      "proved)]", "[total class: T]"] == ["integrand = x", "elementary",
    "[certified decision: the value of uDecideS on the parsed expression (uDecideS_spec)]",
    "[total class: T]"]
#guard !a297Wants ["integrand = x", "not elementary",
    "[certified decision: the value of uDecideS on the parsed expression (uDecideS_spec)]"]

end RTB.CLI
