import RischTragerBronstein.CLI.EC215
import RischTragerBronstein.CLI.Read196
import RischTragerBronstein.Mixed.WhereRead256
import RischTragerBronstein.Algebraic.PowCert278

/-!
# (a256) `where` curves read as radicals: both roots of a quadratic, the node test for `yⁿ = a`

The readings of a179 (`a179WherePre`: `yⁿ = a`, `y² + b y + c₀ = 0` over a tower) and of a215
(`a215SqPre`: `c y² + c₁ y + c₀ = 0`, `c = q xʲ`) substituted one radical expression for `y` and
printed "the decision below … is the decision for every root y of the curve"
(`Uni.WC.whereRad_spec`), without testing the node hypotheses of that theorem and whatever
route answered the read string. Wrong verdicts followed (review c01 A1, A2; c04 C04-03):
`exp(x)/(y+x+1) where y^2 = x^2` (the routes read `root(x², 2) = x`: one component of a
reducible curve), `exp(x)/(y + sqrt(x) + 1) where y^2 = x` (`y` identified with the radical
typed in the integrand).

* **Degree 2** (`y² = a`, the two quadratic forms): the integrand is read with **each** of the
  two expressions of `y` (`±root(a, 2)`, `±root(b²/4 − c₀, 2) − b/2`,
  `(±root(c₁²/4 − c c₀, 2) − c₁/2)/c`); `Uni.WR256.rad2_two`, `sq_two`, `sqNM_two`: where the
  radical node has a value, every root `y` of the curve is the value of one of the two. Both
  read inputs are answered (`Main.answer`); the answer of the input is their common verdict,
  and "unsupported as one question" with the two answers when they differ or one is missing.
  No claim rests on the node hypotheses, on the irreducibility of the curve or on the route.
* **Degree `n > 2`** (`yⁿ = a`, `n ≤ 12`): one read input, `y = root(a, n)`, only when the
  integrand and the radicand have no other radical and are simple (`PE.a256Simple`: no
  `e^(x/m)`, no nested node), the radicand is not found to be a `p`-th
  power for a prime `p | n` nor `−4 b⁴` for `4 | n` (`a256Reducible`: Capelli's two cases;
  unverified code, a refusal when it fires), (a278) the radicand has certificates of not being
  such a power (`a278Irr`: a refusal without them; for a radicand rational in `x` and `4 ∤ n`
  the irreducibility over `ℚ(x)` is then a theorem, `RTB.PowCert.irrChk_spec`), and, when the read tree is an expression of
  `Uni.UE`, the node test
  `Uni.WR256.radChk` passes (`Uni.WR256.whereRad_chk`: then the answer of a decider proved
  `UOK` on the read tree is the decision for every root). The note says exactly this, and what
  is assumed (that `yⁿ − a` stays irreducible over the field of the other nodes).

* **The readings in `u = y`** of a215 (`a215ExpCurvePre`, `a215XCurvePre`) are applied only to
  a simple integrand (`a256UGuard`): `exp(x)/(y^2 + sqrt(x) + 2) where y^4 + 2*y^2 + 1 = x` was
  answered "not elementary" for "every root" (for `y² + 1 = −sqrt(x)` the integrand is `eˣ`).

The cancellation `y/y = 1` of a179's reading is not done any more (it was justified by a
syntactic test of `c₀ ≠ 0` and a guard at sample points).
-/

namespace RTB.CLI

/-- (a256) A reading of a `where` curve: the read input for the first expression of `y`, the
note, the read input and the expression of `y` for the other root of a quadratic, and whether
the reading is given a budget beside the input as typed (`raceRead`, a217). -/
structure WRead256 where
  pos : String
  note : String
  neg : Option (String × String)
  budgeted : Bool

/-- (a256) Does the expression contain a radical (not the curve variable)? -/
def PE.a256HasRoot : PE → Bool
  | .x | .num _ => false
  | .add a b | .mul a b => a.a256HasRoot || b.a256HasRoot
  | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .atan a => a.a256HasRoot
  | .root n a => n != 0 || a.a256HasRoot

/-- (a256) The integrand `pe` with `y = σ`, printed; the text is parsed back (a sanity guard at
sample points: `peGuard`). -/
def a256Sub (σ pe : PE) : Option String :=
  let pe' := PE.a179SubY σ pe
  if pe'.hasY then none
  else
    let s' := pe'.str
    match parse s' with
    | .ok q => if peGuard pe' q then some s' else none
    | .error _ => none

/-- (a256) A polynomial in `x` whose coefficients of positive degree are integers (the argument
of an exponential, a sine or a cosine of a "simple" integrand). -/
def PE.a256IntPoly (e : PE) : Bool :=
  match e.rat? with
  | some (p, q) =>
    let p := CPoly.trim p
    let q := CPoly.trim q
    q.length == 1 && (p.drop 1).all fun (c : ℚ) ↦ (c / q.headD 1).den == 1
  | none => false

mutual

/-- (a256) An argument of an exponential, a sine or a cosine built from `x`, integers and simple
nodes by sums and products (no division, no radical): an "integer polynomial" in `x` and the
nodes. -/
def PE.a256IntArg : PE → Bool
  | .x => true
  | .num q => q.den == 1
  | .add a b | .mul a b => a.a256IntArg && b.a256IntArg
  | .neg a => a.a256IntArg
  | .inv _ | .root _ _ => false
  | .exp a | .sin a | .cos a => a.a256IntPoly || a.a256IntArg
  | .log a | .atan a => a.a256Simple

/-- (a256) **The nodes without `y` of an integrand are "simple"**: no radical without `y`; the
arguments of the exponentials, sines and cosines without `y` are polynomials with integer
coefficients (in positive degree) in `x`, or sums and products of `x`, integers and simple
nodes; the arguments of the logarithms and arctangents without `y` are simple. No node of such
an integrand is a proper root of an element of the field of the others (no `e^(x/m)`, no
`exp(log(x)/m)`, no radical): the field `ℚ(x)`, `ℚ(x, eˣ)` or `ℚ(x, log x)` of a curve is
algebraically closed in the field generated by the nodes, a curve irreducible over the small
field stays irreducible over it, and its roots `y` are conjugate over the field of the nodes —
the argument, not formalized, under which an answer for one root of the curve is the answer for
all (stated in the note when it is used). Nodes that contain `y` are not restricted (they are
carried by the conjugation). -/
def PE.a256Simple : PE → Bool
  | .x | .num _ => true
  | .add a b | .mul a b => a.a256Simple && b.a256Simple
  | .neg a | .inv a => a.a256Simple
  | .root n a => n == 0 || a.hasY
  | .exp a | .sin a | .cos a => a.hasY || a.a256IntPoly || a.a256IntArg
  | .log a | .atan a => a.hasY || a.a256Simple

end

/-- (a256) Is the integrand of the input `<integrand> where <curve>` simple (`PE.a256Simple`)?
The gate of the readings in `u = y` of a215 (`a215ExpCurvePre`, `a215XCurvePre`) in
`Main.a217Read1`: with a radical of `x` or an `e^(x/m)` typed in the integrand the curve may be
reducible over the field of the integrand's nodes (`… sqrt(x) … where (y² + 1)² = x`), and the
answer of a route that reads that radical on a branch is the answer for one component. -/
def a256UGuard (s : String) : Bool :=
  match s.splitOn " where " with
  | [es, _] =>
    match parseXY es with
    | .ok pe => pe.a256Simple
    | .error _ => false
  | _ => false

/-- (a256) Does the expression contain an exponential, a logarithm, an arctangent, a sine or a
cosine? -/
def PE.a256HasNode : PE → Bool
  | .x | .num _ => false
  | .add a b | .mul a b => a.a256HasNode || b.a256HasNode
  | .neg a | .inv a | .root _ a => a.a256HasNode
  | .exp _ | .log _ | .atan _ | .sin _ | .cos _ => true

/-- (a256) A radicand over one exponential (`ex = true`: `exp(j x) ↦ xʲ`) or over `log x`
(`ex = false`: `log(x) ↦ x`) as a rational function of that node, written `x`, the variable
`x` outside the node set to the number `c`. `none` when the radicand has another node. -/
def PE.a256Spec (ex : Bool) (c : ℚ) : PE → Option PE
  | .x => some (.num c)
  | .num q => some (.num q)
  | .add a b => (a.a256Spec ex c).bind fun a' ↦ (b.a256Spec ex c).map fun b' ↦ .add a' b'
  | .mul a b => (a.a256Spec ex c).bind fun a' ↦ (b.a256Spec ex c).map fun b' ↦ .mul a' b'
  | .neg a => (a.a256Spec ex c).map .neg
  | .inv a => (a.a256Spec ex c).map .inv
  | .exp a => if ex then a.a197ExpK.map (a197Pow .x) else none
  | .log a => if !ex && a = .x then some .x else none
  | .root _ _ | .atan _ | .sin _ | .cos _ => none

/-- (a256) Is `b`, rational in `x`, found to be a `p`-th power (`a162PowBase`: exact) or a
rational number with a rational `p`-th root? -/
def a256IsPow (p : ℕ) (b : PE) : Bool :=
  (a162PowBase p b).isSome ||
    (match b.rat? with
      | some (u, v) =>
        let u := CPoly.trim u
        let v := CPoly.trim v
        u.length ≤ 1 && v.length == 1 &&
          (u.isEmpty || (qroot? p (u.headD 0 / v.headD 1)).isSome)
      | none => false)

/-- (a256) **A test that finds `yⁿ − a` reducible** (not trusted, and not a proof of
irreducibility when it finds nothing): `a` is found to be a `p`-th power for a prime `p | n`,
or `−4 b⁴` when `4 | n` (the two cases of Capelli's criterion) — exactly when `a` is rational
in `x` (`a162PowBase`); when `a` is over one exponential or over `log x`, as a rational function
of that node at each of `x = 2, 3, 5` outside the node (a power in two variables is one at each
of them); or a reader of a196 rewrites the radical (`root(exp(u), p)`, a product of powers). -/
def a256Reducible (n : ℕ) (a : PE) : Bool :=
  let ps := [2, 3, 5, 7, 11].filter fun (p : ℕ) ↦ n % p == 0
  let tests : List (ℕ × PE) := (ps.map fun (p : ℕ) ↦ (p, a)) ++
    (if n % 4 == 0 then [(4, PE.mul (.num (-1 / 4)) a)] else [])
  tests.any fun (pb : ℕ × PE) ↦
    (if !pb.2.a256HasNode then a256IsPow pb.1 pb.2
     else [true, false].any fun (ex : Bool) ↦
      ([2, 3, 5] : List ℚ).all fun (c : ℚ) ↦
        match pb.2.a256Spec ex c with
        | some b => a256IsPow pb.1 b
        | none => false) ||
    (a196Pre (PE.root pb.1 pb.2).str).isSome

/-- (a278) The certificates of the irreducibility of `yⁿ − a`: `proved`, the radicand is
rational in `x`, `4 ∤ n`, and `RTB.PowCert.irrChk` accepts the certificates (theorem
`RTB.PowCert.irrChk_spec`: irreducible over `ℚ(x)`); `desc`, the certificates as a text. -/
structure Irr278 where
  proved : Bool
  desc : String

/-- (a278) **`yⁿ − a` is irreducible: a test that cannot accept wrongly.** For every prime
`p ∣ n` the radicand `a` (and `−4a` with the exponent 4 when `4 ∣ n`: Capelli's two conditions)
must have a certificate of not being a `p`-th power: a rational point where its value is a
rational number that is not a `p`-th power (`RTB.PowCert.rfNotPow`, exact arithmetic with
integers of any size; `RTB.PowCert.rfNotPow_spec`). For `a` rational in `x` the point is a value
of `x`; for `a` over one exponential or over `log x` it is a value of `x` and a value of that
node (`a256Spec`: then `a` is not a `p`-th power in the field of rational functions of two
variables, `RTB.PowCert.not_pow_of_eval`). `none` when a certificate is missing: the reading is
refused. (Before: `a256Reducible` looked for a reason of reducibility and accepted when it found
none; a specialization without a value, a number above `10⁶` or a long polynomial made it find
none: review a264, A.) -/
def a278Irr (n : ℕ) (a : PE) : Option Irr278 := do
  let ps := n.primeFactorsList.eraseDups
  let tests : List (ℕ × PE) := (ps.map fun (p : ℕ) ↦ (p, a)) ++
    (if n % 4 == 0 then [(4, PE.mul (.num (-4)) a)] else [])
  let qs (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"
  if !a.a256HasNode then
    let (P, Q) ← a.rat?
    let cs ← tests.mapM fun (kb : ℕ × PE) ↦ do
      let (P', Q') ← kb.2.rat?
      let c ← PowCert.findCert kb.1 P' Q'
      pure (kb.1, c.1, c.2.1, c.2.2, PowCert.evQ P' c.1 / PowCert.evQ Q' c.1)
    let proved := n % 4 != 0 &&
      PowCert.irrChk n P Q (cs.map fun c ↦ (c.1, c.2.1, c.2.2.1, c.2.2.2.1))
    pure ⟨proved, ", ".intercalate (cs.map fun c ↦
      (if c.1 == 4 then "-4 times it is not a 4th power: "
       else s!"not a power of exponent {c.1}: ") ++
      s!"value {qs c.2.2.2.2} at x = {qs c.2.1}")⟩
  else
    let cs ← tests.mapM fun (kb : ℕ × PE) ↦
      [true, false].findSome? fun (ex : Bool) ↦
        ([2, 3, 5, 7, 3 / 2, -2] : List ℚ).findSome? fun (c : ℚ) ↦ do
          let b ← kb.2.a256Spec ex c
          let (P', Q') ← b.rat?
          let ct ← PowCert.findCert kb.1 P' Q'
          pure (kb.1, c, ct.1, PowCert.evQ P' ct.1 / PowCert.evQ Q' ct.1, ex)
    pure ⟨false, ", ".intercalate (cs.map fun c ↦
      (if c.1 == 4 then "-4 times it is not a 4th power: "
       else s!"not a power of exponent {c.1}: ") ++
      s!"value {qs c.2.2.2.1} at x = {qs c.2.1}, " ++
      (if c.2.2.2.2 then "exp(x)" else "log(x)") ++ s!" = {qs c.2.2.1}")⟩

/-- (a256) May `yⁿ = a`, `2 < n ≤ 12`, be read as the one radical `root(a, n)`? No other radical
in the integrand or in the radicand, both simple (`PE.a256Simple`), the radicand rational in `x`,
or in `x` and one exponential `e^(j x)`, or in `x` and `log x`, `a256Reducible` finds nothing, the certificates of irreducibility `a278Irr`
are found (a278), and the node test
`Uni.WR256.radChk` passes on the read tree `q` when it is an expression of `Uni.UE` (`true`;
`false` when the tree has a sine or a cosine: no test). -/
def a256RadOK (n : ℕ) (a pe q : PE) : Option (Bool × Irr278) :=
  if n > 12 || pe.a256HasRoot || a.a256HasRoot || !pe.a256Simple || !a.a256Simple ||
      (a.a256HasNode && (a.a256Spec true 2).isNone && (a.a256Spec false 2).isNone) ||
      a256Reducible n a then none
  else
    -- (a278) the certificates of irreducibility: without them the reading is refused
    match a278Irr n a with
    | none => none
    | some irr =>
      match a.toUE, q.toUE with
      | some aU, some e => if Uni.WR256.radChk n aU e then some (true, irr) else none
      | _, _ => some (false, irr)

/-- (a256) **A `where` curve with exponentials or logarithms in the equation or in the
integrand, read as a radical before every mode** (a179's `a179WherePre`, with the reading
stated as what is proved): the equation `F = G` read as a polynomial in `y` with coefficients
without `y`; a radical curve `c yⁿ + c₀ = 0` (`c` a nonzero rational) gives `yⁿ = a`,
`a = −c₀/c` (`Uni.CR179.radCurve_root`), a quadratic `c y² + c₁ y + c₀ = 0` gives
`(y + b/2)² = b²/4 − c₀/c`, `b = c₁/c` (`Uni.CR179.sqCurve_root`).

For `n = 2` and for the quadratic the integrand is read with each of the two expressions of
`y` (`Uni.WR256.rad2_two`, `Uni.WR256.sq_two`: every root is the value of one of them); for
`n > 2` with `y = root(a, n)` under the test `a256RadOK`. `none` unless the input is of this
form. -/
def a256WherePre (s : String) : Option WRead256 :=
  if (whereParts s).isSome then none
  else
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        let cs0 ← (PE.add pl (.neg pr)).a179YC
        let cs1 := cs0.map PE.a179Simp
        let cs := (cs1.reverse.dropWhile PE.isZeroS).reverse
        let n := cs.length - 1
        if n < 2 then none
        let c ← match cs.getLast? with
          | some (.num c) => if c = 0 then none else some c
          | some (.neg (.num c)) => if c = 0 then none else some (-c)
          | _ => none
        let c₀ := cs.headD (.num 0)
        let mid := (cs.drop 1).dropLast
        let nrm : PE → PE := fun (a : PE) ↦ if c = 1 then a else PE.a179Simp (.mul (.num (1 / c)) a)
        if !pe.hasY then
          -- the integrand does not contain `y`: no reading of the curve
          let s' ← a256Sub (.num 0) pe
          some { pos := s', budgeted := false, neg := none,
                 note := s!"read as {s'}: the integrand does not contain y, the curve is not " ++
                  "used; the answer below is the answer for this expression (parsed back: a " ++
                  "sanity guard at sample points), in the differential field generated over " ++
                  "its constants by x and the nodes of the integrand" }
        else if mid.all PE.isZeroS then
          let a := PE.a179Simp (.neg (nrm c₀))
          let σ := PE.root n a
          let s' ← a256Sub σ pe
          if n = 2 then
            let σm := PE.neg σ
            let sm ← a256Sub σm pe
            some { pos := s', budgeted := false,
                   neg := if sm = s' then none else some (sm, σm.str),
                   note := s!"read as {s'}, with y = {σ.str}: the curve is y^2 = {a.str} " ++
                    "(Uni.CR179.radCurve_root, Mixed/CheapRead179.lean: every root y of the " ++
                    "equation is a square root of the right-hand side; Uni.WR256.rad2_two, " ++
                    s!"Mixed/WhereRead256.lean: where {σ.str} has a value, every root y of " ++
                    s!"the curve is the value of {σ.str} or of {σm.str}); the integrand is " ++
                    "decided with each of the two, as two inputs: the answer for the first " ++
                    "follows, the answer for the other root is given after it, and the " ++
                    "verdict of the input is theirs when they agree (each answer is that of " ++
                    "the printed expression, parsed back: a sanity guard at sample points)" }
          else
            let q ← (parse s').toOption
            let (chk, irr) ← a256RadOK n a pe q
            some { pos := s', budgeted := false, neg := none,
                   note := s!"read as {s'}, with y = {σ.str}: the curve is y^{n} = {a.str} " ++
                    "(Uni.CR179.radCurve_root, Mixed/CheapRead179.lean: every root y of the " ++
                    s!"equation is a root of order {n} of the right-hand side); the answer " ++
                    "below is the answer for this printed expression (parsed back: a sanity " ++
                    "guard at sample points). It is the decision for every root y of the " ++
                    "curve, in every differential field generated over its constants by x, " ++
                    "the logarithms and exponentials of the input and y, when the route " ++
                    "that answers is a decider proved correct for every value of the node " ++
                    s!"{σ.str} (UOK)" ++
                    (if chk then ": Uni.WR256.whereRad_chk, Mixed/WhereRead256.lean, whose " ++
                      "node hypotheses were tested on the read tree (Uni.WR256.radChk: the " ++
                      "radical is a node of the read expression and not of its tower)"
                     else ": Uni.WC.whereRad_spec, its node hypotheses not tested (the read " ++
                      "expression has a sine or a cosine)") ++
                    "; a route that reads the radical on one branch says so and answers " ++
                    s!"for that branch, which is the answer for every root when y^{n} - " ++
                    s!"({a.str}) is irreducible over the field of x and of the logarithms " ++
                    "and exponentials of the input (its roots are then conjugate). " ++
                    (if irr.proved then
                      s!"That y^{n} - ({a.str}) is irreducible over Q(x) is proved: " ++
                      "RTB.PowCert.irrChk_spec, Algebraic/PowCert278.lean, with the " ++
                      s!"certificates checked in exact arithmetic ({irr.desc}). "
                     else
                      "That it is irreducible is not proved by the tool. Computed in exact " ++
                      "arithmetic, with checked certificates: the right-hand side is not a " ++
                      s!"p-th power for the primes p dividing {n}" ++
                      (if n % 4 == 0 then ", nor -4 b^4," else "") ++
                      " in the field of the rational functions of x" ++
                      (if a.a256HasNode then " and of its exponential or logarithm taken " ++
                        "as a second variable" else "") ++
                      s!" ({irr.desc}; RTB.PowCert.rfNotPow_spec, not_pow_of_eval: a " ++
                      "value that is not a power); Capelli's criterion, which is not " ++
                      "formalized here for this case, then gives the irreducibility over " ++
                      "that field. ") ++
                    "That the polynomial stays irreducible over the field generated by the " ++
                    "other nodes of the integrand is assumed, not proved: the integrand and " ++
                    "the right-hand side have no other radical and no exponential of a " ++
                    "fractional multiple (a256Simple: no e^(x/m), no exp(log(x)/m) among " ++
                    "the nodes)" }
        else if n = 2 then
          let b := nrm (cs.getD 1 (.num 0))
          let a := PE.a179Simp (.add (.mul (.num (1 / 4)) (.mul b b)) (.neg (nrm c₀)))
          let hb := PE.a179Simp (.neg (.mul (.num (1 / 2)) b))
          let σ := PE.add (.root 2 a) hb
          let σm := PE.add (.neg (.root 2 a)) hb
          let s' ← a256Sub σ pe
          let sm ← a256Sub σm pe
          some { pos := s', budgeted := false,
                 neg := if sm = s' then none else some (sm, σm.str),
                 note := s!"read as {s'}, with y = {σ.str}: the curve is " ++
                  s!"(y + ({b.str})/2)^2 = {a.str} (Uni.CR179.sqCurve_root, " ++
                  "Mixed/CheapRead179.lean; Uni.WR256.sq_two, Mixed/WhereRead256.lean: where " ++
                  s!"{(PE.root 2 a).str} has a value, every root y of the curve is the value " ++
                  s!"of {σ.str} or of {σm.str}); the integrand is decided with each of the " ++
                  "two, as two inputs: the answer for the first follows, the answer for the " ++
                  "other root is given after it, and the verdict of the input is theirs when " ++
                  "they agree (each answer is that of the printed expression, parsed back: a " ++
                  "sanity guard at sample points)" }
        else none
      | _, _, _ => none
    | _ => none
  | _ => none

/-- (a256) **A quadratic `where` curve whose leading coefficient is `q xʲ` (`j ≥ 1`), before every
mode** (a215's `a215SqPre`, both roots): `c y² + c₁ y + c₀ = 0` gives
`(c y + c₁/2)² = c₁²/4 − c c₀` (`Uni.EC215.sqNM_root`), and the integrand is read with each of
`y = (±root(c₁²/4 − c c₀, 2) − c₁/2)/c` (`Uni.WR256.sqNM_two`: every root of the curve is the
value of one of the two, `c = q xʲ` being nonzero: `Uni.EC215.monoX_val_ne_zero`). `none` unless
the input is of this form. -/
def a256SqPre (s : String) : Option WRead256 :=
  if (whereParts s).isSome then none
  else
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        let cs0 ← (PE.add pl (.neg pr)).a179YC
        let cs1 := cs0.map PE.a179Simp
        let cs := (cs1.reverse.dropWhile PE.isZeroS).reverse
        if cs.length != 3 then none
        let c := cs.getD 2 (.num 0)
        let c₁ := cs.getD 1 (.num 0)
        let c₀ := cs.getD 0 (.num 0)
        -- the leading coefficient `q xʲ`, `j ≥ 1`, `q ≠ 0`
        let cU ← c.toUE
        let pc ← Uni.UE.polyOf cU
        let pc := CPoly.trim pc
        if pc.length < 2 then none
        if (pc.dropLast).any (· ≠ 0) then none
        let R := PE.a179Simp (.add (.mul (.num (1 / 4)) (.mul c₁ c₁)) (.neg (.mul c c₀)))
        let hb := PE.neg (.mul (.num (1 / 2)) c₁)
        let σ : PE := .mul (PE.a179Simp (.add (.root 2 R) hb)) (.inv c)
        let σm : PE := .mul (PE.a179Simp (.add (.neg (.root 2 R)) hb)) (.inv c)
        let s' ← a256Sub σ pe
        let sm ← a256Sub σm pe
        some { pos := s', budgeted := true,
               neg := if sm = s' then none else some (sm, σm.str),
               note := s!"read as {s'}, with y = {σ.str}: the curve is ({c.str})*y^2 + " ++
                s!"({c₁.str})*y + ({c₀.str}) = 0, so that (({c.str})*y + ({c₁.str})/2)^2 = " ++
                s!"{R.str} (Uni.EC215.sqNM_root; the leading coefficient is nonzero, x being " ++
                "nonzero: Uni.EC215.monoX_val_ne_zero, Mixed/ExpCurve215.lean; " ++
                s!"Uni.WR256.sqNM_two, Mixed/WhereRead256.lean: where {(PE.root 2 R).str} " ++
                s!"has a value, every root y of the curve is the value of {σ.str} or of " ++
                s!"{σm.str}); the integrand is decided with each of the two, as two inputs: " ++
                "the answer for the first follows, the answer for the other root is given " ++
                "after it, and the verdict of the input is theirs when they agree (each " ++
                "answer is that of the printed expression, parsed back: a sanity guard at " ++
                "sample points)" }
      | _, _, _ => none
    | _ => none
  | _ => none

/-- (a256) **The other root of a quadratic `where` curve**, for `Main.answer`: when the reading
that `Main.a217Read1` applies to `s` is `a256WherePre` or `a256SqPre` (a197's and a215's readings
in `u = y` come between the two and have no second root) and it has a second expression of `y`:
the reading. -/
def a256Other (s : String) : Option WRead256 :=
  match a256WherePre s with
  | some r => if r.neg.isSome then some r else none
  | none =>
    if (a197ExpCurvePre s).isSome || (a256UGuard s && (a215ExpCurvePre s).isSome) then none
    else (a256SqPre s).bind fun (r : WRead256) ↦ if r.neg.isSome then some r else none

/-- (a256) The verdict of a list of answer lines (not yet indented): `some true` elementary,
`some false` not elementary, from the first line that starts with one of the two words. -/
def a256Verdict (ls : List String) : Option Bool :=
  (ls.find? fun (l : String) ↦ l.startsWith "elementary" || l.startsWith "not elementary").map
    fun (l : String) ↦ l.startsWith "elementary"

/-- (a256) **The answer of a quadratic `where` curve from the answers for its two roots**:
`l1` the answer lines for the first expression of `y` (they begin with the note of the
reading), `l2` those for the other one, `σm`. When both have the same verdict, the first answer
as it is, then the other one under a line that names the root, indented (the benchmark reads
the verdict from the first answer). Otherwise the line "unsupported as one question", and the
two answers, indented, each under the line of its root: no verdict is printed for the input
(when neither has a verdict, the first answer as it is). -/
def a256Combine (note : String) (l1 : List String) (σm : String) (l2 : List String) :
    List String :=
  let ind : List String → List String := fun (ls : List String) ↦ ls.map fun l ↦ "  " ++ l
  let v1 := a256Verdict l1
  let v2 := a256Verdict l2
  if v1.isNone && v2.isNone then l1
  else if v1.isSome && v1 == v2 then
    l1 ++ [s!"the other root of the curve, y = {σm}: the same verdict; its answer:"] ++ ind l2
  else
    let (pre, rest) := match l1 with
      | h :: t => if h = note then ([h], t) else ([], l1)
      | [] => ([], [])
    let why := if v1.isSome && v2.isSome then
        "the two roots y of the curve have different decisions"
      else "the integrand is decided for one of the two roots y of the curve only"
    pre ++ [s!"unsupported as one question: {why} (the answer for each root follows; no " ++
        "verdict is given for the input)",
      "the first root of the curve (y as in the reading above):"] ++ ind rest ++
      [s!"the other root of the curve, y = {σm}:"] ++ ind l2

end RTB.CLI
