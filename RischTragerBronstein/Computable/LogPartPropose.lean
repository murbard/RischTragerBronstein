import RischTragerBronstein.Computable.LogPartCert
import RischTragerBronstein.Computable.KronCert

/-!
# A proposer for the log-part certificate (not verified; its output is checked)

`CPoly.logPartPropose r s` computes a certificate for `r / s` (`s` squarefree, `deg r < deg s`)
and returns it only if `logPartCheck` accepts it (`logPartPropose_check`). Nothing else is proved
about it: when it returns `none` the caller keeps the sum over the roots of `s`.

The computation uses no resultant and no factorisation into irreducibles:

1. the residue as an element of `ℚ[x]/(s)`: `c = r · (s′)⁻¹ mod s` (`residueC`);
2. the minimal polynomial `μ` of `c` over `ℚ` (`minPolyMod`: the first linear dependency between
   the powers of `c`, by elimination); its roots are the residues, and it is squarefree because
   `s` is;
3. Euclid's algorithm on `s` and `r − z s′` over `ℚ[z]/(Q)`, starting with `Q = μ`; when a
   leading coefficient is not invertible modulo `Q`, its gcd `g` with `Q` splits `Q` into `g` and
   `Q/g`, and the computation starts again on each (`termsD`). The result groups the residues as
   Lazard–Rioboo–Trager does (one logand per group);
4. the rational roots of each `Q` are split off as terms of their own (`splitRat`; the
   candidates are the quotients of the divisors of the extreme coefficients, found by trial
   division up to `rootBound`).

A first version factored `μ` with `Kron.factorQ`; on denominators such as `(3x⁴+2)(7x⁴+5)` the
Kronecker search took a second. When `r = a s′` (one residue) steps 1–4 are skipped, whatever the degree. Otherwise the
degree of `s` is bounded by `maxDeg` (the elimination is cubic in it).
-/

namespace CPoly

namespace LP

/-- An inverse modulo `Q`, when the extended gcd is a constant. -/
def invMod (Q a : CPoly ℚ) : Option (CPoly ℚ) :=
  let e := egcd a Q
  match trim e.1 with
  | [γ] => some (trim (red Q (smul γ⁻¹ e.2.1)))
  | _ => none

/-- Coefficients reduced modulo `Q`, zero leading coefficients removed. -/
def norm2 (Q : CPoly ℚ) (p : List (CPoly ℚ)) : List (CPoly ℚ) :=
  ((p.map fun a ↦ trim (red Q a)).reverse.dropWhile (· = [])).reverse

/-- The monic associate of a normalised polynomial, if its leading coefficient is invertible. -/
def monic2 (Q : CPoly ℚ) (p : List (CPoly ℚ)) : Option (List (CPoly ℚ)) :=
  match p.getLast? with
  | none => none
  | some c => (invMod Q c).map fun u ↦ (smul2 Q u p.dropLast).map trim ++ [[1]]

/-- The remainder of the division by a monic `d`. -/
def remAux (Q : CPoly ℚ) (d : List (CPoly ℚ)) : ℕ → List (CPoly ℚ) → List (CPoly ℚ)
  | 0, p => p
  | fuel + 1, p =>
    if p.length < d.length then p
    else
      let c := red Q (p.getLastD [])
      remAux Q d fuel
        (sub2 p (List.replicate (p.length - d.length) [] ++ smul2 Q c d)).dropLast

/-- The associate with a positive leading coefficient (for printing). -/
def posLead (p : CPoly ℚ) : CPoly ℚ := if lead p < 0 then neg p else p

/-- The primitive integral associate with a positive leading coefficient. -/
def nrm (p : CPoly ℚ) : CPoly ℚ := posLead (trim (Kron.primInt p))

/-- Euclid's algorithm over `ℚ[z]/(Q)` (`a` monic). `error g`: a leading coefficient is not
invertible modulo `Q` and `g` is its gcd with `Q` (`[]` when the fuel is exhausted). -/
def gcd2 (Q : CPoly ℚ) : ℕ → List (CPoly ℚ) → List (CPoly ℚ) → Except (CPoly ℚ) (List (CPoly ℚ))
  | 0, _, _ => .error []
  | fuel + 1, a, b =>
    let b' := norm2 Q b
    match b'.getLast? with
    | none => .ok a
    | some c =>
      match monic2 Q b' with
      | none => .error (trim (egcd c Q).1)
      | some bm => gcd2 Q fuel bm (remAux Q bm a.length a)

/-- The terms for the residues that are roots of `Q`, splitting `Q` when Euclid's algorithm
meets a zero divisor. An empty list on failure (the degree count of the check then fails). -/
def termsD (sm rz : List (CPoly ℚ)) : ℕ → CPoly ℚ → List (LogTerm ℚ)
  | 0, _ => []
  | fuel + 1, Q =>
    if Q.length ≤ 1 then []
    else match gcd2 Q (sm.length + 2) sm rz with
      | .ok S => [⟨Q, S⟩]
      | .error g =>
        if g.length ≤ 1 ∨ Q.length ≤ g.length then []
        else termsD sm rz fuel (nrm g) ++ termsD sm rz fuel (nrm (divMod Q g).1)

/-- The powers of `d` dividing `n`, and the cofactor. -/
def stripPow (d : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, n, _, acc => (n, acc)
  | fuel + 1, n, q, acc =>
    if n % d = 0 then stripPow d fuel (n / d) (q * d) (acc ++ [q * d]) else (n, acc)

/-- The loop of `divsT`. -/
def divsAux : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, n, ds => if 1 < n then ds ++ ds.map (· * n) else ds
  | fuel + 1, d, n, ds =>
    if n < d * d then (if 1 < n then ds ++ ds.map (· * n) else ds)
    else if n % d = 0 then
      let np := stripPow d 64 n 1 []
      divsAux fuel (d + 1) np.1 (ds ++ np.2.flatMap fun q ↦ ds.map (· * q))
    else divsAux fuel (d + 1) n ds

/-- Divisors of `n ≠ 0` by trial division up to `cap`; a cofactor left after `cap` is used as
if it were prime (some divisors are then missing: the roots found are checked anyway). -/
def divsT (cap n : ℕ) : List ℕ := divsAux cap 2 n [1]

/-- `∑ cᵢ pⁱ qⁿ⁻ⁱ` modulo `m`, for the coefficients `cs` listed from the leading one. -/
def homEvalMod (m : ℤ) (cs : List ℤ) (p q : ℤ) : ℤ :=
  (cs.foldl (fun (aq : ℤ × ℤ) c ↦ ((aq.1 * p + c * aq.2) % m, (aq.2 * q) % m)) (0, 1)).1

/-- The rational roots of `Q` found among the quotients of the divisors of the extreme
coefficients of its primitive integral associate (trial division up to `rootBound`; no search
when there are more than 100000 pairs). A candidate is first tested modulo the prime
`10⁹ + 7`, then exactly. -/
def ratRootsB (Q : CPoly ℚ) (rootBound : ℕ) : List ℚ :=
  -- the root `0` apart (`Q` is squarefree: it is at most a simple root)
  let P0 := trim (Kron.primInt Q)
  let z : List ℚ := if P0.getD 0 0 = 0 then [0] else []
  let P := P0.dropWhile (· = 0)
  let a0 := (P.getD 0 0).num.natAbs
  let an := (lead P).num.natAbs
  if a0 = 0 ∨ an = 0 then z
  else
    let ps := divsT rootBound a0
    let qs := divsT rootBound an
    if 100000 < ps.length * qs.length then z
    else
      let cs : List ℤ := (P.map Rat.num).reverse
      let cand : List ℚ := ps.flatMap fun (p : ℕ) ↦ qs.flatMap fun (q : ℕ) ↦
        (if homEvalMod 1000000007 cs (p : ℤ) (q : ℤ) = 0 then [((p : ℕ) : ℚ) / ((q : ℕ) : ℚ)] else []) ++
          (if homEvalMod 1000000007 cs (-(p : ℤ)) (q : ℤ) = 0 then [-(((p : ℕ) : ℚ) / ((q : ℕ) : ℚ))]
            else [])
      z ++ (cand.filter fun a ↦ Kron.evalC P a = 0).eraseDups

/-- The rational roots of `Q` as terms of their own; the logand is the same, read modulo the
factor. -/
def splitRat (rootBound : ℕ) (T : LogTerm ℚ) : List (LogTerm ℚ) :=
  if T.Q.length ≤ 2 then [T]
  else
    let rts := ratRootsB T.Q rootBound
    if rts = [] then [T]
    else
      let Q' := nrm (rts.foldl (fun Q a ↦ trim (divMod Q [-a, 1]).1) T.Q)
      (rts.map fun a ↦ (⟨[-a, 1], T.S.map fun c ↦ trim (red [-a, 1] c)⟩ : LogTerm ℚ)) ++
        (if Q'.length ≤ 1 then [] else [⟨Q', T.S.map fun c ↦ trim (red Q' c)⟩])

/-- The residue `r / s′` as an element of `ℚ[x]/(s)`. -/
def residueC (r s : CPoly ℚ) : Option (CPoly ℚ) :=
  (invMod s (deriv s)).map fun u ↦ trim (red s (mul r u))

/-- Reduction of the vector `v` (with the combination `w` that produced it) by the rows of
`basis`, which have distinct lengths. -/
def reduceRow (basis : List (CPoly ℚ × CPoly ℚ)) : ℕ → CPoly ℚ → CPoly ℚ → CPoly ℚ × CPoly ℚ
  | 0, v, w => (trim v, w)
  | fuel + 1, v, w =>
    let v := trim v
    if v = [] then (v, w)
    else match basis.find? (fun b ↦ b.1.length == v.length) with
      | none => (v, w)
      | some b =>
        let a := lead v / lead b.1
        reduceRow basis fuel (sub v (smul a b.1)) (sub w (smul a b.2))

/-- The loop of `minPolyMod`: `pk = cᵏ mod s`, `zk = zᵏ`. -/
def minPolyAux (c s : CPoly ℚ) :
    ℕ → List (CPoly ℚ × CPoly ℚ) → CPoly ℚ → CPoly ℚ → Option (CPoly ℚ)
  | 0, _, _, _ => none
  | fuel + 1, basis, pk, zk =>
    let vw := reduceRow basis (pk.length + 1) pk zk
    if vw.1 = [] then some (trim vw.2)
    else minPolyAux c s fuel (vw :: basis) (red s (mul pk c)) (0 :: zk)

/-- The minimal polynomial over `ℚ` of `c` in `ℚ[x]/(s)`. -/
def minPolyMod (c s : CPoly ℚ) : Option (CPoly ℚ) := minPolyAux c s (s.length + 1) [] [1] [1]

/-- The monic associate. -/
def mkMonic (p : CPoly ℚ) : CPoly ℚ := smul (lead (trim p))⁻¹ (trim p)

/-- The candidate certificate (not checked). -/
def logPartCand (r s : CPoly ℚ) (maxDeg rootBound : ℕ) : Option (List (LogTerm ℚ)) :=
  let st := trim s
  if st.length ≤ 1 then none
  else
    let s' := deriv st
    let a := lead (trim r) / lead (trim s')
    -- one residue: no bound on the degree
    if isZero (sub r (smul a s')) then some [⟨[-a, 1], emb (mkMonic st)⟩]
    else if maxDeg + 1 < st.length then none
    else
      match residueC r st with
      | none => none
      | some c =>
        match minPolyMod c st with
        | none => none
        | some μ =>
          some ((termsD (emb (mkMonic st)) (resid r s') μ.length
            (nrm μ)).flatMap (splitRat rootBound))

end LP

/-- **The proposer**: a certificate that `logPartCheck` accepts, or `none`. -/
def logPartPropose (r s : CPoly ℚ) (maxDeg : ℕ := 12) (rootBound : ℕ := 100000) :
    Option (List (LogTerm ℚ)) :=
  match LP.logPartCand r s maxDeg rootBound with
  | some L => if logPartCheck r s L then some L else none
  | none => none

/-- A proposed certificate is an accepted certificate. -/
theorem logPartPropose_check {r s : CPoly ℚ} {maxDeg rootBound : ℕ} {L : List (LogTerm ℚ)}
    (h : logPartPropose r s maxDeg rootBound = some L) : logPartCheck r s L = true := by
  unfold logPartPropose at h
  split at h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact hc
  · exact absurd h (by simp)

end CPoly

/-! ### Examples -/

section Examples

open CPoly

-- `1/(x² − 1)`: one group with the reducible `Q = 4z² − 1` and the logand `x − 2z` …
#guard logPartCheck ([1] : CPoly ℚ) [-1, 0, 1] [⟨[-1, 0, 4], [[0, -2], [1]]⟩]
-- … or two rational residues `±1/2` with the logands `x ∓ 1`
#guard logPartCheck ([1] : CPoly ℚ) [-1, 0, 1] [⟨[-1, 2], [[-1], [1]]⟩, ⟨[1, 2], [[1], [1]]⟩]
-- a wrong logand, and an incomplete list, are refused
#guard !logPartCheck ([1] : CPoly ℚ) [-1, 0, 1] [⟨[-1, 2], [[-1], [1]]⟩, ⟨[1, 2], [[-1], [1]]⟩]
#guard !logPartCheck ([1] : CPoly ℚ) [-1, 0, 1] [⟨[-1, 2], [[-1], [1]]⟩]
-- the proposer answers on `1/x`, `1/(x² − 1)`, `1/(x² + 1)`, `1/(x³ + 1)`
#guard (logPartPropose [1] [0, 1]).map (·.map fun T ↦ (T.Q, T.S)) = some [([-1, 1], [[0], [1]])]
#guard ((logPartPropose [1] [-1, 0, 1]).map (·.length)) = some 2
#guard (logPartPropose [1, 2, 3] [1, 1, 1, 1]).map (·.map fun T ↦ (T.Q, T.S)) =
  some [([-1, 1], [[1], [1], [1], [1]])]
#guard (logPartPropose [1] [1, 0, 1]).map (·.map fun T ↦ (T.Q, T.S)) =
  some [([1, 0, 4], [[0, 2], [1]])]
#guard ((logPartPropose [1] [1, 0, 0, 1]).map (·.length)) = some 2
-- above the degree bound the proposer does not run, except for a single residue (`r = a s′`)
#guard (logPartPropose [1] [1, 0, 0, 1] 2).isNone
#guard (logPartPropose [0, 0, 6] [1, 0, 0, 1] 2).map (·.map fun T ↦ (T.Q, T.S)) =
  some [([-2, 1], [[1], [0], [0], [1]])]
-- a residue `0` (`r` and `s` with a common factor): `x/(x² − x)` has the residues `0` and `1`
#guard ((logPartPropose [0, 1] [0, -1, 1]).map (·.map fun T ↦ T.Q)) = some [[0, 1], [-1, 1]]
#guard LP.divsT 100 360 = [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120,
  45, 90, 180, 360]

end Examples
