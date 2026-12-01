import RischTragerBronstein.Mixed.PellDCheck

/-!
# The search for the Manin certificate by the connection (untrusted)

`PellManin.pellDSearch` (`PellDCheck.lean`) solves at every round a linear system whose data
contain the rows of the rounds before, so the sizes of the codes are multiplied at each round
(by about the number of equations). Here the linear algebra is done once, on the data of the
curve:

* `connD`: with `Wq` the weights `w` with `φ_w(T (2A (Xᵏ)′ − Xᵏ A′)) = 0` (`k ≤ g`), one
  elimination gives a basis of `W₀ = {w ∈ Wq : φ_w(2A Xᵏ) = 0, k < n}` and, when
  `w ↦ (φ_w(2A Xᵏ))_{k<n}` is onto, weights `w_k ∈ Wq` with `φ_{w_k}(2A Xʲ) = δ_{jk}`;
* a row `a` then gives the row `∇a = a′ + φ_w(Xᵏ δA)`, `w = ∑ aₖ w_k`, by the step
  `(e_i, w, ∇a)` of the certificate: no system is solved, and the sizes add up instead of
  being multiplied. Since `∇(f a) = f ∇a + f′ a`, the span of the rows `φ_w(Xᵏ δA)`, `w ∈ W₀`,
  and of the `∇` of the rows found is the span reached by the prolongation of `pellDSearch`;
* every step is scaled by a factor `scl w` chosen by the caller (the step `(f e_i, f w, ∇(f a))`;
  over `ℚ(x)`: the factor that makes `w` a primitive vector of polynomials), so that the
  certificate has polynomial entries when the curve has: the check `pellDChk` works on
  unreduced fractions, and on rational entries it costs far more than the search;
* `pellDSearchC`: the rows of `W₀`, then `∇` of each row in turn, a row being kept when it
  raises the rank, until `(1, c, c², …)` is in the span (`finalD`) or every row has been
  differentiated. At most `n` rows, so at most `n` steps beyond the first rows. It gives up
  (`none`) when a code exceeds the cap, or when the map above is not onto.

The result is checked by `pellDChk` (`pellDChk_sound`); nothing is proved here.
-/

namespace PellManin

variable {α : Type*} (O : COps α)

section Search

variable (nrm : α → α) (sz : α → ℕ) (cap : ℕ) (scl : List α → α)

/-- A basis of `W₀` and the weights `w_k` (`k < n`), or `none` (a code above the cap, or the
map `w ↦ (φ_w(2A Xᵏ))ₖ` on `Wq` not onto). -/
def connD (A T : GPoly α) (g n wl : ℕ) : Option (List (List α) × List (List α)) :=
  (prepD O nrm sz cap A T g n wl).bind fun pq ↦
    let d := pq.1.length
    let eqs := (List.range n).map fun k ↦
      pq.2.map (fun t ↦ t.getD k O.zero) ++
        (List.range n).map fun j ↦ if j = k then O.neg O.one else O.zero
    (nullBasisB O nrm sz cap (d + n) eqs).bind fun nb ↦
      let wOf := fun (v : List α) ↦ (List.range wl).map fun i ↦ nrm (comb O (v.take d) pq.1 i)
      let isE := fun (k : ℕ) (v : List α) ↦ (List.range n).all fun j ↦
        O.isZero (if j = k then O.add (v.getD (d + j) O.zero) (O.neg O.one)
          else v.getD (d + j) O.zero)
      ((List.range n).mapM fun k ↦ (nb.find? (isE k)).map wOf).bind fun cn ↦
        let w0 := (nb.filter fun v ↦ (v.drop d).all O.isZero).map wOf
        if w0.any (bigRow sz cap) || cn.any (bigRow sz cap) then none else some (w0, cn)

/-- The step `∇` of the row number `i`, scaled. -/
def nablaD (A : GPoly α) (n wl : ℕ) (cn : List (List α)) (rows : List (List α)) (i : ℕ) :
    StepD α :=
  let a := rows.getD i []
  let w0 := (List.range wl).map fun j ↦ nrm (comb O a cn j)
  let f := scl w0
  let w := w0.map fun x ↦ nrm (O.mul f x)
  ((List.range (i + 1)).map fun j ↦ if j = i then f else O.zero, w,
    (List.range n).map fun k ↦
      nrm (O.add (O.deriv (O.mul f (a.getD k O.zero))) (phiC O w (eqS O A k))))

/-- Add a step when its row raises the rank (the rows are kept independent). -/
def pushD (n : ℕ) (st : List (StepD α) × List (List α)) (s : StepD α) :
    Option (List (StepD α) × List (List α)) :=
  if bigRow sz cap s.2.1 || bigRow sz cap s.2.2 then none else
  if n ≤ st.2.length then some st else
  (rankD O nrm sz cap n (st.2 ++ [s.2.2])).map fun k ↦
    if st.2.length < k then (st.1 ++ [s], st.2 ++ [s.2.2]) else st

/-- The closure under `∇`: the row number `i` is differentiated next. -/
def loopC (A : GPoly α) (n wl : ℕ) (cn : List (List α)) (c : α) :
    ℕ → ℕ → List (StepD α) × List (List α) → Option (List (StepD α) × List α)
  | 0, _, _ => none
  | f + 1, i, st =>
    match finalD O nrm sz cap n c st.2 with
    | some mu => some (st.1, mu.map fun x ↦ nrm (O.mul (scl mu) x))
    | none =>
      if st.2.length ≤ i then none else
      (pushD O nrm sz cap n st (nablaD O nrm scl A n wl cn st.2 i)).bind fun st' ↦
        loopC A n wl cn c f (i + 1) st'

/-- **The search for the certificate by the connection** (untrusted; `pellDChk` checks it). -/
def pellDSearchC (A : GPoly α) (g : ℕ) (ts : List α) (c : α) :
    Option (List (StepD α) × List α) :=
  let n := g + ts.length
  let wl := 3 * g + ts.length + 1
  (connD O nrm sz cap A (prodT O ts) g n wl).bind fun wc ↦
    (wc.1.foldlM (fun st w0 ↦
      let w := w0.map fun x ↦ nrm (O.mul (scl w0) x)
      pushD O nrm sz cap n st
        ([], w, (List.range n).map fun k ↦ nrm (phiC O w (eqS O A k)))) ([], [])).bind fun st ↦
      loopC O nrm sz cap scl A n wl wc.2 c (n + 2) 0 st

end Search

end PellManin
