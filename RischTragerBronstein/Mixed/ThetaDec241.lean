import RischTragerBronstein.Mixed.ThetaDec233
import RischTragerBronstein.Mixed.ThetaStruct241

/-!
# (a241) An exponential written as a curve `P(θ) = t`: several places above `t = 0`

The setting of `Mixed/ThetaDec233.lean` (`A₀(θ) + c₁ t = 0`, `t′ = η t`, `t = P(θ)`, the integrand
a polynomial `Fp(θ)`), with `P = p ∏_j (Y − a_j)^{μ_j}`, `a_j ∈ K` distinct: `k ≥ 1` places above
`t = 0`, all rational (`y³ + y² = x² eˣ`). The Liouville form in `θ` is then
`Gd Fp = Δ w + Gd r + ∑_j γ_j Λ_j` with constants `γ_j` (`Δ(Y − a_j) = (Y − a_j) Λ_j`,
`Differential.theta_liouville_multi`), and `∑_j μ_j Λ_j = Gd (η − p′/p)`.

* `PD` (not trusted): the roots `a_j` with their multiplicities, the `Λ_j`, and linear forms
  `ℓ_r` (`r < k − 1`) with `ℓ_r(Gd) = 0`, `ℓ_r(Λ_j) = δ_{rj}` (`j < k − 1`);
* `mGate` (the checks on it), `mGate_spec`;
* `thFinM`: after the loop of a233 (`T233.thLoop`), with `R = Gd Fp − Δ W` of degree at most `ν`:
  `γ_r = ℓ_r(R)` (forced), the checks `γ_r′ = 0` and `R − ∑_{j<k−1} γ_j Λ_j = Gd ρ`;
* **`th_EM`**: an answer `some (W, some (ρ, _))` is the identity
  `Fp(θ) = (W(θ))′ + ρ + ∑_{j<k−1} γ_j (θ − a_j)′/(θ − a_j)`, `γ_j` constants;
* **`th_formM`**: a Liouville form of `Fp(θ)` over `K(θ)` forces the answer `some (W, some (ρ, _))`
  and `ρ = b₀′ + ∑ cᵢ eᵢ′/eᵢ + g (η − p′/p)` with `b₀, eᵢ ∈ K` and a constant `g`.

The proposals `pdOf` (`Λ_j` by division, the linear forms by Gauss–Jordan elimination) are not
trusted. No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

namespace T241

open T233

section Codes

variable {α : Type} (O : COps α)

/-- `∑_{i<n} f i` in codes. -/
def sumA (f : ℕ → α) : ℕ → α
  | 0 => O.zero
  | n + 1 => O.add (sumA f n) (f n)

/-- `∑_{i<n} f i`, polynomials. -/
def sumG (f : ℕ → GPoly α) : ℕ → GPoly α
  | 0 => []
  | n + 1 => GPoly.add O (sumG f n) (f n)

/-- The pairing `∑ᵢ lᵢ pᵢ` of a list of coefficients with a polynomial. -/
def pairC (l p : GPoly α) : α :=
  sumA O (fun i ↦ O.mul (l.getD i O.zero) (p.getD i O.zero)) l.length

/-- `pⁿ`. -/
def gpow (p : GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | n + 1 => GPoly.mul O p (gpow p n)

/-- `Y − a`. -/
def lin (a : α) : GPoly α := [O.neg a, O.one]

/-- `∏ (Y − a_j)^{μ_j}`. -/
def linProd : List (α × ℕ) → GPoly α
  | [] => [O.one]
  | x :: l => GPoly.mul O (gpow O (lin O x.1) x.2) (linProd l)

/-- **The places above `t = 0`** (not trusted; checked by `mGate`): the roots `a_j` of `P` with
their multiplicities, `Λ_j`, and the linear forms `ℓ_r`. -/
structure PD (α : Type) where
  rts : List (α × ℕ)
  Lam : List (GPoly α)
  Lm : List (GPoly α)

/-- The root `a_j`. -/
def rtA (Z : PD α) (j : ℕ) : α := (Z.rts.getD j (O.zero, 0)).1

/-- The multiplicity `μ_j`. -/
def rtM (Z : PD α) (j : ℕ) : ℕ := (Z.rts.getD j (O.zero, 0)).2

/-- `Λ_j`. -/
def lamG (Z : PD α) (j : ℕ) : GPoly α := Z.Lam.getD j []

/-- `ℓ_r`. -/
def lmG (Z : PD α) (r : ℕ) : GPoly α := Z.Lm.getD r []

/-- At least one root, the last multiplicity positive. -/
def chkMu (Z : PD α) : Bool :=
  decide (1 ≤ Z.rts.length) && decide (rtM O Z (Z.rts.length - 1) ≠ 0)

/-- `P = pₙ ∏ (Y − a_j)^{μ_j}`, `pₙ ≠ 0`. -/
def chkFac (D : TD α) (Z : PD α) : Bool :=
  !O.isZero (D.Pc.getD D.n O.zero) &&
    GPoly.isZero O (GPoly.sub O D.Pc (GPoly.mul O [D.Pc.getD D.n O.zero] (linProd O Z.rts)))

/-- The roots are distinct. -/
def chkInj (Z : PD α) : Bool :=
  (List.range Z.rts.length).all fun i ↦ (List.range Z.rts.length).all fun j ↦
    decide (i = j) || !O.isZero (O.add (rtA O Z i) (O.neg (rtA O Z j)))

/-- `Δ(Y − a_j) = (Y − a_j) Λ_j`, `deg Λ_j ≤ ν`. -/
def chkLam (D : TD α) (Z : PD α) : Bool :=
  (List.range Z.rts.length).all fun j ↦
    GPoly.isZero O (GPoly.sub O (L223.dl O D.Gd D.Gn (lin O (rtA O Z j)))
      (GPoly.mul O (lin O (rtA O Z j)) (lamG Z j))) && degLe O (lamG Z j) D.ν

/-- `η − pₙ′/pₙ`. -/
def lamC (D : TD α) (w1 : α) : α :=
  O.add w1 (O.neg (O.mul (O.deriv (D.Pc.getD D.n O.zero)) (O.inv (D.Pc.getD D.n O.zero))))

/-- `∑ μ_j Λ_j = Gd (η − pₙ′/pₙ)`. -/
def chkRel (D : TD α) (w1 : α) (Z : PD α) : Bool :=
  GPoly.isZero O (GPoly.sub O
    (sumG O (fun j ↦ GPoly.mul O [O.natCast (rtM O Z j)] (lamG Z j)) Z.rts.length)
    (GPoly.mul O D.Gd [lamC O D w1]))

/-- `ℓ_r(Gd) = 0`, `ℓ_r(Λ_j) = δ_{rj}` (`r, j < k − 1`). -/
def chkLm (D : TD α) (Z : PD α) : Bool :=
  (List.range (Z.rts.length - 1)).all fun r ↦
    O.isZero (pairC O (lmG Z r) D.Gd) &&
      (List.range (Z.rts.length - 1)).all fun j ↦
        O.isZero (O.add (pairC O (lmG Z r) (lamG Z j))
          (O.neg (if r = j then O.one else O.zero)))

/-- **The checks on the places above `t = 0`.** -/
def mGate (D : TD α) (w1 : α) (Z : PD α) : Bool :=
  chkMu O Z && chkFac O D Z && chkInj O Z && chkLam O D Z && chkRel O D w1 Z && chkLm O D Z

/-- `γ_r = ℓ_r(R)`. -/
def gamC (Z : PD α) (R : GPoly α) (r : ℕ) : α := pairC O (lmG Z r) R

/-- `R − ∑_{j<k−1} γ_j Λ_j`. -/
def rem2 (Z : PD α) (R : GPoly α) : GPoly α :=
  GPoly.sub O R (sumG O (fun j ↦ GPoly.mul O [gamC O Z R j] (lamG Z j)) (Z.rts.length - 1))

/-- `ρ`: the coefficient of `Y^ν` of `rem2` over that of `Gd`. -/
def rhoC (D : TD α) (Z : PD α) (R : GPoly α) : α :=
  O.mul ((rem2 O Z R).getD D.ν O.zero) D.mi

/-- The `γ_r` are constants and `R − ∑ γ_j Λ_j = Gd ρ`. -/
def finOK (D : TD α) (Z : PD α) (R : GPoly α) : Bool :=
  (List.range (Z.rts.length - 1)).all (fun r ↦ O.isZero (O.deriv (gamC O Z R r))) &&
    GPoly.isZero O (GPoly.sub O (rem2 O Z R) (GPoly.mul O D.Gd [rhoC O D Z R]))

/-- **The checks after the loop.** `some (W, some (ρ, γ))`:
`Gd Fp − Δ W = Gd ρ + ∑_{j<k−1} γ_j Λ_j`; `some (W, none)`: no Liouville form. -/
def thFinM (slv : ℕ → α → Option α) (D : TD α) (Z : PD α) (MFp : GPoly α)
    (W : GPoly α) (st : Option ℕ) : Option (GPoly α × Option (α × List α)) :=
  match st with
  | some i =>
    if decide (1 ≤ i) && degLe O (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W)) (D.ν + i) &&
        (slv i (O.mul ((GPoly.sub O MFp (L223.dl O D.Gd D.Gn W)).getD (D.ν + i) O.zero)
          D.mi)).isNone then some (W, none)
    else none
  | none =>
    if degLe O (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W)) D.ν then
      if finOK O D Z (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W)) then
        some (W, some (rhoC O D Z (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W)),
          (List.range (Z.rts.length - 1)).map
            (gamC O Z (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W)))))
      else some (W, none)
    else none

/-- **The gate, with `Gd` and `Gn` divided by a common factor `g`** (the gate `T233.thGate` of
a233 asks for `Gd = ∂_Y A₀` and `Gn` coprime, which fails as soon as `P` has a multiple root).
`g` is proposed by the Euclidean algorithm and the two divisions are checked by
multiplication. -/
def thGateR (wl A0 A1 : GPoly α) (ND : L223.Fr α) : Option (TD α) :=
  match A1 with
  | [c1] =>
    let g := GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1
    let Gd := (GPoly.divMod O (L223.gd O A0 [c1]) g).1
    let Gn := (GPoly.divMod O (L223.gn O wl A0 [c1]) g).1
    let ν := (GPoly.trim O Gd).length - 1
    let Pc := GPoly.mul O [O.neg (O.inv c1)] A0
    let n := (GPoly.trim O Pc).length - 1
    let e := GPoly.egcd O Gd Gn
    let c := (GPoly.trim O e.1).getD 0 O.zero
    let d0 := ND.2.getD 0 O.zero
    if decide (wl.length ≤ 2) && O.isZero (wl.getD 0 O.zero) && !O.isZero c1 &&
        !GPoly.isZero O (L223.gd O A0 [c1]) && !O.isZero c &&
        GPoly.isZero O
          (GPoly.sub O (GPoly.add O (GPoly.mul O e.2.1 Gd) (GPoly.mul O e.2.2 Gn)) [c]) &&
        degLe O Gd ν && !O.isZero (Gd.getD ν O.zero) && degLe O Gn (ν + 1) &&
        decide (1 ≤ n) && !O.isZero (Pc.getD n O.zero) && degLe O Pc n &&
        degLe O ND.2 0 && !O.isZero d0 &&
        GPoly.isZero O (GPoly.sub O (L223.gd O A0 [c1]) (GPoly.mul O g Gd)) &&
        GPoly.isZero O (GPoly.sub O (L223.gn O wl A0 [c1]) (GPoly.mul O g Gn)) then
      some ⟨Pc, Gd, Gn, GPoly.mul O [O.inv d0] ND.1, ν, n, O.inv (Gd.getD ν O.zero)⟩
    else none
  | _ => none

/-- **The decision in `θ`, several rational places above `t = 0`** (`mk`: the proposal of the
places, not trusted). -/
def thRunM (slv : TD α → ℕ → α → Option α) (mk : TD α → PD α) (wl A0 A1 : GPoly α)
    (ND : L223.Fr α) : Option (GPoly α × Option (α × List α)) :=
  match thGateR O wl A0 A1 ND with
  | none => none
  | some D =>
    if mGate O D (wl.getD 1 O.zero) (mk D) then
      thFinM O (slv D) D (mk D) (GPoly.mul O D.Gd D.Fp)
        (thLoop O (slv D) D.Gd D.Gn (GPoly.mul O D.Gd D.Fp) D.ν D.mi D.Fp.length []).1
        (thLoop O (slv D) D.Gd D.Gn (GPoly.mul O D.Gd D.Fp) D.ν D.mi D.Fp.length []).2
    else none

/-! ### The proposals (not trusted) -/

/-- `v − c u`. -/
def rowOp (c : α) (u v : List α) : List α := GPoly.add O v (GPoly.smul O (O.neg c) u)

/-- One step of Gauss–Jordan elimination on the rows `(left, right)`: the pivot of row `i`. -/
def gjStep (rows : List (List α × List α)) (i : ℕ) : Option (List (List α × List α) × ℕ) :=
  let ri := rows.getD i ([], [])
  match (List.range ri.1.length).find? (fun c ↦ !O.isZero (ri.1.getD c O.zero)) with
  | none => none
  | some c =>
    let iv := O.inv (ri.1.getD c O.zero)
    let ri' : List α × List α := (GPoly.smul O iv ri.1, GPoly.smul O iv ri.2)
    some ((List.range rows.length).map (fun r ↦
      if r = i then ri' else
        let rr := rows.getD r ([], [])
        (rowOp O (rr.1.getD c O.zero) ri'.1 rr.1, rowOp O (rr.1.getD c O.zero) ri'.2 rr.2)), c)

/-- Gauss–Jordan elimination, with the pivot columns. -/
def gjLoop : ℕ → ℕ → List (List α × List α) → List ℕ →
    Option (List (List α × List α) × List ℕ)
  | 0, _, rows, pv => some (rows, pv)
  | n + 1, i, rows, pv =>
    match gjStep O rows i with
    | none => none
    | some (rows', c) => gjLoop n (i + 1) rows' (pv ++ [c])

/-- The linear forms `ℓ_r` (`r < k − 1`), proposed: a right inverse of the matrix of the
coefficients of `Gd, Λ_0, …, Λ_{k−2}`. -/
def lmProp (ν : ℕ) (Gd : GPoly α) (Lam : List (GPoly α)) : List (GPoly α) :=
  let k1 := Lam.length - 1
  let pad : GPoly α → List α := fun p ↦ (List.range (ν + 1)).map fun i ↦ p.getD i O.zero
  let unit : ℕ → List α := fun r ↦
    (List.range (k1 + 1)).map fun i ↦ if i = r then O.one else O.zero
  let V : List (List α × List α) :=
    (pad Gd, unit 0) :: (List.range k1).map fun j ↦ (pad (Lam.getD j []), unit (j + 1))
  match gjLoop O (k1 + 1) 0 V [] with
  | none => []
  | some (rows, pv) =>
    (List.range k1).map fun r ↦
      (List.range (ν + 1)).map fun s ↦
        match (List.range (k1 + 1)).find? (fun i ↦ pv.getD i (ν + 1) == s) with
        | some i => (rows.getD i ([], [])).2.getD (r + 1) O.zero
        | none => O.zero

/-- The proposal for the roots `rts`: `Λ_j` by division, the linear forms by elimination. -/
def pdOf (rts : List (α × ℕ)) (D : TD α) : PD α :=
  let Lam := rts.map fun x ↦
    (GPoly.divMod O (L223.dl O D.Gd D.Gn (lin O x.1)) (lin O x.1)).1
  ⟨rts, Lam, lmProp O D.ν D.Gd Lam⟩

end Codes

section SemK

variable {α : Type} {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (M : CField α K O)

lemma sem_sumA (f : ℕ → α) : ∀ n : ℕ,
    M.sem (sumA O f n) = ∑ i ∈ Finset.range n, M.sem (f i)
  | 0 => by rw [sumA, M.sem_zero, Finset.sum_range_zero]
  | n + 1 => by rw [sumA, M.sem_add, sem_sumA f n, Finset.sum_range_succ]

lemma toPoly_sumG (f : ℕ → GPoly α) : ∀ n : ℕ,
    GPoly.toPoly M (sumG O f n) = ∑ i ∈ Finset.range n, GPoly.toPoly M (f i)
  | 0 => by rw [sumG, GPoly.toPoly_nil, Finset.sum_range_zero]
  | n + 1 => by rw [sumG, GPoly.toPoly_add, toPoly_sumG f n, Finset.sum_range_succ]

/-- The linear form of a list of coefficients on `K[X]`. -/
noncomputable def pairS (l : GPoly α) (p : K[X]) : K :=
  ∑ i ∈ Finset.range l.length, M.sem (l.getD i O.zero) * p.coeff i

lemma sem_pairC (l p : GPoly α) : M.sem (pairC O l p) = pairS M l (GPoly.toPoly M p) := by
  rw [pairC, sem_sumA]
  unfold pairS
  exact Finset.sum_congr rfl fun i _ ↦ by rw [M.sem_mul, coeffG]

lemma pairS_add (l : GPoly α) (p q : K[X]) : pairS M l (p + q) = pairS M l p + pairS M l q := by
  unfold pairS
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_add, mul_add]

lemma pairS_C_mul (l : GPoly α) (c : K) (p : K[X]) : pairS M l (C c * p) = c * pairS M l p := by
  unfold pairS
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_C_mul]; ring

lemma pairS_mul_C (l : GPoly α) (p : K[X]) (c : K) : pairS M l (p * C c) = c * pairS M l p := by
  rw [mul_comm, pairS_C_mul]

lemma pairS_sum {ι : Type*} (l : GPoly α) (s : Finset ι) (f : ι → K[X]) :
    pairS M l (∑ j ∈ s, f j) = ∑ j ∈ s, pairS M l (f j) := by
  unfold pairS
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [finset_sum_coeff, Finset.mul_sum]

lemma toPoly_single (a : α) : GPoly.toPoly M [a] = C (M.sem a) := by
  rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]

lemma toPoly_gpow (p : GPoly α) : ∀ n : ℕ,
    GPoly.toPoly M (gpow O p n) = GPoly.toPoly M p ^ n
  | 0 => by rw [gpow, toPoly_single, M.sem_one, C_1, pow_zero]
  | n + 1 => by rw [gpow, GPoly.toPoly_mul, toPoly_gpow p n, pow_succ']

lemma toPoly_lin (a : α) : GPoly.toPoly M (lin O a) = X - C (M.sem a) := by
  rw [lin, GPoly.toPoly_cons, toPoly_single, M.sem_neg, M.sem_one, C_neg, C_1]
  ring

/-- A prime factor of `∏ (Y − a_j)^{μ_j}` divides one of the `Y − a_j`. -/
lemma linProd_dvd : ∀ (l : List (α × ℕ)) (q : K[X]), Prime q →
    q ∣ GPoly.toPoly M (linProd O l) → ∃ x ∈ l, q ∣ X - C (M.sem x.1)
  | [], q, hq, h => by
    rw [linProd, toPoly_single, M.sem_one, C_1] at h
    exact absurd (isUnit_of_dvd_one h) hq.not_unit
  | x :: l, q, hq, h => by
    rw [linProd, GPoly.toPoly_mul, toPoly_gpow, toPoly_lin] at h
    rcases hq.dvd_or_dvd h with h1 | h1
    · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hq.dvd_of_dvd_pow h1⟩
    · obtain ⟨y, hy, hd⟩ := linProd_dvd l q hq h1
      exact ⟨y, List.mem_cons.mpr (Or.inr hy), hd⟩

lemma mem_getD {β : Type*} (d : β) : ∀ (l : List β) (x : β), x ∈ l →
    ∃ j, j < l.length ∧ l.getD j d = x
  | [], x, h => by simp at h
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with h0 | h1
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨j, hj, hx⟩ := mem_getD d l x h1
      exact ⟨j + 1, by rw [List.length_cons]; omega, by simpa using hx⟩

/-- The semantic root `X − a_j`. -/
noncomputable def qS (Z : PD α) (j : ℕ) : K[X] := X - C (M.sem (rtA O Z j))

/-- **What `mGate` establishes** (`lam = η − pₙ′/pₙ`). -/
structure MGS (D : TD α) (Z : PD α) (lam : K) : Prop where
  k1 : 1 ≤ Z.rts.length
  μk : ((rtM O Z (Z.rts.length - 1) : ℕ) : K) ≠ 0
  fac : ∀ q : K[X], q.Monic → Irreducible q → q ∣ GPoly.toPoly M D.Pc →
    ∃ j ∈ Finset.range Z.rts.length, q = qS M Z j
  inj : ∀ j ∈ Finset.range Z.rts.length, ∀ j' ∈ Finset.range Z.rts.length,
    qS M Z j = qS M Z j' → j = j'
  dq : ∀ j ∈ Finset.range Z.rts.length,
    Th233.dl (GPoly.toPoly M D.Gn) (GPoly.toPoly M D.Gd) (qS M Z j) =
      qS M Z j * GPoly.toPoly M (lamG Z j)
  dΛ : ∀ j ∈ Finset.range Z.rts.length, (GPoly.toPoly M (lamG Z j)).natDegree ≤ D.ν
  rel : ∑ j ∈ Finset.range Z.rts.length,
      C ((rtM O Z j : ℕ) : K) * GPoly.toPoly M (lamG Z j) = GPoly.toPoly M D.Gd * C lam
  lmM : ∀ r, r < Z.rts.length - 1 → pairS M (lmG Z r) (GPoly.toPoly M D.Gd) = 0
  lmΛ : ∀ r, r < Z.rts.length - 1 → ∀ j, j < Z.rts.length - 1 →
    pairS M (lmG Z r) (GPoly.toPoly M (lamG Z j)) = if r = j then 1 else 0

lemma sem_lamC (D : TD α) (w1 : α) :
    M.sem (lamC O D w1) = M.sem w1 - logDeriv (M.sem (D.Pc.getD D.n O.zero)) := by
  rw [lamC, M.sem_add, M.sem_neg, M.sem_mul, M.sem_deriv, M.sem_inv, logDeriv, div_eq_mul_inv]
  ring

/-- **The checks are sound.** -/
theorem mGate_spec (D : TD α) (w1 : α) (Z : PD α) (h : mGate O D w1 Z = true) :
    MGS M D Z (M.sem w1 - logDeriv (M.sem (D.Pc.getD D.n O.zero))) := by
  unfold mGate at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hmu, hfac⟩, hinj⟩, hlam⟩, hrel⟩, hlm⟩ := h
  unfold chkMu at hmu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmu
  unfold chkFac at hfac
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfac
  have hpn : M.sem (D.Pc.getD D.n O.zero) ≠ 0 := fun h0 ↦ by
    rw [(M.isZero_iff _).mpr h0] at hfac; cases hfac.1
  have hPc : GPoly.toPoly M D.Pc =
      C (M.sem (D.Pc.getD D.n O.zero)) * GPoly.toPoly M (linProd O Z.rts) := by
    have h0 := (GPoly.isZero_iff M _).mp hfac.2
    rw [GPoly.toPoly_sub, GPoly.toPoly_mul, toPoly_single] at h0
    exact sub_eq_zero.mp h0
  unfold chkInj at hinj
  unfold chkLam at hlam
  unfold chkRel at hrel
  unfold chkLm at hlm
  rw [List.all_eq_true] at hinj hlam hlm
  refine ⟨hmu.1, by exact_mod_cast hmu.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the prime factors of `P`
    intro q hqm hqi hqP
    rw [hPc] at hqP
    rcases hqi.prime.dvd_or_dvd hqP with h1 | h1
    · exact absurd (isUnit_of_dvd_unit h1 (isUnit_C.mpr (IsUnit.mk0 _ hpn))) hqi.not_isUnit
    · obtain ⟨x, hx, hdx⟩ := linProd_dvd M Z.rts q hqi.prime h1
      obtain ⟨j, hj, hjx⟩ := mem_getD (O.zero, 0) Z.rts x hx
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      have hq : q = X - C (M.sem x.1) := eq_of_monic_of_associated hqm (monic_X_sub_C _)
        (hqi.associated_of_dvd (irreducible_X_sub_C _) hdx)
      rw [hq, qS, rtA, hjx]
  · -- distinct
    intro j hj j' hj' hq
    unfold qS at hq
    by_contra hne
    have h1 := hinj j (List.mem_range.mpr (Finset.mem_range.mp hj))
    rw [List.all_eq_true] at h1
    have h2 := h1 j' (List.mem_range.mpr (Finset.mem_range.mp hj'))
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
    have h3 := h2.resolve_left hne
    have h4 : M.sem (rtA O Z j) = M.sem (rtA O Z j') := C_injective (sub_right_inj.mp hq)
    have h5 : O.isZero (O.add (rtA O Z j) (O.neg (rtA O Z j'))) = true :=
      (M.isZero_iff _).mpr (by rw [M.sem_add, M.sem_neg, h4, add_neg_cancel])
    rw [h5] at h3
    cases h3
  · intro j hj
    have h1 := hlam j (List.mem_range.mpr (Finset.mem_range.mp hj))
    rw [Bool.and_eq_true] at h1
    have h0 := (GPoly.isZero_iff M _).mp h1.1
    rw [GPoly.toPoly_sub, toPoly_dl, GPoly.toPoly_mul, toPoly_lin] at h0
    exact sub_eq_zero.mp h0
  · intro j hj
    have h1 := hlam j (List.mem_range.mpr (Finset.mem_range.mp hj))
    rw [Bool.and_eq_true] at h1
    exact degLe_spec M _ _ h1.2
  · have h0 := (GPoly.isZero_iff M _).mp hrel
    rw [GPoly.toPoly_sub, toPoly_sumG, GPoly.toPoly_mul, toPoly_single, sem_lamC] at h0
    rw [← sub_eq_zero.mp h0]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [GPoly.toPoly_mul, toPoly_single, M.sem_natCast]
  · intro r hr
    have h1 := hlm r (List.mem_range.mpr hr)
    rw [Bool.and_eq_true] at h1
    rw [← sem_pairC]
    exact (M.isZero_iff _).mp h1.1
  · intro r hr j hj
    have h1 := hlm r (List.mem_range.mpr hr)
    rw [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := (M.isZero_iff _).mp (h1.2 j (List.mem_range.mpr hj))
    rw [M.sem_add, M.sem_neg, sem_pairC] at h2
    have h3 : M.sem (if r = j then O.one else O.zero) = if r = j then (1 : K) else 0 := by
      by_cases hrj : r = j
      · rw [if_pos hrj, if_pos hrj, M.sem_one]
      · rw [if_neg hrj, if_neg hrj, M.sem_zero]
    rw [h3] at h2
    linear_combination h2

lemma toPoly_rem2 (Z : PD α) (R : GPoly α) :
    GPoly.toPoly M (rem2 O Z R) = GPoly.toPoly M R -
      ∑ j ∈ Finset.range (Z.rts.length - 1),
        C (M.sem (gamC O Z R j)) * GPoly.toPoly M (lamG Z j) := by
  rw [rem2, GPoly.toPoly_sub, toPoly_sumG]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [GPoly.toPoly_mul, toPoly_single]

/-- What the last check establishes. -/
lemma finOK_spec (D : TD α) (Z : PD α) (R : GPoly α) (h : finOK O D Z R = true) :
    (∀ r, r < Z.rts.length - 1 → (M.sem (gamC O Z R r))′ = 0) ∧
      GPoly.toPoly M R = GPoly.toPoly M D.Gd * C (M.sem (rhoC O D Z R)) +
        ∑ j ∈ Finset.range (Z.rts.length - 1),
          C (M.sem (gamC O Z R j)) * GPoly.toPoly M (lamG Z j) := by
  unfold finOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [← M.sem_deriv]
    exact (M.isZero_iff _).mp (h.1 r (List.mem_range.mpr hr))
  · have h0 := (GPoly.isZero_iff M _).mp h.2
    rw [GPoly.toPoly_sub, toPoly_rem2, GPoly.toPoly_mul, toPoly_single] at h0
    linear_combination h0

/-- The last check holds when `R = Gd ρ + ∑ γ_j Λ_j` with `γ_j = ℓ_j(R)` constants. -/
lemma finOK_of (D : TD α) (Z : PD α) (R : GPoly α) (ρ : K)
    (hMν : (GPoly.toPoly M D.Gd).coeff D.ν ≠ 0)
    (hmi : M.sem D.mi = ((GPoly.toPoly M D.Gd).coeff D.ν)⁻¹)
    (hc : ∀ r, r < Z.rts.length - 1 → (M.sem (gamC O Z R r))′ = 0)
    (hR : GPoly.toPoly M R = GPoly.toPoly M D.Gd * C ρ +
      ∑ j ∈ Finset.range (Z.rts.length - 1),
        C (M.sem (gamC O Z R j)) * GPoly.toPoly M (lamG Z j)) :
    finOK O D Z R = true ∧ M.sem (rhoC O D Z R) = ρ := by
  have h2 : GPoly.toPoly M (rem2 O Z R) = GPoly.toPoly M D.Gd * C ρ := by
    rw [toPoly_rem2, hR]; ring
  have hρ : M.sem (rhoC O D Z R) = ρ := by
    rw [rhoC, M.sem_mul, hmi, ← coeffG M (rem2 O Z R), h2, coeff_mul_C]
    field_simp
  refine ⟨?_, hρ⟩
  unfold finOK
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [M.isZero_iff, M.sem_deriv]
    exact hc r (List.mem_range.mp hr)
  · rw [GPoly.isZero_iff M, GPoly.toPoly_sub, h2, GPoly.toPoly_mul, toPoly_single, hρ]
    exact sub_self _

variable (slv : ℕ → α → Option α) (D : TD α) (Z : PD α) (MFp : GPoly α)

local notation "Mp" => GPoly.toPoly M D.Gd

local notation "Np" => GPoly.toPoly M D.Gn

/-- With `some (ρ, _)`: `Gd Fp − Δ W = Gd ρ + ∑_{j<k−1} γ_j Λ_j`, the `γ_j` constants. -/
lemma thFinM_E (W0 : GPoly α) (st : Option ℕ) (W : GPoly α) (r : α) (gs : List α)
    (h : thFinM O slv D Z MFp W0 st = some (W, some (r, gs))) :
    ∃ g : ℕ → K, (∀ j, j < Z.rts.length - 1 → (g j)′ = 0) ∧
      GPoly.toPoly M MFp -
          Th233.dl (GPoly.toPoly M D.Gn) (GPoly.toPoly M D.Gd) (GPoly.toPoly M W) =
        GPoly.toPoly M D.Gd * C (M.sem r) +
          ∑ j ∈ Finset.range (Z.rts.length - 1), C (g j) * GPoly.toPoly M (lamG Z j) := by
  unfold thFinM at h
  cases st with
  | some i =>
    simp only at h
    split_ifs at h
    simp at h
  | none =>
    simp only at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      obtain ⟨hc, hR⟩ := finOK_spec M D Z _ h2
      rw [GPoly.toPoly_sub, toPoly_dl] at hR
      exact ⟨_, hc, hR⟩
    · simp at h

variable (P : K[X]) (η : K)

/-- With a form `Gd Fp = Δ w + Gd r + ∑_{j<k} γ_j Λ_j` (`γ_j` constants): the answer is
`some (ρ, _)` and `ρ = b₀′ + r + g · lam`, `g` a constant. -/
lemma thFinM_form (hM : (GPoly.toPoly M D.Gd).natDegree ≤ D.ν)
    (hN : (GPoly.toPoly M D.Gn).natDegree ≤ D.ν + 1)
    (hMν : (GPoly.toPoly M D.Gd).coeff D.ν ≠ 0)
    (hmi : M.sem D.mi = ((GPoly.toPoly M D.Gd).coeff D.ν)⁻¹)
    (hP : Th233.dl (GPoly.toPoly M D.Gn) (GPoly.toPoly M D.Gd) P =
      C η * GPoly.toPoly M D.Gd * P)
    (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : K, y′ = (j : K) * η * y → y = 0)
    (hslv : ∀ i g, slv i g = none → ∀ y : K, y′ +
      ((i : K) * ((GPoly.toPoly M D.Gn).coeff (D.ν + 1) / (GPoly.toPoly M D.Gd).coeff D.ν)) * y ≠
        M.sem g)
    (lam : K) (MG : MGS M D Z lam)
    (w : K[X]) (rr : K) (γ : ℕ → K) (hγ : ∀ j, (γ j)′ = 0)
    (hform : GPoly.toPoly M MFp =
      Th233.dl (GPoly.toPoly M D.Gn) (GPoly.toPoly M D.Gd) w +
        (GPoly.toPoly M D.Gd * C rr +
          ∑ j ∈ Finset.range Z.rts.length, C (γ j) * GPoly.toPoly M (lamG Z j)))
    (W0 : GPoly α) (st : Option ℕ) (W : GPoly α) (o : Option (α × List α))
    (h : thFinM O slv D Z MFp W0 st = some (W, o)) :
    ∃ r gs, o = some (r, gs) ∧ ∃ b₀ g : K, g′ = 0 ∧ M.sem r = b₀′ + rr + g * lam := by
  set E : K[X] := Mp * C rr +
    ∑ j ∈ Finset.range Z.rts.length, C (γ j) * GPoly.toPoly M (lamG Z j) with hE
  have hEd : E.natDegree ≤ D.ν :=
    natDegree_add_le_of_degree_le ((natDegree_mul_C_le Mp rr).trans hM)
      (natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (natDegree_C_mul_le _ _).trans (MG.dΛ j hj))
  have hR : ∀ W' : GPoly α, GPoly.toPoly M (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W')) =
      GPoly.toPoly M MFp - Th233.dl Np Mp (GPoly.toPoly M W') := fun W' ↦ by
    rw [GPoly.toPoly_sub, toPoly_dl]
  unfold thFinM at h
  cases st with
  | some i =>
    exfalso
    simp only at h
    split_ifs at h with h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h1
    obtain ⟨⟨hi, hdeg⟩, hnone⟩ := h1
    have hdeg' := degLe_spec M _ _ hdeg
    rw [hR] at hdeg'
    obtain ⟨b, hb⟩ := Th241.rde_of_formE Np Mp D.ν P η hM hN hMν hP hPd hhom
      (GPoly.toPoly M MFp) (GPoly.toPoly M W0) w E hEd hform i hi hdeg'
    rw [← hR, coeffG M (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W0))] at hb
    refine hslv i _ hnone b ?_
    rw [M.sem_mul, hmi, ← hb]
    field_simp
  | none =>
    simp only at h
    -- the remainder, whatever the checks say
    have key : degLe O (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W0)) D.ν = true →
        ∃ b₀ g : K, g′ = 0 ∧
          finOK O D Z (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W0)) = true ∧
          M.sem (rhoC O D Z (GPoly.sub O MFp (L223.dl O D.Gd D.Gn W0))) = b₀′ + rr + g * lam := by
      intro h1
      have hdeg' := degLe_spec M _ _ h1
      rw [hR] at hdeg'
      obtain ⟨b₀, hb₀⟩ := Th241.const_of_formE Np Mp D.ν P η hM hN hMν hP hPd hhom
        (GPoly.toPoly M MFp) (GPoly.toPoly M W0) w E hEd hform hdeg'
      rw [← hR] at hb₀
      set R := GPoly.sub O MFp (L223.dl O D.Gd D.Gn W0) with hRdef
      obtain ⟨k', hk'⟩ : ∃ k', Z.rts.length = k' + 1 := ⟨Z.rts.length - 1, by have := MG.k1; omega⟩
      have hk1 : Z.rts.length - 1 = k' := by omega
      have hμ : ((rtM O Z k' : ℕ) : K) ≠ 0 := by have := MG.μk; rwa [hk1] at this
      set g : K := γ k' / ((rtM O Z k' : ℕ) : K) with hg
      have hgμ : g * ((rtM O Z k' : ℕ) : K) = γ k' := by rw [hg, div_mul_cancel₀ _ hμ]
      have hg' : g′ = 0 := by
        rw [hg, Derivation.leibniz_div, hγ k']
        simp
      set γ' : ℕ → K := fun j ↦ γ j - g * ((rtM O Z j : ℕ) : K) with hγ'
      have hμc : ∀ j, (((rtM O Z j : ℕ) : K))′ = 0 := fun j ↦ by simp
      have hγ'c : ∀ j, (γ' j)′ = 0 := fun j ↦ by
        show (γ j - g * ((rtM O Z j : ℕ) : K))′ = 0
        rw [map_sub, Derivation.leibniz, hγ j, hg', hμc j]
        simp
      have hrel := MG.rel
      rw [hk', Finset.sum_range_succ] at hrel
      have e1 : ∑ j ∈ Finset.range k', C (γ' j) * GPoly.toPoly M (lamG Z j) =
          ∑ j ∈ Finset.range k', C (γ j) * GPoly.toPoly M (lamG Z j) -
            C g * ∑ j ∈ Finset.range k', C ((rtM O Z j : ℕ) : K) * GPoly.toPoly M (lamG Z j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [hγ', C_sub, C_mul]
          ring
      have e2 : C (γ k') = C g * C (((rtM O Z k' : ℕ) : K)) := by rw [← C_mul, hgμ]
      have K1 : GPoly.toPoly M R = Mp * C (b₀′ + rr + g * lam) +
          ∑ j ∈ Finset.range k', C (γ' j) * GPoly.toPoly M (lamG Z j) := by
        rw [hb₀, hE, hk', Finset.sum_range_succ, e1, C_add, C_add, C_mul]
        linear_combination (C g) * hrel + GPoly.toPoly M (lamG Z k') * e2
      -- the forced constants
      have hgam : ∀ r, r < k' → M.sem (gamC O Z R r) = γ' r := by
        intro r hr
        rw [gamC, sem_pairC, K1, pairS_add, pairS_mul_C, MG.lmM r (by omega), mul_zero, zero_add,
          pairS_sum]
        have : ∀ j ∈ Finset.range k', pairS M (lmG Z r) (C (γ' j) * GPoly.toPoly M (lamG Z j)) =
            if r = j then γ' j else 0 := fun j hj ↦ by
          rw [pairS_C_mul, MG.lmΛ r (by omega) j (by have := Finset.mem_range.mp hj; omega)]
          by_cases hrj : r = j
          · rw [if_pos hrj, if_pos hrj, mul_one]
          · rw [if_neg hrj, if_neg hrj, mul_zero]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hr)]
      have hfin := finOK_of M D Z R (b₀′ + rr + g * lam) hMν hmi
        (fun r hr ↦ by rw [hgam r (by omega)]; exact hγ'c r)
        (by
          rw [hk1, K1]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by rw [hgam j (Finset.mem_range.mp hj)])
      exact ⟨b₀, g, hg', hfin.1, hfin.2⟩
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨b₀, g, hg', -, hρ⟩ := key h1
      exact ⟨_, _, rfl, b₀, g, hg', hρ⟩
    · exfalso
      obtain ⟨b₀, g, hg', hok, -⟩ := key h1
      exact h2 hok

end SemK

section Sem

variable {α : Type} {O : COps α} {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Differential K] [Differential L] [CharZero K]
  (hcomm : ∀ z : K, (algebraMap K L z)′ = algebraMap K L z′) (M : CField α K O) (θ t : L)

set_option maxHeartbeats 1600000 in
-- the gate is a long conjunction of checks
include hcomm in
/-- **The gate `thGateR` is sound**: what `T233.gate_spec` gives, for the reduced `Gd`, `Gn`. -/
theorem gateR_spec (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = L223.τ M t wl) (hrel : L223.ε M θ A0 + L223.ε M θ A1 * t = 0)
    (ND : L223.Fr α) (D : TD α) (hg : thGateR O wl A0 A1 ND = some D) :
    GS M θ t wl A0 A1 ND D := by
  obtain ⟨c1, rfl⟩ : ∃ c1, A1 = [c1] := by
    match A1, hg with
    | [c1], _ => exact ⟨c1, rfl⟩
    | [], hg => simp [thGateR] at hg
    | _ :: _ :: _, hg => simp [thGateR] at hg
  unfold thGateR at hg
  simp only at hg
  split_ifs at hg with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwl, hw0⟩, hc1⟩, hgd⟩, hc⟩, hbez⟩, hdM⟩, hcM⟩, hdN⟩, hn1⟩, hcP⟩, hdP⟩, hdD⟩,
    hd0⟩, hfd⟩, hfn⟩ := hchk
  rw [Option.some.injEq] at hg
  subst hg
  try simp only
  have hc1' : M.sem c1 ≠ 0 := fun h0 ↦ by
    rw [(M.isZero_iff c1).mpr h0] at hc1; cases hc1
  have hbz : GPoly.isZero O (GPoly.sub O (GPoly.add O (GPoly.mul O [] A0)
      (GPoly.mul O [O.one] [c1])) [c1]) = true := by
    rw [GPoly.isZero_iff M]
    simp [M.sem_one]
  have H0 := L223.hyp_of_chk hcomm M θ t htr wl A0 [c1] ht hrel hwl [] [O.one] c1 hc1 hbz hgd
  have efd : L223.ε M θ (L223.gd O A0 [c1]) =
      L223.ε M θ (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1) *
        L223.ε M θ (GPoly.divMod O (L223.gd O A0 [c1])
          (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)).1 := by
    have h1 : L223.ε M θ (GPoly.sub O (L223.gd O A0 [c1]) (GPoly.mul O
        (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)
        (GPoly.divMod O (L223.gd O A0 [c1])
          (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)).1)) = 0 := by
      rw [L223.ε, (GPoly.isZero_iff M _).mp hfd, map_zero]
    rw [L223.ε_sub, L223.ε_mul] at h1
    exact sub_eq_zero.mp h1
  have efn : L223.ε M θ (L223.gn O wl A0 [c1]) =
      L223.ε M θ (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1) *
        L223.ε M θ (GPoly.divMod O (L223.gn O wl A0 [c1])
          (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)).1 := by
    have h1 : L223.ε M θ (GPoly.sub O (L223.gn O wl A0 [c1]) (GPoly.mul O
        (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)
        (GPoly.divMod O (L223.gn O wl A0 [c1])
          (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)).1)) = 0 := by
      rw [L223.ε, (GPoly.isZero_iff M _).mp hfn, map_zero]
    rw [L223.ε_sub, L223.ε_mul] at h1
    exact sub_eq_zero.mp h1
  have hgd0 := H0.gd
  have hdθ0 := H0.dθ
  rw [efd] at hgd0 hdθ0
  rw [efn] at hdθ0
  have hg0 := left_ne_zero_of_mul hgd0
  have H : L223.Hyp M θ t A0 [c1]
      (GPoly.divMod O (L223.gd O A0 [c1])
        (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)).1
      (GPoly.divMod O (L223.gn O wl A0 [c1])
        (GPoly.trim O (GPoly.egcd O (L223.gd O A0 [c1]) (L223.gn O wl A0 [c1])).1)).1 :=
    ⟨H0.a1, H0.rel, H0.inj, right_ne_zero_of_mul hgd0,
      mul_left_cancel₀ hg0 (by linear_combination hdθ0)⟩
  have hA1 : L223.ε M θ [c1] = algebraMap K L (M.sem c1) := by simp
  have hc1L : algebraMap K L (M.sem c1) ≠ 0 := (_root_.map_ne_zero _).mpr hc1'
  have heP : L223.ε M θ (GPoly.mul O [O.neg (O.inv c1)] A0) = t := by
    rw [L223.ε_mul, L223.ε_cons, L223.ε_nil, mul_zero, add_zero, M.sem_neg, M.sem_inv, map_neg,
      map_inv₀]
    rw [hA1] at hrel
    field_simp
    linear_combination -hrel
  have hθtr : Transcendental K θ := by
    intro halg
    have hA : Algebra.IsAlgebraic K K⟮θ⟯ := isAlgebraic_adjoin_simple halg.isIntegral
    have htm : t ∈ K⟮θ⟯ := by
      rw [← heP, L223.ε, aeval_eq_sum_range]
      exact sum_mem fun i _ ↦
        (K⟮θ⟯).toSubalgebra.smul_mem (pow_mem (mem_adjoin_simple_self K θ) i) _
    have h1 : IsAlgebraic K (⟨t, htm⟩ : K⟮θ⟯) := Algebra.IsAlgebraic.isAlgebraic _
    exact htr ((isAlgebraic_algebraMap_iff (algebraMap K⟮θ⟯ L).injective).mpr h1)
  have hb := (GPoly.isZero_iff M _).mp hbez
  rw [GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_cons,
    GPoly.toPoly_nil, mul_zero, add_zero] at hb
  have hd0' : M.sem (ND.2.getD 0 O.zero) ≠ 0 := fun h0 ↦ by
    rw [(M.isZero_iff _).mpr h0] at hd0; cases hd0
  have hND2 : GPoly.toPoly M ND.2 = C (M.sem (ND.2.getD 0 O.zero)) := by
    rw [eq_C_of_natDegree_le_zero (degLe_spec M _ _ hdD), coeffG]
  have hnP : (GPoly.toPoly M (GPoly.mul O [O.neg (O.inv c1)] A0)).natDegree =
      (GPoly.trim O (GPoly.mul O [O.neg (O.inv c1)] A0)).length - 1 :=
    le_antisymm (degLe_spec M _ _ hdP) (le_natDegree_of_ne_zero (by
      rw [coeffG]
      exact fun h0 ↦ by rw [(M.isZero_iff _).mpr h0] at hcP; cases hcP))
  refine ⟨H, hθtr, ?_, degLe_spec M _ _ hdM, ?_, degLe_spec M _ _ hdN, ?_, hnP, heP, ?_, ?_, ?_⟩
  · -- coprime
    have key : ∀ (a b G1 G2 : K[X]) (c : K), c ≠ 0 → a * G1 + b * G2 = C c → IsCoprime G2 G1 :=
      fun a b G1 G2 c hc h ↦ ⟨C c⁻¹ * b, C c⁻¹ * a, by
        rw [mul_assoc, mul_assoc, ← mul_add, add_comm, h, ← C_mul, inv_mul_cancel₀ hc, C_1]⟩
    exact key _ _ _ _ _ (fun h0 ↦ by rw [(M.isZero_iff _).mpr h0] at hc; cases hc)
      (sub_eq_zero.mp hb)
  · rw [coeffG]
    exact fun h0 ↦ by rw [(M.isZero_iff _).mpr h0] at hcM; cases hcM
  · rw [hnP]; exact hn1
  · rw [ht, L223.τ_two M t wl hwl, (M.isZero_iff _).mp hw0, map_zero, zero_add]
  · rw [L223.V, L223.ε_mul, L223.ε_cons, L223.ε_nil, mul_zero, add_zero, M.sem_inv, map_inv₀]
    have : L223.ε M θ ND.2 = algebraMap K L (M.sem (ND.2.getD 0 O.zero)) := by
      rw [L223.ε, hND2, aeval_C]
    rw [this]
    field_simp
  · rw [M.sem_inv, coeffG]

variable (slv : TD α → ℕ → α → Option α) (mk : TD α → PD α)

omit [Field L] [Algebra K L] [Differential L] in
lemma thRunM_gate (wl A0 A1 : GPoly α) (ND : L223.Fr α)
    (x : GPoly α × Option (α × List α)) (h : thRunM O slv mk wl A0 A1 ND = some x) :
    ∃ D, thGateR O wl A0 A1 ND = some D ∧ mGate O D (wl.getD 1 O.zero) (mk D) = true ∧
      thFinM O (slv D) D (mk D) (GPoly.mul O D.Gd D.Fp)
        (thLoop O (slv D) D.Gd D.Gn (GPoly.mul O D.Gd D.Fp) D.ν D.mi D.Fp.length []).1
        (thLoop O (slv D) D.Gd D.Gn (GPoly.mul O D.Gd D.Fp) D.ν D.mi D.Fp.length []).2 =
          some x := by
  unfold thRunM at h
  cases hg : thGateR O wl A0 A1 ND with
  | none => rw [hg] at h; simp at h
  | some D =>
    rw [hg] at h
    simp only at h
    split_ifs at h with hm
    exact ⟨D, rfl, hm, h⟩

include hcomm in
/-- **The answer `some (ρ, _)` is an identity**:
`Nu(θ)/De(θ) = (W(θ))′ + ρ + ∑_{j<k−1} γ_j (θ − a_j)′/(θ − a_j)` with constants `γ_j`. -/
theorem th_EM (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = L223.τ M t wl) (hrel : L223.ε M θ A0 + L223.ε M θ A1 * t = 0)
    (ND : L223.Fr α) (W : GPoly α) (r : α) (gs : List α)
    (h : thRunM O slv mk wl A0 A1 ND = some (W, some (r, gs))) :
    ∃ (n : ℕ) (g : ℕ → K) (a : ℕ → K), (∀ j, j < n → (g j)′ = 0) ∧
      (∀ j, j < n → θ - algebraMap K L (a j) ≠ 0) ∧
      L223.V M θ ND = (L223.ε M θ W)′ + algebraMap K L (M.sem r) +
        ∑ j ∈ Finset.range n, algebraMap K L (g j) * logDeriv (θ - algebraMap K L (a j)) := by
  obtain ⟨D, hg, hm, hfin⟩ := thRunM_gate slv mk wl A0 A1 ND _ h
  have G := gateR_spec hcomm M θ t htr wl A0 A1 ht hrel ND D hg
  have MG := mGate_spec M D (wl.getD 1 O.zero) (mk D) hm
  have : DifferentialAlgebra K L := ⟨hcomm⟩
  have hinj : Function.Injective (aeval θ : K[X] → L) := transcendental_iff_injective.mp G.tr
  have hθ' : θ′ * aeval θ (GPoly.toPoly M D.Gd) = aeval θ (GPoly.toPoly M D.Gn) := G.H.dθ
  have hMθ : aeval θ (GPoly.toPoly M D.Gd) ≠ 0 := G.H.gd
  have hdlθ : ∀ p : K[X], aeval θ (Th233.dl (GPoly.toPoly M D.Gn) (GPoly.toPoly M D.Gd) p) =
      aeval θ (GPoly.toPoly M D.Gd) * (aeval θ p)′ := fun p ↦ by
    rw [Th233.dl_apply, map_add, map_mul, map_mul, deriv_aeval_eq, ← hθ']; ring
  obtain ⟨g, hgc, h1⟩ := thFinM_E M (slv D) D (mk D) _ _ _ W r gs hfin
  have hq0 : ∀ j, θ - algebraMap K L (M.sem (rtA O (mk D) j)) ≠ 0 := fun j h0 ↦ by
    have h2 : aeval θ (X - C (M.sem (rtA O (mk D) j)) : K[X]) = 0 := by
      rw [map_sub, aeval_X, aeval_C]; exact h0
    exact X_sub_C_ne_zero _ (hinj (by rw [h2, map_zero]))
  have hΛθ : ∀ j ∈ Finset.range ((mk D).rts.length - 1),
      aeval θ (C (g j) * GPoly.toPoly M (lamG (mk D) j)) =
        aeval θ (GPoly.toPoly M D.Gd) * (algebraMap K L (g j) *
          logDeriv (θ - algebraMap K L (M.sem (rtA O (mk D) j)))) := by
    intro j hj
    have hj' : j ∈ Finset.range (mk D).rts.length :=
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    have h2 := congrArg (aeval θ) (MG.dq j hj')
    rw [hdlθ, qS, map_mul, map_sub, aeval_X, aeval_C] at h2
    have h3 : aeval θ (GPoly.toPoly M (lamG (mk D) j)) =
        aeval θ (GPoly.toPoly M D.Gd) *
          logDeriv (θ - algebraMap K L (M.sem (rtA O (mk D) j))) := by
      rw [logDeriv, mul_div_assoc', eq_div_iff (hq0 j)]
      linear_combination -h2
    rw [map_mul, aeval_C, h3]
    ring
  have h2 := congrArg (aeval θ) h1
  rw [map_sub, hdlθ, GPoly.toPoly_mul, map_mul, map_add, map_mul, aeval_C, map_sum,
    Finset.sum_congr rfl hΛθ, ← Finset.mul_sum] at h2
  refine ⟨(mk D).rts.length - 1, g, fun j ↦ M.sem (rtA O (mk D) j), hgc, fun j _ ↦ hq0 j, ?_⟩
  rw [G.eF]
  apply mul_left_cancel₀ hMθ
  simp only [L223.ε] at h2 ⊢
  linear_combination h2

include hcomm in
/-- **Completeness.** If `Nu(θ)/De(θ)` has a Liouville form over `K(θ)` with constant
coefficients in `K`, the decision answers `some (ρ, _)` and
`ρ = b₀′ + ∑ cᵢ eᵢ′/eᵢ + g (η − p′/p)`, `p ≠ 0` the leading coefficient of `P` and `g` a
constant. -/
theorem th_formM (htr : Transcendental K t) (wl A0 A1 : GPoly α)
    (ht : t′ = L223.τ M t wl) (hrel : L223.ε M θ A0 + L223.ε M θ A1 * t = 0)
    (ND : L223.Fr α)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : K, y′ = (j : K) * M.sem (wl.getD 1 O.zero) * y → y = 0)
    (hslv : ∀ D, thGateR O wl A0 A1 ND = some D → ∀ i g, slv D i g = none → ∀ y : K, y′ +
      ((i : K) * ((M.sem (wl.getD 1 O.zero) - logDeriv (M.sem (D.Pc.getD D.n O.zero))) /
        (D.n : K))) * y ≠ M.sem g)
    {ι : Type*} (s : Finset ι) (c : ι → K) (hc : ∀ i ∈ s, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ K⟮θ⟯) (v : L) (hv : v ∈ K⟮θ⟯)
    (hL : L223.V M θ ND = ∑ i ∈ s, algebraMap K L (c i) * logDeriv (u i) + v′)
    (W : GPoly α) (o : Option (α × List α))
    (h : thRunM O slv mk wl A0 A1 ND = some (W, o)) :
    ∃ r gs, o = some (r, gs) ∧ ∃ (p b₀ : K) (e : ι → K) (g : K), p ≠ 0 ∧ (∀ i ∈ s, e i ≠ 0) ∧
      g′ = 0 ∧ M.sem r = b₀′ + (∑ i ∈ s, c i * logDeriv (e i) +
        g * (M.sem (wl.getD 1 O.zero) - logDeriv p)) := by
  obtain ⟨D, hg, hm, hfin⟩ := thRunM_gate slv mk wl A0 A1 ND _ h
  have G := gateR_spec hcomm M θ t htr wl A0 A1 ht hrel ND D hg
  have MG := mGate_spec M D (wl.getD 1 O.zero) (mk D) hm
  have : DifferentialAlgebra K L := ⟨hcomm⟩
  set η := M.sem (wl.getD 1 O.zero) with hη
  set Mp := GPoly.toPoly M D.Gd with hMp
  set Np := GPoly.toPoly M D.Gn with hNp
  set P := GPoly.toPoly M D.Pc with hPdef
  have hinj : Function.Injective (aeval θ : K[X] → L) := transcendental_iff_injective.mp G.tr
  have hθ' : θ′ * aeval θ Mp = aeval θ Np := G.H.dθ
  have htP : (aeval θ P)′ = algebraMap K L η * aeval θ P := by
    have : aeval θ P = t := G.eP
    rw [this]; exact G.dt
  have hdlθ : ∀ p : K[X], aeval θ (Th233.dl Np Mp p) = aeval θ Mp * (aeval θ p)′ := fun p ↦ by
    rw [Th233.dl_apply, map_add, map_mul, map_mul, deriv_aeval_eq, ← hθ']; ring
  have hP : Th233.dl Np Mp P = C η * Mp * P := by
    apply hinj
    rw [hdlθ, htP, map_mul, map_mul, aeval_C]; ring
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have := G.dP
    rw [← hPdef, h0, natDegree_zero] at this
    omega
  have hpn : M.sem (D.Pc.getD D.n O.zero) ≠ 0 := by
    rw [← coeffG, ← G.nP]
    exact leadingCoeff_ne_zero.mpr hP0
  have hF : aeval θ (GPoly.toPoly M D.Fp) =
      ∑ i ∈ s, algebraMap K L (c i) * logDeriv (u i) + v′ := by
    rw [← hL, G.eF]; rfl
  have hqi : ∀ j ∈ Finset.range (mk D).rts.length, Irreducible (qS M (mk D) j) :=
    fun j _ ↦ irreducible_X_sub_C _
  have hsing := Th241.sing_of_dvd Np Mp P η G.cop hhom hP (Finset.range (mk D).rts.length)
    (qS M (mk D)) MG.fac
  have hqP : ∀ j ∈ Finset.range (mk D).rts.length, qS M (mk D) j ∣ P := fun j hj ↦
    Th233.dvd_of_darboux Np Mp P η G.cop hhom hP (hqi j hj) ⟨_, MG.dq j hj⟩
  obtain ⟨w, e, γ, he, hγ, hform⟩ := theta_liouville_multi θ G.tr Np Mp G.cop hθ'
    (Finset.range (mk D).rts.length) (qS M (mk D)) (fun j ↦ GPoly.toPoly M (lamG (mk D) j))
    hqi MG.inj hsing MG.dq
    (fun j hj m hm' a b ha hb ↦ Th241.poly_special Np Mp P η G.cop hhom hP hP0 (hqi j hj)
      (hqP j hj) _ (MG.dq j hj) m hm' a b ha hb)
    s c hc u hu v hv _ hF
  obtain ⟨r, gs, hr, b₀, g, hg', hsem⟩ := thFinM_form M (slv D) D (mk D)
    (GPoly.mul O D.Gd D.Fp) P η G.dM G.dN G.cM G.mi hP G.dP hhom (by
      have := hslv D hg
      rwa [← coeffG, ← G.nP, ← Th233.top_ratio Np Mp D.ν P η G.dM G.dN G.cM hP G.dP]
        at this) _ MG w (∑ i ∈ s, c i * logDeriv (e i)) γ hγ
    (by rw [GPoly.toPoly_mul, hform]; ring) _ _ W o hfin
  exact ⟨r, gs, hr, _, b₀, e, g, hpn, he, hg', by rw [hsem]; ring⟩

end Sem

end T241

end Curves.MT
