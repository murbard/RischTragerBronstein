import RischTragerBronstein.Mixed.UnifiedRexNZ
import RischTragerBronstein.Mixed.UnifiedConicTrig
import RischTragerBronstein.Mixed.RealBranch
import RischTragerBronstein.Elementary.ConstDescent

/-!
# Arcsines with exponentials, logarithms and radicals: exact derivatives over several radicals

The parser reads `asin(x/3)` as the node `θ = atan((x/3)/√(1 − x²/9))`. Integrands such as
`x(−x − 4√(9 − x²) asin(x/3))/(2√(9 − x²)√(asin(x/3)))` (the derivative of `−x²√θ`) mix that
node with other radicals, exponentials, logarithms; they are outside the classes of the
deciders. `exDecide`/`rexDecide` recognise exact derivatives, but with at most one radical of a
non-monomial radicand: here `θ′ = 1/(3s)` only modulo `s² = 1 − x²/9` (`s` the inner root), and
the radicand of `√θ` is the node `θ`.

* **Normal forms with a reduction** (`nf4`, `nf4_val`): `EX.nf3` with the cleaning step replaced
  by any reduction `cl` that keeps the value: here `redR`, the relations of the roots of monomials
  and then `yᵢⁿ = pᵢ` for every radical `yᵢ = root(n, aᵢ)` of `e` whose radicand has a polynomial
  normal form `pᵢ` (`radsOf`, the largest atom first), so that `1 + (x/(3s))²` reduces to `1/s²`;
  and simplified (`smG`, `smG_ok`): the radicals moved out of the denominator monomial
  (`1/yᵏ = y^(nm−k)/pᵐ`), the common monomial of numerator and denominator cancelled, a common
  factor in `x` of the numerator and of a denominator in `x` cancelled (Euclid's algorithm, the
  quotients checked by multiplication). Normal forms of an expression and of its derivative
  together, each subterm read once (`dnf`, `dnf_val`).
* **More atoms known nonzero** (`fList`, `fList_ok`): rounds in which a root is nonzero when the
  numerator of its radicand is, and a logarithm or an arctangent is nonzero when the numerator of
  its derivative is (a zero node has a zero derivative), a logarithm of a rational `c ≠ 1` by
  `Realizes`; polynomials are known nonzero by `nzT`: a nonzero multiple of a monomial in nonzero
  atoms, such a monomial times a polynomial in `x`, `A y + B` for a square root `y` with
  `B² − A² y²` nonzero (`nzRoot`), `exNZ`, `nzLin`, or an eliminant `K P′ + L P` known nonzero
  (`(B, −2B′)` for `B² + c`).
* **The check** `axCheckF`: `e − R − T ≡ q F′` in these normal forms (`propG`), `R` a sum of terms
  of `ldDecide`, `T` a sum of arctangent terms `B′/(B² + c)` (elementary: `hei_atanQ`, logarithms
  over the algebraic closure); then `e` has an elementary integral (`axCheckF_hei`). `axDecide`
  (`axDecide_spec`): the proposals of `AXS.cands` (untrusted): `u · t / u′` for the terms `t` of
  `e` and the atoms `u` (integration by parts), the arctangent terms of the subterms `B² + c` and
  of the square roots of quadratics, the coefficients found modulo a prime (the atoms at random
  values, the radicals at roots of their radicands, the columns by dual numbers) and recovered by
  rational reconstruction. Elementary only.
* `axS` (`axS_spec`): with two square roots of proportional radicands, `axDecide` after
  `√a = ± q √b` (`sgnQDecide`, both signs agreeing), once or twice; else `axDecide`. `axB`
  (`axB_spec`): `axS` after the real branch of one root (`brRun`, under the named hypothesis
  `RealBranch`: `√(9 − x²) = 3√(1 − x²/9)`), for the integrands whose answer depends on the sign
  (`−x²√θ` above: with the other sign the derivative of `θ` changes sign and the integrand is
  another function).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace AX

open LD

/-! ### Normal forms with a reduction -/

/-- The sum of two normal forms. -/
def add4 (cl : Pol → Pol) (r s : EX.NF) : EX.NF :=
  if r.2.2 = s.2.2 then
    (cl (pmul r.1 [(s.2.1, 1)] ++ pmul s.1 [(r.2.1, 1)]), mmul r.2.1 s.2.1, r.2.2)
  else
    (cl (pmul (pmul r.1 [(s.2.1, 1)]) s.2.2 ++ pmul (pmul s.1 [(r.2.1, 1)]) r.2.2),
      mmul r.2.1 s.2.1, cl (pmul r.2.2 s.2.2))

/-- The product of two denominators. -/
def mulQ4 (cl : Pol → Pol) (Q₁ Q₂ : Pol) : Pol :=
  if Q₁ = EX.pone then Q₂ else if Q₂ = EX.pone then Q₁ else cl (pmul Q₁ Q₂)

/-- Products, negatives, constants of normal forms. -/
def mul4 (cl : Pol → Pol) (r s : EX.NF) : EX.NF :=
  (cl (pmul r.1 s.1), mmul r.2.1 s.2.1, mulQ4 cl r.2.2 s.2.2)

def neg4 (r : EX.NF) : EX.NF := (pneg r.1, r.2)

def cst4 (q : ℚ) : EX.NF := ([([], q)], [], EX.pone)

/-- The inverse: `0`, a monomial in nonzero atoms, or a polynomial known nonzero (`nzP`). -/
def inv4 (f : ℕ → Bool) (cl : Pol → Pol) (nzP : Pol → Bool) (r : EX.NF) : Option EX.NF :=
  if cl r.1 = [] then some ([], [], EX.pone)
  else if (cl r.1).length = 1 ∧ nzM f ((cl r.1).headD ([], 0)).1 = true then
    some (pmul [(r.2.1, ((cl r.1).headD ([], 0)).2⁻¹)] r.2.2, ((cl r.1).headD ([], 0)).1,
      EX.pone)
  else if nzP (cl r.1) then some (pmul [(r.2.1, 1)] r.2.2, [], cl r.1)
  else none

/-- The size bound (the tool's choice: beyond it the normal forms give up). -/
def bigN (N : ℕ) (r s : EX.NF) : Bool :=
  decide (N < r.1.length * s.1.length + r.1.length * s.2.2.length +
    s.1.length * r.2.2.length + r.2.2.length * s.2.2.length)

def big (r s : EX.NF) : Bool := bigN 40000 r s

/-- **The normal form** `P/(M Q)`, reduced by `cl`, simplified by `sm`. -/
def nf4 (A : List UE) (f : ℕ → Bool) (cl : Pol → Pol) (nzP : Pol → Bool)
    (sm : EX.NF → EX.NF) : UE → Option EX.NF
  | .x => EX.atom3 A .x
  | .cst q => some (cst4 q)
  | .add a b => do
    let r ← nf4 A f cl nzP sm a
    let s ← nf4 A f cl nzP sm b
    if big r s then none else pure (sm (add4 cl r s))
  | .mul a b => do
    let r ← nf4 A f cl nzP sm a
    let s ← nf4 A f cl nzP sm b
    if big r s then none else pure (sm (mul4 cl r s))
  | .neg a => (nf4 A f cl nzP sm a).map neg4
  | .inv a => (nf4 A f cl nzP sm a).bind fun r ↦ (inv4 f cl nzP r).map sm
  | .root n a => EX.atom3 A (.root n a)
  | .exp a => EX.atom3 A (.exp a)
  | .log a => EX.atom3 A (.log a)
  | .atan a => EX.atom3 A (.atan a)

/-- `r = q s` modulo the reduction, for some `q ∈ ℚ` (cross multiplication). -/
def propG (cl : Pol → Pol) (r s : EX.NF) : Bool :=
  cl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++
    pneg (pscale (ratio rl0 (cl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
      (cl (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))) = []

/-! ### Simplifications of normal forms -/

/-- **The radicals out of the denominator monomial**: `1/yᵏ = y^(n m − k)/pᵐ` for a radical
`(i, n, p)` (`yⁿ = p`), `m = ⌈k/n⌉`. -/
def ratStep (cl : Pol → Pol) (f : ℕ → Bool) (r : EX.NF) (t : ℕ × ℕ × Pol) : EX.NF :=
  if r.2.1.getD t.1 0 = 0 ∨ t.2.1 = 0 ∨ f t.1 = false ∨ nzM f (r.2.1.set t.1 0) = false then r
  else
    (cl (pmul r.1 [(mpow (amono t.1) (t.2.1 * ((r.2.1.getD t.1 0 + t.2.1 - 1) / t.2.1) -
        r.2.1.getD t.1 0), 1)]), r.2.1.set t.1 0,
      mulQ4 cl r.2.2 (RX.ppow t.2.2 ((r.2.1.getD t.1 0 + t.2.1 - 1) / t.2.1)))

/-- The greatest common monomial divisor. -/
def mgcdL : List (List ℕ) → List ℕ
  | [] => []
  | [m] => m
  | m :: ms => List.zipWith min m (mgcdL ms)

/-- `r = (g P′)/(g M′ Q)` checked: `(P′, M′, Q)`. -/
def cancelMW (f : ℕ → Bool) (r : EX.NF) (g : List ℕ) (P' : Pol) (M' : List ℕ) : EX.NF :=
  if pmul [(g, 1)] P' = r.1 ∧ mmul g M' = r.2.1 ∧ nzM f g = true ∧ nzM f M' = true
  then (P', M', r.2.2) else r

/-- **The common monomial of the numerator and of `M` cancelled.** -/
def cancelM (f : ℕ → Bool) (r : EX.NF) : EX.NF :=
  if r.1 = [] then r else
  let g := List.zipWith min (mgcdL (r.1.map (·.1))) r.2.1
  cancelMW f r g (r.1.map fun t ↦ (EXS.mdiv t.1 g, t.2)) (EXS.mdiv r.2.1 g)

/-- A polynomial in `x` as a `CPoly`. -/
def toCP (P : Pol) : CPoly ℚ :=
  P.foldl (fun acc t ↦ CPoly.add acc (List.replicate (t.1.headD 0) 0 ++ [t.2])) []

/-- A `CPoly` as a polynomial in `x`. -/
def ofCP (c : CPoly ℚ) : Pol :=
  ((List.range c.length).zip c).filterMap fun ka ↦ if ka.2 = 0 then none else some ([ka.1], ka.2)

/-- The polynomials in `x` of the monomials without `x`. -/
def grpX (P : Pol) : List (List ℕ × CPoly ℚ) :=
  P.foldl (fun acc t ↦
    let key := EXS.trim0 t.1.tail
    let c : CPoly ℚ := List.replicate (t.1.headD 0) 0 ++ [t.2]
    if acc.any (fun kc ↦ kc.1 == key) then
      acc.map fun kc ↦ if kc.1 == key then (kc.1, CPoly.add kc.2 c) else kc
    else acc ++ [(key, c)]) []

/-- The proposal of a common factor in `x` (Euclid's algorithm): `(P′, Q′, G)`. -/
def cxCand (r : EX.NF) : Option (Pol × Pol × Pol) :=
  if EX.pureX r.2.2 = false ∨ r.2.2 = EX.pone then none else
  let qC := toCP r.2.2
  let gs := grpX r.1
  let G := gs.foldl (fun acc kc ↦ CPoly.trim (CPoly.egcd acc kc.2).1) (CPoly.trim qC)
  if (CPoly.trim G).length ≤ 1 then none else
  some (gs.flatMap (fun kc ↦
      (ofCP (CPoly.divMod kc.2 G).1).map fun t ↦ (t.1.headD 0 :: kc.1, t.2)),
    ofCP (CPoly.divMod qC G).1, ofCP G)

/-- `P = P′ G`, `Q = Q′ G` checked by multiplication: `(P′, M, Q′)`. -/
def cancelXW (r : EX.NF) (P' Q' G : Pol) : EX.NF :=
  if clean rl0 (pmul P' G ++ pneg r.1) = [] ∧ clean rl0 (pmul Q' G ++ pneg r.2.2) = []
  then (P', r.2.1, Q') else r

/-- **A common factor in `x` of the numerator and of a denominator `Q` in `x` cancelled.** -/
def cancelX (r : EX.NF) : EX.NF :=
  match cxCand r with
  | some c => cancelXW r c.1 c.2.1 c.2.2
  | none => r

/-- The simplification: radicals out of `M`, the common monomial, a common factor in `x`. -/
def smG (cl : Pol → Pol) (f : ℕ → Bool) (rads : List (ℕ × ℕ × Pol)) (r : EX.NF) : EX.NF :=
  cancelX (cancelM f (rads.foldl (ratStep cl f) r))

section Sem

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (A : List UE) (f : ℕ → Bool)
  (cl : Pol → Pol) (nzP : Pol → Bool)

/-- The value of a normal form. -/
noncomputable def ev (r : EX.NF) : E :=
  pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2.1 * pev (gA x ρ A) r.2.2)⁻¹

/-- A normal form with a denominator known nonzero. -/
def Gd (r : EX.NF) : Prop := nzM f r.2.1 = true ∧ pev (gA x ρ A) r.2.2 ≠ 0

lemma pev_rl0 (g : ℕ → E) (P : Pol) : pev g (clean rl0 P) = pev g P :=
  pev_clean g rl0 (fun _ _ _ _ h ↦ by simp [rl0] at h) P

lemma pev_mulQ4 (hcl : ∀ P, pev (gA x ρ A) (cl P) = pev (gA x ρ A) P) (Q₁ Q₂ : Pol) :
    pev (gA x ρ A) (mulQ4 cl Q₁ Q₂) = pev (gA x ρ A) Q₁ * pev (gA x ρ A) Q₂ := by
  unfold mulQ4
  split_ifs with h1 h2
  · simp [h1, EX.pev_pone]
  · simp [h2, EX.pev_pone]
  · rw [hcl, pev_pmul]

lemma cst4_ok (q : ℚ) : Gd x ρ A f (cst4 q) ∧ ev x ρ A (cst4 q) = q := by
  refine ⟨⟨by simp [cst4, nzM], by simp [cst4, EX.pev_pone]⟩, ?_⟩
  simp [ev, cst4, pev_single, mev, EX.pev_pone]

lemma neg4_ok {r : EX.NF} (hr : Gd x ρ A f r) :
    Gd x ρ A f (neg4 r) ∧ ev x ρ A (neg4 r) = -ev x ρ A r := by
  refine ⟨hr, ?_⟩
  simp only [ev, neg4, pev_pneg]
  ring

lemma cancelXW_ok {r : EX.NF} (P' Q' G : Pol) (hr : Gd x ρ A f r) :
    Gd x ρ A f (cancelXW r P' Q' G) ∧ ev x ρ A (cancelXW r P' Q' G) = ev x ρ A r := by
  unfold cancelXW
  split_ifs with h2
  · obtain ⟨hP, hQ⟩ := h2
    obtain ⟨hM, hq⟩ := hr
    have eP := pev_rl0 (gA x ρ A) (pmul P' G ++ pneg r.1)
    rw [hP, pev_nil, pev_append, pev_pneg, pev_pmul] at eP
    have eQ := pev_rl0 (gA x ρ A) (pmul Q' G ++ pneg r.2.2)
    rw [hQ, pev_nil, pev_append, pev_pneg, pev_pmul] at eQ
    have eQ' : pev (gA x ρ A) r.2.2 = pev (gA x ρ A) Q' * pev (gA x ρ A) G := by
      linear_combination eQ
    have eP' : pev (gA x ρ A) r.1 = pev (gA x ρ A) P' * pev (gA x ρ A) G := by
      linear_combination eP
    rw [eQ'] at hq
    have hG := right_ne_zero_of_mul hq
    have hQ' := left_ne_zero_of_mul hq
    refine ⟨⟨hM, hQ'⟩, ?_⟩
    simp only [ev]
    rw [eQ', eP', mul_inv, mul_inv, mul_inv]
    field_simp
  · exact ⟨hr, rfl⟩

lemma cancelX_ok {r : EX.NF} (hr : Gd x ρ A f r) :
    Gd x ρ A f (cancelX r) ∧ ev x ρ A (cancelX r) = ev x ρ A r := by
  unfold cancelX
  split
  · exact cancelXW_ok x ρ A f _ _ _ hr
  · exact ⟨hr, rfl⟩

variable (hf : ∀ i, f i = true → gA x ρ A i ≠ 0)
  (hcl : ∀ P, pev (gA x ρ A) (cl P) = pev (gA x ρ A) P)
include hf hcl

lemma cancelMW_ok {r : EX.NF} (g : List ℕ) (P' : Pol) (M' : List ℕ) (hr : Gd x ρ A f r) :
    Gd x ρ A f (cancelMW f r g P' M') ∧ ev x ρ A (cancelMW f r g P' M') = ev x ρ A r := by
  unfold cancelMW
  split_ifs with h1
  · obtain ⟨hP, hMg, hg, hM'⟩ := h1
    have hq := hr.2
    refine ⟨⟨hM', hq⟩, ?_⟩
    have mg := mev_ne_zero _ f (gA x ρ A) hf hg
    have mM' := mev_ne_zero _ f (gA x ρ A) hf hM'
    simp only [ev]
    rw [← hP, ← hMg, pev_pmul, pev_single, mev_mmul]
    simp only [Rat.cast_one, one_mul]
    field_simp
  · exact ⟨hr, rfl⟩

lemma cancelM_ok {r : EX.NF} (hr : Gd x ρ A f r) :
    Gd x ρ A f (cancelM f r) ∧ ev x ρ A (cancelM f r) = ev x ρ A r := by
  unfold cancelM
  split_ifs with h0
  · exact ⟨hr, rfl⟩
  · exact cancelMW_ok x ρ A f cl hf hcl _ _ _ hr

lemma ratStep_ok (r : EX.NF) (i n : ℕ) (p : Pol)
    (ht : gA x ρ A i ^ n = pev (gA x ρ A) p) (hr : Gd x ρ A f r) :
    Gd x ρ A f (ratStep cl f r (i, n, p)) ∧
      ev x ρ A (ratStep cl f r (i, n, p)) = ev x ρ A r := by
  have hMs : mev (gA x ρ A) r.2.1 =
      mev (gA x ρ A) (r.2.1.set i 0) * gA x ρ A i ^ (r.2.1.getD i 0) := by
    have := RX.mev_set 1 r.2.1 i (gA x ρ A)
    simpa only [Nat.mod_one, Nat.div_one, one_mul] using this
  dsimp only [ratStep]
  split_ifs with h0
  · exact ⟨hr, rfl⟩
  · simp only [not_or, Bool.not_eq_false] at h0
    obtain ⟨hk, hn, hfi, hM0⟩ := h0
    obtain ⟨hM, hq⟩ := hr
    have hy : gA x ρ A i ≠ 0 := hf _ hfi
    generalize r.2.1.getD i 0 = k at hk hMs ⊢
    obtain ⟨m, hm⟩ : ∃ m, (k + n - 1) / n = m := ⟨_, rfl⟩
    have hnm : k ≤ n * m := by
      have h1 := Nat.div_add_mod (k + n - 1) n
      have h2 := Nat.mod_lt (k + n - 1) (Nat.pos_of_ne_zero hn)
      rw [hm] at h1
      generalize n * m = X at h1 ⊢
      generalize (k + n - 1) % n = Y at h1 h2
      omega
    rw [hm]
    have hpm : pev (gA x ρ A) (RX.ppow p m) = gA x ρ A i ^ (n * m) := by
      rw [RX.pev_ppow, ← ht, pow_mul]
    obtain ⟨d, hd⟩ : ∃ d, n * m = k + d := ⟨n * m - k, by omega⟩
    have hm0 := mev_ne_zero _ f (gA x ρ A) hf hM0
    refine ⟨⟨hM0, ?_⟩, ?_⟩
    · rw [pev_mulQ4 x ρ A cl hcl, hpm]
      exact mul_ne_zero hq (pow_ne_zero _ hy)
    · simp only [ev]
      rw [hcl, pev_pmul, pev_single, mev_mpow, mev_amono, pev_mulQ4 x ρ A cl hcl, hpm, hMs, hd,
        Nat.add_sub_cancel_left, pow_add]
      simp only [Rat.cast_one, one_mul]
      field_simp

lemma smG_ok (rads : List (ℕ × ℕ × Pol))
    (hrads : ∀ t ∈ rads, gA x ρ A t.1 ^ t.2.1 = pev (gA x ρ A) t.2.2) {r : EX.NF}
    (hr : Gd x ρ A f r) :
    Gd x ρ A f (smG cl f rads r) ∧ ev x ρ A (smG cl f rads r) = ev x ρ A r := by
  have hfold : ∀ (l : List (ℕ × ℕ × Pol)), (∀ t ∈ l, gA x ρ A t.1 ^ t.2.1 = pev (gA x ρ A) t.2.2) →
      ∀ r, Gd x ρ A f r → Gd x ρ A f (l.foldl (ratStep cl f) r) ∧
        ev x ρ A (l.foldl (ratStep cl f) r) = ev x ρ A r := by
    intro l
    induction l with
    | nil => intro _ r hr; exact ⟨hr, rfl⟩
    | cons t l ih =>
      intro hl r hr
      rw [List.foldl_cons]
      obtain ⟨g1, v1⟩ := ratStep_ok x ρ A f cl hf hcl r t.1 t.2.1 t.2.2 (hl t List.mem_cons_self) hr
      obtain ⟨g2, v2⟩ := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) _ g1
      exact ⟨g2, v2.trans v1⟩
  obtain ⟨g1, v1⟩ := hfold rads hrads r hr
  obtain ⟨g2, v2⟩ := cancelM_ok x ρ A f cl hf hcl g1
  obtain ⟨g3, v3⟩ := cancelX_ok x ρ A f g2
  exact ⟨g3, v3.trans (v2.trans v1)⟩

lemma add4_ok {r s : EX.NF} (hr : Gd x ρ A f r) (hs : Gd x ρ A f s) :
    Gd x ρ A f (add4 cl r s) ∧ ev x ρ A (add4 cl r s) = ev x ρ A r + ev x ρ A s := by
  obtain ⟨n₁, q₁⟩ := hr
  obtain ⟨n₂, q₂⟩ := hs
  have m₁ := mev_ne_zero _ f (gA x ρ A) hf n₁
  have m₂ := mev_ne_zero _ f (gA x ρ A) hf n₂
  unfold add4
  split_ifs with hq
  · refine ⟨⟨nzM_mmul _ _ f n₁ n₂, q₁⟩, ?_⟩
    simp only [ev]
    rw [← hq]
    simp only [hcl, pev_append, pev_pmul, pev_single, mev_mmul, Rat.cast_one, one_mul]
    field_simp
  · refine ⟨⟨nzM_mmul _ _ f n₁ n₂, by rw [hcl, pev_pmul]; exact mul_ne_zero q₁ q₂⟩, ?_⟩
    simp only [ev, hcl, pev_append, pev_pmul, pev_single, mev_mmul, Rat.cast_one, one_mul]
    field_simp

lemma mul4_ok {r s : EX.NF} (hr : Gd x ρ A f r) (hs : Gd x ρ A f s) :
    Gd x ρ A f (mul4 cl r s) ∧ ev x ρ A (mul4 cl r s) = ev x ρ A r * ev x ρ A s := by
  obtain ⟨n₁, q₁⟩ := hr
  obtain ⟨n₂, q₂⟩ := hs
  refine ⟨⟨nzM_mmul _ _ f n₁ n₂, by rw [mul4, pev_mulQ4 x ρ A cl hcl]; exact mul_ne_zero q₁ q₂⟩,
    ?_⟩
  simp only [ev, mul4, hcl, pev_pmul, mev_mmul, pev_mulQ4 x ρ A cl hcl, mul_inv]
  ring

lemma inv4_ok (hX : ∀ P, nzP P = true → pev (gA x ρ A) P ≠ 0) {r s : EX.NF}
    (h : inv4 f cl nzP r = some s) : Gd x ρ A f s ∧ ev x ρ A s = (ev x ρ A r)⁻¹ := by
  have hc := hcl r.1
  unfold inv4 at h
  split_ifs at h with h0 h1 h2
  · obtain rfl := Option.some.inj h
    rw [h0, pev_nil] at hc
    refine ⟨⟨by simp [nzM], by simp [EX.pev_pone]⟩, ?_⟩
    simp only [ev]
    rw [← hc]
    simp [pev_nil]
  · obtain rfl := Option.some.inj h
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp h1.1
    have h1' := h1.2
    rw [ht] at h1' hc ⊢
    simp only [List.headD_cons] at h1' ⊢
    rw [pev_single] at hc
    refine ⟨⟨h1', by simp [EX.pev_pone]⟩, ?_⟩
    simp only [ev]
    rw [← hc, pev_pmul, pev_single, EX.pev_pone]
    simp only [mul_inv, inv_inv, mul_one, Rat.cast_inv]
    ring
  · obtain rfl := Option.some.inj h
    refine ⟨⟨by simp [nzM], hX _ h2⟩, ?_⟩
    simp only [ev]
    rw [pev_pmul, pev_single, hc]
    simp only [mev, Rat.cast_one, one_mul, mul_inv, inv_inv]
    ring

lemma atom3_ok (u : UE) {r : EX.NF} (h : EX.atom3 A u = some r) :
    Gd x ρ A f r ∧ UE.val x ρ u = ev x ρ A r := by
  obtain ⟨k₁, k₂, k₃⟩ := EX.atom3_val x ρ A f u r h
  exact ⟨⟨k₁, k₂⟩, k₃⟩

lemma nf4_val (sm : EX.NF → EX.NF)
    (hsm : ∀ r, Gd x ρ A f r → Gd x ρ A f (sm r) ∧ ev x ρ A (sm r) = ev x ρ A r)
    (hX : ∀ P, nzP P = true → pev (gA x ρ A) P ≠ 0) :
    ∀ (e : UE) (r : EX.NF), nf4 A f cl nzP sm e = some r →
      Gd x ρ A f r ∧ UE.val x ρ e = ev x ρ A r
  | .x, r, h => atom3_ok x ρ A f cl hf hcl _ h
  | .root n a, r, h => atom3_ok x ρ A f cl hf hcl _ h
  | .exp a, r, h => atom3_ok x ρ A f cl hf hcl _ h
  | .log a, r, h => atom3_ok x ρ A f cl hf hcl _ h
  | .atan a, r, h => atom3_ok x ρ A f cl hf hcl _ h
  | .cst q, r, h => by
    obtain rfl := Option.some.inj h
    obtain ⟨g1, v1⟩ := cst4_ok x ρ A f q
    exact ⟨g1, by rw [v1]; rfl⟩
  | .add a b, r, h => by
    simp only [nf4, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨r₁, h₁, s, h₂, h⟩ := h
    split_ifs at h
    obtain rfl := Option.some.inj h
    obtain ⟨g1, v1⟩ := nf4_val sm hsm hX a r₁ h₁
    obtain ⟨g2, v2⟩ := nf4_val sm hsm hX b s h₂
    obtain ⟨g3, v3⟩ := add4_ok x ρ A f cl hf hcl g1 g2
    obtain ⟨g4, v4⟩ := hsm _ g3
    exact ⟨g4, by rw [v4, v3, UE.val, v1, v2]⟩
  | .mul a b, r, h => by
    simp only [nf4, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨r₁, h₁, s, h₂, h⟩ := h
    split_ifs at h
    obtain rfl := Option.some.inj h
    obtain ⟨g1, v1⟩ := nf4_val sm hsm hX a r₁ h₁
    obtain ⟨g2, v2⟩ := nf4_val sm hsm hX b s h₂
    obtain ⟨g3, v3⟩ := mul4_ok x ρ A f cl hf hcl g1 g2
    obtain ⟨g4, v4⟩ := hsm _ g3
    exact ⟨g4, by rw [v4, v3, UE.val, v1, v2]⟩
  | .neg a, r, h => by
    obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, v1⟩ := nf4_val sm hsm hX a r₁ h₁
    obtain ⟨g2, v2⟩ := neg4_ok x ρ A f g1
    exact ⟨g2, by rw [v2, UE.val, v1]⟩
  | .inv a, r, h => by
    obtain ⟨r₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨_, v1⟩ := nf4_val sm hsm hX a r₁ h₁
    obtain ⟨g2, v2⟩ := inv4_ok x ρ A f cl nzP hf hcl hX hi
    obtain ⟨g3, v3⟩ := hsm _ g2
    exact ⟨g3, by rw [v3, v2, UE.val, v1]⟩

omit hf hcl in
lemma propG_val (g : ℕ → E) (hcl : ∀ P, pev g (cl P) = pev g P) (r s : EX.NF)
    (h : propG cl r s = true)
    (hr : mev g r.2.1 ≠ 0) (hrq : pev g r.2.2 ≠ 0)
    (hs : mev g s.2.1 ≠ 0) (hsq : pev g s.2.2 ≠ 0) : ∃ q : ℚ,
      pev g r.1 * (mev g r.2.1 * pev g r.2.2)⁻¹ =
        q * (pev g s.1 * (mev g s.2.1 * pev g s.2.2)⁻¹) := by
  unfold propG at h
  simp only [decide_eq_true_eq] at h
  set q := ratio rl0 (cl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
    (cl (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
  refine ⟨q, ?_⟩
  have h0 := hcl
    (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++ pneg (pscale q (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
  rw [h, pev_nil, pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_pmul, pev_pmul,
    pev_single, pev_single] at h0
  push_cast at h0
  field_simp
  linear_combination -h0

end Sem

/-! ### The reduction by the radicals -/

/-- **The reduction**: the relations `rl` of the roots of monomials, then `yᵢⁿ = p` for the
radicals `(i, n, p)` of the list, in turn. -/
def redR (rl : Rel) (rads : List (ℕ × ℕ × Pol)) (P : Pol) : Pol :=
  rads.foldl (fun Q t ↦ RX.radC rl t.1 t.2.1 t.2.2 [] Q) (clean rl P)

lemma pev_foldR {E : Type*} [Field E] [CharZero E] (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl) :
    ∀ (rads : List (ℕ × ℕ × Pol)), (∀ t ∈ rads, g t.1 ^ t.2.1 = pev g t.2.2) →
      ∀ P, pev g (rads.foldl (fun Q t ↦ RX.radC rl t.1 t.2.1 t.2.2 [] Q) P) = pev g P
  | [], _, P => rfl
  | t :: rads, hr, P => by
    rw [List.foldl_cons, pev_foldR g rl hrl rads (fun s hs ↦ hr s (List.mem_cons_of_mem _ hs))]
    obtain ⟨K, hK⟩ := RX.pev_radC g rl hrl t.1 t.2.1 t.2.2 [] (by
      simp only [mev, mul_one]; exact hr t List.mem_cons_self) P
    rw [hK]
    simp only [mev, one_pow, mul_one]

lemma pev_redR {E : Type*} [Field E] [CharZero E] (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl)
    (rads : List (ℕ × ℕ × Pol)) (hr : ∀ t ∈ rads, g t.1 ^ t.2.1 = pev g t.2.2) (P : Pol) :
    pev g (redR rl rads P) = pev g P := by
  rw [redR, pev_foldR g rl hrl rads hr, pev_clean g rl hrl]

/-- **The radicals of `e` with a polynomial radicand**: `(i, n, p)` for the atom `i = root(n, a)`
and the normal form `p/1` of `a`, the largest index first. -/
def radsOf (e : UE) : List (ℕ × ℕ × Pol) :=
  (List.range (e.nodes.length + 1)).reverse.filterMap fun i ↦
    match (UE.x :: e.nodes).getD i (.cst 0) with
    | .root n a =>
      if 0 < n then
        match nf0 e a with
        | some (P, M, Q) => if M = [] ∧ Q = EX.pone then some (i, n, P) else none
        | none => none
      else none
    | _ => none

/-- `radsOf` with the atoms of `e` computed once (compiled code, `radsOf_eq_radsOfF`). -/
def radsOfF (e : UE) : List (ℕ × ℕ × Pol) :=
  let ns := UE.x :: e.nodes
  (List.range ns.length).reverse.filterMap fun i ↦
    match ns.getD i (.cst 0) with
    | .root n a =>
      if 0 < n then
        match nf0 e a with
        | some (P, M, Q) => if M = [] ∧ Q = EX.pone then some (i, n, P) else none
        | none => none
      else none
    | _ => none

@[csimp] theorem radsOf_eq_radsOfF : @radsOf = @radsOfF := rfl

/-- The reduction of `e`. -/
def clE (e : UE) : Pol → Pol :=
  redR (relA (UE.x :: e.nodes) (nzA (UE.x :: e.nodes))) (radsOf e)

/-- The simplification of `e`. -/
def smE (e : UE) (f : ℕ → Bool) : EX.NF → EX.NF := smG (clE e) f (radsOf e)

/-! (compiled code, speed only) `clE e` and `smE e f` are passed as functions to the normal forms
(`nf4`, `dnf`), which apply them at every product. `clEM`, `smEM` (the same functions,
`clE_eq_clEM`, `smE_eq_smEM`) are unfolded where they are passed (`macro_inline`), so the
radicals of `e` and the table of the relations of its atoms (`LD.relAT`) are computed once per
normal form, not once per product. -/

@[macro_inline] def clEM (e : UE) : Pol → Pol :=
  redR (relAT (UE.x :: e.nodes) (nzA (UE.x :: e.nodes))) (radsOfF e)

@[macro_inline] def smEM (e : UE) (f : ℕ → Bool) : EX.NF → EX.NF := smG (clEM e) f (radsOfF e)

@[csimp] theorem clE_eq_clEM : @clE = @clEM := by
  funext e
  rw [clEM, ← relA_eq_relAT]
  rfl

@[csimp] theorem smE_eq_smEM : @smE = @smEM := by
  funext e f
  rw [smEM, ← clE_eq_clEM]
  rfl

section SemE

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)

lemma radsOf_ok (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ t ∈ radsOf e, gA x ρ (UE.x :: e.nodes) t.1 ^ t.2.1 = pev (gA x ρ (UE.x :: e.nodes)) t.2.2 := by
  intro t ht
  unfold radsOf at ht
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp ht
  split at hi
  · next n a hget =>
    split_ifs at hi with hn
    split at hi
    · next P M Q hnf =>
      split_ifs at hi with hMQ
      obtain rfl := Option.some.inj hi
      obtain ⟨rfl, rfl⟩ := hMQ
      have hmem : UE.root n a ∈ e.nodes := by
        rcases ex_memA e i with h0 | h0
        · rw [hget] at h0
          cases h0
        · rw [hget] at h0
          rcases List.mem_cons.mp h0 with h1 | h1
          · cases h1
          · exact h1
      obtain ⟨-, -, hva⟩ := EX.nf3_val x ρ _ _ _ _ (ex_hf x ρ hR hx) (ex_hrl x ρ hR hx)
        (exNZ_ne x ρ hR hx) a _ hnf
      simp only [mev, EX.pev_pone, mul_one, inv_one] at hva
      have hgi : gA x ρ (UE.x :: e.nodes) i = ρ (.root n a) := by
        simp only [gA, hget, UE.val]
      show gA x ρ (UE.x :: e.nodes) i ^ n = pev (gA x ρ (UE.x :: e.nodes)) P
      rw [hgi, hR.1 n a hmem, hva]
    · cases hi
  · cases hi

lemma pev_clE (hR : Realizes x ρ e) (hx : x′ = 1) (P : Pol) :
    pev (gA x ρ (UE.x :: e.nodes)) (clE e P) = pev (gA x ρ (UE.x :: e.nodes)) P :=
  pev_redR _ _ (ex_hrl x ρ hR hx) _ (radsOf_ok x ρ e hR hx) P

lemma smE_ok (hR : Realizes x ρ e) (hx : x′ = 1) (f : ℕ → Bool)
    (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0) (r : EX.NF)
    (hr : Gd x ρ (UE.x :: e.nodes) f r) :
    Gd x ρ (UE.x :: e.nodes) f (smE e f r) ∧
      ev x ρ (UE.x :: e.nodes) (smE e f r) = ev x ρ (UE.x :: e.nodes) r :=
  smG_ok x ρ _ f (clE e) hf (pev_clE x ρ e hR hx) (radsOf e) (radsOf_ok x ρ e hR hx) hr

end SemE

/-! ### Polynomials and atoms known nonzero -/

/-- The greatest common monomial divisor. -/
def mgcd : List (List ℕ) → List ℕ
  | [] => []
  | [m] => m
  | m :: ms => List.zipWith min m (mgcd ms)

/-- `P = g · P₀` with `g` a monomial in nonzero atoms and `P₀` a polynomial in `x` alone,
nonzero at a rational point. -/
def contentNZ (f : ℕ → Bool) (P : Pol) : Bool :=
  let g := mgcd (P.map (·.1))
  let P₀ : Pol := P.map fun t ↦ (EXS.trim0 (EXS.mdiv t.1 g), t.2)
  decide (pmul [(g, 1)] P₀ = P) && nzM f g && EX.pxNZ P₀

/-- `P = A y + B` with `y` the atom `iy` absent from `A` and `B`. -/
def splitY (iy : ℕ) : Pol → Option (Pol × Pol)
  | [] => some ([], [])
  | t :: P => (splitY iy P).bind fun AB ↦
      if t.1.getD iy 0 = 0 then some (AB.1, t :: AB.2)
      else if t.1.getD iy 0 = 1 then some ((t.1.set iy 0, t.2) :: AB.1, AB.2)
      else none

lemma splitY_val {E : Type*} [Field E] [CharZero E] (g : ℕ → E) (iy : ℕ) :
    ∀ (P A B : Pol), splitY iy P = some (A, B) → pev g P = pev g A * g iy + pev g B
  | [], A, B, h => by
    simp only [splitY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [pev]
  | t :: P, A, B, h => by
    simp only [splitY] at h
    obtain ⟨⟨A₀, B₀⟩, hAB, h⟩ := Option.bind_eq_some_iff.mp h
    have ih := splitY_val g iy P A₀ B₀ hAB
    have hm := RX.mev_set 1 t.1 iy g
    simp only [Nat.mod_one, Nat.div_one, one_mul] at hm
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · rw [pev_cons, ih, pev_cons]
      ring
    · rw [pev_cons, ih, pev_cons, hm, h2]
      simp only [pow_one]
      ring

/-- `P = A y + B` for a square root `y` (`y² = p`, a radical of `e`) absent from `A` and `B`, with
`B² − A² p` (reduced) a polynomial in `x`, or such a polynomial times a monomial, nonzero (if
`P = 0` then `B² = A² y² = A² p`). -/
def nzRoot (e : UE) (f : ℕ → Bool) (P : Pol) : Bool :=
  decide (P.length ≤ 24) && (radsOf e).any fun t ↦
    decide (t.2.1 = 2) && P.any (fun u ↦ decide (u.1.getD t.1 0 ≠ 0)) &&
      match splitY t.1 P with
      | some (Ap, Bp) =>
        let W := clE e (pmul Bp Bp ++ pneg (pmul (pmul Ap Ap) t.2.2))
        EX.pxNZ W || contentNZ f W
      | none => false

/-- A nonzero multiple of a monomial in nonzero atoms, such a monomial times a polynomial in
`x`, `exNZ`, `nzLin`. -/
def nzB (e : UE) (f : ℕ → Bool) (P : Pol) : Bool :=
  (match P with
    | [(m, c)] => decide (c ≠ 0) && nzM f m
    | _ => false) || contentNZ f P || exNZ e P || nzLin e P || nzRoot e f P

/-- The subterms `B·B + c` (`c ≠ 0`) of `e` outside the nodes: arctangent terms
`B′/(B² + c)`. -/
def atCands : UE → List (UE × ℚ)
  | .add a b =>
    (match a, b with
      | .mul B B', .cst c => if B = B' ∧ c ≠ 0 then [(B, c)] else []
      | .cst c, .mul B B' => if B = B' ∧ c ≠ 0 then [(B, c)] else []
      | _, _ => []) ++ atCands a ++ atCands b
  | .mul a b => atCands a ++ atCands b
  | .neg a => atCands a
  | .inv a => atCands a
  | _ => []

/-- The content split: `P = g P₀` with `g` a monomial in nonzero atoms (checked), else `P`. -/
def splitC (f : ℕ → Bool) (P : Pol) : Pol :=
  let g := mgcdL (P.map (·.1))
  let P₀ : Pol := P.map fun t ↦ (EXS.trim0 (EXS.mdiv t.1 g), t.2)
  if pmul [(g, 1)] P₀ = P ∧ nzM f g = true then P₀ else P

/-- The proposals of the elimination: `RN.elimKL`, and `(B, −2B′)` for the subterms `B·B + c`
of `e` (`B (B² + c)′ − 2B′ (B² + c) = −2c B′`). -/
def kls (e : UE) (P : Pol) : List (UE × UE) :=
  if 40 < P.length then [] else
  (atCands e).filterMap (fun Bc ↦
    (dUE Bc.1).map fun dB ↦ (Bc.1, UE.mul (.cst (-2)) dB)) ++ RN.elimKL e P

/-- **The nonzero test** with `k` levels of elimination: `nzB` on the reduced polynomial, or an
eliminant `K P₀′ + L P₀` of its part without a monomial factor (`K`, `L` proposed by `kls`) known
nonzero. -/
def nzT (e : UE) (f : ℕ → Bool) : ℕ → Pol → Bool
  | 0, P => nzB e f (clE e P)
  | k + 1, P =>
    nzB e f (clE e P) ||
      (match dUE (RN.polUE (UE.x :: e.nodes) (splitC f (clE e P))) with
        | none => false
        | some d => (kls e (splitC f (clE e P))).any fun KL ↦
            match nf4 (UE.x :: e.nodes) f (clE e) (nzT e f k) (smE e f)
                (.add (.mul KL.1 d)
                  (.mul KL.2 (RN.polUE (UE.x :: e.nodes) (splitC f (clE e P))))) with
            | some r => nzT e f k r.1
            | none => false)

/-- The logarithm of a rational constant other than `1` (transcendental: `Realizes`). -/
def logCst : UE → Bool
  | .log (.cst c) => decide (c ≠ 1)
  | _ => false

/-- **An atom known nonzero** from the atoms `f`: a root whose radicand has a numerator known
nonzero; a logarithm or an arctangent whose derivative has a numerator known nonzero. -/
def atomNZ (e : UE) (f : ℕ → Bool) (u : UE) : Bool :=
  logCst u ||
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: e.nodes) f (clE e) (nzT e f 1) (smE e f) a with
      | some r => nzT e f 1 r.1
      | none => false
  | .log _ | .atan _ =>
      match dUE u with
      | some d =>
        match nf4 (UE.x :: e.nodes) f (clE e) (nzT e f 1) (smE e f) d with
        | some r => nzT e f 1 r.1
        | none => false
      | none => false
  | _ => false

/-- One round of the atoms known nonzero. -/
def fRound (e : UE) (fl : List Bool) : List Bool :=
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || nzA (UE.x :: e.nodes) i ||
      atomNZ e (fun j ↦ fl.getD j false) ((UE.x :: e.nodes).getD i (.cst 0))

/-- `k` rounds. -/
def fList (e : UE) : ℕ → List Bool
  | 0 => []
  | k + 1 => fRound e (fList e k)

section SemNZ

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma nzB_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (P : Pol) (h : nzB e f P = true) : pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := by
  unfold nzB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · split at h
    · next m c =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [pev_single]
      exact mul_ne_zero (by exact_mod_cast h.1) (mev_ne_zero _ _ _ hf h.2)
    · cases h
  · unfold contentNZ at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hP, hg⟩, h0⟩ := h
    rw [← hP, pev_pmul, pev_single]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (mev_ne_zero _ _ _ hf hg)) ?_
    exact EX.pxNZ_ne x hx _ (by simp [gA, UE.val]) _ h0
  · exact exNZ_ne x ρ hR hx P h
  · exact nzLin_ne x ρ e hR hx P h
  · unfold nzRoot at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, -⟩, h⟩ := h
    split at h
    · next Ap Bp hs =>
      have hP := splitY_val (gA x ρ (UE.x :: e.nodes)) t.1 P Ap Bp hs
      have hy := radsOf_ok x ρ e hR hx t ht
      rw [hn] at hy
      have hW : pev (gA x ρ (UE.x :: e.nodes)) (clE e (pmul Bp Bp ++ pneg (pmul (pmul Ap Ap) t.2.2)))
          ≠ 0 := by
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact EX.pxNZ_ne x hx (gA x ρ (UE.x :: e.nodes)) (by simp [gA, UE.val]) _ h
        · unfold contentNZ at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hQ, hg⟩, h0⟩ := h
          rw [← hQ, pev_pmul, pev_single]
          refine mul_ne_zero (mul_ne_zero (by norm_num) (mev_ne_zero _ _ _ hf hg)) ?_
          exact EX.pxNZ_ne x hx _ (by simp [gA, UE.val]) _ h0
      rw [pev_clE x ρ e hR hx, pev_append, pev_pneg, pev_pmul, pev_pmul, pev_pmul] at hW
      intro h0
      apply hW
      rw [hP] at h0
      have hB : pev (gA x ρ (UE.x :: e.nodes)) Bp =
          -(pev (gA x ρ (UE.x :: e.nodes)) Ap * gA x ρ (UE.x :: e.nodes) t.1) := by
        linear_combination h0
      rw [hB, ← hy]
      ring
    · cases h

lemma nzT_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0) :
    ∀ (k : ℕ) (P : Pol), nzT e f k P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0
  | 0, P, h => by
    rw [← pev_clE x ρ e hR hx P]
    exact nzB_ne x ρ e hR hx f hf _ h
  | k + 1, P, h => by
    simp only [nzT, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [← pev_clE x ρ e hR hx P]
      exact nzB_ne x ρ e hR hx f hf _ h
    · split at h
      · cases h
      · next d hd =>
        obtain ⟨KL, -, hKL⟩ := List.any_eq_true.mp h
        split at hKL
        · next r hr =>
          intro h0
          have h0' : pev (gA x ρ (UE.x :: e.nodes)) (splitC f (clE e P)) = 0 := by
            have h1 : pev (gA x ρ (UE.x :: e.nodes)) (clE e P) = 0 := by
              rw [pev_clE x ρ e hR hx P]
              exact h0
            simp only [splitC]
            split_ifs with hs
            · obtain ⟨hP, hg⟩ := hs
              rw [← hP, pev_pmul, pev_single] at h1
              have mg := mev_ne_zero _ _ _ hf hg
              simp only [Rat.cast_one, one_mul] at h1
              exact (mul_eq_zero.mp h1).resolve_left mg
            · exact h1
          obtain ⟨⟨hn, hq⟩, hv⟩ := nf4_val x ρ _ f (clE e) (nzT e f k) hf (pev_clE x ρ e hR hx)
            (smE e f) (smE_ok x ρ e hR hx f hf) (nzT_ne f hf k) _ r hr
          simp only [ev] at hv
          have hdv := dUE_val x ρ hR hx _ d (RN.nodes_polUE_e e _) hd
          rw [RN.val_polUE, h0', map_zero] at hdv
          simp only [UE.val, hdv, RN.val_polUE, h0', mul_zero, add_zero] at hv
          have hm := mev_ne_zero _ _ _ hf hn
          rcases mul_eq_zero.mp hv.symm with h1 | h1
          · exact nzT_ne f hf k r.1 hKL h1
          · exact inv_ne_zero (mul_ne_zero hm hq) h1
        · cases hKL

lemma logCst_ne (u : UE) (hu : u ∈ e.nodes) (h : logCst u = true) : UE.val x ρ u ≠ 0 := by
  match u, hu, h with
  | .log (.cst c), hu, h =>
    simp only [logCst, decide_eq_true_eq] at h
    have := hR.2.2.2.2 c hu h Polynomial.X Polynomial.X_ne_zero
    simpa [UE.val] using this

lemma atomNZ_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (u : UE) (hu : u ∈ e.nodes) (h : atomNZ e f u = true) : UE.val x ρ u ≠ 0 := by
  unfold atomNZ at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact logCst_ne x ρ e hR hx u hu h
  have hX := nzT_ne x ρ e hR hx f hf 1
  have hX1 := nzT_ne x ρ e hR hx f hf 1
  have hcl := pev_clE x ρ e hR hx
  cases u with
  | root n a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, h⟩ := h
    split at h
    · next r hr =>
      obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
        hX1 a r hr
      simp only [ev] at hv
      have ha : UE.val x ρ a ≠ 0 := by
        rw [hv]
        exact mul_ne_zero (hX _ h) (inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq))
      intro h0
      have h1 := hR.1 n a hu
      simp only [UE.val] at h0
      rw [h0, zero_pow hn.ne'] at h1
      exact ha h1.symm
    · cases h
  | log a =>
    simp only at h
    split at h
    · next d hd =>
      split at h
      · next r hr =>
        obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
          hX1 d r hr
        simp only [ev] at hv
        have hdv := dUE_val x ρ hR hx (.log a) d (nodes_sub e _ hu) hd
        intro h0
        rw [h0, map_zero, hv] at hdv
        rcases mul_eq_zero.mp hdv with h1 | h1
        · exact hX _ h h1
        · exact inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq) h1
      · cases h
    · cases h
  | atan a =>
    simp only at h
    split at h
    · next d hd =>
      split at h
      · next r hr =>
        obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
          hX1 d r hr
        simp only [ev] at hv
        have hdv := dUE_val x ρ hR hx (.atan a) d (nodes_sub e _ hu) hd
        intro h0
        rw [h0, map_zero, hv] at hdv
        rcases mul_eq_zero.mp hdv with h1 | h1
        · exact hX _ h h1
        · exact inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq) h1
      · cases h
    · cases h
  | x => simp at h
  | cst _ => simp at h
  | add _ _ => simp at h
  | mul _ _ => simp at h
  | neg _ => simp at h
  | inv _ => simp at h
  | exp _ => simp at h

lemma fList_ok : ∀ (k i : ℕ), (fList e k).getD i false = true →
    gA x ρ (UE.x :: e.nodes) i ≠ 0
  | 0, i, h => by simp [fList] at h
  | k + 1, i, h => by
    have hf : ∀ j, (fList e k).getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0 :=
      fList_ok k
    simp only [fList, fRound] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
    by_cases hi : i < e.nodes.length + 1
    · rw [List.getElem?_range hi] at h
      simp only [Option.map_some, Option.getD_some, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact hf i h
      · exact ex_hf x ρ hR hx i h
      · show UE.val x ρ ((UE.x :: e.nodes).getD i (.cst 0)) ≠ 0
        rcases ex_memA e i with h0 | h0
        · rw [h0] at h
          simp [atomNZ, logCst] at h
        · rcases List.mem_cons.mp h0 with h1 | h1
          · rw [h1] at h
            simp [atomNZ, logCst] at h
          · exact atomNZ_ne x ρ e hR hx _ hf _ h1 h
    · rw [List.getElem?_eq_none (by simpa using hi)] at h
      simp at h

end SemNZ

/-! ### Arctangent terms -/

universe u in
/-- **`B′/(B² + c)` has an elementary integral** (`c ≠ 0` rational): over the algebraic
closure it is `(1/2r)(log(B − r) − log(B + r))′` with `r² = −c`
(`hasElementaryIntegral_of_liouville_algebraic`). -/
theorem hei_atanQ {E : Type u} [Field E] [Differential E] [CharZero E] (B : E) (c : ℚ)
    (hc : c ≠ 0) : HasElementaryIntegral (B′ * (B * B + c)⁻¹) := by
  classical
  by_cases h0 : B * B + (c : E) = 0
  · rw [h0, inv_zero, mul_zero]
    simpa using hasElementaryIntegral_of_deriv (0 : E)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(c : AlgebraicClosure E)) (by norm_num : 0 < 2)
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h1 : ((c : ℚ) : AlgebraicClosure E) = 0 := by linear_combination hr
    exact hc (by exact_mod_cast h1)
  have hr' : r′ = 0 := by
    have h1 : (r ^ 2)′ = 0 := by rw [hr, map_neg, Differential.deriv_ratCast_L, neg_zero]
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : AlgebraicClosure E) * r ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hr0)
    have h2 : ((2 : ℕ) : AlgebraicClosure E) * r ^ (2 - 1) * r′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  set b : AlgebraicClosure E := algebraMap E (AlgebraicClosure E) B with hb
  have hb' : b′ = algebraMap E (AlgebraicClosure E) B′ := by rw [hb, deriv_algebraMap]
  have hc' : ((c : ℚ) : AlgebraicClosure E) = -r ^ 2 := by linear_combination hr
  have hbc : b * b + -r ^ 2 ≠ 0 := by
    have : b * b + -r ^ 2 = algebraMap E (AlgebraicClosure E) (B * B + c) := by
      rw [map_add, map_mul, map_ratCast, ← hb, hc']
    rw [this]
    exact (_root_.map_ne_zero _).mpr h0
  have hm : b - r ≠ 0 := by
    intro h
    apply hbc
    rw [sub_eq_zero.mp h]
    ring
  have hp : b + r ≠ 0 := by
    intro h
    apply hbc
    rw [eq_neg_of_add_eq_zero_left h]
    ring
  have h2 : (2 : AlgebraicClosure E)′ = 0 := by
    rw [show (2 : AlgebraicClosure E) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have h2r : ((2 * r)⁻¹)′ = 0 := by
    rw [Derivation.leibniz_inv, Derivation.leibniz, hr', h2]
    simp
  refine hasElementaryIntegral_of_liouville_algebraic (Ω := AlgebraicClosure E) _ 0
    [((2 * r)⁻¹, b - r), (-(2 * r)⁻¹, b + r)] ?_ ?_
  · intro cw hcw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcw
    rcases hcw with rfl | rfl
    · exact ⟨h2r, hm⟩
    · exact ⟨by rw [map_neg, h2r, neg_zero], hp⟩
  · have hd1 : (b - r)′ = b′ := by rw [map_sub, hr', sub_zero]
    have hd2 : (b + r)′ = b′ := by rw [map_add, hr', add_zero]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_zero, zero_add,
      add_zero, logDeriv, hd1, hd2]
    rw [map_mul, map_inv₀, ← hb', map_add, map_mul, map_ratCast, ← hb, hc']
    have hD : b * b + -r ^ 2 = (b - r) * (b + r) := by ring
    rw [hD]
    field_simp
    ring

/-- **Arctangent terms**: sums of rational multiples of `B′/(B·B + c)` (`c ≠ 0`, `B′ = dUE B`). -/
def atSum : UE → Bool
  | .add a b => atSum a && atSum b
  | .cst q => decide (q = 0)
  | .mul a t =>
    (match a with
      | .cst _ => atSum t
      | _ => false) ||
    (match t with
      | .inv (.add (.mul B B') (.cst c)) =>
        decide (B = B') && decide (c ≠ 0) && decide (dUE B = some a)
      | _ => false)
  | _ => false

lemma atSum_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ T : UE, (∀ n ∈ T.nodes, n ∈ e.nodes) → atSum T = true →
      HasElementaryIntegral (UE.val x ρ T)
  | .add a b, hn, h => by
    simp only [atSum, Bool.and_eq_true] at h
    simp only [UE.val]
    exact (atSum_hei x ρ e hR hx a (fun n hn' ↦ hn n (List.mem_append_left _ hn')) h.1).add
      (atSum_hei x ρ e hR hx b (fun n hn' ↦ hn n (List.mem_append_right _ hn')) h.2)
  | .cst q, _, h => by
    simp only [atSum, decide_eq_true_eq] at h
    subst h
    simpa [UE.val] using hasElementaryIntegral_of_deriv (0 : E)
  | .mul a t, hn, h => by
    simp only [atSum, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · next q =>
        simp only [UE.val]
        exact (atSum_hei x ρ e hR hx t (fun n hn' ↦ hn n (List.mem_append_right _ hn')) h).const_mul
          _ (Differential.deriv_ratCast_L q)
      · cases h
    · split at h
      · next B B' c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hc⟩, hd⟩ := h
        have hBn : ∀ n ∈ B.nodes, n ∈ e.nodes := fun n hn' ↦ hn n (by simp [UE.nodes, hn'])
        have hdv := dUE_val x ρ hR hx B a hBn hd
        simp only [UE.val, hdv]
        exact hei_atanQ (UE.val x ρ B) c hc
      · cases h
  | .x, _, h => by simp [atSum] at h
  | .neg _, _, h => by simp [atSum] at h
  | .inv _, _, h => by simp [atSum] at h
  | .root _ _, _, h => by simp [atSum] at h
  | .exp _, _, h => by simp [atSum] at h
  | .log _, _, h => by simp [atSum] at h
  | .atan _, _, h => by simp [atSum] at h

/-! ### Derivatives in normal form -/

/-- **The normal forms of an expression and of its derivative**, each subterm read once (the
symbolic derivative `dUE` repeats subterms). -/
def dnf (A : List UE) (f : ℕ → Bool) (cl : Pol → Pol) (nzP : Pol → Bool)
    (sm : EX.NF → EX.NF) : UE → Option (EX.NF × EX.NF)
  | .x => (EX.atom3 A .x).map fun r ↦ (r, cst4 1)
  | .cst q => some (cst4 q, cst4 0)
  | .add a b => do
    let r ← dnf A f cl nzP sm a
    let s ← dnf A f cl nzP sm b
    if bigN 200000 r.1 s.1 || bigN 200000 r.2 s.2 then none
    else pure (sm (add4 cl r.1 s.1), sm (add4 cl r.2 s.2))
  | .mul a b => do
    let r ← dnf A f cl nzP sm a
    let s ← dnf A f cl nzP sm b
    if bigN 200000 r.1 s.1 || bigN 200000 r.2 s.1 || bigN 200000 r.1 s.2 then none
    else pure (sm (mul4 cl r.1 s.1), sm (add4 cl (mul4 cl r.2 s.1) (mul4 cl r.1 s.2)))
  | .neg a => (dnf A f cl nzP sm a).map fun r ↦ (neg4 r.1, neg4 r.2)
  | .inv a => do
    let r ← dnf A f cl nzP sm a
    let i ← inv4 f cl nzP r.1
    pure (sm i, sm (neg4 (mul4 cl r.2 (mul4 cl (sm i) (sm i)))))
  | .root n a => do
    let r ← dnf A f cl nzP sm a
    let y ← EX.atom3 A (.root n a)
    let ia ← inv4 f cl nzP (mul4 cl (cst4 n) r.1)
    if n = 0 then none else pure (y, sm (mul4 cl (mul4 cl r.2 y) ia))
  | .exp a => do
    let r ← dnf A f cl nzP sm a
    let w ← EX.atom3 A (.exp a)
    pure (w, sm (mul4 cl r.2 w))
  | .log a => do
    let r ← dnf A f cl nzP sm a
    let w ← EX.atom3 A (.log a)
    let ia ← inv4 f cl nzP r.1
    pure (w, sm (mul4 cl r.2 ia))
  | .atan a => do
    let r ← dnf A f cl nzP sm a
    let w ← EX.atom3 A (.atan a)
    let id ← inv4 f cl nzP (add4 cl (cst4 1) (mul4 cl r.1 r.1))
    pure (w, sm (mul4 cl r.2 id))

/-- The derivative of a root. -/
lemma root_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (r a : E) (n : ℕ)
    (hn : n ≠ 0) (h : r ^ n = a) : r′ = a′ * r * ((n : E) * a)⁻¹ := by
  subst h
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

section SemDnf

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (A : List UE) (f : ℕ → Bool)
  (cl : Pol → Pol) (nzP : Pol → Bool)
  (hf : ∀ i, f i = true → gA x ρ A i ≠ 0)
  (hcl : ∀ P, pev (gA x ρ A) (cl P) = pev (gA x ρ A) P)
include hf hcl

lemma dnf_val [Differential E] (sm : EX.NF → EX.NF)
    (hsm : ∀ r, Gd x ρ A f r → Gd x ρ A f (sm r) ∧ ev x ρ A (sm r) = ev x ρ A r)
    (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hX : ∀ P, nzP P = true → pev (gA x ρ A) P ≠ 0) :
    ∀ (u : UE) (r : EX.NF × EX.NF), (∀ n ∈ u.nodes, n ∈ e.nodes) →
      dnf A f cl nzP sm u = some r →
      Gd x ρ A f r.1 ∧ Gd x ρ A f r.2 ∧ UE.val x ρ u = ev x ρ A r.1 ∧
        (UE.val x ρ u)′ = ev x ρ A r.2
  | .x, r, _, h => by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, v1⟩ := atom3_ok x ρ A f cl hf hcl _ ha
    obtain ⟨g2, v2⟩ := cst4_ok x ρ A f 1
    refine ⟨g1, g2, v1, ?_⟩
    show x′ = _
    rw [v2, hx]
    simp
  | .cst q, r, _, h => by
    obtain rfl := Option.some.inj h
    obtain ⟨g1, v1⟩ := cst4_ok x ρ A f q
    obtain ⟨g2, v2⟩ := cst4_ok x ρ A f 0
    refine ⟨g1, g2, by rw [v1]; rfl, ?_⟩
    rw [v2]
    simp [UE.val, Differential.deriv_ratCast_L]
  | .add a b, r, hn, h => by
    simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨ra, ha, rb, hb, h⟩ := h
    split_ifs at h
    obtain rfl := Option.some.inj h
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra
      (fun n h' ↦ hn n (List.mem_append_left _ h')) ha
    obtain ⟨g3, g4, v3, d3⟩ := dnf_val sm hsm e hR hx hX b rb
      (fun n h' ↦ hn n (List.mem_append_right _ h')) hb
    obtain ⟨k1, w1⟩ := add4_ok x ρ A f cl hf hcl g1 g3
    obtain ⟨k2, w2⟩ := add4_ok x ρ A f cl hf hcl g2 g4
    obtain ⟨s1, u1⟩ := hsm _ k1
    obtain ⟨s2, u2⟩ := hsm _ k2
    refine ⟨s1, s2, ?_, ?_⟩
    · rw [u1, w1, UE.val, v1, v3]
    · rw [u2, w2, UE.val, map_add, d1, d3]
  | .mul a b, r, hn, h => by
    simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨ra, ha, rb, hb, h⟩ := h
    split_ifs at h
    obtain rfl := Option.some.inj h
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra
      (fun n h' ↦ hn n (List.mem_append_left _ h')) ha
    obtain ⟨g3, g4, v3, d3⟩ := dnf_val sm hsm e hR hx hX b rb
      (fun n h' ↦ hn n (List.mem_append_right _ h')) hb
    obtain ⟨k1, w1⟩ := mul4_ok x ρ A f cl hf hcl g1 g3
    obtain ⟨k5, w5⟩ := mul4_ok x ρ A f cl hf hcl g2 g3
    obtain ⟨k6, w6⟩ := mul4_ok x ρ A f cl hf hcl g1 g4
    obtain ⟨k2, w2⟩ := add4_ok x ρ A f cl hf hcl k5 k6
    obtain ⟨s1, u1⟩ := hsm _ k1
    obtain ⟨s2, u2⟩ := hsm _ k2
    refine ⟨s1, s2, ?_, ?_⟩
    · rw [u1, w1, UE.val, v1, v3]
    · rw [u2, w2, w5, w6, UE.val, Derivation.leibniz, smul_eq_mul, smul_eq_mul, d1, d3, ← v1,
        ← v3]
      ring
  | .neg a, r, hn, h => by
    obtain ⟨ra, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra hn ha
    obtain ⟨k1, w1⟩ := neg4_ok x ρ A f g1
    obtain ⟨k2, w2⟩ := neg4_ok x ρ A f g2
    refine ⟨k1, k2, ?_, ?_⟩
    · rw [w1, UE.val, v1]
    · rw [w2, UE.val, map_neg, d1]
  | .inv a, r, hn, h => by
    simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ra, ha, i, hi, rfl⟩ := h
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra hn ha
    obtain ⟨k1, w1⟩ := inv4_ok x ρ A f cl nzP hf hcl hX hi
    obtain ⟨s1, u1⟩ := hsm _ k1
    obtain ⟨k3, w3⟩ := mul4_ok x ρ A f cl hf hcl s1 s1
    obtain ⟨k4, w4⟩ := mul4_ok x ρ A f cl hf hcl g2 k3
    obtain ⟨k2, w2⟩ := neg4_ok x ρ A f k4
    obtain ⟨s2, u2⟩ := hsm _ k2
    refine ⟨s1, s2, ?_, ?_⟩
    · rw [u1, w1, UE.val, v1]
    · rw [u2, w2, w4, w3, u1, w1, UE.val, Derivation.leibniz_inv, smul_eq_mul, d1, ← v1]
      ring
  | .root n a, r, hn, h => by
    simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨ra, ha, y, hy, ia, hia, h⟩ := h
    split_ifs at h with hn0
    obtain rfl := Option.some.inj h
    have hmem : UE.root n a ∈ e.nodes := hn _ (by simp [UE.nodes])
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra
      (fun m h' ↦ hn m (List.mem_append_left _ h')) ha
    obtain ⟨gy, vy⟩ := atom3_ok x ρ A f cl hf hcl _ hy
    obtain ⟨gc, vc⟩ := cst4_ok x ρ A f n
    obtain ⟨k0, w0⟩ := mul4_ok x ρ A f cl hf hcl gc g1
    obtain ⟨ki, wi⟩ := inv4_ok x ρ A f cl nzP hf hcl hX hia
    obtain ⟨k5, w5⟩ := mul4_ok x ρ A f cl hf hcl g2 gy
    obtain ⟨k2, w2⟩ := mul4_ok x ρ A f cl hf hcl k5 ki
    obtain ⟨s2, u2⟩ := hsm _ k2
    refine ⟨gy, s2, vy, ?_⟩
    rw [u2, w2, w5, wi, w0, vc, ← vy, ← d1, ← v1]
    simp only [UE.val]
    rw [root_deriv (ρ (.root n a)) (UE.val x ρ a) n hn0 (hR.1 n a hmem)]
    push_cast
    ring
  | .exp a, r, hn, h => by
    simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ra, ha, w, hw, rfl⟩ := h
    have hmem : UE.exp a ∈ e.nodes := hn _ (by simp [UE.nodes])
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra
      (fun m h' ↦ hn m (List.mem_append_left _ h')) ha
    obtain ⟨gw, vw⟩ := atom3_ok x ρ A f cl hf hcl _ hw
    obtain ⟨k2, w2⟩ := mul4_ok x ρ A f cl hf hcl g2 gw
    obtain ⟨s2, u2⟩ := hsm _ k2
    refine ⟨gw, s2, vw, ?_⟩
    rw [u2, w2, ← vw, ← d1]
    simp only [UE.val]
    exact (hR.2.1 a hmem).1
  | .log a, r, hn, h => by
    simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ra, ha, w, hw, ia, hia, rfl⟩ := h
    have hmem : UE.log a ∈ e.nodes := hn _ (by simp [UE.nodes])
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra
      (fun m h' ↦ hn m (List.mem_append_left _ h')) ha
    obtain ⟨gw, vw⟩ := atom3_ok x ρ A f cl hf hcl _ hw
    obtain ⟨ki, wi⟩ := inv4_ok x ρ A f cl nzP hf hcl hX hia
    obtain ⟨k2, w2⟩ := mul4_ok x ρ A f cl hf hcl g2 ki
    obtain ⟨s2, u2⟩ := hsm _ k2
    refine ⟨gw, s2, vw, ?_⟩
    rw [u2, w2, wi, ← d1, ← v1]
    simp only [UE.val]
    rw [(hR.2.2.1 a hmem).1, div_eq_mul_inv]
  | .atan a, r, hn, h => by
    simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ra, ha, w, hw, id, hid, rfl⟩ := h
    have hmem : UE.atan a ∈ e.nodes := hn _ (by simp [UE.nodes])
    obtain ⟨g1, g2, v1, d1⟩ := dnf_val sm hsm e hR hx hX a ra
      (fun m h' ↦ hn m (List.mem_append_left _ h')) ha
    obtain ⟨gw, vw⟩ := atom3_ok x ρ A f cl hf hcl _ hw
    obtain ⟨gc, vc⟩ := cst4_ok x ρ A f 1
    obtain ⟨km, wm⟩ := mul4_ok x ρ A f cl hf hcl g1 g1
    obtain ⟨ks, ws⟩ := add4_ok x ρ A f cl hf hcl gc km
    obtain ⟨ki, wi⟩ := inv4_ok x ρ A f cl nzP hf hcl hX hid
    obtain ⟨k2, w2⟩ := mul4_ok x ρ A f cl hf hcl g2 ki
    obtain ⟨s2, u2⟩ := hsm _ k2
    refine ⟨gw, s2, vw, ?_⟩
    rw [u2, w2, wi, ws, wm, vc, ← d1, ← v1]
    simp only [UE.val]
    rw [(hR.2.2.2.1 a hmem).1, div_eq_mul_inv]
    push_cast
    ring

end SemDnf

/-! ### The check -/

/-- The normal form over the atoms of `e`, the atoms of `fl` known nonzero. -/
abbrev nfF (fl : List Bool) (e : UE) : UE → Option EX.NF :=
  nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e) (nzT e (fun j ↦ fl.getD j false) 1)
    (smE e (fun j ↦ fl.getD j false))

/-- **The check**: `F`, `R`, `T` with nodes among those of `e`, `R` a sum of terms of
`ldDecide`, `T` a sum of arctangent terms (`atSum`), and `e − (R + T) ≡ q F′` in the reduced
normal forms (the inverses of products split, `sInv`). -/
def axCheckF (fl : List Bool) (e F R T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && LD.ldSum (UE.x :: e.nodes) R && atSum T &&
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
        (nzT e (fun j ↦ fl.getD j false) 1) (smE e (fun j ↦ fl.getD j false)) F with
    | none => false
    | some rs =>
      match nfF fl e (sInv (.add e (.neg (.add R T)))) with
      | some r => propG (clE e) r rs.2
      | none => false

theorem axCheckF_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (fl : List Bool) (e F R T : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCheckF fl e F R T = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold axCheckF at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hF, hRn⟩, hTn⟩, hl⟩, ht⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX := nzT_ne x ρ e hR hx _ hfl 1
  split at hm
  · simp at hm
  · next rr hd =>
    split at hm
    · next r hr =>
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨q, hq⟩ := propG_val (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have hRe := ldSum_hei x ρ hR hx R hRn hl
      have hTe := atSum_hei x ρ e hR hx T hTn ht
      have h1 : UE.val x ρ e + -(UE.val x ρ R + UE.val x ρ T) = q * (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, ev] at this
        rw [this, hq, hdv]
        rfl
      have heq : UE.val x ρ e =
          ((q : E) * UE.val x ρ F)′ + (UE.val x ρ R + UE.val x ρ T) := by
        rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
        linear_combination h1
      rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add (hRe.add hTe)
    · simp at hm

/-! ### The proposals (untrusted) -/

namespace AXS

/-! The coefficients of the proposals are found modulo a prime `ℓ`: the atoms get random values,
the radicals values satisfying their relations (`n`-th roots modulo `ℓ`), every column and the
integrand are evaluated with their derivatives (dual numbers), and the linear system is solved
modulo `ℓ`, the coefficients recovered by rational reconstruction. Untrusted: the check
`axCheckF` decides. -/

/-- The prime: `ℓ ≡ 1 (mod 8)` (`−1` and `2` have square and fourth roots), `ℓ − 1` prime to
`3`, `5`, `7` (unique cube, fifth, seventh roots), `ℓ < 2³¹` (products of residues are machine
integers). -/
def ell : ℕ := 2147483489

/-- A quadratic non-residue modulo `ℓ`, and `ℓ − 1 = q · 2^s`. -/
def zNR : ℕ := 3
def qOdd : ℕ := 67108859
def sTwo : ℕ := 5

/-- Fast exponentiation modulo `ℓ`. -/
def powF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, e =>
    if e = 0 then 1 else
    let h := powF fuel (b * b % ell) (e / 2)
    if e % 2 = 1 then h * b % ell else h

def pw (b e : ℕ) : ℕ := powF 70 (b % ell) e

def invM (a : ℕ) : ℕ := pw a (ell - 2)

/-- A rational modulo `ℓ`. -/
def ratM (q : ℚ) : Option ℕ :=
  if q.den % ell = 0 then none
  else some ((q.num % (ell : ℤ)).toNat * invM q.den % ell)

lemma invM_one : invM 1 = 1 := by decide +kernel

/-- `ratM` without the modular inverse of the denominator `1`. -/
def ratMF (q : ℚ) : Option ℕ :=
  if q.den = 1 then some ((q.num % (ell : ℤ)).toNat * 1 % ell) else ratM q

/-- (a243) **`ratM` in the compiled code** (speed only): an integer constant costs no modular
inverse (a power of 31 squarings, for every constant of every evaluation of the proposer). -/
@[csimp] theorem ratM_eq_ratMF : @ratM = @ratMF := by
  funext q
  unfold ratMF
  split_ifs with h
  · unfold ratM
    rw [h, if_neg (by decide), invM_one]
  · rfl

/-- The least `i` with `t^(2^i) = 1`. -/
def ordTwo : ℕ → ℕ → ℕ → ℕ
  | 0, _, i => i
  | fuel + 1, t, i => if t % ell = 1 then i else ordTwo fuel (t * t % ell) (i + 1)

/-- Tonelli–Shanks. -/
def tsLoop : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _, _ => none
  | fuel + 1, m, c, t, r =>
    if t % ell = 1 then some r else
    let i := ordTwo 70 t 0
    if i ≥ m then none else
    let b := pw c (2 ^ (m - i - 1))
    tsLoop fuel i (b * b % ell) (t * b % ell * b % ell) (r * b % ell)

/-- A square root modulo `ℓ`, if any. -/
def sqrtM (a : ℕ) : Option ℕ :=
  let a := a % ell
  if a = 0 then some 0
  else if pw a ((ell - 1) / 2) ≠ 1 then none
  else (tsLoop 70 sTwo (pw zNR qOdd) (pw a qOdd) (pw a ((qOdd + 1) / 2))).bind fun r ↦
    if r * r % ell = a then some r else none

/-- The inverse of `m` modulo `ℓ − 1` (`m` odd, prime to `ℓ − 1`), by the extended Euclid. -/
def egcd : ℕ → ℤ → ℤ → ℤ × ℤ × ℤ
  | 0, a, _ => (a, 1, 0)
  | fuel + 1, a, b =>
    if b = 0 then (a, 1, 0) else
    let (g, s, t) := egcd fuel b (a % b)
    (g, t, s - (a / b) * t)

/-- The number of factors `2` of `n`. -/
def twoAdic : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≠ 0 ∧ n % 2 = 0 then twoAdic fuel (n / 2) + 1 else 0

/-- An `n`-th root modulo `ℓ`: the odd part `m` by the inverse of `m` modulo `ℓ − 1`, the
powers of `2` by square roots. -/
def rootM (n v : ℕ) : Option ℕ :=
  if n = 0 then none else
  let tw := twoAdic 64 n
  let m := n / 2 ^ tw
  let (g, s, _) := egcd 200 (m : ℤ) ((ell - 1 : ℕ) : ℤ)
  if g ≠ 1 then none else
  let w := pw v ((s % ((ell - 1 : ℕ) : ℤ)).toNat)
  (List.range tw).foldl (fun acc _ ↦ acc.bind sqrtM) (some w)

/-- The value of an atom of `A`. -/
def atomV (A : List UE) (vals : List ℕ) (u : UE) : Option ℕ :=
  (LD.aIdx u A).bind fun i ↦ vals[i]?

/-- **The value and the derivative** of an expression modulo `ℓ` (dual numbers), the atoms with
the values `vals`, their derivatives by the rules of `dUE`. -/
def evD (A : List UE) (vals : List ℕ) : UE → Option (ℕ × ℕ)
  | .x => (atomV A vals .x).map fun v ↦ (v, 1)
  | .cst q => (ratM q).map fun v ↦ (v, 0)
  | .add a b => do
    let (u, du) ← evD A vals a
    let (v, dv) ← evD A vals b
    pure ((u + v) % ell, (du + dv) % ell)
  | .mul a b => do
    let (u, du) ← evD A vals a
    let (v, dv) ← evD A vals b
    pure (u * v % ell, (du * v + u * dv) % ell)
  | .neg a => do
    let (u, du) ← evD A vals a
    pure ((ell - u) % ell, (ell - du) % ell)
  | .inv a => do
    let (u, du) ← evD A vals a
    if u = 0 then none else
    let i := invM u
    pure (i, (ell - du * i % ell * i % ell) % ell)
  | .root n a => do
    let (u, du) ← evD A vals a
    let r ← atomV A vals (.root n a)
    if u = 0 ∨ n % ell = 0 then none else
    pure (r, r * du % ell * invM (n * u % ell) % ell)
  | .exp a => do
    let (_, du) ← evD A vals a
    let w ← atomV A vals (.exp a)
    pure (w, du * w % ell)
  | .log a => do
    let (u, du) ← evD A vals a
    let w ← atomV A vals (.log a)
    if u = 0 then none else
    pure (w, du * invM u % ell)
  | .atan a => do
    let (u, du) ← evD A vals a
    let w ← atomV A vals (.atan a)
    let d := (1 + u * u) % ell
    if d = 0 then none else
    pure (w, du * invM d % ell)

/-- A pseudo-random value (a high power, so that the points do not lie on a curve of low
degree). -/
def rnd (seed i : ℕ) : ℕ :=
  pw ((seed * 1103515245 + i * 2654435761 + 12345) % ell) 1000000007

/-- **A point**: values of the atoms in order, a radical the `n`-th root of the value of its
radicand; an atom that is the radicand of roots is given a value that is a power of their
orders, so that the roots exist. -/
def point (A : List UE) (seed : ℕ) : Option (List ℕ) :=
  A.foldl (fun acc u ↦ acc.bind fun vals ↦
    match u with
    | .root n a => do
      let (v, _) ← evD A vals a
      let w ← rootM n v
      pure (vals ++ [w])
    | _ =>
      let k := (A.filterMap fun v ↦ match v with
        | .root n a => if a = u then some n else none
        | _ => none).foldl (· * ·) 1
      some (vals ++ [pw (rnd seed vals.length) k]))
    (some [])

/-- Up to `k` points, from the seeds `seed, seed + 1, …` (at most `fuel` of them). -/
def pointsAux (A : List UE) (k : ℕ) : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, _, acc => acc.reverse
  | fuel + 1, seed, acc =>
    if k ≤ acc.length then acc.reverse else
    match point A seed with
    | some p => pointsAux A k fuel (seed + 1) (p :: acc)
    | none => pointsAux A k fuel (seed + 1) acc

/-- Up to `k` points among the seeds `1, …, tries`. -/
def points (A : List UE) (k tries : ℕ) : List (List ℕ) := pointsAux A k tries 1 []

/-- Gauss–Jordan elimination modulo `ℓ` on rows `[a₀, …, aₙ₋₁, b]`: the pivots and the rows
left. -/
def gaussM (n : ℕ) : ℕ → List (List ℕ) → List (ℕ × List ℕ) → List (ℕ × List ℕ) × List (List ℕ)
  | 0, rows, piv => (piv, rows)
  | k + 1, rows, piv =>
    let j := n - (k + 1)
    match rows.find? (fun r ↦ r.getD j 0 % ell != 0) with
    | none => gaussM n k rows piv
    | some pr =>
      let iv := invM (pr.getD j 0)
      let p := pr.map (· * iv % ell)
      let red : List ℕ → List ℕ := fun r ↦
        let c := r.getD j 0 % ell
        List.zipWith (fun a b ↦ (a + ell - c * b % ell) % ell) r p
      gaussM n k ((rows.erase pr).map red) ((piv.map fun c ↦ (c.1, red c.2)) ++ [(j, p)])

/-- A solution modulo `ℓ`, if the system is consistent. -/
def solveM (n : ℕ) (rows : List (List ℕ)) : Option (List ℕ) :=
  let g := gaussM n n rows []
  if g.2.all (fun r ↦ r.getD n 0 % ell == 0) then
    some ((List.range n).map fun j ↦
      match g.1.find? (fun c ↦ c.1 == j) with
      | some c => c.2.getD n 0
      | none => 0)
  else none

/-- Rational reconstruction: `a/b ≡ c (mod ℓ)` with `|a|, b < 2¹⁵`. -/
def ratRec (c : ℕ) : Option ℚ :=
  let B : ℤ := 2 ^ 15
  let rec go : ℕ → ℤ → ℤ → ℤ → ℤ → Option ℚ
    | 0, _, _, _, _ => none
    | fuel + 1, r0, r1, t0, t1 =>
      if r1 < B then
        if t1 = 0 ∨ t1.natAbs ≥ B.natAbs then none
        else some ((r1 : ℚ) / (t1 : ℚ))
      else
        let qq := r0 / r1
        go fuel r1 (r0 - qq * r1) t1 (t0 - qq * t1)
  go 200 (ell : ℤ) (c : ℤ) 0 1

/-- **The proposals** `(F, R, T)`: `F` a combination of `u · t / u′` for the terms `t` of `e`
not recognised by `ldDecide` and the non-constant atoms `u` (`x` among them), and of `θ`, `θ²`,
`x θ` for the logarithms and arctangents `θ`; `R` a combination of the recognised terms; `T` of
the arctangent terms `B′/(B·B + c)` (the subterms `B·B + c` of `e`, and the arcsines
`B = (x + β/(2γ))/r` of the square roots `r` of quadratics `α + βx + γx²`); the coefficients
modulo `ℓ`, by rational reconstruction. -/
def cands (e : UE) : List (UE × UE × UE) :=
  let A := UE.x :: e.nodes
  let ts := (EXS.terms e).dedup
  let recs := ts.filter (LD.ldTerm A)
  let unrec := ts.filter fun t ↦ !LD.ldTerm A t
  let pre := points A 3 60
  if pre.isEmpty then [] else
  let us : List (UE × UE) := (UE.x :: e.nodes.eraseDups).filterMap fun u ↦
    (dUE u).bind fun du ↦
      if pre.all (fun p ↦ ((evD A p u).map (·.2)) = some 0) then none else some (u, du)
  let cP : List UE := unrec.flatMap fun t ↦ us.map fun p ↦ UE.mul p.1 (.mul t (.inv p.2))
  let cL : List UE := (EXS.laNodes e).flatMap fun u ↦ [u, UE.mul u u, UE.mul .x u]
  let cs : List UE := cP ++ cL
  let rq : List (UE × ℚ) := e.nodes.eraseDups.filterMap fun r ↦
    match r with
    | .root 2 a => (radPoly? a).bind fun p ↦
        match CPoly.trim p with
        | [_, β, γ] =>
          if γ ≠ 0 then some (UE.mul (.add .x (.cst (β / (2 * γ)))) (.inv r), -1 / γ) else none
        | _ => none
    | _ => none
  let ac : List UE := (atCands e ++ rq).dedup.filterMap fun Bc ↦
    (dUE Bc.1).map fun dB ↦ UE.mul dB (.inv (.add (.mul Bc.1 Bc.1) (.cst Bc.2)))
  let n := cs.length + recs.length + ac.length
  if 200 < n then [] else
  let pts := points A (n + 6) (8 * n + 80)
  let rows : List (List ℕ) := pts.filterMap fun p ↦ do
    -- `(u t / u′)′` from the dual values of `t`, `u`, `u′`, each computed once
    let tv ← unrec.mapM fun t ↦ evD A p t
    let uv ← us.mapM fun q ↦ do pure (← evD A p q.1, ← evD A p q.2)
    let cF₁ ← tv.flatMap (fun tt ↦ uv.map fun ud ↦
        let (t, t') := tt
        let ((u, u'), (d, d')) := ud
        if d % ell = 0 then none else
        let i := invM d
        some (((u' * t + u * t') % ell * i + (ell - u * t % ell * d' % ell * i % ell * i % ell))
          % ell)) |>.mapM id
    let cF₂ ← cL.mapM fun F ↦ (evD A p F).map (·.2)
    let cF := cF₁ ++ cF₂
    let cR ← recs.mapM fun t ↦ (evD A p t).map (·.1)
    let cT ← ac.mapM fun t ↦ (evD A p t).map (·.1)
    let (v, _) ← evD A p e
    pure (cT ++ cR ++ cF ++ [v])
  if rows.length < n + 2 then [] else
  match solveM n rows with
  | none => []
  | some sol =>
    match sol.mapM ratRec with
    | none => []
    | some q =>
      [(EXS.sumC cs (q.drop (ac.length + recs.length)),
        EXS.sumC recs ((q.drop ac.length).take recs.length),
        EXS.sumC ac (q.take ac.length))]

end AXS

/-! ### The decisions -/

/-- **Exact derivatives over several radicals, plus terms of `ldDecide`: elementary.** -/
def axDecide (e : UE) : Option Bool :=
  let cs := AXS.cands e
  if cs.isEmpty then none
  else if cs.any (fun p ↦ axCheckF (fList e 2) e p.1 p.2.1 p.2.2) then some true else none

theorem axDecide_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : axDecide e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [axDecide] at h
  split_ifs at h with h0 ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ axCheckF_hei x ρ _ e p.1 p.2.1 p.2.2 hR hx (fList_ok x ρ e hR hx 2) hp,
    fun _ ↦ rfl⟩

lemma axDecide_ok : UOK axDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
  axDecide_spec e ans h x ρ hx hR

/-- Two square roots of proportional radicands (the tool's choice). -/
def hasPair (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  ns.any fun r ↦ ns.any fun y ↦ decide (r ≠ y) && (sqFactor? r y).isSome

/-- The first pair of square roots of proportional radicands has proposals for both signs (the
tool's choice: otherwise the decisions for the two signs cannot agree on *elementary*). -/
def pairCands (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  match ns.findSome? fun r ↦ ns.findSome? fun y ↦
      if r ≠ y then (sqFactor? r y).map fun q ↦ (r, y, q) else none with
  | some (r, y, q) =>
    !(AXS.cands (sgnRepl r y q e)).isEmpty && !(AXS.cands (sgnRepl r y (-q) e)).isEmpty
  | none => false

/-- **`axDecide`, then after `√a = ± q √b`** for one or two pairs of square roots of
proportional radicands (`sgnQDecide`: both signs, agreeing). -/
def axS (e : UE) : Option Bool :=
  if hasPair e then
    if pairCands e then
      (sgnQDecide axDecide e).orElse fun _ ↦ sgnQDecide (sgnQDecide axDecide) e
    else none
  else axDecide e

lemma axS_ok : UOK axS := by
  have h1 := (sgnQDecide_ok _ axDecide_ok).orElse (sgnQDecide_ok _ (sgnQDecide_ok _ axDecide_ok))
  intro e ans h
  unfold axS at h
  split_ifs at h
  · exact h1 e ans h
  · exact axDecide_ok e ans h

/-- **`axS` is correct**: an answer is the decision for the value of `e` in every differential
field generated over its constants by `x` and values realizing the nodes. -/
theorem axS_spec (e : UE) (ans : Bool) (h : axS e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  axS_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **`axS` after the real branch of one root** (`brRun` with the plan of `brFind`). -/
def axB (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun axS pl e
  | none => none

/-- **`axB` is correct** under `RealBranch` for the plan of `brFind`. -/
theorem axB_spec (e : UE) (ans : Bool) (h : axB e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold axB at h
  split at h
  next pl hpl => exact brRun_spec _ axS_ok pl e ans h hC hconst x ρ hx hR hG (hB pl hpl)
  next => cases h

/-- **When to try these routes** (the tool's choice, no part of a theorem): an arctangent whose
argument has a square root (`asin`, `acos`). -/
def axGate (e : UE) : Bool :=
  e.nodes.any fun n ↦ match n with
    | .atan b => b.nodes.any fun r ↦ match r with
      | .root 2 _ => true
      | _ => false
    | _ => false

end AX

end Uni
