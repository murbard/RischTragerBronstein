import RischTragerBronstein.Mixed.ExpLaurent
import RischTragerBronstein.Mixed.LogLin

/-!
# Laurent polynomials in `c₁^q₁, …, cₙ^qₙ` over `ℚ(x)`, under `LogLin` only

`lpDecide e`: the exponential nodes of `e` are `cᵢ^qᵢ = exp(qᵢ log cᵢ)` with linear `qᵢ` of
integer slope and multiplicatively independent positive rational bases (`genChk`, `baseOK`: a
prime of its own for one base, then the others); the other nodes are the
`log cᵢ`; `e` is read as a Laurent polynomial `∑ (Pₖ/Qₖ)(x) t^{eₖ}` in the generators `tᵢ = cᵢ^qᵢ`
(`lpar`, terms with the same exponent vector merged by `grp`). If a term with a non-zero exponent
vector has a simple pole (`spChk`: `Qₖ = s s₂`, `s` separable non-constant, coprime to `Pₖ` and
`s₂`, all checked by Bézout identities), the answer is **no elementary integral**
(`lpDecide_spec`, through `Differential.not_hasElementaryIntegral_laurent`).

The only hypothesis on the constants is `LogLin` (`∑ kᵢ log cᵢ = 0 ⇒ ∏ cᵢ^kᵢ = 1`, true of the
real logarithms by unique factorisation): it makes the logarithmic derivatives `mᵢ log cᵢ`
linearly independent over `ℚ` (`ind_of_logLin`, the `p`-adic valuation at a prime factor of each
base). No transcendence statement is used.

Examples: `(2ˣ + 3ˣ)/x`, `(2ˣ − 3ˣ)/x`, `2ˣ 3ˣ 5ˣ/x`, `(2ˣ + 3ˣ + 5ˣ)/(x + 1)`,
`2ˣ/x + 3ˣ/(x² − 2)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-! ### Multiplicative independence of positive rationals -/

/-- The prime `p` divides the numerator or the denominator of `cs[i]` and of no other `cs[j]`. -/
def privOK (cs : List ℚ) (i p : ℕ) : Bool :=
  (List.range cs.length).all fun j ↦
    j == i || (!decide ((p : ℤ) ∣ (cs.getD j 0).num) && !decide (p ∣ (cs.getD j 0).den))

/-- Peel off, one at a time, a base with a prime of its own. -/
def greedy : ℕ → List ℚ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, cs =>
    (List.range cs.length).any fun i ↦
      (Nat.primeFactorsList ((cs.getD i 0).num.natAbs * (cs.getD i 0).den)).any fun p ↦
        privOK cs i p && greedy n (cs.eraseIdx i)

/-- Positive rationals, multiplicatively independent by `greedy` (e.g. pairwise coprime integers
`≥ 2`, or `6`, `10`, or `2`, `3/2`). -/
def baseOK (cs : List ℚ) : Bool :=
  cs.all (fun c ↦ decide (0 < c)) && greedy cs.length cs

lemma pv_zero_list (p : ℕ) [Fact p.Prime] :
    ∀ l : List (ℚ × ℤ), (∀ q ∈ l, q.1 ≠ 0 ∧ padicValRat p q.1 = 0) →
      (l.map fun q ↦ q.1 ^ q.2).prod ≠ 0 ∧ padicValRat p (l.map fun q ↦ q.1 ^ q.2).prod = 0
  | [], _ => by simp
  | q :: l, h => by
    obtain ⟨h2, h3⟩ := h q (List.mem_cons_self ..)
    obtain ⟨ih1, ih2⟩ := pv_zero_list p l fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have hq0 : q.1 ^ q.2 ≠ 0 := zpow_ne_zero _ h2
    refine ⟨by simpa using mul_ne_zero hq0 ih1, ?_⟩
    rw [List.map_cons, List.prod_cons, padicValRat.mul hq0 ih1, ih2, padicValRat.zpow, h3]
    simp

lemma pv_of_not_dvd (p : ℕ) (c : ℚ) (h1 : ¬(p : ℤ) ∣ c.num) (h2 : ¬p ∣ c.den) :
    padicValRat p c = 0 := by
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd h1, padicValNat.eq_zero_of_not_dvd h2]
  simp

lemma pv_ne_zero (p : ℕ) [hp : Fact p.Prime] (c : ℚ) (hc : c ≠ 0)
    (h : p ∣ c.num.natAbs * c.den) : padicValRat p c ≠ 0 := by
  have hcop := c.reduced
  rw [padicValRat_def]
  rcases (Nat.Prime.dvd_mul hp.out).mp h with h1 | h1
  · have hnd : ¬p ∣ c.den := fun h2 ↦ by
      have := Nat.dvd_gcd h1 h2
      rw [hcop] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
    rw [padicValNat.eq_zero_of_not_dvd hnd]
    have hn0 : c.num.natAbs ≠ 0 := by simpa using hc
    have : 1 ≤ padicValNat p c.num.natAbs := one_le_padicValNat_of_dvd hn0 h1
    have e : padicValInt p c.num = padicValNat p c.num.natAbs := rfl
    rw [e]; omega
  · have hnn : ¬(p : ℤ) ∣ c.num := fun h2 ↦ by
      have h2' : p ∣ c.num.natAbs := Int.natCast_dvd.mp h2
      have := Nat.dvd_gcd h2' h1
      rw [hcop] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
    rw [padicValInt.eq_zero_of_not_dvd hnn]
    have : 1 ≤ padicValNat p c.den := one_le_padicValNat_of_dvd c.den_nz h1
    omega

lemma prod_one_zero_aux : ∀ (n : ℕ) (l : List (ℚ × ℤ)), (∀ q ∈ l, 0 < q.1) →
    greedy n (l.map Prod.fst) = true → (l.map fun q ↦ q.1 ^ q.2).prod = 1 → ∀ q ∈ l, q.2 = 0
  | _, [], _, _, _ => by simp
  | 0, _ :: _, _, hg, _ => by simp [greedy] at hg
  | n + 1, q₀ :: l₀, hpos, hg, hp => by
    simp only [List.map_cons, greedy, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hg
    rw [← List.map_cons] at hg
    set l := q₀ :: l₀ with hl
    obtain ⟨i, hi, p, hpf, hpriv, hgr⟩ := hg
    rw [List.length_map] at hi
    have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hpf
    haveI := Fact.mk hpr
    have hgi : (l.map Prod.fst).getD i 0 = l[i].1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    rw [hgi] at hpf
    have hci : l[i].1 ≠ 0 := (hpos _ (List.getElem_mem hi)).ne'
    have hvi := pv_ne_zero p l[i].1 hci (Nat.dvd_of_mem_primeFactorsList hpf)
    have hperm := List.getElem_cons_eraseIdx_perm hi
    have hrest : ∀ q ∈ l.eraseIdx i, q.1 ≠ 0 ∧ padicValRat p q.1 = 0 := by
      intro q hq
      obtain ⟨j, hj, hji, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hq
      refine ⟨(hpos _ (List.getElem_mem hj)).ne', ?_⟩
      simp only [privOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpriv
      rcases hpriv j (by simpa using hj) with h | ⟨h1, h2⟩
      · exact absurd h hji
      · have hgj : (l.map Prod.fst).getD j 0 = l[j].1 := by
          rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
        rw [hgj] at h1 h2
        exact pv_of_not_dvd p _ h1 h2
    obtain ⟨hne, hv⟩ := pv_zero_list p _ hrest
    have hprod : (l.map fun q ↦ q.1 ^ q.2).prod =
        l[i].1 ^ l[i].2 * ((l.eraseIdx i).map fun q ↦ q.1 ^ q.2).prod := by
      rw [← (hperm.map _).prod_eq]
      simp
    rw [hprod] at hp
    have hqk0 : l[i].1 ^ l[i].2 ≠ 0 := zpow_ne_zero _ hci
    have hv1 := congrArg (padicValRat p) hp
    rw [padicValRat.mul hqk0 hne, hv, padicValRat.zpow, padicValRat.one, add_zero] at hv1
    have hk : l[i].2 = 0 := (mul_eq_zero.mp hv1).resolve_right hvi
    rw [hk, zpow_zero, one_mul] at hp
    have ih := prod_one_zero_aux n (l.eraseIdx i)
      (fun q hq ↦ hpos q (List.mem_of_mem_eraseIdx hq)) (by rw [← List.eraseIdx_map]; exact hgr) hp
    intro q hq
    rcases List.mem_cons.mp ((hperm.symm).subset hq) with rfl | hq'
    · exact hk
    · exact ih q hq'

/-- **Multiplicative independence** under `baseOK`. -/
theorem prod_one_zero (l : List (ℚ × ℤ)) (hb : baseOK (l.map Prod.fst) = true)
    (hp : (l.map fun q ↦ q.1 ^ q.2).prod = 1) : ∀ q ∈ l, q.2 = 0 := by
  simp only [baseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  exact prod_one_zero_aux _ l (fun q hq ↦ hb.1 q.1 (List.mem_map_of_mem hq))
    (by simpa using hb.2) hp

/-! ### The generators -/

/-- `exp(q log c)`, `q` linear with integer slope `m ≠ 0`, `c > 0`: `(m, c)`. -/
def gdat : UE → Option (ℚ × ℚ)
  | .exp (.mul q (.log (.cst c))) =>
    match polyOf q with
    | some p =>
      match CPoly.trim (CPoly.deriv p) with
      | [m] => if m ≠ 0 ∧ m.den = 1 ∧ 0 < c then some (m, c) else none
      | _ => none
    | none => none
  | _ => none

/-- The generators with their data `(N, m, c)`. -/
def gens : List UE → Option (List (UE × ℚ × ℚ))
  | [] => some []
  | N :: ns => (gdat N).bind fun md ↦ (gens ns).map ((N, md) :: ·)

/-- The generators: exponential nodes with their data, bases multiplicatively independent
(`baseOK`), and the nodes of
`e` are exactly the generators and the logarithms of their bases. -/
def genChk (ns : List UE) (e : UE) : Bool :=
  match gens ns with
  | some ds => baseOK (ds.map fun d ↦ d.2.2) &&
      nodesIn e (ns ++ ds.map fun d ↦ UE.log (.cst d.2.2))
  | none => false

/-! ### Reading a Laurent polynomial -/

/-- A term: exponent vector, numerator, denominator. -/
abbrev LTerm := List ℤ × CPoly ℚ × CPoly ℚ

/-- The unit vector of the node `M` in `ns`. -/
def uvec : List UE → UE → Option (List ℤ)
  | [], _ => none
  | N :: ns, M => if N = M then some (1 :: List.replicate ns.length 0) else (uvec ns M).map (0 :: ·)

/-- The sum of a list of rational functions (all exponents zero). -/
def fsum : List LTerm → CPoly ℚ × CPoly ℚ
  | [] => ([], [1])
  | s :: l => (CPoly.add (CPoly.mul s.2.1 (fsum l).2) (CPoly.mul (fsum l).1 s.2.2),
      CPoly.mul s.2.2 (fsum l).2)

/-- **The Laurent polynomial** in the generators `ns`. -/
def lpar (ns : List UE) : UE → Option (List LTerm)
  | .x => some [(List.replicate ns.length 0, [0, 1], [1])]
  | .cst q => some [(List.replicate ns.length 0, [q], [1])]
  | .add a b => (lpar ns a).bind fun la ↦ (lpar ns b).map fun lb ↦ la ++ lb
  | .mul a b => (lpar ns a).bind fun la ↦ (lpar ns b).map fun lb ↦
      la.flatMap fun s ↦ lb.map fun t ↦
        (List.zipWith (· + ·) s.1 t.1, CPoly.mul s.2.1 t.2.1, CPoly.mul s.2.2 t.2.2)
  | .neg a => (lpar ns a).map fun l ↦ l.map fun s ↦ (s.1, CPoly.neg s.2.1, s.2.2)
  | .inv a =>
    match lpar ns a with
    | some [s] => if isZero s.2.1 then none else some [(s.1.map Neg.neg, s.2.2, s.2.1)]
    | some l =>
      if l.all (fun s ↦ s.1.all (· = 0)) && !isZero (fsum l).1 then
        some [(List.replicate ns.length 0, (fsum l).2, (fsum l).1)]
      else none
    | none => none
  | .exp a => (uvec ns (.exp a)).map fun u ↦ [(u, [1], [1])]
  | .root _ _ => none
  | .log _ => none
  | .atan _ => none

/-- Insert a term, merging it with the term of the same exponent vector. -/
def ins (s : LTerm) : List LTerm → List LTerm
  | [] => [s]
  | t :: l =>
    if t.1 = s.1 then
      (t.1, CPoly.add (CPoly.mul t.2.1 s.2.2) (CPoly.mul s.2.1 t.2.2), CPoly.mul t.2.2 s.2.2) :: l
    else t :: ins s l

/-- Merge the terms with the same exponent vector. -/
def grp : List LTerm → List LTerm
  | [] => []
  | s :: l => ins s (grp l)

/-- A term with numerator and denominator divided by their computed gcd (checked). -/
def red (s : LTerm) : LTerm :=
  let G := (egcd s.2.1 s.2.2).1
  let P' := (divMod s.2.1 G).1
  let Q' := (divMod s.2.2 G).1
  if isZero (CPoly.sub s.2.1 (CPoly.mul P' G)) && isZero (CPoly.sub s.2.2 (CPoly.mul Q' G)) &&
      !isZero G && !isZero Q' then (s.1, P', Q') else s

/-! ### A simple pole, checked -/

/-- `a`, `b` coprime: their computed gcd is a non-zero constant. -/
def copChk (a b : CPoly ℚ) : Bool :=
  match CPoly.trim (egcd a b).1 with
  | [c] => c ≠ 0
  | _ => false

/-- A simple pole of `P/Q`: `Q = s s₂` with `s` the factors of multiplicity one not dividing `P`. -/
def spChk (P Q : CPoly ℚ) : Bool :=
  let G := (egcd Q (CPoly.deriv Q)).1
  let R := (divMod Q G).1
  let s₀ := (divMod R (egcd R G).1).1
  let s := (divMod s₀ (egcd s₀ P).1).1
  let s₂ := (divMod Q s).1
  isZero (CPoly.sub Q (CPoly.mul s s₂)) && copChk s (CPoly.deriv s) && copChk P s &&
    copChk s s₂ && !isZero (CPoly.deriv s)

/-- A term with a non-zero exponent at the top generator and a simple pole. -/
def lpRun (ns : List UE) (e : UE) : Bool :=
  match lpar ns e with
  | some l => ((grp l).map red).any fun s ↦ decide (s.1.headD 0 ≠ 0) && spChk s.2.1 s.2.2
  | none => false

/-- The list with its `i`-th element moved to the front. -/
def toFront {α : Type*} (l : List α) (i : ℕ) : List α :=
  match l[i]? with
  | some a => a :: l.eraseIdx i
  | none => l

/-- **A Laurent polynomial in exponentials of multiplicatively independent bases with a simple pole
at a non-zero exponent: no elementary integral, under `LogLin`.** -/
def lpDecide (e : UE) : Option Bool :=
  let ns₀ := (expArgsU e).map UE.exp
  if 1 ≤ ns₀.length then
    (List.range ns₀.length).findSome? fun i ↦
      if genChk (toFront ns₀ i) e && lpRun (toFront ns₀ i) e then some false else none
  else none

/-! ### Values -/

section Val

variable {E : Type*} [Field E] [CharZero E]

/-- `∏ vᵢ ^ eᵢ`. -/
def monoV (vs : List E) (e : List ℤ) : E := (List.zipWith (fun v k ↦ v ^ k) vs e).prod

lemma monoV_zero : ∀ vs : List E, monoV vs (List.replicate vs.length 0) = 1
  | [] => by simp [monoV]
  | v :: vs => by
    have := monoV_zero vs
    simp only [monoV] at this ⊢
    simp [List.replicate_succ, this]

lemma monoV_add : ∀ (vs : List E) (e₁ e₂ : List ℤ), e₁.length = vs.length →
    e₂.length = vs.length → (∀ v ∈ vs, v ≠ 0) →
    monoV vs (List.zipWith (· + ·) e₁ e₂) = monoV vs e₁ * monoV vs e₂
  | [], _, _, _, _, _ => by simp [monoV]
  | v :: vs, k₁ :: e₁, k₂ :: e₂, h₁, h₂, hv => by
    have ih := monoV_add vs e₁ e₂ (by simpa using h₁) (by simpa using h₂)
      (fun w hw ↦ hv w (List.mem_cons_of_mem _ hw))
    simp only [monoV] at ih ⊢
    simp only [List.zipWith_cons_cons, List.prod_cons, ih]
    rw [zpow_add₀ (hv v (List.mem_cons_self ..))]
    ring
  | _ :: _, [], _, h₁, _, _ => by simp at h₁
  | _ :: _, _ :: _, [], _, h₂, _ => by simp at h₂

lemma monoV_neg : ∀ (vs : List E) (e : List ℤ), monoV vs (e.map Neg.neg) = (monoV vs e)⁻¹
  | [], _ => by simp [monoV]
  | _ :: _, [] => by simp [monoV]
  | v :: vs, k :: e => by
    have ih := monoV_neg vs e
    simp only [monoV] at ih ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, List.prod_cons, ih, zpow_neg, mul_inv]

lemma monoV_allZero : ∀ (vs : List E) (e : List ℤ), (e.all fun k ↦ k = 0) = true →
    monoV vs e = 1
  | [], _, _ => by simp [monoV]
  | _ :: _, [], _ => by simp [monoV]
  | v :: vs, k :: e, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := monoV_allZero vs e h.2
    simp only [monoV] at ih ⊢
    simp [h.1, ih]

variable (x : E) (ρ : UE → E)

lemma uvec_spec : ∀ (ns : List UE) (M : UE) (u : List ℤ), uvec ns M = some u →
    u.length = ns.length ∧ monoV (ns.map ρ) u = ρ M
  | [], _, _, h => by cases h
  | N :: ns, M, u, h => by
    simp only [uvec] at h
    split_ifs at h with hNM
    · cases h
      refine ⟨by simp, ?_⟩
      have := monoV_zero (ns.map ρ)
      simp only [monoV, List.length_map] at this ⊢
      simp [this, hNM]
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := uvec_spec ns M u' hu'
      refine ⟨by simp [h1], ?_⟩
      simp only [monoV] at h2 ⊢
      simp [h2]

variable (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0)
include hP

lemma fsum_spec : ∀ l : List LTerm, (∀ s ∈ l, isZero s.2.2 = false) →
    isZero (fsum l).2 = false ∧
      (l.map fun s ↦ P x s.2.1 / P x s.2.2).sum = P x (fsum l).1 / P x (fsum l).2
  | [], _ => by simp [fsum, isZero_one, P, CPoly.toPoly]
  | s :: l, h => by
    obtain ⟨ih1, ih2⟩ := fsum_spec l fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    have hs := h s (List.mem_cons_self ..)
    refine ⟨isZero_mul_false hs ih1, ?_⟩
    simp only [List.map_cons, List.sum_cons, ih2, fsum, P_add, P_mul]
    rw [div_add_div _ _ (hP _ hs) (hP _ ih1)]
    ring

omit hP in
lemma sum_flatMap_mul {α : Type*} (la lb : List α) (V : α → E) (f : α → α → α)
    (hf : ∀ s ∈ la, ∀ t ∈ lb, V (f s t) = V s * V t) :
    ((la.flatMap fun s ↦ lb.map (f s)).map V).sum = (la.map V).sum * (lb.map V).sum := by
  induction la with
  | nil => simp
  | cons s la ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      ih (fun s' hs' ↦ hf s' (List.mem_cons_of_mem _ hs')), List.map_cons, List.sum_cons,
      add_mul, List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun t ht ↦ hf s (List.mem_cons_self ..) t ht

/-- The value of a term. -/
noncomputable def tv (ns : List UE) (s : LTerm) : E := P x s.2.1 / P x s.2.2 * monoV (ns.map ρ) s.1

omit hP in
lemma tv_def (ns : List UE) (s : LTerm) :
    tv x ρ ns s = P x s.2.1 / P x s.2.2 * monoV (ns.map ρ) s.1 := rfl

/-- **The value of the Laurent polynomial.** -/
theorem lpar_spec (ns : List UE) (hns : ∀ N ∈ ns, ρ N ≠ 0) :
    ∀ (e : UE) (l : List LTerm), lpar ns e = some l →
      (∀ s ∈ l, s.1.length = ns.length ∧ isZero s.2.2 = false) ∧
        val x ρ e = (l.map (tv x ρ ns)).sum
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [isZero_one], ?_⟩
    have := monoV_zero (ns.map ρ)
    simp only [List.length_map] at this
    simp [tv, this, UE.val, P_X, P, CPoly.toPoly]
  | .cst q, l, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [isZero_one], ?_⟩
    have := monoV_zero (ns.map ρ)
    simp only [List.length_map] at this
    simp [tv, this, UE.val, P_cst, P, CPoly.toPoly]
  | .add a b, l, h => by
    obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ia1, ia2⟩ := lpar_spec ns hns a la ha
    obtain ⟨ib1, ib2⟩ := lpar_spec ns hns b lb hb
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact ia1 s hs
      · exact ib1 s hs
    · rw [UE.val, ia2, ib2, List.map_append, List.sum_append]
  | .mul a b, l, h => by
    obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ia1, ia2⟩ := lpar_spec ns hns a la ha
    obtain ⟨ib1, ib2⟩ := lpar_spec ns hns b lb hb
    have hvs : ∀ v ∈ ns.map ρ, v ≠ 0 := fun v hv ↦ by
      obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hv
      exact hns N hN
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · obtain ⟨s₁, hs₁, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hs
      obtain ⟨h1, h2⟩ := ia1 s₁ hs₁
      obtain ⟨h3, h4⟩ := ib1 s₂ hs₂
      exact ⟨by simp [h1, h3], isZero_mul_false h2 h4⟩
    · rw [UE.val, ia2, ib2]
      refine (sum_flatMap_mul la lb (tv x ρ ns) _ fun s₁ hs₁ s₂ hs₂ ↦ ?_).symm
      obtain ⟨h1, h2⟩ := ia1 s₁ hs₁
      obtain ⟨h3, h4⟩ := ib1 s₂ hs₂
      simp only [tv, P_mul]
      rw [monoV_add _ _ _ (by simpa using h1) (by simpa using h3) hvs]
      field_simp
  | .neg a, l, h => by
    obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ia1, ia2⟩ := lpar_spec ns hns a la ha
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs
      exact ia1 s₁ hs₁
    · rw [UE.val, ia2, List.map_map]
      clear ia1 ia2 ha h
      induction la with
      | nil => simp
      | cons s la ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, neg_add, ih]
        congr 1
        simp only [tv, P_neg]
        ring
  | .inv a, l, h => by
    simp only [lpar] at h
    split at h
    · rename_i s ha
      split_ifs at h with hz
      obtain rfl := Option.some.inj h
      obtain ⟨ia1, ia2⟩ := lpar_spec ns hns a [s] ha
      obtain ⟨h1, h2⟩ := ia1 s (List.mem_singleton_self _)
      refine ⟨by simpa [h1] using hz, ?_⟩
      rw [UE.val, ia2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tv,
        monoV_neg, mul_inv, inv_div]
    · rename_i l' _ ha
      split_ifs at h with hc
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
      obtain ⟨ia1, ia2⟩ := lpar_spec ns hns a l' ha
      obtain ⟨f1, f2⟩ := fsum_spec x hP l' fun s hs ↦ (ia1 s hs).2
      refine ⟨by simp [hc.2], ?_⟩
      rw [UE.val, ia2]
      have e1 : (l'.map (tv x ρ ns)).sum = (l'.map fun s ↦ P x s.2.1 / P x s.2.2).sum := by
        congr 1
        refine List.map_congr_left fun s hs ↦ ?_
        rw [tv, monoV_allZero _ _ (List.all_eq_true.mpr (hc.1 s hs)), mul_one]
      rw [e1, f2]
      have := monoV_zero (ns.map ρ)
      simp only [List.length_map] at this
      simp [tv, this, inv_div]
    · cases h
  | .exp a, l, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := uvec_spec ρ ns _ u hu
    refine ⟨by simp [h1, isZero_one], ?_⟩
    simp [tv, h2, UE.val, P, CPoly.toPoly]
  | .root _ _, l, h => by cases h
  | .log _, l, h => by cases h
  | .atan _, l, h => by cases h

end Val

/-! ### Merging, reducing, checking -/

section Merge

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
variable (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0)
include hP

lemma ins_spec (ns : List UE) (s : LTerm) (hs : s.1.length = ns.length ∧ isZero s.2.2 = false) :
    ∀ l : List LTerm, (∀ t ∈ l, t.1.length = ns.length ∧ isZero t.2.2 = false) →
      (l.map Prod.fst).Nodup →
      (∀ t ∈ ins s l, t.1.length = ns.length ∧ isZero t.2.2 = false) ∧
      ((ins s l).map Prod.fst).Nodup ∧
      ((ins s l).map (tv x ρ ns)).sum = tv x ρ ns s + (l.map (tv x ρ ns)).sum ∧
      ∀ k ∈ (ins s l).map Prod.fst, k ∈ l.map Prod.fst ∨ k = s.1
  | [], _, _ => by
    refine ⟨by simpa [ins] using hs, by simp [ins], by simp [ins], by simp [ins]⟩
  | t :: l, hl, hnd => by
    have ht := hl t (List.mem_cons_self ..)
    by_cases hts : t.1 = s.1
    · simp only [ins, if_pos hts]
      refine ⟨fun r hr ↦ ?_, by simpa only [List.map_cons] using hnd, ?_,
        fun k hk ↦ Or.inl (by simpa only [List.map_cons] using hk)⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨ht.1, isZero_mul_false ht.2 hs.2⟩
        · exact hl r (List.mem_cons_of_mem _ hr)
      · simp only [List.map_cons, List.sum_cons, tv, P_add, P_mul, hts]
        have := hP _ ht.2
        have := hP _ hs.2
        field_simp
        ring
    · simp only [ins, if_neg hts]
      obtain ⟨i1, i2, i3, i4⟩ := ins_spec ns s hs l (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))
        (List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)).2
      have hnd' := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
      refine ⟨fun r hr ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ht
        · exact i1 r hr
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, i2⟩
        rcases i4 _ hm with h | h
        · exact hnd'.1 h
        · exact hts h
      · simp only [List.map_cons, List.sum_cons, i3]
        ring
      · rw [List.map_cons] at hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl (List.mem_cons_self ..)
        · rcases i4 k hk with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h

lemma grp_spec (ns : List UE) : ∀ l : List LTerm,
    (∀ t ∈ l, t.1.length = ns.length ∧ isZero t.2.2 = false) →
      (∀ t ∈ grp l, t.1.length = ns.length ∧ isZero t.2.2 = false) ∧
      ((grp l).map Prod.fst).Nodup ∧ ((grp l).map (tv x ρ ns)).sum = (l.map (tv x ρ ns)).sum
  | [], _ => by simp [grp]
  | s :: l, hl => by
    obtain ⟨g1, g2, g3⟩ := grp_spec ns l fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨i1, i2, i3, -⟩ := ins_spec x ρ hP ns s (hl s (List.mem_cons_self ..)) (grp l) g1 g2
    refine ⟨i1, i2, ?_⟩
    simp only [grp, i3, g3, List.map_cons, List.sum_cons]

omit hP in
lemma isZero_sub_eq {a b : CPoly ℚ} (h : isZero (CPoly.sub a b) = true) : toPoly a = toPoly b := by
  rw [isZero_iff, toPoly_sub, sub_eq_zero] at h
  exact h

lemma red_spec (ns : List UE) (s : LTerm) (hs : isZero s.2.2 = false) :
    (red s).1 = s.1 ∧ isZero (red s).2.2 = false ∧ tv x ρ ns (red s) = tv x ρ ns s := by
  unfold red
  dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    refine ⟨rfl, h4, ?_⟩
    have e1 : P x s.2.1 = P x (divMod s.2.1 (egcd s.2.1 s.2.2).1).1 * P x (egcd s.2.1 s.2.2).1 := by
      rw [← P_mul]; unfold P; rw [isZero_sub_eq h1]
    have e2 : P x s.2.2 = P x (divMod s.2.2 (egcd s.2.1 s.2.2).1).1 * P x (egcd s.2.1 s.2.2).1 := by
      rw [← P_mul]; unfold P; rw [isZero_sub_eq h2]
    simp only [tv]
    rw [e1, e2, mul_div_mul_right _ _ (hP _ h3)]
  · exact ⟨rfl, hs, rfl⟩

omit hP in
lemma copChk_spec {a b : CPoly ℚ} (h : copChk a b = true) : IsCoprime (toPoly a) (toPoly b) := by
  unfold copChk at h
  split at h
  · rename_i c hc
    have hc0 : c ≠ 0 := by simpa using h
    have hg : toPoly (egcd a b).1 = C c := by
      rw [← toPoly_trim, hc]; simp
    have hs := egcd_spec a b
    rw [hg] at hs
    refine ⟨C c⁻¹ * toPoly (egcd a b).2.1, C c⁻¹ * toPoly (egcd a b).2.2, ?_⟩
    have : C c⁻¹ * C c = (1 : ℚ[X]) := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    linear_combination C c⁻¹ * hs + this
  · cases h

omit hP in
lemma spChk_spec {P Q : CPoly ℚ} (h : spChk P Q = true) :
    Differential.SimplePole (toPoly P) (toPoly Q) := by
  unfold spChk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨_, _, ?_, ?_, ?_, copChk_spec h3, copChk_spec h4⟩
  · rw [← toPoly_mul]; exact isZero_sub_eq h1
  · have := copChk_spec h2
    rw [toPoly_deriv] at this
    exact this
  · apply Nat.pos_of_ne_zero
    intro hd
    have h0 := Polynomial.derivative_of_natDegree_zero hd
    rw [← toPoly_deriv, ← isZero_iff] at h0
    rw [h0] at h5
    cases h5

end Merge

/-! ### The generators in a realization -/

lemma gens_spec : ∀ (ns : List UE) (ds : List (UE × ℚ × ℚ)), gens ns = some ds →
    ds.map Prod.fst = ns ∧ ∀ d ∈ ds, gdat d.1 = some d.2
  | [], ds, h => by cases h; simp
  | N :: ns, ds, h => by
    obtain ⟨md, hmd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ds', hds', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := gens_spec ns ds' hds'
    refine ⟨by simp [h1], fun d hd ↦ ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hmd
    · exact h2 d hd

lemma gdat_spec {N : UE} {m c : ℚ} (h : gdat N = some (m, c)) :
    ∃ q p, N = .exp (.mul q (.log (.cst c))) ∧ polyOf q = some p ∧
      CPoly.trim (CPoly.deriv p) = [m] ∧ m ≠ 0 ∧ m.den = 1 ∧ 0 < c := by
  unfold gdat at h
  split at h
  · rename_i q c'
    split at h
    · rename_i p hp
      split at h
      · rename_i m' hm
        split_ifs at h with hc
        cases h
        exact ⟨q, p, rfl, hp, hm, hc.1, hc.2.1, hc.2.2⟩
      · cases h
    · cases h
  · cases h

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
  [Differential Kc] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- A nonzero polynomial does not vanish at `x`. -/
lemma P_ne_zero' (hC : ∀ c : Kc, c′ = 0) (x : E) (hx : x′ = 1) (q : CPoly ℚ)
    (hq : isZero q = false) : P x q ≠ 0 := by
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  intro h
  have h1 : aeval x ((toPoly q).map (algebraMap ℚ Kc)) = 0 := by
    rw [aeval_map_algebraMap]; exact h
  have h2 := transcendental_iff_injective.mp htr (h1.trans (map_zero _).symm)
  have h3 : toPoly q = 0 :=
    Polynomial.map_injective _ (algebraMap ℚ Kc).injective (by rw [h2, Polynomial.map_zero])
  rw [← isZero_iff] at h3
  rw [h3] at hq
  cases hq

/-- The generators `(ρ N, m log c)`. -/
noncomputable def gpairs (ρ : UE → E) (ds : List (UE × ℚ × ℚ)) : List (E × E) :=
  ds.map fun d ↦ (ρ d.1, (d.2.1 : E) * ρ (.log (.cst d.2.2)))

lemma lin_gpairs (ρ : UE → E) : ∀ (ds : List (UE × ℚ × ℚ)) (v : List ℤ),
    v.length = ds.length → (∀ d ∈ ds, d.2.1.den = 1) →
    Differential.lin (gpairs ρ ds) v =
      ((List.zipWith (fun d k ↦ (d.2.2, k * d.2.1.num)) ds v).map
        fun p ↦ (p.2 : E) * ρ (.log (.cst p.1))).sum
  | [], v, _, _ => by simp [gpairs]
  | d :: ds, k :: v, hv, hd => by
    have ih := lin_gpairs ρ ds v (by simpa using hv)
      (fun d' hd' ↦ hd d' (List.mem_cons_of_mem _ hd'))
    simp only [gpairs] at ih ⊢
    rw [List.map_cons, Differential.lin_cons, ih, List.zipWith_cons_cons, List.map_cons,
      List.sum_cons]
    have hm : (d.2.1 : E) = ((d.2.1.num : ℤ) : E) := by
      rw [← Rat.coe_int_num_of_den_eq_one (hd d (List.mem_cons_self ..))]; simp
    rw [hm]; push_cast; ring
  | _ :: _, [], hv, _ => by simp at hv

lemma zero_of_zip : ∀ (ds : List (UE × ℚ × ℚ)) (v : List ℤ), v.length = ds.length →
    (∀ d ∈ ds, d.2.1 ≠ 0 ∧ d.2.1.den = 1) →
    (∀ p ∈ List.zipWith (fun d k ↦ (d.2.2, k * d.2.1.num)) ds v, p.2 = 0) → ∀ k ∈ v, k = 0
  | [], [], _, _, _ => by simp
  | d :: ds, k :: v, hv, hd, h => by
    intro k' hk'
    have h0 := h _ (List.mem_cons_self ..)
    have hnum : d.2.1.num ≠ 0 := Rat.num_ne_zero.mpr (hd d (List.mem_cons_self ..)).1
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact (mul_eq_zero.mp h0).resolve_right hnum
    · exact zero_of_zip ds v (by simpa using hv) (fun d' hd' ↦ hd d' (List.mem_cons_of_mem _ hd'))
        (fun p hp ↦ h p (by rw [List.zipWith_cons_cons]; exact List.mem_cons_of_mem _ hp)) k' hk'
  | [], _ :: _, hv, _, _ => by simp at hv
  | _ :: _, [], hv, _, _ => by simp at hv

lemma zip_fst : ∀ (ds : List (UE × ℚ × ℚ)) (v : List ℤ), v.length = ds.length →
    (List.zipWith (fun d k ↦ (d.2.2, k * d.2.1.num)) ds v).map Prod.fst = ds.map fun d ↦ d.2.2
  | [], _, _ => by simp
  | d :: ds, k :: v, hv => by
    simp only [List.zipWith_cons_cons, List.map_cons, zip_fst ds v (by simpa using hv)]
  | _ :: _, [], hv => by simp at hv

/-- **`LogLin` makes the logarithmic derivatives `m log c` independent** (independent bases,
integer slopes). -/
lemma ind_gpairs (ρ : UE → E) (e : UE) (hL : LogLin ρ e) (ds : List (UE × ℚ × ℚ))
    (hd : ∀ d ∈ ds, d.2.1 ≠ 0 ∧ d.2.1.den = 1 ∧ 0 < d.2.2 ∧ UE.log (.cst d.2.2) ∈ e.nodes)
    (hb : baseOK (ds.map fun d ↦ d.2.2) = true) : Differential.Ind (gpairs ρ ds) := by
  intro v hv h0
  have hv' : v.length = ds.length := by simpa [gpairs] using hv
  rw [lin_gpairs ρ ds v hv' fun d hd' ↦ (hd d hd').2.1] at h0
  set lst := List.zipWith (fun d k ↦ (d.2.2, k * d.2.1.num)) ds v with hlst
  have hfst := zip_fst ds v hv'
  have hmem : ∀ p ∈ lst, ∃ d ∈ ds, d.2.2 = p.1 := fun p hp ↦ by
    have : p.1 ∈ lst.map Prod.fst := List.mem_map_of_mem hp
    rw [hfst] at this
    exact List.mem_map.mp this
  have hprod := hL lst (fun p hp ↦ by
    obtain ⟨d, hd', hdp⟩ := hmem p hp
    rw [← hdp]
    exact ⟨(hd d hd').2.2.2, (hd d hd').2.2.1⟩) h0
  have hz := prod_one_zero lst (by rw [hfst]; exact hb) hprod
  exact zero_of_zip ds v hv' (fun d hd' ↦ ⟨(hd d hd').1, (hd d hd').2.1⟩) hz

set_option maxHeartbeats 1600000 in
/-- **`lpRun` is correct under `LogLin`**: no elementary integral. -/
theorem lpRun_spec (ns : List UE) (e : UE) (hg : genChk ns e = true) (hr : lpRun ns e = true)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hL : LogLin ρ e) (hG : Gen Kc x ρ e) : ¬HasElementaryIntegral (val x ρ e) := by
  unfold genChk at hg
  split at hg
  · rename_i ds hds
    simp only [Bool.and_eq_true] at hg
    obtain ⟨hb, hN⟩ := hg
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    obtain ⟨hdf, hdg⟩ := gens_spec ns ds hds
    have hdat : ∀ d ∈ ds, ∃ q p, d.1 = .exp (.mul q (.log (.cst d.2.2))) ∧ polyOf q = some p ∧
        CPoly.trim (CPoly.deriv p) = [d.2.1] ∧ d.2.1 ≠ 0 ∧ d.2.1.den = 1 ∧ 0 < d.2.2 :=
      fun d hd ↦ gdat_spec (hdg d hd)
    have hNmem : ∀ d ∈ ds, d.1 ∈ e.nodes := fun d hd ↦
      hmem _ (List.mem_append_left _ (hdf ▸ List.mem_map_of_mem hd))
    have hLmem : ∀ d ∈ ds, UE.log (.cst d.2.2) ∈ e.nodes := fun d hd ↦
      hmem _ (List.mem_append_right _ (List.mem_map.mpr ⟨d, hd, rfl⟩))
    set gs := gpairs ρ ds with hgs
    have hGen : Differential.GenOK gs := by
      intro g hg
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
      obtain ⟨q, p, hNd, hp, hm, -, -, -⟩ := hdat d hd
      have hτ := hR.2.1 _ (hNd ▸ hNmem d hd)
      have hL' := logCst_deriv x ρ e hR d.2.2 (hLmem d hd)
      have hq' : (val x ρ q)′ = (d.2.1 : E) := by
        rw [deriv_polyOf x hx ρ q p hp, hm, aeval_short x _ (by simp)]; rfl
      refine ⟨?_, ?_, ?_⟩
      · change ((d.2.1 : E) * ρ (.log (.cst d.2.2)))′ = 0
        rw [Derivation.leibniz, hL', Differential.deriv_ratCast_L]; simp
      · change ρ d.1 ≠ 0
        rw [hNd]; exact hτ.2
      · change (ρ d.1)′ = (d.2.1 : E) * ρ (.log (.cst d.2.2)) * ρ d.1
        rw [hNd, hτ.1]
        simp only [UE.val]
        rw [Derivation.leibniz, hL', hq']
        simp only [smul_eq_mul, mul_zero, zero_add]
        ring
    have hInd : Differential.Ind gs := ind_gpairs ρ e hL ds (fun d hd ↦ by
      obtain ⟨-, -, -, -, -, h1, h2, h3⟩ := hdat d hd
      exact ⟨h1, h2, h3, hLmem d hd⟩) (by simpa using hb)
    have hgsf : gs.map Prod.fst = ns.map ρ := by
      rw [hgs, gpairs, List.map_map, ← hdf, List.map_map]; rfl
    have hgen : ∀ z : E, z ∈ Subfield.closure
        (insert x {t | t ∈ gs.map Prod.fst} ∪ {c : E | c′ = 0}) := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          insert x (ρ '' {s | s ∈ e.nodes})) := hG z
      refine Subfield.closure_le.mpr ?_ hz
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · exact Subfield.subset_closure (Or.inr (by
          simp only [Set.mem_setOf_eq]; rw [deriv_algebraMap, hC, map_zero]))
      · exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
      · rcases List.mem_append.mp (hsub s hs) with hs' | hs'
        · refine Subfield.subset_closure (Or.inl (Or.inr ?_))
          change ρ s ∈ gs.map Prod.fst
          rw [hgsf]
          exact List.mem_map_of_mem hs'
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs'
          exact Subfield.subset_closure (Or.inr (logCst_deriv x ρ e hR d.2.2 (hLmem d hd)))
    unfold lpRun at hr
    split at hr
    · rename_i l hl
      obtain ⟨s, hs, hsw⟩ := List.any_eq_true.mp hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsw
      have hP := P_ne_zero' hC x hx
      have hns : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ by
        rw [← hdf] at hN
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hN
        obtain ⟨q, p, hNd, -⟩ := hdat d hd
        rw [hNd]
        exact (hR.2.1 _ (hNd ▸ hNmem d hd)).2
      obtain ⟨i1, i2⟩ := lpar_spec x ρ hP ns hns e l hl
      obtain ⟨g1, g2, g3⟩ := grp_spec x ρ hP ns l i1
      have hrl : ∀ t ∈ (grp l).map red, t.1.length = ns.length ∧ isZero t.2.2 = false := by
        intro t ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        obtain ⟨r1, r2, -⟩ := red_spec x ρ hP ns t' (g1 t' ht').2
        exact ⟨by rw [r1]; exact (g1 t' ht').1, r2⟩
      have hkeys : ((grp l).map red).map Prod.fst = (grp l).map Prod.fst := by
        rw [List.map_map]
        exact List.map_congr_left fun t ht ↦ (red_spec x ρ hP ns t (g1 t ht).2).1
      have hsum : (((grp l).map red).map (tv x ρ ns)).sum = ((grp l).map (tv x ρ ns)).sum := by
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun t ht ↦ (red_spec x ρ hP ns t (g1 t ht).2).2.2
      set terms := ((grp l).map red).map fun t ↦ (t.1, (1 : E), toPoly t.2.1, toPoly t.2.2)
        with hterms
      have hmono : ∀ e' : List ℤ, Differential.mono gs e' = monoV (ns.map ρ) e' := by
        intro e'
        rw [← hgsf]
        simp only [Differential.mono, monoV, List.zipWith_map_left]
      have hval : val x ρ e = (terms.map (Differential.termVal x gs)).sum := by
        rw [i2, ← g3, ← hsum, hterms]
        simp only [List.map_map]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, Differential.termVal, tv, P, hmono, one_mul]
      rw [hval]
      refine Differential.not_hasElementaryIntegral_laurent x hx gs hGen hInd hgen terms ?_ ?_
        (s.1, 1, toPoly s.2.1, toPoly s.2.2) (List.mem_map.mpr ⟨s, hs, rfl⟩) hsw.1 one_ne_zero
        (spChk_spec hsw.2)
      · intro p hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        refine ⟨?_, by simp⟩
        have : gs.length = ns.length := by
          rw [← List.length_map (f := Prod.fst), hgsf, List.length_map]
        rw [(hrl t ht).1, this]
      · rw [List.map_map]
        have : (Prod.fst ∘ fun t : LTerm ↦ (t.1, (1 : E), toPoly t.2.1, toPoly t.2.2)) =
            Prod.fst := rfl
        rw [this, hkeys]
        exact g2
    · cases hr
  · cases hg

/-- **`lpDecide` is correct under `LogLin`** (no transcendence hypothesis): its only answer is
`false`, no elementary integral. -/
theorem lpDecide_spec (e : UE) (ans : Bool) (h : lpDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hL : LogLin ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold lpDecide at h
  dsimp only at h
  split_ifs at h
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hi with hc
  cases hi
  simp only [Bool.and_eq_true] at hc
  simp only [Bool.false_eq_true, false_iff]
  exact lpRun_spec _ e hc.1 hc.2 hC x ρ hx hR hL hG

end Spec

end Uni
