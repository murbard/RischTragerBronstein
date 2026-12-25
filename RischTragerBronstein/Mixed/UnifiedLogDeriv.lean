import RischTragerBronstein.Mixed.UnifiedExpPoly

/-!
# Logarithmic derivatives are elementary

`dUE e` is the symbolic derivative of an expression (the rules of the nodes: `(exp a)′ =
a′ exp a`, `(log a)′ = a′/a`, `(atan a)′ = a′/(1 + a²)`, `(ⁿ√a)′ = a′ ⁿ√a/(n a)`), whose value
is the derivative of the value when `ρ` realizes the nodes (`dUE_val`).

`LD.nf` writes an expression as a Laurent polynomial over `ℚ` in independent indeterminates,
the atoms `x` and the nodes (`P/M`, `P` a polynomial, `M` a monomial), when every inverted
subexpression is a monomial in atoms known to be nonzero (`x`, since `x′ = 1`; an exponential;
`ⁿ√c`, `c ≠ 0`). Equal normal forms (by cross multiplication) give equal values for every
assignment of nonzero values to those atoms (`LD.nf_val`): a *formal* identity test.

A term `N/D` with `N ≡ q D′` formally (`q ∈ ℚ`) is `q D′/D`, which is `q log D` differentiated
(Liouville's form, `hasElementaryIntegral_of_liouville_form`), or `0` when `D = 0`. `ldDecide`
answers *elementary* on the sums of such terms and of the terms of `epDecide`
(`ldDecide_spec`); through `exp(i b)` (`runTrigG_spec`), `tDecideLD`:
`(2 exp(2x) + exp x + cos x)/(exp(2x) + exp x + sin x)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **The symbolic derivative.** -/
def dUE : UE → Option UE
  | .x => some (.cst 1)
  | .cst _ => some (.cst 0)
  | .add a b => do pure (.add (← dUE a) (← dUE b))
  | .mul a b => do
    let da ← dUE a
    let db ← dUE b
    pure (.add (.mul da b) (.mul a db))
  | .neg a => (dUE a).map .neg
  | .inv a => (dUE a).map fun da ↦ .neg (.mul da (.mul (.inv a) (.inv a)))
  | .root n a =>
    if n = 0 then none
    else (dUE a).map fun da ↦ .mul (.mul da (.root n a)) (.inv (.mul (.cst n) a))
  | .exp a => (dUE a).map fun da ↦ .mul da (.exp a)
  | .log a => (dUE a).map fun da ↦ .mul da (.inv a)
  | .atan a => (dUE a).map fun da ↦ .mul da (.inv (.add (.cst 1) (.mul a a)))

namespace LD

/-- Product of monomials (exponent lists). -/
def mmul : List ℕ → List ℕ → List ℕ
  | [], n => n
  | a :: m, [] => a :: m
  | a :: m, b :: n => (a + b) :: mmul m n

/-- The atom `i`. -/
def amono : ℕ → List ℕ
  | 0 => [1]
  | i + 1 => 0 :: amono i

/-- Only atoms flagged nonzero occur. -/
def nzM : (ℕ → Bool) → List ℕ → Bool
  | _, [] => true
  | f, k :: m => (k == 0 || f 0) && nzM (fun i ↦ f (i + 1)) m

/-- Polynomials: sums of terms `c · monomial`. -/
abbrev Pol := List (List ℕ × ℚ)

def pmul (p q : Pol) : Pol := p.flatMap fun s ↦ q.map fun t ↦ (mmul s.1 t.1, s.2 * t.2)

def pneg (p : Pol) : Pol := p.map fun t ↦ (t.1, -t.2)

def pscale (c : ℚ) (p : Pol) : Pol := p.map fun t ↦ (t.1, c * t.2)

/-- (a243) **The product in `ℚ`, the cheap cases first** (speed only; `qmul_eq`): two integers
are multiplied as integers, a factor `1` is dropped. `Rat.mul` computes two gcds and four
quotients for every product, also for these. -/
def qmul (a b : ℚ) : ℚ :=
  if a.den = 1 ∧ b.den = 1 then ((a.num * b.num : ℤ) : ℚ)
  else if b = 1 then a else if a = 1 then b else a * b

lemma qmul_eq (a b : ℚ) : qmul a b = a * b := by
  unfold qmul
  split_ifs with h h1 h2
  · have ha : ((a.num : ℤ) : ℚ) = a := Rat.coe_int_num_of_den_eq_one h.1
    have hb : ((b.num : ℤ) : ℚ) = b := Rat.coe_int_num_of_den_eq_one h.2
    rw [Int.cast_mul, ha, hb]
  · rw [h1, mul_one]
  · rw [h2, one_mul]
  · rfl

/-- (a243) **The sum in `ℚ`, two integers first** (speed only; `qadd_eq`). -/
def qadd (a b : ℚ) : ℚ :=
  if a.den = 1 ∧ b.den = 1 then ((a.num + b.num : ℤ) : ℚ) else a + b

lemma qadd_eq (a b : ℚ) : qadd a b = a + b := by
  unfold qadd
  split_ifs with h
  · have ha : ((a.num : ℤ) : ℚ) = a := Rat.coe_int_num_of_den_eq_one h.1
    have hb : ((b.num : ℤ) : ℚ) = b := Rat.coe_int_num_of_den_eq_one h.2
    rw [Int.cast_add, ha, hb]
  · rfl

/-- `pmul` with `qmul`. -/
def pmulF (p q : Pol) : Pol := p.flatMap fun s ↦ q.map fun t ↦ (mmul s.1 t.1, qmul s.2 t.2)

/-- (a243) **`pmul` in the compiled code** (speed only): the coefficients by `qmul`. -/
@[csimp] theorem pmul_eq_pmulF : @pmul = @pmulF := by
  funext p q
  simp only [pmul, pmulF, qmul_eq]

/-- `pscale` with `qmul`. -/
def pscaleF (c : ℚ) (p : Pol) : Pol := p.map fun t ↦ (t.1, qmul c t.2)

/-- (a243) **`pscale` in the compiled code** (speed only). -/
@[csimp] theorem pscale_eq_pscaleF : @pscale = @pscaleF := by
  funext c p
  simp only [pscale, pscaleF, qmul_eq]

def ins (t : List ℕ × ℚ) : Pol → Pol
  | [] => [t]
  | s :: r => if s.1 = t.1 then (s.1, s.2 + t.2) :: r else s :: ins t r

/-- `k :: m` without a trailing zero. -/
def cons0 : ℕ → List ℕ → List ℕ
  | 0, [] => []
  | k, m => k :: m

/-- Relations `aᵢⁿ = c · m` of the atoms (`rl i = some (n, c, m)`). -/
abbrev Rel := ℕ → Option (ℕ × ℚ × List ℕ)

/-- No relation. -/
def rl0 : Rel := fun _ ↦ none

/-- The power of a monomial. -/
def mpow (m : List ℕ) (q : ℕ) : List ℕ := m.map (· * q)

/-- A monomial (its atoms from the index `j` on) reduced by the relations: the reduced part,
the factor, the monomial of the right-hand sides. -/
def mred (rl : Rel) : ℕ → List ℕ → List ℕ × ℚ × List ℕ
  | _, [] => ([], 1, [])
  | j, k :: m =>
    match rl j with
    | some (n, c, mm) =>
      if 0 < n then (cons0 (k % n) (mred rl (j + 1) m).1,
        c ^ (k / n) * (mred rl (j + 1) m).2.1, mmul (mpow mm (k / n)) (mred rl (j + 1) m).2.2)
      else (cons0 k (mred rl (j + 1) m).1, (mred rl (j + 1) m).2)
    | none => (cons0 k (mred rl (j + 1) m).1, (mred rl (j + 1) m).2)

def redP (rl : Rel) (p : Pol) : Pol :=
  p.map fun t ↦ (mmul (mred rl 0 t.1).1 (mred rl 0 t.1).2.2, t.2 * (mred rl 0 t.1).2.1)

/-- `mred` without arithmetic in `ℚ` for an exponent below the order of its relation (the
factor is then `c⁰ · q = q`). -/
def mredF (rl : Rel) : ℕ → List ℕ → List ℕ × ℚ × List ℕ
  | _, [] => ([], 1, [])
  | j, k :: m =>
    let r := mredF rl (j + 1) m
    match rl j with
    | some (n, c, mm) =>
      if 0 < n then (cons0 (k % n) r.1,
        if k < n then r.2.1 else qmul (c ^ (k / n)) r.2.1, mmul (mpow mm (k / n)) r.2.2)
      else (cons0 k r.1, r.2)
    | none => (cons0 k r.1, r.2)

lemma mredF_eq (rl : Rel) : ∀ (m : List ℕ) (j : ℕ), mredF rl j m = mred rl j m
  | [], _ => by simp only [mredF, mred]
  | k :: m, j => by
    unfold mredF mred
    rw [mredF_eq rl m (j + 1)]
    cases rl j with
    | none => rfl
    | some t =>
      obtain ⟨n, c, mm⟩ := t
      simp only
      split_ifs with hn hk
      · rw [Nat.div_eq_of_lt hk, pow_zero, one_mul]
      · rw [qmul_eq]
      · rfl

/-- (a243) **`mred` in the compiled code** (speed only): a reduced monomial costs no power and
no product in `ℚ`. In the radical normal forms (`AX.nf4`, `redR`, `RX.radC`) `mred` and `redP`
run on every term of every reduction, nearly always on reduced monomials. -/
@[csimp] theorem mred_eq_mredF : @mred = @mredF := by
  funext rl j m
  exact (mredF_eq rl m j).symm

/-- `redP` with `mredF` and `qmul`. -/
def redPF (rl : Rel) (p : Pol) : Pol :=
  p.map fun t ↦ (mmul (mredF rl 0 t.1).1 (mredF rl 0 t.1).2.2, qmul t.2 (mredF rl 0 t.1).2.1)

/-- (a243) **`redP` in the compiled code** (speed only). -/
@[csimp] theorem redP_eq_redPF : @redP = @redPF := by
  funext rl p
  simp only [redP, redPF, mredF_eq, qmul_eq]

/-- Reduced by the relations of the roots, like terms gathered, zero terms dropped. -/
def clean (rl : Rel) (p : Pol) : Pol :=
  ((redP rl p).foldr ins []).filter fun t ↦ t.2 ≠ 0

/-- The position of the first term of monomial `m`. -/
def posM (m : List ℕ) : Pol → Option ℕ
  | [] => none
  | s :: r => if s.1 = m then some 0 else (posM m r).map (· + 1)

lemma ins_of_posM_none (t : List ℕ × ℚ) : ∀ L : Pol, posM t.1 L = none → ins t L = L ++ [t]
  | [], _ => rfl
  | s :: r, h => by
    simp only [posM] at h
    split_ifs at h with hs
    simp only [Option.map_eq_none_iff] at h
    simp only [ins, hs, ite_false, List.cons_append, ins_of_posM_none t r h]

lemma ins_of_posM_some (t : List ℕ × ℚ) : ∀ (L : Pol) (i : ℕ), posM t.1 L = some i →
    ins t L = L.modify i (fun s ↦ (s.1, s.2 + t.2))
  | [], _, h => by simp [posM] at h
  | s :: r, i, h => by
    simp only [posM] at h
    split_ifs at h with hs
    · obtain rfl := Option.some.inj h
      simp [ins, hs]
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [ins, hs, ite_false, ins_of_posM_some t r j hj]
      rfl

lemma posM_modify (m : List ℕ) (g : List ℕ × ℚ → List ℕ × ℚ) (hg : ∀ s, (g s).1 = s.1) :
    ∀ (L : Pol) (i : ℕ), posM m (L.modify i g) = posM m L
  | [], i => by simp [posM]
  | s :: r, 0 => by simp [posM, hg]
  | s :: r, i + 1 => by
    simp only [List.modify_succ_cons, posM, posM_modify m g hg r i]

lemma posM_append (m : List ℕ) (t : List ℕ × ℚ) : ∀ L : Pol,
    posM m (L ++ [t]) = match posM m L with
      | some j => some j
      | none => if t.1 = m then some L.length else none
  | [] => by simp [posM]
  | s :: r => by
    simp only [List.cons_append, posM]
    by_cases hs : s.1 = m
    · simp [hs]
    · simp only [hs, ite_false]
      rw [posM_append m t r]
      cases posM m r with
      | some j => simp
      | none =>
        simp only [Option.map_none, List.length_cons]
        split_ifs <;> simp

/-- One step of `insH`. -/
def insH (st : Std.HashMap (List ℕ) ℕ × Array (List ℕ × ℚ)) (t : List ℕ × ℚ) :
    Std.HashMap (List ℕ) ℕ × Array (List ℕ × ℚ) :=
  match st.1[t.1]? with
  | some i => (st.1, st.2.modify i fun s ↦ (s.1, s.2 + t.2))
  | none => (st.1.insert t.1 st.2.size, st.2.push t)

/-- `insH` with `qadd`. -/
def insHF (st : Std.HashMap (List ℕ) ℕ × Array (List ℕ × ℚ)) (t : List ℕ × ℚ) :
    Std.HashMap (List ℕ) ℕ × Array (List ℕ × ℚ) :=
  match st.1[t.1]? with
  | some i => (st.1, st.2.modify i fun s ↦ (s.1, qadd s.2 t.2))
  | none => (st.1.insert t.1 st.2.size, st.2.push t)

/-- (a243) **`insH` in the compiled code** (speed only): the coefficients by `qadd`. -/
@[csimp] theorem insH_eq_insHF : @insH = @insHF := by
  funext st t
  simp only [insH, insHF, qadd_eq]

lemma foldr_insH (q : Pol) :
    (q.foldr (fun t st ↦ insH st t) (∅, #[])).2.toList = q.foldr ins [] ∧
      ∀ m, (q.foldr (fun t st ↦ insH st t) (∅, #[])).1[m]? = posM m (q.foldr ins []) := by
  induction q with
  | nil => exact ⟨rfl, fun m ↦ by simp [posM]⟩
  | cons t q ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.foldr_cons]
    generalize q.foldr (fun t st ↦ insH st t) (∅, #[]) = st at h1 h2
    generalize q.foldr ins [] = L at h1 h2
    unfold insH
    cases hst : st.1[t.1]? with
    | some i =>
      have hp : posM t.1 L = some i := (h2 t.1).symm.trans hst
      refine ⟨?_, fun m ↦ ?_⟩
      · simp only [Array.toList_modify, h1, ins_of_posM_some t L i hp]
      · rw [h2 m, ins_of_posM_some t L i hp,
          posM_modify m (fun s ↦ (s.1, s.2 + t.2)) (fun _ ↦ rfl) L i]
    | none =>
      have hp : posM t.1 L = none := (h2 t.1).symm.trans hst
      refine ⟨?_, fun m ↦ ?_⟩
      · simp only [Array.toList_push, h1, ins_of_posM_none t L hp]
      · rw [ins_of_posM_none t L hp, posM_append, Std.HashMap.getElem?_insert, ← h2 m]
        have hsz : st.2.size = L.length := by rw [← h1, Array.length_toList]
        by_cases hm : t.1 = m
        · subst hm
          simp [hst, hsz]
        · have : (t.1 == m) = false := by simpa using hm
          rw [this]
          cases st.1[m]? <;> simp [hm]

/-- **`clean` in the compiled code** (speed only; `clean_eq_cleanH`): the like terms gathered
through a hash map from the monomials to their positions, in the order of `foldr ins`, instead of
a search of the list for every term. -/
def cleanH (rl : Rel) (p : Pol) : Pol :=
  (((redP rl p).foldr (fun t st ↦ insH st t) (∅, #[])).2.toList).filter fun t ↦ t.2 ≠ 0

@[csimp] theorem clean_eq_cleanH : @clean = @cleanH := by
  funext rl p
  simp only [clean, cleanH, (foldr_insH (redP rl p)).1]

/-- The position of an atom. -/
def aIdx (u : UE) : List UE → Option ℕ
  | [] => none
  | a :: A => if a = u then some 0 else (aIdx u A).map (· + 1)

def atomNF (A : List UE) (u : UE) : Option (Pol × List ℕ) :=
  (aIdx u A).map fun i ↦ ([(amono i, 1)], [])

def addRF (rl : Rel) (r s : Pol × List ℕ) : Pol × List ℕ :=
  (clean rl (pmul r.1 [(s.2, 1)] ++ pmul s.1 [(r.2, 1)]), mmul r.2 s.2)

def invRF (f : ℕ → Bool) (rl : Rel) (r : Pol × List ℕ) :
    Option (Pol × List ℕ) :=
  match clean rl r.1 with
  | [] => some ([], [])
  | [(m, c)] => if nzM f m then some ([(r.2, c⁻¹)], m) else none
  | _ => none

/-- **The Laurent normal form** `P/M` over the atoms `A` (`f`: the atoms known nonzero). -/
def nf (A : List UE) (f : ℕ → Bool) (rl : Rel) : UE → Option (Pol × List ℕ)
  | .x => atomNF A .x
  | .cst q => some ([([], q)], [])
  | .add a b => do
    let r ← nf A f rl a
    let s ← nf A f rl b
    pure (addRF rl r s)
  | .mul a b => do
    let r ← nf A f rl a
    let s ← nf A f rl b
    pure (clean rl (pmul r.1 s.1), mmul r.2 s.2)
  | .neg a => (nf A f rl a).map fun r ↦ (pneg r.1, r.2)
  | .inv a => (nf A f rl a).bind (invRF f rl)
  | .root n a => atomNF A (.root n a)
  | .exp a => atomNF A (.exp a)
  | .log a => atomNF A (.log a)
  | .atan a => atomNF A (.atan a)

/-- A proposed `q` with `X = q Y`. -/
def ratio (rl : Rel) (X Y : Pol) : ℚ :=
  match clean rl X with
  | [] => 0
  | (m, c) :: _ =>
    match (clean rl Y).find? (fun t ↦ t.1 = m) with
    | some (_, d) => c / d
    | none => 0

/-- `r = q s` formally, for some `q ∈ ℚ` (cross multiplication). -/
def propOK (rl : Rel) (r s : Pol × List ℕ) : Bool :=
  let X := pmul r.1 [(s.2, 1)]
  let Y := pmul s.1 [(r.2, 1)]
  clean rl (X ++ pneg (pscale (ratio rl X Y) Y)) = []

/-- `x`, an exponential, a nonzero rational constant. -/
def nzRad : UE → Bool
  | .x => true
  | .exp _ => true
  | .cst c => decide (c ≠ 0)
  | .add _ _ | .mul _ _ | .neg _ | .inv _ | .root _ _ | .log _ | .atan _ => false

/-- The atoms known to be nonzero. -/
def nzAt : UE → Bool
  | .x => true
  | .exp _ => true
  | .root n a => decide (0 < n) && nzRad a
  | .cst _ | .add _ _ | .mul _ _ | .neg _ | .inv _ | .log _ | .atan _ => false

lemma nzRad_spec (a : UE) (h : nzRad a = true) :
    a = .x ∨ (∃ b, a = .exp b) ∨ ∃ c : ℚ, a = .cst c ∧ c ≠ 0 := by
  cases a <;> simp_all [nzRad]

/-- The relation of a root whose radicand is a monomial: `(ⁿ√a)ⁿ = c · m`. -/
def rootRel (A : List UE) (f : ℕ → Bool) : UE → Option (ℕ × ℚ × List ℕ)
  | .root n a =>
    if 0 < n then
      match nf A f rl0 a with
      | some (P, []) =>
        match clean rl0 P with
        | [] => some (n, 0, [])
        | [(m, c)] => some (n, c, m)
        | _ => none
      | _ => none
    else none
  | _ => none

/-- The relations of the atoms. -/
def relA (A : List UE) (f : ℕ → Bool) : Rel := fun i ↦ rootRel A f (A.getD i (.cst 0))

/-- The atoms known to be nonzero. -/
def nzA (A : List UE) : ℕ → Bool := fun i ↦ nzAt (A.getD i (.cst 0))

/-- **`relA` in the compiled code** (speed only; `relA_eq_relAT`): the relation of each atom is
computed at most once, in a table of suspended values built where the relations are passed as
an argument (`macro_inline`). `relA` recomputed `rootRel`, a normal form of the radicand, at
every look-up of the atom, that is for every monomial of every reduction. -/
@[macro_inline] def relAT (A : List UE) (f : ℕ → Bool) : Rel :=
  -- (a243) the table as an array and the default suspended once: a look-up no longer walks
  -- the list of the atoms and no longer allocates the default (`mred` looks the relation of
  -- every atom of every monomial up)
  let tbl := (A.map fun u ↦ Thunk.mk fun _ ↦ rootRel A f u).toArray
  let d := Thunk.mk fun _ ↦ rootRel A f (.cst 0)
  fun i ↦ (tbl.getD i d).get

@[csimp] theorem relA_eq_relAT : @relA = @relAT := by
  funext A f i
  simp only [relA, relAT]
  have h : ((A.map fun u ↦ Thunk.mk fun _ ↦ rootRel A f u).toArray.getD i
      (Thunk.mk fun _ ↦ rootRel A f (.cst 0))) =
      (A.map fun u ↦ Thunk.mk fun _ ↦ rootRel A f u).getD i
        (Thunk.mk fun _ ↦ rootRel A f (.cst 0)) := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [h, List.getD_map (f := fun u ↦ Thunk.mk fun _ ↦ rootRel A f u)]
  rfl

/-- `1/(b₁ b₂) = b₁⁻¹/b₂`. -/
def invS : UE → List (UE × UE)
  | .mul b₁ b₂ => [(.inv b₁, b₂), (.inv b₂, b₁)]
  | .x | .cst _ | .add _ _ | .neg _ | .inv _ | .root _ _ | .exp _ | .log _ | .atan _ => []

/-- Ways of writing `t = a/b`. -/
def splits : UE → List (UE × UE)
  | .inv b => (.cst 1, b) :: invS b
  | .mul l r =>
    (splits r).map (fun p ↦ (.mul l p.1, p.2)) ++ (splits l).map (fun p ↦ (.mul p.1 r, p.2))
  | .x | .cst _ | .add _ _ | .neg _ | .root _ _ | .exp _ | .log _ | .atan _ => []

/-- `a ≡ q b′` formally. -/
def ldPair (A : List UE) (p : UE × UE) : Bool :=
  match dUE p.2 with
  | some d =>
    match nf A (nzA A) (relA A (nzA A)) p.1, nf A (nzA A) (relA A (nzA A)) d with
    | some r, some s => propOK (relA A (nzA A)) r s
    | _, _ => false
  | none => false

/-- A term: a term of `epDecide`, or `a/b` with `a ≡ q b′` formally. -/
def ldTerm (A : List UE) (t : UE) : Bool := termL t || (splits t).any (ldPair A)

/-- Sums of terms. -/
def ldSum (A : List UE) : UE → Bool
  | .add a b => ldSum A a && ldSum A b
  | .neg a => ldSum A a
  | t => ldTerm A t

section Sem

variable {E : Type*} [Field E] [CharZero E]

/-- The value of a monomial. -/
def mev (g : ℕ → E) : List ℕ → E
  | [] => 1
  | k :: m => g 0 ^ k * mev (fun i ↦ g (i + 1)) m

/-- The value of a polynomial. -/
def pev (g : ℕ → E) (p : Pol) : E := (p.map fun t ↦ (t.2 : E) * mev g t.1).sum

lemma mev_mmul : ∀ (m n : List ℕ) (g : ℕ → E), mev g (mmul m n) = mev g m * mev g n
  | [], n, g => by simp [mmul, mev]
  | a :: m, [], g => by simp [mmul, mev]
  | a :: m, b :: n, g => by
    simp only [mmul, mev, mev_mmul m n, pow_add]
    ring

lemma mev_amono : ∀ (i : ℕ) (g : ℕ → E), mev g (amono i) = g i
  | 0, g => by simp [amono, mev]
  | i + 1, g => by simp [amono, mev, mev_amono i]

lemma mev_ne_zero : ∀ (m : List ℕ) (f : ℕ → Bool) (g : ℕ → E), (∀ i, f i = true → g i ≠ 0) →
    nzM f m = true → mev g m ≠ 0
  | [], _, _, _, _ => by simp [mev]
  | k :: m, f, g, hf, h => by
    simp only [nzM, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [mev]
    refine mul_ne_zero ?_ (mev_ne_zero m _ _ (fun i hi ↦ hf (i + 1) hi) h.2)
    rcases h.1 with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (hf 0 h0)

lemma nzM_mmul : ∀ (m n : List ℕ) (f : ℕ → Bool), nzM f m = true → nzM f n = true →
    nzM f (mmul m n) = true
  | [], n, f, _, h => by simpa [mmul] using h
  | a :: m, [], f, h, _ => by simpa [mmul] using h
  | a :: m, b :: n, f, h1, h2 => by
    simp only [nzM, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 h2
    simp only [mmul, nzM, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_, nzM_mmul m n _ h1.2 h2.2⟩
    rcases h1.1 with h | h
    · rcases h2.1 with h' | h'
      · left; omega
      · right; exact h'
    · right; exact h

lemma pev_nil (g : ℕ → E) : pev g [] = 0 := by simp [pev]

lemma pev_cons (g : ℕ → E) (t : List ℕ × ℚ) (p : Pol) :
    pev g (t :: p) = (t.2 : E) * mev g t.1 + pev g p := by simp [pev]

lemma pev_append (g : ℕ → E) (p q : Pol) : pev g (p ++ q) = pev g p + pev g q := by
  simp [pev]

lemma pev_pneg (g : ℕ → E) (p : Pol) : pev g (pneg p) = -pev g p := by
  induction p with
  | nil => simp [pneg, pev]
  | cons t p ih =>
    simp only [pneg, List.map_cons] at ih ⊢
    rw [pev_cons, pev_cons, ih]
    push_cast
    ring

lemma pev_pscale (g : ℕ → E) (c : ℚ) (p : Pol) : pev g (pscale c p) = c * pev g p := by
  induction p with
  | nil => simp [pscale, pev]
  | cons t p ih =>
    simp only [pscale, List.map_cons] at ih ⊢
    rw [pev_cons, pev_cons, ih]
    push_cast
    ring

lemma pev_pmul (g : ℕ → E) (p q : Pol) : pev g (pmul p q) = pev g p * pev g q := by
  induction p with
  | nil => simp [pmul, pev]
  | cons s p ih =>
    have hq : pev g (q.map fun t ↦ (mmul s.1 t.1, s.2 * t.2)) =
        (s.2 : E) * mev g s.1 * pev g q := by
      clear ih
      induction q with
      | nil => simp [pev]
      | cons t q ihq =>
        rw [List.map_cons, pev_cons, ihq, pev_cons, mev_mmul]
        push_cast
        ring
    simp only [pmul, List.flatMap_cons] at ih ⊢
    rw [pev_append, hq, ih, pev_cons]
    ring

lemma pev_ins (g : ℕ → E) (t : List ℕ × ℚ) : ∀ p : Pol,
    pev g (ins t p) = pev g p + (t.2 : E) * mev g t.1
  | [] => by simp [ins, pev]
  | s :: r => by
    unfold ins
    split_ifs with h
    · rw [pev_cons, pev_cons, h]
      push_cast
      ring
    · rw [pev_cons, pev_cons, pev_ins g t r]
      ring

lemma mev_cons0 (g : ℕ → E) (k : ℕ) (m : List ℕ) :
    mev g (cons0 k m) = g 0 ^ k * mev (fun i ↦ g (i + 1)) m := by
  unfold cons0
  split
  · simp [mev]
  · rfl

/-- The relations hold. -/
def RelOK (g : ℕ → E) (rl : Rel) : Prop :=
  ∀ i n c m, rl i = some (n, c, m) → 0 < n → g i ^ n = c * mev g m

lemma mev_mpow : ∀ (m : List ℕ) (q : ℕ) (g : ℕ → E), mev g (mpow m q) = mev g m ^ q
  | [], q, g => by simp [mpow, mev]
  | k :: m, q, g => by
    have ih := mev_mpow m q (fun i ↦ g (i + 1))
    simp only [mpow, List.map_cons] at ih ⊢
    simp only [mev, ih, pow_mul, mul_pow]

lemma mev_shift (g : ℕ → E) (j k : ℕ) (m : List ℕ) :
    mev (fun i ↦ g (i + j)) (k :: m) = g j ^ k * mev (fun i ↦ g (i + (j + 1))) m := by
  simp only [mev, zero_add]
  congr 2
  funext i
  congr 1
  omega

lemma mred_val (rl : Rel) (g : ℕ → E) (hrl : RelOK g rl) : ∀ (m : List ℕ) (j : ℕ),
    ((mred rl j m).2.1 : E) * mev (fun i ↦ g (i + j)) (mred rl j m).1 *
      mev g (mred rl j m).2.2 = mev (fun i ↦ g (i + j)) m
  | [], _ => by simp [mred, mev]
  | k :: m, j => by
    have ih := mred_val rl g hrl m (j + 1)
    unfold mred
    split
    · next n c mm hrc =>
      split_ifs with hn
      · simp only [mev_cons0, mev_mmul, mev_mpow, mev_shift]
        have hg := hrl j n c mm hrc hn
        have hk : g j ^ k = g j ^ (k % n) * ((c : E) * mev g mm) ^ (k / n) := by
          conv_lhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hg]
        rw [hk, ← ih]
        push_cast
        ring_nf
      · simp only [mev_cons0, mev_shift, ← ih]
        ring_nf
    · simp only [mev_cons0, mev_shift, ← ih]
      ring_nf

lemma pev_redP (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl) (p : Pol) :
    pev g (redP rl p) = pev g p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [redP, List.map_cons] at ih ⊢
    have h := mred_val rl g hrl t.1 0
    simp only [add_zero] at h
    rw [pev_cons, pev_cons, ih, ← h, mev_mmul]
    push_cast
    ring

lemma pev_clean (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl) (p : Pol) :
    pev g (clean rl p) = pev g p := by
  have h1 : ∀ p : Pol, pev g (p.foldr ins []) = pev g p := by
    intro p
    induction p with
    | nil => rfl
    | cons t p ih =>
      rw [List.foldr_cons, pev_ins, ih, pev_cons]
      ring
  have h2 : ∀ p : Pol, pev g (p.filter fun t ↦ t.2 ≠ 0) = pev g p := by
    intro p
    induction p with
    | nil => rfl
    | cons t p ih =>
      rw [List.filter_cons]
      split_ifs with h
      · rw [pev_cons, pev_cons, ih]
      · simp only [ne_eq, decide_eq_true_eq, not_not] at h
        rw [ih, pev_cons, h]
        simp
  unfold clean
  rw [h2, h1, pev_redP g rl hrl]

lemma pev_single (g : ℕ → E) (m : List ℕ) (c : ℚ) : pev g [(m, c)] = (c : E) * mev g m := by
  simp [pev]

lemma aIdx_getD (u : UE) : ∀ (A : List UE) (i : ℕ), aIdx u A = some i →
    A.getD i (.cst 0) = u
  | [], i, h => by simp [aIdx] at h
  | a :: A, i, h => by
    unfold aIdx at h
    split_ifs at h with ha
    · obtain rfl := Option.some.inj h
      simpa using ha
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using aIdx_getD u A j hj

variable (x : E) (ρ : UE → E) (A : List UE) (f : ℕ → Bool) (rl : Rel)

/-- The value of the atom `i`. -/
noncomputable def gA (i : ℕ) : E := UE.val x ρ (A.getD i (.cst 0))

lemma atomNF_val (u : UE) (r : Pol × List ℕ) (h : atomNF A u = some r) :
    nzM f r.2 = true ∧ UE.val x ρ u = pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2)⁻¹ := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨by simp [nzM], ?_⟩
  simp only [pev_single, mev_amono, mev, inv_one, mul_one, Rat.cast_one, one_mul, gA,
    aIdx_getD u A i hi]

lemma nf_val (hf : ∀ i, f i = true → gA x ρ A i ≠ 0)
    (hrl : RelOK (gA x ρ A) rl) :
    ∀ (e : UE) (r : Pol × List ℕ), nf A f rl e = some r →
      nzM f r.2 = true ∧ UE.val x ρ e = pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2)⁻¹
  | .x, r, h => atomNF_val x ρ A f _ r h
  | .root n a, r, h => atomNF_val x ρ A f _ r h
  | .exp a, r, h => atomNF_val x ρ A f _ r h
  | .log a, r, h => atomNF_val x ρ A f _ r h
  | .atan a, r, h => atomNF_val x ρ A f _ r h
  | .cst q, r, h => by
    obtain rfl := Option.some.inj h
    simp [nzM, pev_single, mev, UE.val]
  | .add a b, r, h => by
    simp only [nf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r₁, h₁, s, h₂, rfl⟩ := h
    obtain ⟨n₁, v₁⟩ := nf_val hf hrl a r₁ h₁
    obtain ⟨n₂, v₂⟩ := nf_val hf hrl b s h₂
    have m₁ := mev_ne_zero _ f (gA x ρ A) hf n₁
    have m₂ := mev_ne_zero _ f (gA x ρ A) hf n₂
    refine ⟨nzM_mmul _ _ f n₁ n₂, ?_⟩
    simp only [addRF, pev_clean _ rl hrl, pev_append, pev_pmul, pev_single, mev_mmul, UE.val,
      v₁, v₂,
      Rat.cast_one, one_mul]
    field_simp
  | .mul a b, r, h => by
    simp only [nf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r₁, h₁, s, h₂, rfl⟩ := h
    obtain ⟨n₁, v₁⟩ := nf_val hf hrl a r₁ h₁
    obtain ⟨n₂, v₂⟩ := nf_val hf hrl b s h₂
    refine ⟨nzM_mmul _ _ f n₁ n₂, ?_⟩
    simp only [pev_clean _ rl hrl, pev_pmul, mev_mmul, UE.val, v₁, v₂, mul_inv]
    ring
  | .neg a, r, h => by
    obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n₁, v₁⟩ := nf_val hf hrl a r₁ h₁
    refine ⟨n₁, ?_⟩
    simp only [pev_pneg, UE.val, v₁]
    ring
  | .inv a, r, h => by
    obtain ⟨r₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n₁, v₁⟩ := nf_val hf hrl a r₁ h₁
    have hc := pev_clean (gA x ρ A) rl hrl r₁.1
    unfold invRF at h₂
    split at h₂
    · next hcl =>
      obtain rfl := Option.some.inj h₂
      rw [hcl, pev_nil] at hc
      refine ⟨by simp [nzM], ?_⟩
      simp [UE.val, v₁, ← hc, pev_nil]
    · next m c hcl =>
      split_ifs at h₂ with hm
      obtain rfl := Option.some.inj h₂
      rw [hcl, pev_single] at hc
      refine ⟨hm, ?_⟩
      simp only [UE.val, v₁, ← hc, pev_single, Rat.cast_inv, mul_inv, inv_inv]
      ring
    · simp at h₂

lemma propOK_val (hrl : RelOK (gA x ρ A) rl)
    (r s : Pol × List ℕ) (h : propOK rl r s = true) (hr : mev (gA x ρ A) r.2 ≠ 0)
    (hs : mev (gA x ρ A) s.2 ≠ 0) : ∃ q : ℚ,
      pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2)⁻¹ =
        q * (pev (gA x ρ A) s.1 * (mev (gA x ρ A) s.2)⁻¹) := by
  unfold propOK at h
  simp only [decide_eq_true_eq] at h
  refine ⟨ratio rl (pmul r.1 [(s.2, 1)]) (pmul s.1 [(r.2, 1)]), ?_⟩
  set q := ratio rl (pmul r.1 [(s.2, 1)]) (pmul s.1 [(r.2, 1)])
  have h0 := pev_clean (gA x ρ A) rl hrl
    (pmul r.1 [(s.2, 1)] ++ pneg (pscale q (pmul s.1 [(r.2, 1)])))
  rw [h, pev_nil, pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_single,
    pev_single] at h0
  push_cast at h0
  field_simp
  linear_combination -h0

lemma rootRel_val (hf : ∀ i, f i = true → gA x ρ A i ≠ 0) (u : UE) (n : ℕ) (c : ℚ)
    (m : List ℕ) (h : rootRel A f u = some (n, c, m)) :
    ∃ a, u = .root n a ∧ UE.val x ρ a = c * mev (gA x ρ A) m := by
  have h0 : RelOK (gA x ρ A) rl0 := fun i n c m h ↦ by simp [rl0] at h
  unfold rootRel at h
  split at h
  · next n' a =>
    split_ifs at h with hn
    split at h
    · next P hP =>
      obtain ⟨_, v⟩ := nf_val x ρ A f rl0 hf h0 a _ hP
      have hc := pev_clean (gA x ρ A) rl0 h0 P
      simp only [mev, inv_one, mul_one] at v
      split at h
      · next hcl =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hcl, pev_nil] at hc
        exact ⟨a, rfl, by rw [v, ← hc]; simp⟩
      · next m' c' hcl =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hcl, pev_single] at hc
        exact ⟨a, rfl, by rw [v, ← hc]⟩
      · simp at h
    · simp at h
  · simp at h

end Sem

end LD

section SemD

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

/-- **The symbolic derivative is the derivative.** -/
lemma dUE_val (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ (m d : UE),
    (∀ n ∈ m.nodes, n ∈ e.nodes) → dUE m = some d → UE.val x ρ d = (UE.val x ρ m)′
  | .x, d, _, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, hx]
  | .cst q, d, _, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, Differential.deriv_ratCast_L]
  | .add a b, d, hm, h => by
    simp only [dUE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨da, ha, db, hb, rfl⟩ := h
    simp only [UE.val, map_add,
      dUE_val hR hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha,
      dUE_val hR hx b db (fun n hn ↦ hm n (List.mem_append_right _ hn)) hb]
  | .mul a b, d, hm, h => by
    simp only [dUE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨da, ha, db, hb, rfl⟩ := h
    simp only [UE.val, Derivation.leibniz, smul_eq_mul,
      dUE_val hR hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha,
      dUE_val hR hx b db (fun n hn ↦ hm n (List.mem_append_right _ hn)) hb]
    ring
  | .neg a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, map_neg, dUE_val hR hx a da hm ha]
  | .inv a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, Derivation.leibniz_inv, smul_eq_mul, dUE_val hR hx a da hm ha]
    ring
  | .exp a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem : UE.exp a ∈ e.nodes := hm _ (by simp [UE.nodes])
    simp only [UE.val, (hR.2.1 a hmem).1,
      dUE_val hR hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .log a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem : UE.log a ∈ e.nodes := hm _ (by simp [UE.nodes])
    simp only [UE.val, (hR.2.2.1 a hmem).1, div_eq_mul_inv,
      dUE_val hR hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .atan a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem : UE.atan a ∈ e.nodes := hm _ (by simp [UE.nodes])
    simp only [UE.val, (hR.2.2.2.1 a hmem).1, div_eq_mul_inv, Rat.cast_one, pow_two,
      dUE_val hR hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .root n a, d, hm, h => by
    unfold dUE at h
    split_ifs at h with hn
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem : UE.root n a ∈ e.nodes := hm _ (by simp [UE.nodes])
    have h1 := hR.1 n a hmem
    have hd := dUE_val hR hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha
    simp only [UE.val, Rat.cast_natCast, hd]
    set r := ρ (.root n a)
    rw [← h1]
    by_cases hr : r = 0
    · rw [hr, map_zero]
      simp
    · rw [Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul]
      have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring

lemma x_ne_zero (hx : x′ = 1) : x ≠ 0 := by
  intro h0
  have : (x : E)′ = 0 := by rw [h0, map_zero]
  rw [hx] at this
  exact one_ne_zero this

lemma nzAt_ne (hR : Realizes x ρ e) (hx : x′ = 1) (u : UE) (hu : u = .x ∨ u ∈ e.nodes)
    (h : LD.nzAt u = true) : UE.val x ρ u ≠ 0 := by
  cases u with
  | x => exact x_ne_zero x hx
  | exp a =>
    rcases hu with hu | hu
    · cases hu
    · exact (hR.2.1 a hu).2
  | root n a =>
    rcases hu with hu | hu
    · cases hu
    · simp only [LD.nzAt, Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : UE.val x ρ a ≠ 0 := by
        rcases LD.nzRad_spec a h.2 with rfl | ⟨b, rfl⟩ | ⟨c, rfl, hc⟩
        · exact x_ne_zero x hx
        · exact (hR.2.1 b (nodes_sub e _ hu _ (by simp [UE.nodes]))).2
        · simpa [UE.val] using hc
      intro h0
      have h1 := hR.1 n a hu
      simp only [UE.val] at h0
      rw [h0, zero_pow h.1.ne'] at h1
      exact ha h1.symm
  | cst _ => simp [LD.nzAt] at h
  | add _ _ => simp [LD.nzAt] at h
  | mul _ _ => simp [LD.nzAt] at h
  | neg _ => simp [LD.nzAt] at h
  | inv _ => simp [LD.nzAt] at h
  | log _ => simp [LD.nzAt] at h
  | atan _ => simp [LD.nzAt] at h

lemma invS_val (b : UE) (p : UE × UE) (hp : p ∈ LD.invS b) :
    (∀ n ∈ p.2.nodes, n ∈ b.nodes) ∧ (UE.val x ρ b)⁻¹ = UE.val x ρ p.1 * (UE.val x ρ p.2)⁻¹ := by
  cases b <;> simp only [LD.invS, List.mem_cons, or_false, List.not_mem_nil] at hp
  next b₁ b₂ =>
  rcases hp with rfl | rfl
  · exact ⟨fun n hn ↦ List.mem_append_right _ hn, by simp only [UE.val, mul_inv]⟩
  · exact ⟨fun n hn ↦ List.mem_append_left _ hn, by simp only [UE.val, mul_inv]; ring⟩

lemma splits_val : ∀ (t : UE) (p : UE × UE), p ∈ LD.splits t →
    (∀ n ∈ p.2.nodes, n ∈ t.nodes) ∧ UE.val x ρ t = UE.val x ρ p.1 * (UE.val x ρ p.2)⁻¹
  | .inv b, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨fun n hn ↦ hn, by simp [UE.val]⟩
    · exact invS_val x ρ b p hp
  | .mul l r, p, hp => by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := splits_val r p' hp'
      exact ⟨fun n hn ↦ List.mem_append_right _ (h1 n hn), by simp only [UE.val, h2]; ring⟩
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := splits_val l p' hp'
      exact ⟨fun n hn ↦ List.mem_append_left _ (h1 n hn), by simp only [UE.val, h2]; ring⟩
  | .x, _, hp | .cst _, _, hp | .add _ _, _, hp | .neg _, _, hp
  | .root _ _, _, hp | .exp _, _, hp | .log _, _, hp | .atan _, _, hp => by
    simp [LD.splits] at hp

/-- `q B′/B` has an elementary integral. -/
lemma hei_logDeriv (q : ℚ) (B : E) : HasElementaryIntegral ((q : E) * (B′ * B⁻¹)) := by
  by_cases hB : B = 0
  · have : (q : E) * (B′ * B⁻¹) = (0 : E)′ := by simp [hB]
    rw [this]
    exact hasElementaryIntegral_of_deriv _
  · have h := hasElementaryIntegral_of_liouville_form (0 : E) [((q : E), B)]
      (by
        intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨Differential.deriv_ratCast_L q, hB⟩)
    simpa [logDeriv, div_eq_mul_inv] using h

lemma ldPair_hei (hR : Realizes x ρ e) (hx : x′ = 1) (p : UE × UE)
    (hp : ∀ n ∈ p.2.nodes, n ∈ e.nodes) (h : LD.ldPair (.x :: e.nodes) p = true) :
    HasElementaryIntegral (UE.val x ρ p.1 * (UE.val x ρ p.2)⁻¹) := by
  set A : List UE := .x :: e.nodes
  have hmemA : ∀ i, A.getD i (.cst 0) = .cst 0 ∨ A.getD i (.cst 0) ∈ A := by
    intro i
    by_cases hl : i < A.length
    · right
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    · left
      exact List.getD_eq_default _ _ (by omega)
  have hf : ∀ i, LD.nzA A i = true → LD.gA x ρ A i ≠ 0 := by
    intro i hi
    rcases hmemA i with h0 | h0
    · simp only [LD.nzA, h0] at hi
      simp [LD.nzAt] at hi
    · refine nzAt_ne x ρ hR hx _ ?_ hi
      simpa [A] using h0
  have hrl : LD.RelOK (LD.gA x ρ A) (LD.relA A (LD.nzA A)) := by
    intro i n c m h hn
    obtain ⟨a, hu, hv⟩ := LD.rootRel_val x ρ A _ hf _ n c m h
    have hmem : UE.root n a ∈ e.nodes := by
      rcases hmemA i with h0 | h0
      · rw [h0] at hu
        cases hu
      · rw [hu] at h0
        rcases List.mem_cons.mp h0 with h0 | h0
        · cases h0
        · exact h0
    simp only [LD.gA, hu, UE.val]
    rw [hR.1 n a hmem, hv]
  unfold LD.ldPair at h
  split at h
  · next d hd =>
    split at h
    · next r s hr hs =>
      obtain ⟨n₁, v₁⟩ := LD.nf_val x ρ A _ _ hf hrl _ r hr
      obtain ⟨n₂, v₂⟩ := LD.nf_val x ρ A _ _ hf hrl d s hs
      obtain ⟨q, hq⟩ := LD.propOK_val x ρ A _ hrl r s h (LD.mev_ne_zero _ _ _ hf n₁)
        (LD.mev_ne_zero _ _ _ hf n₂)
      have hdv := dUE_val x ρ hR hx p.2 d hp hd
      rw [v₁, hq, ← v₂, hdv, mul_assoc]
      exact hei_logDeriv q _
    · simp at h
  · simp at h

lemma ldTerm_hei (hR : Realizes x ρ e) (hx : x′ = 1) (t : UE) (ht : ∀ n ∈ t.nodes, n ∈ e.nodes)
    (h : LD.ldTerm (.x :: e.nodes) t = true) : HasElementaryIntegral (UE.val x ρ t) := by
  unfold LD.ldTerm at h
  rcases Bool.or_eq_true_iff.mp h with h' | h'
  · exact expPoly_hei x hx (termL_expPoly x ρ hR hx t ht h')
  obtain ⟨p, hp, hpp⟩ := List.any_eq_true.mp h'
  obtain ⟨h1, h2⟩ := splits_val x ρ t p hp
  rw [h2]
  exact ldPair_hei x ρ hR hx p (fun n hn ↦ ht n (h1 n hn)) hpp

lemma ldSum_hei (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ (t : UE), (∀ n ∈ t.nodes, n ∈ e.nodes) →
    LD.ldSum (.x :: e.nodes) t = true → HasElementaryIntegral (UE.val x ρ t)
  | .add a b, ht, h => by
    simp only [LD.ldSum, Bool.and_eq_true] at h
    exact (ldSum_hei hR hx a (fun n hn ↦ ht n (List.mem_append_left _ hn)) h.1).add
      (ldSum_hei hR hx b (fun n hn ↦ ht n (List.mem_append_right _ hn)) h.2)
  | .neg a, ht, h => by
    simp only [LD.ldSum] at h
    have := (ldSum_hei hR hx a ht h).const_mul (-1) (by simp)
    simpa [UE.val] using this
  | .x, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)
  | .cst _, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)
  | .mul _ _, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)
  | .inv _, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)
  | .root _ _, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)
  | .exp _, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)
  | .log _, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)
  | .atan _, ht, h => ldTerm_hei x ρ hR hx _ ht (by simpa [LD.ldSum] using h)

end SemD

/-- **Sums of logarithmic derivatives `q D′/D` (formally) and of exponential polynomials:
elementary.** -/
def ldDecide (e : UE) : Option Bool := if LD.ldSum (.x :: e.nodes) e then some true else none

theorem ldDecide_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : ldDecide e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold ldDecide at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  exact ⟨fun _ ↦ ldSum_hei x ρ hR hx e (fun _ hn ↦ hn) ht, fun _ ↦ rfl⟩

/-- **The same with sines and cosines of `b`**, read through `exp(i b)`. -/
def tDecideLD (b : UE) (e : UT) : Option Bool := runTrigG ldDecide b e

theorem tDecideLD_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecideLD b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec ldDecide (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ _ _ x' ρ' hx' hR' _ ↦
    ldDecide_spec e₀ ans h x' ρ' hx' hR') b e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
