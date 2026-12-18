import RischTragerBronstein.Algebraic.SupModRank
import RischTragerBronstein.Algebraic.SupColsFast
import RischTragerBronstein.Algebraic.SupKerNF

/-!
# The torsion search with the modular rank test first

`torsSearch f n bound` asks `supPrincipalC` (one linear system over the field `K`) for
`N = 1, …, bound`; over a number field of degree 6–8 the elimination (`rankFull`) dominates when
`N Γ` is not principal, the usual case. `torsSearchK tbl` first reduces the columns at the
reductions of the table `tbl = redTbl redAt ps` (the first three primes of `ps` with a reduction,
computed once per search: `redAt` itself searches a root of `M` modulo `p`), a164's `modFull`
test: if the reduced columns are independent over `𝔽_p`, there is no relation
(`nullSearch_eq_none_of_modFull`) and the exact elimination is skipped. When the modular tests find a dependency, a proposer `ker`
(untrusted: `KerNF.kerNF`, multimodular over `ℚ[θ]/(M)`) gives the coefficients of a relation,
checked over `K` (`relOK`: `∑ cᵢ colᵢ = 0`, some `cᵢ ≠ 0`, `nullSearch_isSome_of_relOK`); only
when neither answers does the exact search run. With valid reductions the two searches are equal
(`torsSearchK_eq`), so `torsSearchK_spec` is `torsSearch_spec`.
-/

open Polynomial CPoly

namespace Sup

variable {K : Type*} [Field K] [DecidableEq K]

/-- The first `k` primes of `ps` with a reduction, and the reductions. -/
def redTblAux (redAt : (p : ℕ) → Option (RedFns p K)) :
    ℕ → List ℕ → List ((p : ℕ) × Option (RedFns p K))
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, p :: ps =>
    match redAt p with
    | some R => ⟨p, some R⟩ :: redTblAux redAt k ps
    | none => redTblAux redAt (k + 1) ps

/-- The reductions at the primes `ps`, computed once (data, not a function: `torsSearchK` asks
for them at every order): the first three primes of `ps` with a reduction. -/
def redTbl (redAt : (p : ℕ) → Option (RedFns p K)) (ps : List ℕ) :
    List ((p : ℕ) × Option (RedFns p K)) :=
  redTblAux redAt 3 ps

/-- Every entry of the table is a value of `redAt`. -/
def TblOK (redAt : (p : ℕ) → Option (RedFns p K)) (tbl : List ((p : ℕ) × Option (RedFns p K))) :
    Prop :=
  ∀ e ∈ tbl, e.2 = redAt e.1

lemma redTblAux_ok (redAt : (p : ℕ) → Option (RedFns p K)) :
    ∀ (k : ℕ) (ps : List ℕ), TblOK redAt (redTblAux redAt k ps)
  | 0, _ => by intro e he; simp [redTblAux] at he
  | _ + 1, [] => by intro e he; simp [redTblAux] at he
  | k + 1, p :: ps => by
    intro e he
    simp only [redTblAux] at he
    split at he
    · rename_i R hR
      rcases List.mem_cons.mp he with rfl | he
      · exact hR.symm
      · exact redTblAux_ok redAt k ps e he
    · exact redTblAux_ok redAt (k + 1) ps e he

lemma redTbl_ok (redAt : (p : ℕ) → Option (RedFns p K)) (ps : List ℕ) :
    TblOK redAt (redTbl redAt ps) :=
  redTblAux_ok redAt 3 ps

/-- Some entry of the table with a reduction at which the columns are independent. -/
def modAny (tbl : List ((p : ℕ) × Option (RedFns p K))) (cols : List (CPoly K)) : Bool :=
  tbl.any fun e ↦
    if h : e.1.Prime then
      haveI : Fact e.1.Prime := ⟨h⟩
      match e.2 with
      | some R => modFull R cols
      | none => false
    else false

theorem nullSearch_eq_none_of_modAny (redAt : (p : ℕ) → Option (RedFns p K))
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (tbl : List ((p : ℕ) × Option (RedFns p K))) (htbl : TblOK redAt tbl)
    (cols : List (CPoly K)) (h : modAny tbl cols = true) :
    nullSearch cols = none := by
  obtain ⟨⟨p, o⟩, hmem, hp⟩ := List.any_eq_true.mp h
  have he : o = redAt p := htbl _ hmem
  simp only at hp
  split_ifs at hp with hpr
  have : Fact p.Prime := ⟨hpr⟩
  cases o with
  | none => cases hp
  | some R =>
    obtain ⟨φ, hφ⟩ := hred p R he.symm
    exact nullSearch_eq_none_of_modFull R φ hφ cols hp

/-- `∑ cᵢ vᵢ` in `CPoly`. -/
def lcombK (cs : List K) (vs : List (CPoly K)) : CPoly K :=
  (List.zipWith (fun c v ↦ smul c v) cs vs).foldr add []

lemma toPoly_lcombK : ∀ (cs : List K) (vs : List (CPoly K)), toPoly (lcombK cs vs) = lcomb cs vs
  | [], vs => by simp [lcombK, lcomb]
  | x :: cs, [] => by simp [lcombK, lcomb]
  | x :: cs, v :: vs => by
    have ih := toPoly_lcombK cs vs
    simp only [lcombK, lcomb, List.zipWith_cons_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    rw [toPoly_add, toPoly_smul, ih]

/-- A proposed relation, checked: `∑ cᵢ colᵢ = 0` with some `cᵢ ≠ 0`. -/
def relOK (cols : List (CPoly K)) (cs : List K) : Bool :=
  cs.length == cols.length && cs.any (· != 0) && isZero (lcombK cs cols)

/-- **A checked relation makes the search succeed.** -/
theorem nullSearch_isSome_of_relOK (cols : List (CPoly K)) (cs : List K)
    (h : relOK cols cs = true) : (nullSearch cols).isSome = true := by
  simp only [relOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hl, hnz⟩, h0⟩ := h
  obtain ⟨c, hc, hc0⟩ := List.any_eq_true.mp hnz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hne := nullSearch_complete (RingHom.id K) cols cs hl ⟨j, hl ▸ hj, ?_⟩ ?_
  · exact Option.isSome_iff_ne_none.mpr hne
  · rw [List.getD_eq_getElem _ _ hj]
    simpa using hc0
  · have e : lcombS (RingHom.id K) cs cols = lcomb cs cols := by simp [lcombS, lcomb]
    rw [e, ← toPoly_lcombK]
    exact (isZero_iff _).mp h0

/-- The proposal, checked. -/
def kerOK (ker : List (CPoly K) → Option (List K)) (cols : List (CPoly K)) : Bool :=
  match ker cols with
  | some cs => relOK cols cs
  | none => false

/-- The principality test: the modular rank test first (no relation), then a proposed relation
checked over `K` (a relation), then the exact search. -/
def prinK (tbl : List ((p : ℕ) × Option (RedFns p K)))
    (ker : List (CPoly K) → Option (List K)) (f : CPoly K) (n d : ℕ)
    (Γ : List (K × K × ℕ)) (M : ℕ) : Bool :=
  let cols := colsNH f n d Γ M
  if modAny tbl cols then false
  else if kerOK ker cols then true
  else (nullSearch cols).isSome

theorem prinK_eq (redAt : (p : ℕ) → Option (RedFns p K))
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (tbl : List ((p : ℕ) × Option (RedFns p K))) (htbl : TblOK redAt tbl)
    (ker : List (CPoly K) → Option (List K)) (f : CPoly K) (n d : ℕ)
    (Γ : List (K × K × ℕ)) (M : ℕ) :
    prinK tbl ker f n d Γ M = (supPrincipalC f n d Γ M).isSome := by
  unfold prinK supPrincipalC
  simp only [colsNH_eq]
  split_ifs with h h2
  · rw [nullSearch_eq_none_of_modAny redAt hred tbl htbl _ h]; rfl
  · unfold kerOK at h2
    split at h2
    · exact (nullSearch_isSome_of_relOK _ _ h2).symm
    · cases h2
  · rfl

/-- **`torsSearch` with the modular rank test.** -/
def torsSearchK (tbl : List ((p : ℕ) × Option (RedFns p K)))
    (ker : List (CPoly K) → Option (List K)) (f : CPoly K) (n bound : ℕ) (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  ((List.range bound).find? fun N ↦ prinK tbl ker f n (f.length - 1)
    (l.map fun q ↦ (q.1, q.2.1, (N + 1) * q.2.2)) ((N + 1) * (l.map fun q ↦ q.2.2).sum)).map
    fun N ↦ some (N + 1)

theorem torsSearchK_eq (redAt : (p : ℕ) → Option (RedFns p K))
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (tbl : List ((p : ℕ) × Option (RedFns p K))) (htbl : TblOK redAt tbl)
    (ker : List (CPoly K) → Option (List K)) (f : CPoly K) (n bound : ℕ) :
    torsSearchK tbl ker f n bound = torsSearch f n bound := by
  funext l
  unfold torsSearchK torsSearch
  simp only [prinK_eq redAt hred tbl htbl]

/-- **The search oracle with the modular test is correct.** -/
theorem torsSearchK_spec [CharZero K] (redAt : (p : ℕ) → Option (RedFns p K))
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ps : List ℕ) (ker : List (CPoly K) → Option (List K)) (f : CPoly K) {n : ℕ} (hn : 0 < n)
    (bound : ℕ) : TorsSpecN f n (torsSearchK (redTbl redAt ps) ker f n bound) := by
  rw [torsSearchK_eq redAt hred _ (redTbl_ok redAt ps)]
  exact torsSearch_spec f hn bound

/-- The primes of the modular rank test. -/
def redPs : List ℕ := [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069]

end Sup
