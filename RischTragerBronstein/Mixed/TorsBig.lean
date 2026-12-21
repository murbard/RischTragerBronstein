import RischTragerBronstein.Algebraic.SupLogAlgo

/-!
# A torsion oracle for residue divisors of large degree (a192)

The front ends of `Mixed/SupFrontK2.lean` gave no answer when a residue divisor had degree above
`divCap`: every test of the ordinary oracles is a linear system over the field with at least that
many unknowns. `TorsBig F` carries an oracle for those divisors **with its proof** (`TorsSpecN`);
the default instance answers nothing, the instance over a number field
(`Mixed/TorsNegProp.lean`) proves non-torsion by the group law modulo primes
(`Mixed/TorsNeg.lean`).

* `torsSel cap tbl big small`: `big` (through a table of its values) on the divisors of degree
  above `cap`, `small` on the others; **`torsSel_spec`**.
-/

open Polynomial CPoly

namespace Sup

/-- **An oracle for the residue divisors of large degree, with its proof.** -/
class TorsBig (F : Type*) [Field F] [DecidableEq F] where
  /-- the oracle of the curve `yⁿ = f` -/
  tors : CPoly F → ℕ → List (F × F × ℕ) → Option (Option ℕ)
  /-- it is a torsion oracle -/
  spec : ∀ (f : CPoly F) (n : ℕ), Squarefree (toPoly f) → Nat.Coprime n (f.length - 1) →
    TorsSpecN f n (tors f n)

/-- The oracle without answers. -/
lemma torsSpecN_none {F : Type*} [Field F] (f : CPoly F) (n : ℕ) :
    TorsSpecN f n (fun _ ↦ none) :=
  fun _ _ _ _ _ _ ↦ ⟨fun _ h ↦ (by cases h), fun h ↦ (by cases h)⟩

instance (priority := low) torsBigNone (F : Type*) [Field F] [DecidableEq F] : TorsBig F :=
  ⟨fun _ _ _ ↦ none, fun f n _ _ ↦ torsSpecN_none f n⟩

section Sel

variable {F : Type*} [Field F] [DecidableEq F]

/-- The values of an oracle on a list of divisors. -/
def bigTbl (big : List (F × F × ℕ) → Option (Option ℕ)) (ls : List (List (F × F × ℕ))) :
    List (List (F × F × ℕ) × Option (Option ℕ)) :=
  ls.map fun l ↦ (l, big l)

/-- The value of the table for `l`, else `big l`. -/
def tblVal (tbl : List (List (F × F × ℕ) × Option (Option ℕ)))
    (big : List (F × F × ℕ) → Option (Option ℕ)) (l : List (F × F × ℕ)) : Option (Option ℕ) :=
  match tbl.find? fun e ↦ decide (e.1 = l) with
  | some e => e.2
  | none => big l

lemma tblVal_eq (big : List (F × F × ℕ) → Option (Option ℕ)) (ls : List (List (F × F × ℕ)))
    (l : List (F × F × ℕ)) : tblVal (bigTbl big ls) big l = big l := by
  unfold tblVal
  split
  · rename_i e he
    have h1 := List.find?_some he
    have h2 := List.mem_of_find?_eq_some he
    obtain ⟨l', -, rfl⟩ := List.mem_map.mp h2
    have h3 : l' = l := by simpa using h1
    rw [h3]
  · rfl

/-- **The oracle `big` on the divisors of degree above `cap`, `small` on the others.** -/
def torsSel (cap : ℕ) (tbl : List (List (F × F × ℕ) × Option (Option ℕ)))
    (big small : List (F × F × ℕ) → Option (Option ℕ)) (l : List (F × F × ℕ)) :
    Option (Option ℕ) :=
  if cap < (l.map fun q ↦ q.2.2).sum then tblVal tbl big l else small l

theorem torsSel_spec {f : CPoly F} {n : ℕ} (cap : ℕ) (ls : List (List (F × F × ℕ)))
    {big small : List (F × F × ℕ) → Option (Option ℕ)} (hb : TorsSpecN f n big)
    (hs : TorsSpecN f n small) : TorsSpecN f n (torsSel cap (bigTbl big ls) big small) := by
  intro r α β mq hv hinj
  unfold torsSel
  split_ifs
  · rw [tblVal_eq]
    exact hb r α β mq hv hinj
  · exact hs r α β mq hv hinj

/-- The values of an oracle along a list of divisors, up to the first answer "not torsion". -/
def bigTblUntil (big : List (F × F × ℕ) → Option (Option ℕ)) :
    List (List (F × F × ℕ)) → List (List (F × F × ℕ) × Option (Option ℕ))
  | [] => []
  | l :: ls =>
    let r := big l
    (l, r) :: (if r == some none then [] else bigTblUntil big ls)

lemma bigTblUntil_mem (big : List (F × F × ℕ) → Option (Option ℕ)) :
    ∀ (ls : List (List (F × F × ℕ))), ∀ e ∈ bigTblUntil big ls, e.2 = big e.1
  | [], e, he => by cases he
  | l :: ls, e, he => by
    unfold bigTblUntil at he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · split_ifs at he
      · cases he
      · exact bigTblUntil_mem big ls e he

/-- The value of the table for `l`; no answer for a divisor that is not in it. -/
def tblOnly (tbl : List (List (F × F × ℕ) × Option (Option ℕ))) (l : List (F × F × ℕ)) :
    Option (Option ℕ) :=
  match tbl.find? fun e ↦ decide (e.1 = l) with
  | some e => e.2
  | none => none

/-- **A table of values of an oracle is an oracle.** -/
theorem tblOnly_spec {f : CPoly F} {n : ℕ} {big : List (F × F × ℕ) → Option (Option ℕ)}
    (hb : TorsSpecN f n big) (tbl : List (List (F × F × ℕ) × Option (Option ℕ)))
    (htbl : ∀ e ∈ tbl, e.2 = big e.1) : TorsSpecN f n (tblOnly tbl) := by
  intro r α β mq hv hinj
  unfold tblOnly
  split
  · rename_i e he
    have h1 := List.find?_some he
    have h2 := List.mem_of_find?_eq_some he
    have h3 : e.1 = gammaL α β mq 1 := by simpa using h1
    rw [htbl e h2, h3]
    exact hb r α β mq hv hinj
  · exact ⟨fun _ h ↦ (by cases h), fun h ↦ (by cases h)⟩

/-- **`torsSel` on a table of values.** -/
theorem torsSel_spec' {f : CPoly F} {n : ℕ} (cap : ℕ)
    {big small : List (F × F × ℕ) → Option (Option ℕ)} (hb : TorsSpecN f n big)
    (hs : TorsSpecN f n small) (tbl : List (List (F × F × ℕ) × Option (Option ℕ)))
    (htbl : ∀ e ∈ tbl, e.2 = big e.1) : TorsSpecN f n (torsSel cap tbl big small) := by
  intro r α β mq hv hinj
  unfold torsSel
  split_ifs
  · have : tblVal tbl big (gammaL α β mq 1) = big (gammaL α β mq 1) := by
      unfold tblVal
      split
      · rename_i e he
        have h1 := List.find?_some he
        have h3 : e.1 = gammaL α β mq 1 := by simpa using h1
        rw [htbl e (List.mem_of_find?_eq_some he), h3]
      · rfl
    rw [this]
    exact hb r α β mq hv hinj
  · exact hs r α β mq hv hinj

end Sel

end Sup
