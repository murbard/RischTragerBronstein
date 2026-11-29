import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# The first value of a sequence of options, with one evaluation per index

`firstSome f h` is `(f (Nat.find h)).get _`, computed by a single pass (`firstSome_eq`): the
definitions by `Nat.find` evaluate `f` once more at the index found.
-/

/-- The search from the index `N`. -/
def firstSomeAux {α : Type*} (f : ℕ → Option α) (h : ∃ N, (f N).isSome = true) (N : ℕ)
    (hN : ∀ m < N, (f m).isSome = false) : {a : α // f (Nat.find h) = some a} :=
  match hf : f N with
  | some a => ⟨a, by
      have h1 : Nat.find h = N := by
        refine le_antisymm (Nat.find_min' h (by rw [hf]; rfl)) ?_
        by_contra hlt
        push_neg at hlt
        have := hN _ hlt
        rw [Nat.find_spec h] at this
        cases this
      rw [h1, hf]⟩
  | none => firstSomeAux f h (N + 1) fun m hm ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact hN m hm
      · rw [hf]; rfl
termination_by Nat.find h - N
decreasing_by
  have hlt : N < Nat.find h := by
    by_contra hge
    push_neg at hge
    rcases Nat.lt_or_eq_of_le hge with hlt | heq
    · have := hN _ hlt
      rw [Nat.find_spec h] at this
      cases this
    · have := Nat.find_spec h
      rw [heq, hf] at this
      cases this
  omega

/-- **The first value of `f`.** -/
def firstSome {α : Type*} (f : ℕ → Option α) (h : ∃ N, (f N).isSome = true) : α :=
  (firstSomeAux f h 0 fun m hm ↦ absurd hm (Nat.not_lt_zero m)).1

lemma firstSome_spec {α : Type*} (f : ℕ → Option α) (h : ∃ N, (f N).isSome = true) :
    f (Nat.find h) = some (firstSome f h) :=
  (firstSomeAux f h 0 fun m hm ↦ absurd hm (Nat.not_lt_zero m)).2

lemma firstSome_eq {α : Type*} (f : ℕ → Option α) (h : ∃ N, (f N).isSome = true) :
    firstSome f h = (f (Nat.find h)).get (Nat.find_spec h) := by
  apply Option.some.inj
  rw [Option.some_get]
  exact (firstSome_spec f h).symm
