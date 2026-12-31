/-
(a259, round 13) **No verdict without a theorem.**

The command-line tool prints the words `elementary` / `not elementary` on a line of their own
(the answer line read by `scripts/bench.py`). The rule of the project: such a line is printed
only when the answer names the theorem that covers it (a line `[certified …]`), or states the
change of variable made by the tool (`[after the change of variable …]`), or states in words the
unverified reading that the theorem cited is applied to (`[unverified reading: …]`).

`a259Gate` enforces the rule on the final list of answer lines, whatever route produced it:
an answer with a verdict line and none of these lines loses its verdict lines and starts with a
refusal (`unsupported: …`). `a259Gate_spec` proves that a verdict line in the output of the gate
implies a tag line in its input.
-/

namespace RTB.CLI

/-- The first words of the lines that name the theorem behind a verdict, or state the change of
variable or the unverified reading it is applied after. -/
def a259TagPrefixes : List String :=
  ["[certified", "[after the change of variable", "[unverified reading"]

/-- Is the line one of the tag lines of an answer (at the top level of the answer: the lines of
the sub-answers are indented)? -/
def a259IsTag (l : String) : Bool :=
  a259TagPrefixes.any fun (p : String) ↦ l.startsWith p

/-- Is the line a verdict line (at the top level of the answer)? -/
def a259IsVerdict (l : String) : Bool :=
  l.startsWith "elementary" || l.startsWith "not elementary"

/-- Does the answer carry a tag line? -/
def a259HasTag (ls : List String) : Bool := ls.any a259IsTag

/-- An answer with a verdict line and no tag line. -/
def a259Untagged (ls : List String) : Bool := ls.any a259IsVerdict && !a259HasTag ls

/-- Is the first verdict line of the answer `not elementary`? (The verdict is read from the
first verdict line alone, as the benchmark script does; a later display line does not count.) -/
def a259FirstIsN (ls : List String) : Bool :=
  match ls.find? a259IsVerdict with
  | some l => l.startsWith "not elementary"
  | none => false

/-- An answer with a verdict line whose tag lines only state a change of variable or an
unverified reading made by the tool: no line `[certified …]`. -/
def a259Weak (ls : List String) : Bool :=
  ls.any a259IsVerdict && a259HasTag ls && !ls.any fun (l : String) ↦ l.startsWith "[certified"

/-- **The certified answer first**: `fr` is an answer of the tool whose verdict has no
`[certified …]` line, `q` the answer of the decision routes (the reference decision first). When
`q` has a verdict and a `[certified …]` line it is the answer; when both say `elementary`, the
answer of the tool follows it, indented, for its display. Otherwise `fr`. -/
def a259Prefer (fr q : List String) : List String :=
  if !(q.any a259IsVerdict && q.any fun (l : String) ↦ l.startsWith "[certified") then fr
  else if a259FirstIsN q || a259FirstIsN fr || !fr.any a259IsVerdict then q
  else q ++ ("(the answer of the tool by its own substitutions and readings, which no theorem " ++
    "relates to the input, shown for its display:)") :: fr.map fun (l : String) ↦ "  " ++ l

/-- The gate with the refusal line `r` as a parameter: an answer without a tag line loses its
verdict lines and starts with `r`. -/
def a259GateWith (r : Bool → String) (ls : List String) : List String :=
  if a259HasTag ls then ls
  else if ls.any a259IsVerdict then
    r (a259FirstIsN ls) :: ls.filter fun (l : String) ↦ !a259IsVerdict l
  else ls

/-- The refusal line of the gate (`n`: the unverified computation said `not elementary`). -/
def a259Refusal (n : Bool) : String :=
  "unsupported: no theorem covers this input (the unverified computation of the tool, by the " ++
    "substitutions and readings shown, says: " ++
    (if n then "no elementary antiderivative" else "an elementary antiderivative") ++
    "; that is not a verdict)"

/-- **The gate**: the final answer lines of the tool. -/
def a259Gate (ls : List String) : List String := a259GateWith a259Refusal ls

/-- **A verdict line of the gated answer implies a tag line of the answer**, for every refusal
line that is not itself a verdict line. -/
theorem a259GateWith_spec (r : Bool → String) (hr : ∀ b, a259IsVerdict (r b) = false)
    (ls : List String) (l : String) (hl : l ∈ a259GateWith r ls)
    (hv : a259IsVerdict l = true) : a259HasTag ls = true := by
  unfold a259GateWith at hl
  by_cases h : a259HasTag ls = true
  · exact h
  · rw [if_neg h] at hl
    by_cases h2 : ls.any a259IsVerdict = true
    · rw [if_pos h2] at hl
      rcases List.mem_cons.mp hl with h3 | h3
      · rw [h3, hr] at hv
        exact absurd hv (by simp)
      · have h4 := (List.mem_filter.mp h3).2
        rw [hv] at h4
        exact absurd h4 (by simp)
    · rw [if_neg h2] at hl
      exact absurd (List.any_eq_true.mpr ⟨l, hl, hv⟩) h2

/-- The gate leaves an answer with a tag line unchanged. -/
theorem a259GateWith_tagged (r : Bool → String) (ls : List String) (h : a259HasTag ls = true) :
    a259GateWith r ls = ls := by
  unfold a259GateWith
  rw [if_pos h]

/-- The gate leaves an answer without a verdict line unchanged. -/
theorem a259GateWith_noVerdict (r : Bool → String) (ls : List String)
    (h : ls.any a259IsVerdict = false) : a259GateWith r ls = ls := by
  unfold a259GateWith
  split
  · rfl
  · rw [if_neg (by simp [h])]

/-- The refusal line of the gate is not a verdict line. -/
theorem a259Refusal_notVerdict (b : Bool) : a259IsVerdict (a259Refusal b) = false := by
  cases b <;> simp [a259IsVerdict, a259Refusal]

/-- **No verdict without a tag**: a verdict line among the lines that the tool prints
(`a259Gate ls`) implies that the answer `ls` has a tag line: a line `[certified …]`,
`[after the change of variable …]` or `[unverified reading …]`. -/
theorem a259Gate_spec (ls : List String) (l : String) (hl : l ∈ a259Gate ls)
    (hv : a259IsVerdict l = true) : a259HasTag ls = true :=
  a259GateWith_spec a259Refusal a259Refusal_notVerdict ls l hl hv

end RTB.CLI
