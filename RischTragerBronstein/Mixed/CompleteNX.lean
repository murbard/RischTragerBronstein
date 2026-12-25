import RischTragerBronstein.Mixed.NestAnti221

/-!
# (a236) Totality and the route `nestXDecideN`: what can be proved, and a class without floats

`nestXDecideN` (`Mixed/UnifiedNestEx.lean`) answers *elementary* from a certificate found by a
search. The census of a227 (`notes/totality-census.md`) puts its vectors — all of depth 1, the
route `nestQ` of the tool — outside every class and asks for "a theorem of existence".

**What stands in the way.** At depth 1 the only certificates are the exact derivatives
`f = q F′` without remainder, and the candidates `F` come from `exCands`, which solves a least
squares problem in **floating point** (`solveQ`, `lsq`, `ratioQ`, `evalF`). The operations of
`Float` are opaque to the kernel: no theorem can state that `exCands f` contains anything, for
any `f`. So there is no class of inputs, however small, on which `nestXDecideN` itself can be
proved to answer. What *is* provable is stated here.

1. **The exact domain of depth 1** (`nestXDecideN_one_iff`): `nestXDecideN 1` answers exactly when
   the proposer lists a candidate without remainder that passes the exact check `exROK`; the
   same for the tool's `nestQCert` (`nestQCert_isSome_iff`), hence
   `nestQCert_iff_nestXDecideN_one`: the tool's route answers exactly where `nestXDecideN 1`
   does. At every depth and from every entry, such a candidate suffices
   (`nestXDecideN_of_cand`). The floats are the only unproved part of the existence: the checks
   (`exROK`, `idCheckA`) are exact.

2. **A proposer without floats** (`exCandsX`): the candidates `F = (t/u′) · u` of `candF`, for a
   term `t` of `f` and a node `u`, the factors of `u′` cancelled against equal factors of `t`,
   or against factors proportional to them by the exact identity check (`ratioX`, in place of
   the numerical test `ratioQ`), the others moved to the denominator. In place of the least
   squares, one combination only: when every term of a sum is itself an exact derivative found
   this way, the sum of the antiderivatives (`exSumX`), checked on the whole integrand like any
   candidate. A derivative of a combination of candidates that is not of this kind
   (`exp(x²) x sin(x²)`) is outside. `nestQX` runs the same exact check (`exROKQ`) over them.

3. **The class** `clsNX f := (nestQX f).isSome`, a Boolean function of the input computed in
   exact arithmetic (rational numbers and lists; evaluable by the kernel in principle), and the
   decider `nxDecide := nestQX, else nestQCert`:
   * `nxDecide_total`: on `clsNX`, `nxDecide` answers;
   * `nxDecide_spec`: every answer is the decision (it is *elementary*), in every differential
     field with `x′ = 1` realizing the nodes; `nxCert_spec`: with the antiderivative `q F`;
   * `nxDecide_of_nestXDecideN`: `nxDecide` answers wherever `nestXDecideN 1` does;
   * `clsNX_spec`: on the class the integrand has an elementary integral.

**What the class is, and is not.** `clsNX` is not a syntactic description of a family of
integrands: it is the run of an exact search with an exact check (as `clsXP` of
`Mixed/CompleteXP.lean` runs a decider on its terms of character zero). A syntactic class would
need the *completeness* of the normal form `EX.nf3` on a family of atoms (equal values ⟹ the check
passes), a structure theorem that the library does not have. The gain over the route as it stood
is that existence no longer depends on unverifiable arithmetic: on `clsNX` the answer exists by a
computation the kernel can replay.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

open UE

namespace NE

/-! ### The exact domain of `nestXDecideN` at depth 1 -/

section Dom

variable (D DT : UE → Option Bool)

lemma splitSX_some {r : NE → Option SX} {f : NE} {c : SX} (h : splitSX r f = some c) :
    ∃ e c', r e = some c' := by
  cases f with
  | add a b =>
    obtain ⟨c₁, h₁, -⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨a, c₁, h₁⟩
  | neg a =>
    obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a, c₁, h₁⟩
  | _ => simp [splitSX] at h

/-- From the top, a certificate of depth `n + 1` is an exact derivative, or it contains a
certificate of depth `n`. -/
lemma findSX_top_cases (n : ℕ) (g : NE) (c : SX) (h : findSX D DT (n + 1) true g = some c) :
    (∃ c', exStep (findSX D DT n false) g = some c') ∨
      ∃ e c', findSX D DT n false e = some c' := by
  unfold findSX at h
  split at h
  · next c' h1 => simp at h1
  · split at h
    · next c' h1 => simp at h1
    · split at h
      · next c' h1 => exact Or.inl ⟨c', h1⟩
      · split at h
        · next c' h1 => exact Or.inr (splitSX_some h1)
        · split at h
          · next c' h1 =>
            obtain ⟨g', hg⟩ := findSome_some h1
            obtain ⟨H, hH⟩ := findSome_some hg
            split_ifs at hH with hs
            obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp hH
            exact Or.inr ⟨H, c₁, h₁⟩
          · obtain ⟨f', hf'⟩ := findSome_some h
            split_ifs at hf' with hs
            obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp hf'
            exact Or.inr ⟨f', c₁, h₁⟩

lemma findSX_zero (top : Bool) (e : NE) : findSX D DT 0 top e = none := by
  simp [findSX]

/-- An exact derivative found is an answer of the search, at every depth and from every entry. -/
lemma findSX_of_exStep (n : ℕ) (top : Bool) (g : NE)
    (h : (exStep (findSX D DT n false) g).isSome = true) :
    (findSX D DT (n + 1) top g).isSome = true := by
  unfold findSX
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · next h1 =>
        rw [h1] at h
        cases h

/-- A candidate without remainder that passes the check is an exact derivative found, whatever
decides the remainders. -/
lemma exStep_of_cand (r : NE → Option SX) (g : NE)
    (h : ∃ FR ∈ exCands g, FR.2 = .cst 0 ∧ exROK g FR.1 FR.2 = true) :
    (exStep r g).isSome = true := by
  obtain ⟨FR, hm, h0, hk⟩ := h
  unfold exStep
  rw [List.findSome?_isSome_iff]
  refine ⟨FR, hm, ?_⟩
  rw [if_pos hk, if_pos h0]
  rfl

/-- Without a decider of the remainders, the exact derivatives found are the candidates without
remainder that pass the check. -/
lemma exStep_none_cand (g : NE) (c : SX) (h : exStep (fun _ ↦ none) g = some c) :
    ∃ FR ∈ exCands g, FR.2 = .cst 0 ∧ exROK g FR.1 FR.2 = true := by
  unfold exStep at h
  obtain ⟨FR, hm, hFR⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨FR, hm, ?_⟩
  split_ifs at hFR with h1 h2
  · exact ⟨h2, h1⟩
  · simp at hFR

end Dom

end NE

/-- **The exact domain of `nestXDecideN` at depth 1**: it answers exactly when the proposer
`exCands` (floating point, unverified) lists a candidate without remainder that passes the exact
check `exROK` on the integrand with the inverses split. -/
theorem nestXDecideN_one_iff (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) :
    (nestXDecideN 1 search cert f).isSome = true ↔
      ∃ FR ∈ NE.exCands (NE.push f), FR.2 = .cst 0 ∧ NE.exROK (NE.push f) FR.1 FR.2 = true := by
  unfold nestXDecideN nestXCertN
  rw [Option.isSome_map]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    have h0 : NE.findSX (nestD search cert) nestDT 0 false = fun _ ↦ none := by
      funext e
      exact NE.findSX_zero _ _ false e
    rcases NE.findSX_top_cases (nestD search cert) nestDT 0 (NE.push f) c hc with ⟨c', h1⟩ | ⟨e, c', h1⟩
    · rw [h0] at h1
      exact NE.exStep_none_cand _ c' h1
    · rw [NE.findSX_zero] at h1
      cases h1
  · intro h
    exact NE.findSX_of_exStep _ _ 0 true _ (NE.exStep_of_cand _ _ h)

/-- **A sufficient condition at every depth**: a candidate without remainder that passes the
exact check. (The proposer is the only part of the existence that is not proved.) -/
theorem nestXDecideN_of_cand (n : ℕ) (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE)
    (h : ∃ FR ∈ NE.exCands (NE.push f), FR.2 = .cst 0 ∧ NE.exROK (NE.push f) FR.1 FR.2 = true) :
    (nestXDecideN (n + 1) search cert f).isSome = true := by
  unfold nestXDecideN nestXCertN
  rw [Option.isSome_map]
  exact NE.findSX_of_exStep _ _ n true _ (NE.exStep_of_cand _ _ h)

namespace NE

/-! ### The checks with their ratio answer wherever the checks hold -/

lemma idCheckQ_of {L : List NE} {f F : NE} (h : idCheckA L f F = true) :
    (idCheckQ L f F).isSome = true := by
  unfold idCheckA at h
  unfold idCheckQ
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hf, hF⟩, h⟩ := h
  rw [if_pos (by rw [hf, hF]; rfl)]
  split at h
  · next r s hr hs =>
    rw [hr, hs]
    simp only [Bool.or_eq_true] at h
    by_cases h1 : EX.prop3 (rlN L) r s = true
    · simp only []
      rw [if_pos h1]
      rfl
    · have h2 := h.resolve_left h1
      simp only []
      rw [if_neg h1, if_pos h2]
      rfl
  · cases h

lemma exROKQ_of {f F : NE} (h : exROK f F (.cst 0) = true) : (exROKQ f F).isSome = true := by
  unfold exROK at h
  unfold exROKQ
  split at h
  · next dF hd =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hF, -⟩, hok⟩, hid⟩ := h
    rw [hd]
    simp only []
    rw [if_pos (by rw [hF, hok]; rfl)]
    exact idCheckQ_of hid
  · cases h

/-- **The exact domain of the tool's route `nestQCert`.** -/
theorem nestQCert_isSome_iff (f : NE) :
    (nestQCert f).isSome = true ↔
      ∃ FR ∈ exCands (push f), FR.2 = .cst 0 ∧ exROK (push f) FR.1 FR.2 = true := by
  unfold nestQCert exFindQ
  rw [List.findSome?_isSome_iff]
  constructor
  · rintro ⟨FR, hm, hFR⟩
    refine ⟨FR, hm, ?_⟩
    split_ifs at hFR with h0
    · rw [Option.isSome_map] at hFR
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hFR
      rw [h0]
      exact ⟨rfl, (exROKQ_spec hq).1⟩
    · cases hFR
  · rintro ⟨FR, hm, h0, hk⟩
    refine ⟨FR, hm, ?_⟩
    rw [if_pos h0, Option.isSome_map]
    rw [h0] at hk
    exact exROKQ_of hk

end NE

/-- **The tool's route answers exactly where `nestXDecideN 1` does.** -/
theorem nestQCert_iff_nestXDecideN_one
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) :
    (NE.nestQCert f).isSome = true ↔ (nestXDecideN 1 search cert f).isSome = true := by
  rw [NE.nestQCert_isSome_iff, nestXDecideN_one_iff]

namespace NE

/-! ### A proposer without floats -/

/-- Is the expression a sum? -/
def isSum : NE → Bool
  | .add _ _ => true
  | _ => false

/-- **Exactly `a = r d` for a rational `r ≠ 0`** (the exact counterpart of the numerical test
`ratioQ`): the identity check of the normal forms over the nodes `L`, with its ratio. Tried for
small factors one of which is a sum (`4x + exp x` against `2·2x + exp x`); over no node at all
when the two factors have none. -/
def ratioX (L : List NE) (a d : NE) : Option ℚ :=
  if (isSum a || isSum d) && decide (size a + size d ≤ 60) then
    (idCheckQ (if a.nodes.isEmpty && d.nodes.isEmpty then [] else L) a d).bind fun r ↦
      if r = 0 then none else some r
  else none

/-- One factor `d` of `u′` cancelled against a factor of `t`: an equal one, or one proportional
to it with a rational ratio (`ratioX`). -/
def cancelX (L : List NE) (tf : List NE) (d : NE) : Option (ℚ × List NE) :=
  match tf.findIdx? (· = d) with
  | some i => some (1, tf.eraseIdx i)
  | none =>
    (List.range tf.length).findSome? fun i ↦
      match tf.getD i (.cst 0) with
      | .cst _ => none
      | a => (ratioX L a d).map fun r ↦ (r, tf.eraseIdx i)

/-- `t/u′` as a list of factors: each factor of `u′` cancelled against a factor of `t`
(`cancelX`), or moved to the other side (the exact check decides whether it may be inverted). -/
def divFX (L : List NE) (tf df : List NE) : Option (List NE) :=
  df.foldlM (init := tf) fun acc d ↦
    match d with
    | .cst q => if q = 0 then none else some (.cst q⁻¹ :: acc)
    | _ =>
      match cancelX L acc d with
      | some (r, acc') => some (.cst r :: acc')
      | none =>
        match d with
        | .inv h => some (h :: acc)
        | _ => some (.inv d :: acc)

/-- The candidate `(t/u′) · u` for the node `u` and the term `t`. -/
def candFX (L : List NE) (t u : NE) : Option NE := do
  let du ← dNE u
  let A ← divFX L (facs t) (facs du)
  let F := mkProd (A ++ [u])
  if decide (size F ≤ 120) then some F else none

/-- **The candidates, without floats**: for the terms of `f` (as written, with the common
factors collected, with the products distributed) and the nodes of `f` and their partners, outer
nodes first; at most `k` of them. -/
def exCandsX (k : ℕ) (f : NE) : List NE :=
  let ts0 := expandT 40 f
  let ts := if ts0.length ≤ 40 then ts0 else sumTerms f
  let t1 := (sumTerms f ++ [collect (sumTerms f), collect ts]).eraseDups
  let us := (((cl f.nodes).eraseDups).filter hasX).reverse
  let L := f.nodes.eraseDups
  ((us.flatMap fun u ↦ t1.filterMap fun t ↦ candFX L t u) ++
    (us.flatMap fun u ↦ (ts.take 40).filterMap fun t ↦ candFX L t u)).eraseDups.take k

/-- The first candidate of `exCandsX k f` with `f = q F′`, and `q`. -/
def exFind1 (k : ℕ) (f : NE) : Option (NE × ℚ) :=
  (exCandsX k f).findSome? fun F ↦ (exROKQ f F).map fun q ↦ (F, q)

/-- **A sum, term by term** (in place of the least squares): when every term of the sum `f` is
an exact derivative `tᵢ = qᵢ Fᵢ′` found by `exFind1`, the combination `Σ qᵢ Fᵢ`. A proposal only:
it is checked on the whole of `f` like every other candidate. -/
def exSumX (k : ℕ) (f : NE) : Option NE :=
  let ts := sumTerms f
  if ts.length < 2 then none
  else (ts.mapM fun t ↦ exFind1 k t).map fun l ↦ lincomb (l.map fun (Fq : NE × ℚ) ↦ (Fq.2, Fq.1))

/-- **The exact search**: a single candidate (`exFind1`), else the combination of `exSumX`,
checked by `exROKQ` on `f`. -/
def exFindX (k : ℕ) (f : NE) : Option (NE × ℚ) :=
  (exFind1 k f).orElse fun _ ↦ (exSumX k f).bind fun F ↦ (exROKQ f F).map fun q ↦ (F, q)

/-- Every result of the exact search passed the exact check. -/
lemma exFindX_ok {k : ℕ} {f F : NE} {q : ℚ} (h : exFindX k f = some (F, q)) :
    exROKQ f F = some q := by
  unfold exFindX at h
  rcases h1 : exFind1 k f with _ | c
  · rw [h1] at h
    have h' : (exSumX k f).bind (fun F ↦ (exROKQ f F).map fun q ↦ (F, q)) = some (F, q) := h
    obtain ⟨F', -, hF'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨q', hq', he⟩ := Option.map_eq_some_iff.mp hF'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hq'
  · rw [h1] at h
    have hc : c = (F, q) := Option.some.inj h
    rw [hc] at h1
    unfold exFind1 at h1
    obtain ⟨F', -, hF'⟩ := List.exists_of_findSome?_eq_some h1
    obtain ⟨q', hq', he⟩ := Option.map_eq_some_iff.mp hF'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hq'

/-- **The certificate without floats**: `exFindX` on `f` with the inverses split. -/
def nestQXk (k : ℕ) (f : NE) : Option (NE × ℚ) := exFindX k (push f)

/-- With at most 12 candidates (for the integrand, and for each of its terms). -/
def nestQX (f : NE) : Option (NE × ℚ) := nestQXk 12 f

/-- **`nestQXk` is correct**: the value of `f` has an elementary integral, and it is the
derivative of `q F`. -/
theorem nestQXk_spec {k : ℕ} {f F : NE} {q : ℚ} (h : nestQXk k f = some (F, q))
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : Real x ν f.nodes) :
    HasElementaryIntegral (val x ν f) ∧ val x ν f = ((q : E) * val x ν F)′ := by
  unfold nestQXk at h
  obtain ⟨h1, h2⟩ := exROKQ_spec (exFindX_ok h)
  refine ⟨sok_push (sok_exR h1 sok_zero) Kc E hC hconst x ν hx hR, ?_⟩
  rw [← h2]
  exact nestX_anti h1 hx hR

/-! ### The class, the decider, totality -/

/-- **The class**: the exact search finds an exact derivative. A Boolean function of the input,
computed without floating point. -/
def clsNX (f : NE) : Bool := (nestQX f).isSome

/-- **The certificate**: the exact search, else the search of the tool (`nestQCert`, with the
floating-point proposer). -/
def nxCert (f : NE) : Option (NE × ℚ) := (nestQX f).orElse fun _ ↦ nestQCert f

/-- **The decision**: *elementary* when a certificate is found. -/
def nxDecide (f : NE) : Option Bool := (nxCert f).map fun _ ↦ true

/-- **`nxDecide` is total on `clsNX`.** -/
theorem nxDecide_total (f : NE) (h : clsNX f = true) : (nxDecide f).isSome = true := by
  unfold clsNX at h
  unfold nxDecide nxCert
  rw [Option.isSome_map]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  rw [hc]
  rfl

/-- **Every certificate of `nxCert` is correct**, with its antiderivative `q F`. -/
theorem nxCert_spec {f F : NE} {q : ℚ} (h : nxCert f = some (F, q))
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : Real x ν f.nodes) :
    HasElementaryIntegral (val x ν f) ∧ val x ν f = ((q : E) * val x ν F)′ := by
  unfold nxCert at h
  rcases hq : nestQX f with _ | c
  · rw [hq] at h
    exact nestQ_spec h hC hconst x ν hx hR
  · rw [hq] at h
    have hc : c = (F, q) := Option.some.inj h
    rw [hc] at hq
    exact nestQXk_spec hq hC hconst x ν hx hR

/-- **Every answer of `nxDecide` is the decision.** -/
theorem nxDecide_spec (f : NE) (ans : Bool) (h : nxDecide f = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : Real x ν f.nodes) :
    ans = true ↔ HasElementaryIntegral (val x ν f) := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨F, q⟩ := c
  exact ⟨fun _ ↦ (nxCert_spec hc hC hconst x ν hx hR).1, fun _ ↦ rfl⟩

/-- **The total decision on the class**: no `Option`. -/
def nxDecideClass (f : NE) (h : clsNX f = true) : Bool := (nxDecide f).get (nxDecide_total f h)

/-- **The completeness theorem on `clsNX`**: the total decision is `true` exactly when the value
has an elementary integral (it is, and it has). -/
theorem nxDecideClass_spec (f : NE) (h : clsNX f = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : Real x ν f.nodes) :
    nxDecideClass f h = true ↔ HasElementaryIntegral (val x ν f) :=
  nxDecide_spec f _ (Option.some_get _).symm hC hconst x ν hx hR

/-- On the class the integrand has an elementary integral. -/
theorem clsNX_spec (f : NE) (h : clsNX f = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : Real x ν f.nodes) :
    HasElementaryIntegral (val x ν f) := by
  unfold clsNX at h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨F, q⟩ := c
  exact (nestQXk_spec hc hC hconst x ν hx hR).1

end NE

/-- **`nxDecide` answers wherever `nestXDecideN 1` does** (and on `clsNX`, where the answer of
`nestXDecideN` depends on floating point). -/
theorem nxDecide_of_nestXDecideN (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE)
    (h : (nestXDecideN 1 search cert f).isSome = true) : (NE.nxDecide f).isSome = true := by
  have h' := (nestQCert_iff_nestXDecideN_one search cert f).mpr h
  unfold NE.nxDecide NE.nxCert
  rw [Option.isSome_map]
  rcases hq : NE.nestQX f with _ | c
  · exact h'
  · rfl

end Uni
