import RischTragerBronstein.Computable.KronComplete
import RischTragerBronstein.Computable.BigPrime

/-!
# A fast irreducibility test over `ℚ`

`irredQF` is `irredQ` with the exhaustive Kronecker search for a factor of degree `e` skipped
whenever the factor degrees modulo some prime exclude `e` (`DegCert.degExcluded_sound`,
`noFactor_complete`), or the factorisation modulo a large prime does (`BigPrime.bigK_sound`).
`irredQ_eq_irredQF` makes it the compiled code of `irredQ`.
-/

open Polynomial

namespace CPoly

namespace Kron

/-- The prime, the factorisation modulo it, and the degree-independent part of the test of
`BigPrime` (a thunk: computed at most once, and only when a degree is not excluded otherwise). -/
def bigT (F : CPoly ℚ) : Thunk (ℕ × List (List ℤ) × Bool) :=
  Thunk.mk fun _ ↦
    let bd := BigPrime.bigData (trim F)
    (bd.1, bd.2, BigPrime.preK bd.1 bd.2 (trim F))

/-- No factor of degree `e`, by the factorisation modulo a large prime. -/
def bigExcl (t : Thunk (ℕ × List (List ℤ) × Bool)) (F : CPoly ℚ) (e : ℕ) : Bool :=
  t.get.2.2 && BigPrime.degK t.get.1 t.get.2.1 (trim F) e

theorem bigExcl_sound (F : CPoly ℚ) (e : ℕ) (h : bigExcl (bigT F) F e = true) (g : ℚ[X])
    (hg : g ∣ toPoly F) : g.natDegree ≠ e := by
  have h' : (BigPrime.preK (BigPrime.bigData (trim F)).1 (BigPrime.bigData (trim F)).2 (trim F) &&
      BigPrime.degK (BigPrime.bigData (trim F)).1 (BigPrime.bigData (trim F)).2 (trim F) e) =
        true := h
  rw [Bool.and_eq_true] at h'
  exact BigPrime.bigK_sound _ _ (trim F) e h'.1 h'.2 g (by rw [toPoly_trim]; exact hg)

/-- The degrees of `es` that the factor degrees modulo `p` do not exclude. -/
def stepDegs (F : CPoly ℚ) (p : ℕ) (es : List ℕ) : List ℕ :=
  match DegCert.primeSums p F with
  | some S => es.filter (S.contains ·)
  | none => es

/-- The degrees of `es` that no prime of the list excludes: the primes are tried one at a time,
and none after the list of degrees is empty. -/
def remDegsS (F : CPoly ℚ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], es => es
  | 0, _ :: _, es => es
  | s + 1, p :: ps, es =>
    if es.isEmpty then []
    else remDegsS F (if (stepDegs F p es).length < es.length then 3 else s) ps (stepDegs F p es)

/-- The degrees that the primes do not exclude; the search stops after three primes in a row
that exclude nothing (the remaining degrees go to the large prime, then to Kronecker). -/
def remDegs (F : CPoly ℚ) (ps es : List ℕ) : List ℕ := remDegsS F 3 ps es

lemma stepDegs_subset (F : CPoly ℚ) (p : ℕ) (es : List ℕ) : stepDegs F p es ⊆ es := by
  unfold stepDegs
  split
  · exact List.filter_sublist.subset
  · exact List.Subset.refl _

lemma stepDegs_sound (F : CPoly ℚ) (hint : ∀ q ∈ F, q.den = 1) (p : ℕ) (es : List ℕ) (e : ℕ)
    (he : e ∈ es) (hn : e ∉ stepDegs F p es) (g : ℚ[X]) (hg : g ∣ toPoly F) :
    g.natDegree ≠ e := by
  unfold stepDegs at hn
  split at hn
  · rename_i S hS
    intro hge
    apply hn
    have hmem := DegCert.primeSums_sound p F hint S hS g hg
    rw [hge] at hmem
    exact List.mem_filter.mpr ⟨he, by simpa using hmem⟩
  · exact absurd he hn

lemma remDegsS_subset (F : CPoly ℚ) : ∀ (s : ℕ) (ps es : List ℕ), remDegsS F s ps es ⊆ es
  | _, [], es => by simp [remDegsS]
  | 0, _ :: _, es => by simp [remDegsS]
  | s + 1, p :: ps, es => by
    unfold remDegsS
    split_ifs
    · exact List.nil_subset _
    all_goals exact fun x hx ↦ stepDegs_subset F p es (remDegsS_subset F _ ps _ hx)

lemma remDegs_subset (F : CPoly ℚ) (ps es : List ℕ) : remDegs F ps es ⊆ es :=
  remDegsS_subset F 3 ps es

lemma remDegsS_sound (F : CPoly ℚ) (hint : ∀ q ∈ F, q.den = 1) :
    ∀ (s : ℕ) (ps es : List ℕ) (e : ℕ),
    e ∈ es → e ∉ remDegsS F s ps es → ∀ g : ℚ[X], g ∣ toPoly F → g.natDegree ≠ e
  | _, [], es, e, he, hn => by simp [remDegsS] at hn; exact absurd he hn
  | 0, _ :: _, es, e, he, hn => by simp [remDegsS] at hn; exact absurd he hn
  | s + 1, p :: ps, es, e, he, hn => by
    unfold remDegsS at hn
    by_cases hm : e ∈ stepDegs F p es
    · split_ifs at hn with hemp
      · rw [List.isEmpty_iff] at hemp
        rw [hemp] at he
        cases he
      all_goals exact remDegsS_sound F hint _ ps _ e hm hn
    · exact stepDegs_sound F hint p es e he hm

lemma remDegs_sound (F : CPoly ℚ) (hint : ∀ q ∈ F, q.den = 1) (ps es : List ℕ) (e : ℕ)
    (he : e ∈ es) (hn : e ∉ remDegs F ps es) : ∀ g : ℚ[X], g ∣ toPoly F → g.natDegree ≠ e :=
  remDegsS_sound F hint 3 ps es e he hn

/-- `irredQ`, trying the degree certificates first (one prime at a time), then the factorisation
modulo a large prime. -/
def irredQF (F : CPoly ℚ) : Bool :=
  F.all (fun q ↦ q.den == 1) && gcdL (F.map Rat.num) == 1 && decide (1 ≤ degC F) &&
    (let t := bigT F
     (remDegs (trim F) DegCert.certPrimes ((List.range (degC F / 2)).map (· + 1))).all fun e ↦
       bigExcl t F e || noFactor F e)

@[csimp] theorem irredQ_eq_irredQF : @irredQ = @irredQF := by
  funext F
  unfold irredQ irredQF
  dsimp only
  by_cases h1 : 1 ≤ degC F
  swap
  · simp [h1]
  by_cases hint : F.all (fun q ↦ q.den == 1) = true
  swap
  · rw [Bool.not_eq_true] at hint
    simp [hint]
  have hF0 : toPoly F ≠ 0 := fun h0 ↦ by
    have : trim F = [] := (trim_eq_nil_iff F).mpr h0
    rw [degC, this] at h1
    simp at h1
  have hint' : ∀ q ∈ trim F, q.den = 1 := fun q hq ↦ by
    unfold trim at hq
    have hq' : q ∈ F :=
      List.mem_reverse.mp ((List.dropWhile_sublist _).subset (List.mem_reverse.mp hq))
    simpa using (List.all_eq_true.mp hint) q hq'
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (remDegs_subset _ _ _ he)
    rw [h e' he', Bool.or_true]
  · intro h e he
    by_cases hm : e + 1 ∈
        remDegs (trim F) DegCert.certPrimes ((List.range (degC F / 2)).map (· + 1))
    · rcases Bool.or_eq_true_iff.mp (h _ hm) with hb | hn
      · exact noFactor_complete F hF0 (e + 1) fun g hg ↦ bigExcl_sound F (e + 1) hb g hg
      · exact hn
    · exact noFactor_complete F hF0 (e + 1) fun g hg ↦
        remDegs_sound (trim F) hint' _ _ (e + 1) (List.mem_map.mpr ⟨e, he, rfl⟩) hm g
          (by rw [toPoly_trim]; exact hg)

end Kron

end CPoly
