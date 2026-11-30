import RischTragerBronstein.Mixed.KYRelCodes
import RischTragerBronstein.Mixed.KXCertBridgeCKS
import RischTragerBronstein.Mixed.Ell3Rel

/-!
# Independence certificates for the relation question of `kyDecideRC` (cube roots, rational data)

The question left open by `kyDecideRL_decides` is the independence, in `J ⊗ ℚ`, of a residue class
`D_f` of `yⁿ = A(t)` from the classes over `t = 0`:
`∀ N ≥ 1, ∀ a, ¬ PrincipalMulN (kyFA A) n d kyRAl kyRBe (kyRMult f N a) 1`.

Here: `n = 3`, `deg A = 2` (so `J` is an elliptic curve, `Y² = X³ + B`), the coefficients of `A`
and the abscissae of the points rational, the ordinates in `ℚ · ζʲ` (`ζ = zN` in `N = ℚ(ζ₃)`),
all verified by equality in `Kₘ ⊗ N` (`ky3OK`: `nfRat`, `nfRZ`). The certificate `kyIndep3` is the
height certificate `cert3` for the rational points `U, V` (the class `D_f = U + [ζ]V`) and `e` (the
fibre over `0`):

* **`kyIndep3_sound`**: if `kyIndep3` passes, `D_f` has no relation with the fibre over `t = 0`;
* **`kyIndep3_complete`**: if the data are accepted (`ky3OK`) and `D_f` has no relation, then
  `kyIndep3` passes for every large height level.
-/

open Polynomial CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX Ell3

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)

section Vals

variable (m : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]

/-- The rational value of an element of `Kₘ ⊗ N`, verified. -/
def nfRat (c : NFM Fc m M) : Option ℚ :=
  match ratOfK Fc m (c.1.headD 0) with
  | some q => if ((q : ℚ) : NFM Fc m M) = c then some q else none
  | none => none

lemma nfRat_spec {c : NFM Fc m M} {q : ℚ} (h : nfRat Fc m M c = some q) :
    ((q : ℚ) : NFM Fc m M) = c := by
  unfold nfRat at h
  split at h
  · split_ifs at h with hq
    cases h; exact hq
  · exact absurd h (by simp)

/-- `β = r ζʲ` with `r ∈ ℚ`, `j < 3`. -/
def nfRZ (ζ β : NFM Fc m M) : Option (ℚ × ℕ) :=
  (List.range 3).findSome? fun jj ↦ (nfRat Fc m M (β * ζ ^ ((3 - jj) % 3))).map fun r ↦ (r, jj)

lemma nfRZ_spec {ζ β : NFM Fc m M} (hζ3 : ζ ^ 3 = 1) {r : ℚ} {jj : ℕ}
    (h : nfRZ Fc m M ζ β = some (r, jj)) : β = (r : NFM Fc m M) * ζ ^ jj ∧ jj < 3 := by
  obtain ⟨jj', hjj', hs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.mp hs
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hjj : jj' < 3 := List.mem_range.mp hjj'
  refine ⟨?_, hjj⟩
  rw [nfRat_spec Fc m M hr', mul_assoc, ← pow_add]
  interval_cases jj'
  · simp
  · rw [show (3 - 1) % 3 + 1 = 3 by norm_num, hζ3, mul_one]
  · rw [show (3 - 2) % 3 + 2 = 3 by norm_num, hζ3, mul_one]

end Vals

section Data

variable (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ)
  (gs : List (CPoly ℚ)) (z : LC m) (g0 : CPoly ℚ)

/-- The data `(t, r, j)` of the point `i`: `(t, r ζʲ)`. -/
def ky3Pt (i : Fin (cs.length * n + n)) : Option (ℚ × ℚ × ℕ) :=
  match nfRat Fc m M (kyRAl Fc ks m n M cs i),
    nfRZ Fc m M (ofQ Fc m M zN) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) with
  | some t, some (r, jj) => some (t, r, jj)
  | _, _ => none

/-- `t` of the point `i`. -/
def ky3t (i : Fin (cs.length * n + n)) : ℚ :=
  ((ky3Pt Fc ks m n j M g A B kt l cs zN gs z g0 i).getD (0, 0, 0)).1

/-- `r` of the point `i`. -/
def ky3r (i : Fin (cs.length * n + n)) : ℚ :=
  ((ky3Pt Fc ks m n j M g A B kt l cs zN gs z g0 i).getD (0, 0, 0)).2.1

/-- `j` of the point `i`. -/
def ky3j (i : Fin (cs.length * n + n)) : ℕ :=
  ((ky3Pt Fc ks m n j M g A B kt l cs zN gs z g0 i).getD (0, 0, 0)).2.2

/-- `(t, r)` over `t = 0` (the point of index `r n`). -/
def ky3E : ℚ × ℚ :=
  if h : 0 < n then
    (ky3t Fc ks m n j M g A B kt l cs zN gs z g0 ⟨cs.length * n, by omega⟩,
      ky3r Fc ks m n j M g A B kt l cs zN gs z g0 ⟨cs.length * n, by omega⟩)
  else (0, 0)

/-- The coefficients `(a₂, a₁, a₀)` of `A`, rational. -/
def ky3A : Option (ℚ × ℚ × ℚ) :=
  if (kyFA Fc m M A).length = 3 then
    match nfRat Fc m M ((kyFA Fc m M A).getD 0 0), nfRat Fc m M ((kyFA Fc m M A).getD 1 0),
      nfRat Fc m M ((kyFA Fc m M A).getD 2 0) with
    | some a0, some a1, some a2 => some (a2, a1, a0)
    | _, _, _ => none
  else none

/-- The multiplicities of `D_f` (`0` over `t = 0`). -/
def ky3md (f : ℕ) (i : Fin (cs.length * n + n)) : ℕ :=
  if h : (i : ℕ) < cs.length * n then kyMult n j M zN gs cs.length f ⟨i, h⟩ else 0

/-- **The accepted data**: `n = 3`, `ζ² + ζ + 1 = 0`, `A = a₂t² + a₁t + a₀` rational with
`a₂ ≠ 0`, `B ≠ 0`, every point `(t, r ζʲ)` with `t, r ∈ ℚ`, `r ≠ 0`, `r³ = A(t)`, the points
distinct, and the points over `t = 0` with a common `(t, r)`. -/
def ky3OK : Bool :=
  decide (n = 3) &&
  decide (ofQ Fc m M zN ^ 2 + ofQ Fc m M zN + 1 = 0) &&
  match ky3A Fc m M A with
  | none => false
  | some (a2, a1, a0) =>
    decide (a2 ≠ 0) && decide (Differential.SuperData.B3 a2 a1 a0 ≠ 0) &&
    (List.finRange (cs.length * n + n)).all (fun i ↦
      (ky3Pt Fc ks m n j M g A B kt l cs zN gs z g0 i).isSome &&
      decide (ky3r Fc ks m n j M g A B kt l cs zN gs z g0 i ≠ 0) &&
      decide (ky3r Fc ks m n j M g A B kt l cs zN gs z g0 i ^ 3 =
        a2 * ky3t Fc ks m n j M g A B kt l cs zN gs z g0 i ^ 2 +
          a1 * ky3t Fc ks m n j M g A B kt l cs zN gs z g0 i + a0)) &&
    (List.finRange (cs.length * n + n)).all (fun i ↦ (List.finRange (cs.length * n + n)).all
      fun i' ↦ decide (i = i') || decide ((kyRAl Fc ks m n M cs i,
        kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) ≠ (kyRAl Fc ks m n M cs i',
        kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i'))) &&
    (List.finRange (cs.length * n + n)).all (fun i ↦ decide ((i : ℕ) < cs.length * n) ||
      decide ((ky3t Fc ks m n j M g A B kt l cs zN gs z g0 i,
        ky3r Fc ks m n j M g A B kt l cs zN gs z g0 i) = ky3E Fc ks m n j M g A B kt l cs zN gs z g0))

/-- **The independence certificate** of the component `f` at height level `kmax`. -/
def kyIndep3 (kmax f : ℕ) : Bool :=
  ky3OK Fc ks m n j M g A B kt l cs zN gs z g0 &&
  match ky3A Fc m M A with
  | none => false
  | some (a2, a1, a0) =>
    cert3 kmax (Differential.SuperData.B3 a2 a1 a0)
      (uvCode a2 a1 (ky3t Fc ks m n j M g A B kt l cs zN gs z g0)
        (ky3r Fc ks m n j M g A B kt l cs zN gs z g0) (ky3j Fc ks m n j M g A B kt l cs zN gs z g0)
        (ky3md m n j M cs zN gs f) 1)
      (uvCode a2 a1 (ky3t Fc ks m n j M g A B kt l cs zN gs z g0)
        (ky3r Fc ks m n j M g A B kt l cs zN gs z g0) (ky3j Fc ks m n j M g A B kt l cs zN gs z g0)
        (ky3md m n j M cs zN gs f) 2)
      (p0c a2 a1 (ky3E Fc ks m n j M g A B kt l cs zN gs z g0).1
        (ky3E Fc ks m n j M g A B kt l cs zN gs z g0).2)

end Data

/-! ### The facts behind an accepted datum -/

section Facts

variable {m n j : ℕ} {M : CPoly ℚ} [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  {g : LC m} {A B : GPoly (LC m)} {kt l : ℕ} {cs : List (LC m)} {zN : CPoly ℚ}
  {gs : List (CPoly ℚ)} {z : LC m} {g0 : CPoly ℚ}

lemma list3 {α : Type*} (d : α) (l : List α) (h : l.length = 3) :
    l = [l.getD 0 d, l.getD 1 d, l.getD 2 d] := by
  match l, h with
  | [a, b, c], _ => rfl

lemma ky3A_spec {a2 a1 a0 : ℚ} (h : ky3A Fc m M A = some (a2, a1, a0)) :
    (kyFA Fc m M A).length - 1 = 2 ∧ toPoly (kyFA Fc m M A) = quadF (NFM Fc m M) a2 a1 a0 := by
  unfold ky3A at h
  split_ifs at h with hl
  split at h
  · rename_i b0 b1 b2 e0 e1 e2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [list3 0 _ hl, ← nfRat_spec Fc m M e0, ← nfRat_spec Fc m M e1, ← nfRat_spec Fc m M e2]
    simp only [toPoly_cons, CPoly.toPoly, quadF]
    ring
  · exact absurd h (by simp)

/-- The facts of an accepted datum. -/
structure Ky3Facts (a2 a1 a0 : ℚ) : Prop where
  n3 : n = 3
  hζ : ofQ Fc m M zN ^ 2 + ofQ Fc m M zN + 1 = 0
  hA : ky3A Fc m M A = some (a2, a1, a0)
  ha2 : a2 ≠ 0
  hB : Differential.SuperData.B3 a2 a1 a0 ≠ 0
  hpt : ∀ i, (ky3Pt Fc ks m n j M g A B kt l cs zN gs z g0 i).isSome = true
  hr0 : ∀ i, ky3r Fc ks m n j M g A B kt l cs zN gs z g0 i ≠ 0
  hon : ∀ i, ky3r Fc ks m n j M g A B kt l cs zN gs z g0 i ^ 3 =
    a2 * ky3t Fc ks m n j M g A B kt l cs zN gs z g0 i ^ 2 +
      a1 * ky3t Fc ks m n j M g A B kt l cs zN gs z g0 i + a0
  hinj : ∀ i i', (kyRAl Fc ks m n M cs i, kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) =
    (kyRAl Fc ks m n M cs i', kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i') → i = i'
  hE : ∀ i : Fin (cs.length * n + n), cs.length * n ≤ (i : ℕ) →
    (ky3t Fc ks m n j M g A B kt l cs zN gs z g0 i, ky3r Fc ks m n j M g A B kt l cs zN gs z g0 i) =
      ky3E Fc ks m n j M g A B kt l cs zN gs z g0

lemma ky3OK_spec (h : ky3OK Fc ks m n j M g A B kt l cs zN gs z g0 = true) :
    ∃ a2 a1 a0, ky3A Fc m M A = some (a2, a1, a0) ∧
      Ky3Facts Fc ks (m := m) (n := n) (j := j) (M := M) (g := g) (A := A) (B := B) (kt := kt)
        (l := l) (cs := cs) (zN := zN) (gs := gs) (z := z) (g0 := g0) a2 a1 a0 := by
  unfold ky3OK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn3, hζ⟩, hrest⟩ := h
  rcases hA : ky3A Fc m M A with _ | ⟨a2, a1, a0⟩
  · rw [hA] at hrest; exact absurd hrest (by simp)
  rw [hA] at hrest
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true] at hrest
  obtain ⟨⟨⟨⟨ha2, hB⟩, hpts⟩, hinj⟩, hE⟩ := hrest
  refine ⟨a2, a1, a0, rfl, ⟨hn3, hζ, hA, ha2, hB, fun i ↦ (hpts i).1.1, fun i ↦ (hpts i).1.2,
    fun i ↦ (hpts i).2, fun i i' e ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rcases hinj i i' with h1 | h1
    · exact h1
    · exact absurd e h1
  · rcases hE i with h1 | h1
    · omega
    · exact h1

variable {a2 a1 a0 : ℚ}

lemma Ky3Facts.ζ3 (hF : Ky3Facts Fc ks (m := m) (n := n) (j := j) (M := M) (g := g) (A := A) (B := B)
    (kt := kt) (l := l) (cs := cs) (zN := zN) (gs := gs) (z := z) (g0 := g0) a2 a1 a0) :
    ofQ Fc m M zN ^ 3 = 1 := zeta_cube hF.hζ

lemma Ky3Facts.al (hF : Ky3Facts Fc ks (m := m) (n := n) (j := j) (M := M) (g := g) (A := A) (B := B)
    (kt := kt) (l := l) (cs := cs) (zN := zN) (gs := gs) (z := z) (g0 := g0) a2 a1 a0)
    (i : Fin (cs.length * n + n)) :
    kyRAl Fc ks m n M cs i = ((ky3t Fc ks m n j M g A B kt l cs zN gs z g0 i : ℚ) : NFM Fc m M) ∧
    kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i =
      ((ky3r Fc ks m n j M g A B kt l cs zN gs z g0 i : ℚ) : NFM Fc m M) *
        ofQ Fc m M zN ^ ky3j Fc ks m n j M g A B kt l cs zN gs z g0 i ∧
    ky3j Fc ks m n j M g A B kt l cs zN gs z g0 i < 3 := by
  have hs := hF.hpt i
  unfold ky3t ky3r ky3j
  unfold ky3Pt at hs ⊢
  split at hs
  · rename_i t r jj e1 e2
    simp only [Option.getD_some]
    obtain ⟨hb, hj⟩ := nfRZ_spec Fc m M hF.ζ3 e2
    exact ⟨(nfRat_spec Fc m M e1).symm, hb, hj⟩
  · exact absurd hs (by simp)

end Facts

/-! ### Soundness and completeness -/

section Main

variable {m n j : ℕ} {M : CPoly ℚ} [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  {g : LC m} {A B : GPoly (LC m)} {kt l : ℕ} {cs : List (LC m)} {zN : CPoly ℚ}
  {gs : List (CPoly ℚ)} {z : LC m} {g0 : CPoly ℚ}

lemma kyRMult_multE (f N : ℕ) (av : List ℕ) :
    kyRMult m n j M cs zN gs f N av = multE (fun i : Fin (cs.length * n + n) ↦ cs.length * n ≤ (i : ℕ))
      N (ky3md m n j M cs zN gs f) (fun i ↦ av.getD ((i : ℕ) - cs.length * n) 0) := by
  funext i
  simp only [kyRMult, multE, ky3md]
  by_cases hi : (i : ℕ) < cs.length * n
  · rw [dif_pos hi, if_neg (by omega), dif_pos hi]
  · rw [dif_neg hi, if_pos (by omega)]

/-- **Soundness**: a passing certificate proves that `D_f` has no relation with the fibre over
`t = 0`. -/
theorem kyIndep3_sound {kmax f : ℕ}
    (h : kyIndep3 Fc ks m n j M g A B kt l cs zN gs z g0 kmax f = true) :
    ∀ N av, 1 ≤ N → ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
      (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
      (kyRMult m n j M cs zN gs f N av) 1 := by
  intro N av hN hpm
  unfold kyIndep3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hok, hc⟩ := h
  obtain ⟨a2, a1, a0, hA, hF⟩ := ky3OK_spec Fc ks hok
  rw [hA] at hc
  obtain ⟨hd, hpoly⟩ := ky3A_spec Fc hA
  rw [hd, hpoly, hF.n3] at hpm
  set t := ky3t Fc ks m n j M g A B kt l cs zN gs z g0
  set r := ky3r Fc ks m n j M g A B kt l cs zN gs z g0
  set jj := ky3j Fc ks m n j M g A B kt l cs zN gs z g0
  have hn3 := hF.n3
  subst hn3
  have hal : kyRAl Fc ks m 3 M cs = fun i ↦ ((t i : ℚ) : NFM Fc m M) := funext fun i ↦ (hF.al Fc ks i).1
  have hbe : kyRBe Fc ks m 3 j M g A B kt l cs zN gs z g0 =
      fun i ↦ ((r i : ℚ) : NFM Fc m M) * ofQ Fc m M zN ^ jj i := funext fun i ↦ (hF.al Fc ks i).2.1
  rw [hal, hbe, kyRMult_multE] at hpm
  have hinj : Function.Injective fun i ↦ (((t i : ℚ) : NFM Fc m M),
      ((r i : ℚ) : NFM Fc m M) * ofQ Fc m M zN ^ jj i) := by
    intro i i' e
    apply hF.hinj i i'
    rw [hal, hbe] at *
    exact e
  have hE := hF.hE
  set e := ky3E Fc ks m 3 j M g A B kt l cs zN gs z g0
  refine rel3_sound (ofQ Fc m M zN) hF.hζ a2 a1 a0 hF.ha2 hF.hB t r jj hF.hr0 hF.hon hinj
    (fun i : Fin (cs.length * 3 + 3) ↦ cs.length * 3 ≤ (i : ℕ)) e.1 e.2 ?_
    (fun i hi ↦ by have := hE i hi; rw [← this]; exact ⟨rfl, rfl⟩)
    (ky3md m 3 j M cs zN gs f) (fun i hi ↦ by simp only [ky3md]; rw [dif_neg (by omega)])
    hc N hN _ hpm
  · have hi : cs.length * 3 ≤ ((⟨cs.length * 3, by omega⟩ : Fin (cs.length * 3 + 3)) : ℕ) := le_refl _
    have := hE _ hi
    rw [← this]; exact hF.hon _

/-- **Completeness**: for accepted data, if `D_f` has no relation with the fibre over `t = 0`,
the certificate passes at every large height level. -/
theorem kyIndep3_complete {f : ℕ} (hok : ky3OK Fc ks m n j M g A B kt l cs zN gs z g0 = true)
    (hno : ∀ N av, 1 ≤ N → ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
      (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
      (kyRMult m n j M cs zN gs f N av) 1) :
    ∃ K0, ∀ k, K0 ≤ k → kyIndep3 Fc ks m n j M g A B kt l cs zN gs z g0 k f = true := by
  obtain ⟨a2, a1, a0, hA, hF⟩ := ky3OK_spec Fc ks hok
  obtain ⟨hd, hpoly⟩ := ky3A_spec Fc hA
  set t := ky3t Fc ks m n j M g A B kt l cs zN gs z g0
  set r := ky3r Fc ks m n j M g A B kt l cs zN gs z g0
  set jj := ky3j Fc ks m n j M g A B kt l cs zN gs z g0
  have hn3 := hF.n3
  subst hn3
  have hal : kyRAl Fc ks m 3 M cs = fun i ↦ ((t i : ℚ) : NFM Fc m M) := funext fun i ↦ (hF.al Fc ks i).1
  have hbe : kyRBe Fc ks m 3 j M g A B kt l cs zN gs z g0 =
      fun i ↦ ((r i : ℚ) : NFM Fc m M) * ofQ Fc m M zN ^ jj i := funext fun i ↦ (hF.al Fc ks i).2.1
  have hinj : Function.Injective fun i ↦ (((t i : ℚ) : NFM Fc m M),
      ((r i : ℚ) : NFM Fc m M) * ofQ Fc m M zN ^ jj i) := by
    intro i i' e
    apply hF.hinj i i'
    rw [hal, hbe]
    exact e
  have hE := hF.hE
  set e := ky3E Fc ks m 3 j M g A B kt l cs zN gs z g0
  have hEon : e.2 ^ 3 = a2 * e.1 ^ 2 + a1 * e.1 + a0 := by
    have hi : cs.length * 3 ≤ ((⟨cs.length * 3, by omega⟩ : Fin (cs.length * 3 + 3)) : ℕ) := le_refl _
    have := hE _ hi
    rw [← this]; exact hF.hon _
  -- the points over `t = 0` carry `j = 0, 1, 2`
  set E0 : Fin (cs.length * 3 + 3) := ⟨cs.length * 3, by omega⟩
  set E1 : Fin (cs.length * 3 + 3) := ⟨cs.length * 3 + 1, by omega⟩
  set E2 : Fin (cs.length * 3 + 3) := ⟨cs.length * 3 + 2, by omega⟩
  have hEE : ∀ i i' : Fin (cs.length * 3 + 3), cs.length * 3 ≤ (i : ℕ) → cs.length * 3 ≤ (i' : ℕ) →
      jj i = jj i' → i = i' := by
    intro i i' hi hi' hj
    apply hinj
    have h1 := hE i hi
    have h2 := hE i' hi'
    simp only [Prod.mk.injEq]
    have et : t i = t i' := by rw [show t i = (t i, r i).1 from rfl, h1, ← h2]
    have er : r i = r i' := by rw [show r i = (t i, r i).2 from rfl, h1, ← h2]
    rw [et, er, hj]; exact ⟨rfl, rfl⟩
  have hj3 : ∀ i, jj i < 3 := fun i ↦ (hF.al Fc ks i).2.2
  have hd01 : jj E0 ≠ jj E1 := fun h ↦ by
    have := hEE E0 E1 (le_refl _) (by simp [E1]) h; simp [E0, E1, Fin.ext_iff] at this
  have hd02 : jj E0 ≠ jj E2 := fun h ↦ by
    have := hEE E0 E2 (le_refl _) (by simp [E2]) h; simp [E0, E2, Fin.ext_iff] at this
  have hd12 : jj E1 ≠ jj E2 := fun h ↦ by
    have := hEE E1 E2 (by simp [E1]) (by simp [E2]) h; simp [E1, E2, Fin.ext_iff] at this
  have hcover : ∀ v < 3, ∃ i : Fin (cs.length * 3 + 3), cs.length * 3 ≤ (i : ℕ) ∧ jj i = v := by
    intro v hv
    have h0 := hj3 E0
    have h1 := hj3 E1
    have h2 := hj3 E2
    by_cases c0 : jj E0 = v
    · exact ⟨E0, le_refl _, c0⟩
    by_cases c1 : jj E1 = v
    · exact ⟨E1, by simp [E1], c1⟩
    refine ⟨E2, by simp [E2], ?_⟩
    omega
  obtain ⟨e0, he0, hj0⟩ := hcover 0 (by norm_num)
  obtain ⟨e1, he1, hj1⟩ := hcover 1 (by norm_num)
  obtain ⟨e2, he2, hj2⟩ := hcover 2 (by norm_num)
  obtain ⟨K0, hK0⟩ := rel3_complete (ofQ Fc m M zN) hF.hζ a2 a1 a0 hF.ha2 hF.hB t r jj hF.hr0
    hF.hon hinj (fun i : Fin (cs.length * 3 + 3) ↦ cs.length * 3 ≤ (i : ℕ)) e.1 e.2 hEon
    (fun i hi ↦ by have := hE i hi; rw [← this]; exact ⟨rfl, rfl⟩)
    (ky3md m 3 j M cs zN gs f) (fun i hi ↦ by simp only [ky3md]; rw [dif_neg (by omega)])
    e0 e1 e2 he0 he1 he2 hj0 hj1 hj2 (fun N hN avF hpm ↦ by
      apply hno N (List.ofFn fun k : Fin 3 ↦ avF ⟨cs.length * 3 + k, by omega⟩) hN
      rw [hd, hpoly, hal, hbe, kyRMult_multE]
      have hm : multE (fun i : Fin (cs.length * 3 + 3) ↦ cs.length * 3 ≤ (i : ℕ)) N
          (ky3md m 3 j M cs zN gs f) (fun i ↦ (List.ofFn fun k : Fin 3 ↦
            avF ⟨cs.length * 3 + k, by omega⟩).getD ((i : ℕ) - cs.length * 3) 0) =
          multE (fun i : Fin (cs.length * 3 + 3) ↦ cs.length * 3 ≤ (i : ℕ)) N
            (ky3md m 3 j M cs zN gs f) avF := by
        funext i
        simp only [multE]
        split_ifs with hi
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
          congr 1; ext; simp; omega
        · rfl
      rw [hm]; exact hpm)
  refine ⟨K0, fun k hk ↦ ?_⟩
  unfold kyIndep3
  rw [hok, hA, Bool.true_and]
  exact hK0 k hk

end Main

end Curves.MT
