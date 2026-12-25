import RischTragerBronstein.Mixed.KYIndep3Main
import RischTragerBronstein.Mixed.Ell3TwistGlue

/-!
# Independence certificates at a pole with irrational ordinates (cube roots, the cubic twist) (a242)

`kyIndep3` (`KYIndep3.lean`) asks that every point of `y³ = A(t)` over the poles has its
ordinate in `ℚ · ζʲ`. Here: **one** pole `t = c`, `c` rational, with `d = A(c)` *not* a rational
cube; the points over it are `(c, ζᵏ δ)`, `δ³ = d` (`δ` the ordinate of the first point, an
element of `Kₘ ⊗ N`), the points over `t = 0` are `(0, r₀ ζᵏ)` with `r₀` rational, all verified
by equality in `Kₘ ⊗ N` (`ky3TOK`). The certificate `kyIndep3T` is `Ell3.certT`: the height
certificate `recQ1` over `ℚ` of the point `P′ = (a₂ d, d (a₂² c + a₂a₁/2))` of the cubic twist
`Y² = X³ + B d²`, and the component `D_f` not a multiple of the fibre over `c`.

* `cubeN`, `notCubeQ`, `notCubeQ_spec`: the cube test in `ℚ`;
* **`kyIndep3T_sound`**: if `kyIndep3T` passes, `D_f` has no relation with the fibre over
  `t = 0` (the statement of `kyIndep3_sound`; by `Ell3.twistRel_sound`);
* `kyIndepBranchT`, `kyDecideRC3T` (= `kyDecideRC3`, then the twist branch),
  **`kyDecideRC3T_correct`**: every answer is correct.

Soundness only: the converse (`P′` torsion gives a relation) and the eventual-answer theorem
are not here.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX Ell3

/-! ### The cube test -/

/-- Is `n` the cube of a natural number? -/
def cubeN (n : ℕ) : Bool := (List.range (Nat.sqrt n + 2)).any fun r ↦ r ^ 3 == n

lemma cubeN_cube (r : ℕ) : cubeN (r ^ 3) = true := by
  unfold cubeN
  rw [List.any_eq_true]
  refine ⟨r, List.mem_range.mpr ?_, by simp⟩
  have h1 : r ≤ Nat.sqrt (r ^ 3) := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · rw [Nat.le_sqrt]
      calc r * r = r * r * 1 := by ring
        _ ≤ r * r * r := Nat.mul_le_mul_left _ h
        _ = r ^ 3 := by ring
  omega

/-- `d` is not the cube of a rational number (sufficient test: its numerator or its denominator
is not a cube). -/
def notCubeQ (d : ℚ) : Bool := !(cubeN d.num.natAbs && cubeN d.den)

lemma notCubeQ_spec {d : ℚ} (h : notCubeQ d = true) : ∀ q : ℚ, q ^ 3 ≠ d := by
  intro q hq
  have hn : d.num.natAbs = q.num.natAbs ^ 3 := by
    rw [← hq, Rat.num_pow, Int.natAbs_pow]
  have hd : d.den = q.den ^ 3 := by rw [← hq, Rat.den_pow]
  unfold notCubeQ at h
  rw [hn, hd, cubeN_cube, cubeN_cube] at h
  exact absurd h (by decide)

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

section Data

variable (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ)
  (gs : List (CPoly ℚ)) (z : LC m) (g0 : CPoly ℚ)

/-- `δ`: the ordinate of the first point over the pole. -/
def ky3Td : NFM Fc m M :=
  if h : 0 < cs.length * n + n then kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 ⟨0, h⟩ else 0

/-- `c`: the abscissa of the first point, rational. -/
def ky3Tc : Option ℚ :=
  if h : 0 < cs.length * n + n then nfRat Fc m M (kyRAl Fc ks m n M cs ⟨0, h⟩) else none

/-- `(r, k)` with ordinate `r ζᵏ` (for the points over `t = 0`). -/
def ky3Trk (i : Fin (cs.length * n + n)) : ℚ × ℕ :=
  (nfRZ Fc m M (ofQ Fc m M zN) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i)).getD (0, 0)

/-- `r₀` of the first point over `t = 0`. -/
def ky3Tr0 : ℚ :=
  if h : 0 < n then (ky3Trk Fc ks m n j M g A B kt l cs zN gs z g0 ⟨cs.length * n, by omega⟩).1
  else 0

/-- Over the pole? -/
def ky3Ts (i : Fin (cs.length * n + n)) : Bool := decide ((i : ℕ) < cs.length * n)

/-- The exponent `k` of `ζ` at the point `i`. -/
def ky3Tk (i : Fin (cs.length * n + n)) : ℕ :=
  if (i : ℕ) < cs.length * n then (i : ℕ) % 3
  else (ky3Trk Fc ks m n j M g A B kt l cs zN gs z g0 i).2

/-- **The accepted data**: `n = 3`, `ζ² + ζ + 1 = 0`, `A = a₂t² + a₁t + a₀` rational with
`a₂ ≠ 0`, `B ≠ 0`; the points over the poles are `(c, ζ^(i mod 3) δ)` with `c` rational,
`d = A(c)` not a rational cube and `δ³ = d`; the points over `t = 0` are `(0, r₀ ζᵏ)`, `r₀ ≠ 0`
rational, `r₀³ = a₀`; the points are distinct. -/
def ky3TOK : Bool :=
  decide (n = 3) &&
  decide (ofQ Fc m M zN ^ 2 + ofQ Fc m M zN + 1 = 0) &&
  match ky3A Fc m M A, ky3Tc Fc ks m n M cs with
  | some (a2, a1, a0), some c =>
    decide (a2 ≠ 0) && decide (Differential.SuperData.B3 a2 a1 a0 ≠ 0) &&
    notCubeQ (a2 * c ^ 2 + a1 * c + a0) &&
    decide (ky3Td Fc ks m n j M g A B kt l cs zN gs z g0 ^ 3 =
      ((a2 * c ^ 2 + a1 * c + a0 : ℚ) : NFM Fc m M)) &&
    decide (ky3Tr0 Fc ks m n j M g A B kt l cs zN gs z g0 ≠ 0) &&
    decide (ky3Tr0 Fc ks m n j M g A B kt l cs zN gs z g0 ^ 3 = a0) &&
    (List.finRange (cs.length * n + n)).all (fun i ↦
      if (i : ℕ) < cs.length * n then
        decide (kyRAl Fc ks m n M cs i = ((c : ℚ) : NFM Fc m M)) &&
        decide (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i =
          ofQ Fc m M zN ^ ((i : ℕ) % 3) * ky3Td Fc ks m n j M g A B kt l cs zN gs z g0)
      else
        decide (kyRAl Fc ks m n M cs i = 0) &&
        decide (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i =
          ((ky3Tr0 Fc ks m n j M g A B kt l cs zN gs z g0 : ℚ) : NFM Fc m M) *
            ofQ Fc m M zN ^ (ky3Trk Fc ks m n j M g A B kt l cs zN gs z g0 i).2)) &&
    (List.finRange (cs.length * n + n)).all (fun i ↦ (List.finRange (cs.length * n + n)).all
      fun i' ↦ decide (i = i') || decide ((kyRAl Fc ks m n M cs i,
        kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) ≠ (kyRAl Fc ks m n M cs i',
        kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i')))
  | _, _ => false

/-- **The independence certificate by the cubic twist** of the component `f` at height level
`kmax`. -/
def kyIndep3T (kmax f : ℕ) : Bool :=
  ky3TOK Fc ks m n j M g A B kt l cs zN gs z g0 &&
  match ky3A Fc m M A, ky3Tc Fc ks m n M cs with
  | some (a2, a1, a0), some c =>
    certT kmax a2 a1 a0 c (ky3Ts m n cs) (ky3Tk Fc ks m n j M g A B kt l cs zN gs z g0)
      (ky3md m n j M cs zN gs f)
  | _, _ => false

end Data

/-! ### Soundness -/

section Main

variable {m n j : ℕ} {M : CPoly ℚ} [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  {g : LC m} {A B : GPoly (LC m)} {kt l : ℕ} {cs : List (LC m)} {zN : CPoly ℚ}
  {gs : List (CPoly ℚ)} {z : LC m} {g0 : CPoly ℚ}

set_option maxHeartbeats 1600000 in
-- the data of `ky3TOK` read into the statement of `Ell3.twistRel_sound`
/-- **Soundness**: a passing certificate proves that `D_f` has no relation with the fibre over
`t = 0`. -/
theorem kyIndep3T_sound {kmax f : ℕ}
    (h : kyIndep3T Fc ks m n j M g A B kt l cs zN gs z g0 kmax f = true) :
    ∀ N av, 1 ≤ N → ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
      (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
      (kyRMult m n j M cs zN gs f N av) 1 := by
  intro N av hN hpm
  unfold kyIndep3T at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hok, hc⟩ := h
  unfold ky3TOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hn3, hζ⟩, hrest⟩ := hok
  rcases hA : ky3A Fc m M A with _ | ⟨a2, a1, a0⟩
  · rw [hA] at hrest; exact absurd hrest (by simp)
  rcases hcq : ky3Tc Fc ks m n M cs with _ | c
  · rw [hA, hcq] at hrest; exact absurd hrest (by simp)
  rw [hA, hcq] at hrest hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨ha2, hB⟩, hnc⟩, hδ⟩, hr0⟩, hr3⟩, hpts⟩, hinj⟩ := hrest
  obtain ⟨hd, hpoly⟩ := ky3A_spec Fc hA
  rw [hd, hpoly] at hpm
  subst hn3
  have hal : kyRAl Fc ks m 3 M cs = fun i ↦
      if ky3Ts m 3 cs i then ((c : ℚ) : NFM Fc m M) else 0 := funext fun i ↦ by
    have hp := hpts i
    by_cases hi : (i : ℕ) < cs.length * 3
    · rw [if_pos hi] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [if_pos (by simp [ky3Ts, hi])]
      exact hp.1
    · rw [if_neg hi] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [if_neg (by simp [ky3Ts, hi])]
      exact hp.1
  have hbe : kyRBe Fc ks m 3 j M g A B kt l cs zN gs z g0 = fun i ↦
      if ky3Ts m 3 cs i then
        ofQ Fc m M zN ^ ky3Tk Fc ks m 3 j M g A B kt l cs zN gs z g0 i *
          ky3Td Fc ks m 3 j M g A B kt l cs zN gs z g0
      else ((ky3Tr0 Fc ks m 3 j M g A B kt l cs zN gs z g0 : ℚ) : NFM Fc m M) *
        ofQ Fc m M zN ^ ky3Tk Fc ks m 3 j M g A B kt l cs zN gs z g0 i := funext fun i ↦ by
    have hp := hpts i
    by_cases hi : (i : ℕ) < cs.length * 3
    · rw [if_pos hi] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hk : ky3Tk Fc ks m 3 j M g A B kt l cs zN gs z g0 i = (i : ℕ) % 3 := by
        simp [ky3Tk, hi]
      rw [if_pos (by simp [ky3Ts, hi]), hk]
      exact hp.2
    · rw [if_neg hi] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hk : ky3Tk Fc ks m 3 j M g A B kt l cs zN gs z g0 i =
          (ky3Trk Fc ks m 3 j M g A B kt l cs zN gs z g0 i).2 := by
        simp [ky3Tk, hi]
      rw [if_neg (by simp [ky3Ts, hi]), hk]
      exact hp.2
  have hmu : kyRMult m 3 j M cs zN gs f N av = fun i ↦
      if ky3Ts m 3 cs i then N * ky3md m 3 j M cs zN gs f i
      else av.getD ((i : ℕ) - cs.length * 3) 0 := funext fun i ↦ by
    simp only [kyRMult, ky3md]
    by_cases hi : (i : ℕ) < cs.length * 3
    · rw [dif_pos hi, dif_pos hi, if_pos (by simp [ky3Ts, hi])]
    · rw [dif_neg hi, if_neg (by simp [ky3Ts, hi])]
  have hinj' : Function.Injective fun i : Fin (cs.length * 3 + 3) ↦
      ((if ky3Ts m 3 cs i then ((c : ℚ) : NFM Fc m M) else 0),
        (if ky3Ts m 3 cs i then
          ofQ Fc m M zN ^ ky3Tk Fc ks m 3 j M g A B kt l cs zN gs z g0 i *
            ky3Td Fc ks m 3 j M g A B kt l cs zN gs z g0
        else ((ky3Tr0 Fc ks m 3 j M g A B kt l cs zN gs z g0 : ℚ) : NFM Fc m M) *
          ofQ Fc m M zN ^ ky3Tk Fc ks m 3 j M g A B kt l cs zN gs z g0 i)) := by
    intro i i' e
    rcases hinj i i' with h1 | h1
    · exact h1
    · exfalso
      apply h1
      rw [hal, hbe]
      exact e
  rw [hal, hbe, hmu] at hpm
  exact twistRel_sound (ofQ Fc m M zN) (ky3Td Fc ks m 3 j M g A B kt l cs zN gs z g0) hζ a2 a1 a0
    ha2 hB c (ky3Tr0 Fc ks m 3 j M g A B kt l cs zN gs z g0) hr0 hr3 (notCubeQ_spec hnc) hδ
    (ky3Ts m 3 cs) (ky3Tk Fc ks m 3 j M g A B kt l cs zN gs z g0) hinj'
    (ky3md m 3 j M cs zN gs f) hc N hN (fun i ↦ av.getD ((i : ℕ) - cs.length * 3) 0) hpm

end Main

/-! ### The branch and the decision -/

/-- **The independence branch by the cubic twist** (answers only `some false`): `kyIndepBranch`
with the certificate `kyIndep3T`. -/
def kyIndepBranchT (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (g0 : CPoly ℚ) (kmax : ℕ) : Option Bool :=
  if !(decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n)) then none
  else if cs.length = 0 then none
  else if !kxOK Fc ks m A B kt l cs then none
  else if !kyConst Fc ks m n j g A B kt l cs then none
  else if !kyFieldOK Fc ks m n j g A B kt l cs M zN gs then none
  else
    match krZ Fc ks lv m n A with
    | none => none
    | some z =>
      if !decide (powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z]) then none
      else if ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).any
          (fun f ↦ kyIndep3T Fc ks m n j M g A B kt l cs zN gs z g0 kmax f) then some false
      else none

/-- **The decision with relations and both independence certificates**: `kyDecideRC3`, then the
twist branch. -/
def kyDecideRC3T (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  (kyDecideRC3 Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax).orElse
    fun _ ↦ g0s.findSome? fun g0 ↦ kyIndepBranchT Fc ks lv m n j g M zN gs A B kt l cs g0 kmax

universe u

variable {Fc ks lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- What a `some` answer of the twist branch provides. -/
lemma kyIndepBranchT_spec {m n j : ℕ} {g : LC m} {M : CPoly ℚ}
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] {zN : CPoly ℚ} {gs : List (CPoly ℚ)}
    {A B : GPoly (LC m)} {kt l : ℕ} {cs : List (LC m)} {g0 : CPoly ℚ} {kmax : ℕ} {b : Bool}
    (h : kyIndepBranchT Fc ks lv m n j g M zN gs A B kt l cs g0 kmax = some b) :
    b = false ∧ 1 < n ∧ 0 < j ∧ j < n ∧ Nat.Coprime j n ∧ kxOK Fc ks m A B kt l cs = true ∧
      kyConst Fc ks m n j g A B kt l cs = true ∧
      kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true ∧
      ∃ z, krZ Fc ks lv m n A = some z ∧ powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] ∧
        ∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)),
          kyIndep3T Fc ks m n j M g A B kt l cs zN gs z g0 kmax f = true := by
  unfold kyIndepBranchT at h
  split_ifs at h with h1 h2 h3 h4 h5
  have h1' : 1 < n ∧ 0 < j ∧ j < n ∧ Nat.Coprime j n := by
    simp at h1
    exact ⟨h1.1.1.1, Nat.pos_of_ne_zero h1.1.1.2, h1.1.2, h1.2⟩
  have h3' : kxOK Fc ks m A B kt l cs = true := by simpa using h3
  have h4' : kyConst Fc ks m n j g A B kt l cs = true := by simpa using h4
  have h5' : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true := by simpa using h5
  split at h
  · exact absurd h (by simp)
  · rename_i z hz
    split_ifs at h with h6 h7
    have h6' : powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] := by simpa using h6
    cases h
    obtain ⟨f, hf, hfc⟩ := List.any_eq_true.mp h7
    exact ⟨rfl, h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2, h3', h4', h5', z, hz, h6', f, hf, hfc⟩

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 4000000 in
-- `kyDecideRC3_correct`, then `ky_rel_neg` with `kyIndep3T_sound`
/-- **The decision with the twist certificate is correct.** -/
theorem kyDecideRC3T_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    {cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)} (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (kmax : ℕ) (b : Bool)
    (hdec : kyDecideRC3T Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax =
      some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
      b = true := by
  unfold kyDecideRC3T at hdec
  rcases h1 : kyDecideRC3 Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax
    with _ | b1
  · rw [h1, Option.orElse_none] at hdec
    obtain ⟨g0, -, hg0⟩ := List.exists_of_findSome?_eq_some hdec
    obtain ⟨rfl, hn1, hj0, hjn, hjc, hok, hcst, hF, z, hz, hg0c, f, hf, hcert⟩ :=
      kyIndepBranchT_spec hg0
    simp only [Bool.false_eq_true, iff_false]
    exact T.ky_rel_neg hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt l cs
      hn1 hj0 hjn hjc hok hcst hF z hz g0 hg0c f hf (kyIndep3T_sound Fc ks hcert)
  · rw [h1, Option.orElse_some, Option.some.injEq] at hdec
    subst hdec
    exact T.kyDecideRC3_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B
      kt l cs ps bound rs g0s cands kmax b1 h1

end MTower

end Curves.MT
