import RischTragerBronstein.Mixed.KYIndep3
import RischTragerBronstein.Mixed.KYRelNegMain

/-!
# The decision with relations and independence certificates

`kyDecideRC3` = `kyDecideC`, then the **independence branch** `kyIndepBranch`, then the
relation branch of `kyDecideRC` (an extension of `kyDecideRC`: it answers whenever `kyDecideRC`
does). The independence branch: for accepted data with `A(0) = κ/zⁿ` and a
checked `γ₀ⁿ = κ`, if some component `D_f` passes the independence certificate `kyIndep3`
(`n = 3`, `deg A = 2`, rational data, Néron–Tate heights over `ℚ`), the answer is *not elementary*
(`ky_rel_neg` with `kyIndep3_sound`).

* **`kyDecideRC3_correct`**: every answer is correct;
* **`ky_decided_rel3`**: the eventual-answer theorem `ky_decided_rel` with the exception narrowed:
  the independence question remains open only when the data of the curve are not accepted by
  `ky3OK` (`n ≠ 3`, `deg A ≠ 2`, or irrational data) — for accepted data, independence is
  certified (`kyIndep3_complete`) and `kyDecideRL3` answers.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The independence branch** (answers only `some false`). -/
def kyIndepBranch (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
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
          (fun f ↦ kyIndep3 Fc ks m n j M g A B kt l cs zN gs z g0 kmax f) then some false
      else none

/-- **The decision with relations and independence certificates**: `kyDecideC`, then the
independence branch (cheap: height certificates over `ℚ`), then the relation branch of
`kyDecideRC` (the search for relation witnesses). -/
def kyDecideRC3 (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  match kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs with
  | some b => some b
  | none =>
    (g0s.findSome? fun g0 ↦ kyIndepBranch Fc ks lv m n j g M zN gs A B kt l cs g0 kmax).orElse
      fun _ ↦ g0s.findSome? fun g0 ↦
        kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0 cands

/-- `kyDecideRC3` with certificates by search modulo `p`. -/
def kyDecideR3 (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  kyDecideRC3 Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ searchCert fK n) ps bound rs g0s cands
    kmax

/-- `kyDecideRC3` with local torsion certificates, the complete candidate list and height level
`R`. -/
def kyDecideRL3 (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (R : ℕ) : Option Bool :=
  kyDecideRC3 Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n) ps bound rs g0s
    (kyRelCands n R) R

universe u

variable {Fc ks lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- What a `some` answer of the independence branch provides. -/
lemma kyIndepBranch_spec {m n j : ℕ} {g : LC m} {M : CPoly ℚ}
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] {zN : CPoly ℚ} {gs : List (CPoly ℚ)}
    {A B : GPoly (LC m)} {kt l : ℕ} {cs : List (LC m)} {g0 : CPoly ℚ} {kmax : ℕ} {b : Bool}
    (h : kyIndepBranch Fc ks lv m n j g M zN gs A B kt l cs g0 kmax = some b) :
    b = false ∧ 1 < n ∧ 0 < j ∧ j < n ∧ Nat.Coprime j n ∧ kxOK Fc ks m A B kt l cs = true ∧
      kyConst Fc ks m n j g A B kt l cs = true ∧ kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true ∧
      ∃ z, krZ Fc ks lv m n A = some z ∧ powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] ∧
        ∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)),
          kyIndep3 Fc ks m n j M g A B kt l cs zN gs z g0 kmax f = true := by
  unfold kyIndepBranch at h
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
/-- **The decision with independence certificates is correct.** -/
theorem kyDecideRC3_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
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
    (hdec : kyDecideRC3 Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
      b = true := by
  unfold kyDecideRC3 at hdec
  rcases h1 : kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs with _ | b1
  · simp only [h1] at hdec
    rcases h2 : (g0s.findSome? fun g0 ↦ kyIndepBranch Fc ks lv m n j g M zN gs A B kt l cs g0 kmax)
      with _ | b2
    · rw [h2, Option.orElse_none] at hdec
      obtain ⟨g0, -, hg0⟩ := List.exists_of_findSome?_eq_some hdec
      exact T.kyRelBranch_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B
        kt l cs ps bound rs g0 cands b hg0
    · rw [h2, Option.orElse_some, Option.some.injEq] at hdec
      subst hdec
      obtain ⟨g0, -, hg0⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨rfl, hn1, hj0, hjn, hjc, hok, hcst, hF, z, hz, hg0c, f, hf, hcert⟩ :=
        kyIndepBranch_spec hg0
      simp only [Bool.false_eq_true, iff_false]
      exact T.ky_rel_neg hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt l cs
        hn1 hj0 hjn hjc hok hcst hF z hz g0 hg0c f hf (kyIndep3_sound Fc ks hcert)
  · simp only [h1, Option.some.injEq] at hdec
    subst hdec
    have h1' : kyDecideRC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands =
        some b1 := by
      unfold kyDecideRC; rw [h1]
    exact T.kyDecideRC_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt
      l cs ps bound rs g0s cands b1 h1'

set_option maxHeartbeats 8000000 in
open Classical in
/-- **Radicals over an exponential level with poles are decided, the Mordell–Weil case included
for cube roots of quadratics with rational data**: at suitable residues, for every large bound and
every large relation bound `R` (also the height level), either `kyDecideRL3` answers correctly, or
the fibre over `t = 0` is not handled (only for `n = 4, 6`), or the integral is not elementary
because some component `D_f` is independent of the classes over `t = 0` **and** the curve data are
not accepted by `ky3OK` (`n ≠ 3`, `deg A ≠ 2`, or irrational data). -/
theorem ky_decided_rel3 (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n) (hr0 : cs.length ≠ 0)
    (hok : kxOK Fc ks m A B kt l cs = true)
    (hF : kyConst Fc ks m n j g A B kt l cs = true →
      kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (g0s : List (CPoly ℚ))
    (hg0 : ∀ z, krZ Fc ks lv m n A = some z →
      ∃ g0 ∈ g0s, powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z]) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd → ∃ R0, ∀ R, R0 ≤ R →
      (∃ b, kyDecideRL3 Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R = some b ∧
        (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
          b = true)) ∨
      ((krZ Fc ks lv m n A = none ∧ ∃ ℓ, ℓ.Prime ∧ ℓ ∣ n ∧ (krZ Fc ks lv m ℓ A).isSome) ∨
        (∃ z, krZ Fc ks lv m n A = some z ∧ (∃ k < n,
          kyZeroQ Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs k = some none) ∧
          kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs ≠ some none) ∨
        (¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ∧
          ∃ z, krZ Fc ks lv m n A = some z ∧ ∀ g0 ∈ g0s,
            powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] →
            (∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)), ∀ N av, 1 ≤ N →
              ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
                (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
                (kyRMult m n j M cs zN gs f N av) 1) ∧
            ky3OK Fc ks m n j M g A B kt l cs zN gs z g0 = false)) := by
  obtain ⟨rs, B0, h⟩ := T.ky_decided_rel hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ
    hgen B kt l cs hn1 hj0 hjn hjc hr0 hok hF g0s hg0
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  obtain ⟨R0, hR⟩ := h Bd hBd
  -- `kyDecideRL3` answers whenever `kyDecideRL` does
  have hlift : ∀ R b, kyDecideRL Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R =
      some b → ∃ b', kyDecideRL3 Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R =
      some b' := fun R b hb ↦ by
    unfold kyDecideRL kyDecideRC at hb
    unfold kyDecideRL3 kyDecideRC3
    rcases h1 : kyDecideC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
      (primesBelow Bd) Bd rs with _ | b1
    · rw [h1] at hb
      simp only
      rcases h2 : (g0s.findSome? fun g0 ↦
          kyIndepBranch Fc ks lv m n j g M zN gs A B kt l cs g0 R) with _ | b2
      · rw [Option.orElse_none]; exact ⟨b, hb⟩
      · rw [Option.orElse_some]; exact ⟨b2, rfl⟩
    · exact ⟨b1, rfl⟩

  -- correctness of every answer of `kyDecideRL3`
  have hcorr : ∀ R b, kyDecideRL3 Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R =
      some b → (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) *
        θ ^ j) ↔ b = true) := fun R b hb ↦
    T.kyDecideRC3_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt l cs
      _ _ rs g0s _ R b hb
  by_cases hD4 : ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) *
      θ ^ j) ∧ ∃ z, krZ Fc ks lv m n A = some z ∧ ∀ g0 ∈ g0s,
        powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] →
        ∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)), ∀ N av, 1 ≤ N →
          ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
            (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
            (kyRMult m n j M cs zN gs f N av) 1
  · obtain ⟨hne, z, hz, hall⟩ := hD4
    by_cases hacc : ∃ g0 ∈ g0s, powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] ∧
        ky3OK Fc ks m n j M g A B kt l cs zN gs z g0 = true
    · obtain ⟨g0, hg0m, hg0c, h3⟩ := hacc
      obtain ⟨f, hf, hnr⟩ := hall g0 hg0m hg0c
      obtain ⟨K0, hK0⟩ := kyIndep3_complete Fc ks h3 hnr
      refine ⟨max R0 K0, fun R hR' ↦ Or.inl ?_⟩
      rcases hRL : kyDecideRL Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R
        with _ | b
      · -- `kyDecideRL` does not answer: the independence branch at `g0` answers
        have hRC : kyDecideRC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs g0s (kyRelCands n R) = none := hRL
        have hC : kyDecideC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs = none := by
          unfold kyDecideRC at hRC
          rcases e : kyDecideC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs with _ | b'
          · rfl
          · rw [e] at hRC; exact absurd hRC (by simp)
        have hacc' : (!(decide (1 < n) && decide (0 < j) && decide (j < n) &&
            decide (Nat.Coprime j n))) = false := by
          simp only [decide_eq_true hn1, decide_eq_true hj0, decide_eq_true hjn,
            decide_eq_true hjc]
          rfl
        have hcst : kyConst Fc ks m n j g A B kt l cs = true := by
          by_contra hcst
          have : (kyDecideC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
              (primesBelow Bd) Bd rs).isSome := by
            unfold kyDecideC
            dsimp only
            rw [if_neg (by rw [hacc']; decide), if_neg hr0, if_neg (by simp [hok]),
              if_pos (by simpa using hcst)]
            rfl
          rw [hC] at this; exact absurd this (by simp)
        have hbr : kyIndepBranch Fc ks lv m n j g M zN gs A B kt l cs g0 R = some false := by
          unfold kyIndepBranch
          rw [if_neg (by rw [hacc']; decide), if_neg hr0, if_neg (by simp [hok]),
            if_neg (by simp [hcst]), if_neg (by simp [hF hcst]), hz]
          dsimp only
          rw [if_neg (by simp [hg0c]), if_pos (List.any_eq_true.mpr ⟨f, hf, hK0 R (by omega)⟩)]
        have hfs : (g0s.findSome? fun g0 ↦
            kyIndepBranch Fc ks lv m n j g M zN gs A B kt l cs g0 R).isSome := by
          rw [List.findSome?_isSome_iff]
          exact ⟨g0, hg0m, by rw [hbr]; rfl⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hfs
        have hRL3 : kyDecideRL3 Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R =
            some b := by
          unfold kyDecideRL3 kyDecideRC3
          rw [hC]
          simp only
          rw [hb, Option.orElse_some]
        exact ⟨b, hRL3, hcorr R b hRL3⟩
      · obtain ⟨b', hb'⟩ := hlift R b hRL
        exact ⟨b', hb', hcorr R b' hb'⟩
    · push_neg at hacc
      refine ⟨R0, fun R _ ↦ Or.inr (Or.inr (Or.inr ⟨hne, z, hz, fun g0 hg0m hg0c ↦
        ⟨hall g0 hg0m hg0c, ?_⟩⟩))⟩
      have := hacc g0 hg0m hg0c
      simpa using this
  · refine ⟨R0, fun R hR' ↦ ?_⟩
    rcases hR R hR' with ⟨b, hb, hiff⟩ | h2 | h3 | h4
    · obtain ⟨b', hb'⟩ := hlift R b hb
      exact Or.inl ⟨b', hb', hcorr R b' hb'⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact absurd h4 hD4

end MTower

end Curves.MT
