import RischTragerBronstein.Mixed.KYManinSup
import RischTragerBronstein.Mixed.UnifiedRootPoleF
import RischTragerBronstein.Mixed.TorsFast
import RischTragerBronstein.Mixed.UnifiedConstRoot
import RischTragerBronstein.Mixed.OneRad
import RischTragerBronstein.Mixed.CompleteDep

/-!
# Superelliptic Picard–Fuchs Manin Decision & Fast Weil-Hinted Superelliptic-Exponential Decider

This file wires the higher-order superelliptic Picard–Fuchs / Gauss–Manin independence certificates
of `KYManinSup.lean` (`n = 3, 4, 6`, general `deg A`, arbitrary tower data) together with a fast
Weil-zeta Jacobian-order hinted superelliptic curve decider into a verified `Uni.UOK` decider
`Uni.uDecideKYSup` (and `Uni.uDecideKYSupF` under the function semantics `RealizesF`):

1. **Superelliptic tower Picard–Fuchs decision (`kySupIndepBranch`, `kyDecideRCSup`)**:
   - `kySupIndepBranch` runs `kySupIndepCert` directly on all active residue components without
     needing `krZ` or `g0` over `t = 0` (covering `n = 3, 4, 6`, arbitrary `deg A`, irrational or
     non-constant data, and partially split fibres over `t = 0`), falling back to `kyDecideRC3F`.
   - `MTower.kyDecideRCSup_correct`: **100% unconditional soundness** (`kySupIndep_not_elementary`
     and `kyDecideRC3F_correct`).
   - `MTower.ky_decided_relSup`: conditional eventual decision under the explicit `Prop` hypothesis
     `MKTsup Fc ks` (never an axiom), narrowing the open Mordell–Weil exception of `ky_decided_rel3F`
     to isotrivial curves (`dC A = 0`).
   - `Front.frontRootAutoXSup`, `Front.frontRootAutoXSup_sound`, `Uni.uDecideRPSup`,
     `Uni.uDecideRPSup_ok : Uni.UOK Uni.uDecideRPSup`.

2. **Weil `#Jac(𝔽_p)` hinted superelliptic number-field front ends (`Sup.WeilHint`,
   `supPtsFrontHW`, `supMobFrontHW`, `uDecideSupHW`)**:
   - `Sup.WeilHint.hint` (untrusted): counts `#C(𝔽_{p^k})` (`1 ≤ k ≤ g ≤ 3`) on `yⁿ = P(u)`
     (`gcd(n, deg P) = 1`), reconstructs `#Jac(𝔽_p)` via Newton's zeta identities, and tests only
     the divisors of `#Jac(𝔽_p)` using `kerTest` + `colsNG`, proposing two split good primes of
     smallest reduced divisor order to the verified `torsOracleF` (`torsOracleF_spec`).
   - `Uni.uDecideSupHW`, `Uni.uDecideSupHW_ok : Uni.UOK Uni.uDecideSupHW`: decides constant-base
     and non-binomial superelliptic-exponential integrals (via `uDecideE0G`, e.g.
     `exp(x)/(exp(3*x)+exp(x)+1)^(1/3)`, `exp(x)/(exp(2*x)+1)^(1/4)`,
     `(exp(x)+1)/(exp(4*x)+exp(x)+1)^(1/4)`, and their `E` derivative counterparts).

3. **Combined unified decider (`Uni.uDecideKYSup`, `Uni.uDecideKYSup_ok`, `Uni.uDecideKYSupF`)**.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The superelliptic Picard–Fuchs independence branch** (answers only `some false`; does not
require `krZ` or `g0` over `t = 0`). -/
def kySupIndepBranch (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) :
    Option Bool :=
  if !(decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n)) then none
  else if cs.length = 0 then none
  else if !kxOK Fc ks m A B kt l cs then none
  else if !kyConst Fc ks m n j g A B kt l cs then none
  else if !kyFieldOK Fc ks m n j g A B kt l cs M zN gs then none
  else if ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).any
      (fun f ↦ kySupIndepCert Fc ks m n j M g A B kt l cs zN gs f) then some false
  else none

/-- What a `some` answer of `kySupIndepBranch` certifies. -/
lemma kySupIndepBranch_spec {Fc ks} [Fact (Irreducible (toPoly (fKc Fc)))]
    {m n j : ℕ} {g : LC m} {M : CPoly ℚ} [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    {zN : CPoly ℚ} {gs : List (CPoly ℚ)} {A B : GPoly (LC m)} {kt l : ℕ} {cs : List (LC m)}
    {b : Bool} (h : kySupIndepBranch Fc ks m n j g M zN gs A B kt l cs = some b) :
    b = false ∧
      ∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)),
        kySupIndepCert Fc ks m n j M g A B kt l cs zN gs f = true := by
  unfold kySupIndepBranch at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  cases h
  obtain ⟨f, hf, hcert⟩ := List.any_eq_true.mp h6
  exact ⟨rfl, f, hf, hcert⟩

/-- **The superelliptic tower decision**: when no modular relation candidate passes `kyRelFirst`,
runs the fast algebraic Picard–Fuchs branch `kySupIndepBranch` first, then `kyDecideRC3F`; when a
modular relation candidate passes `kyRelFirst`, tries `kyDecideRC3F` first and falls back to
`kySupIndepBranch`. -/
def kyDecideRCSup (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  if kyRelFirst Fc ks lv m n j g M zN gs A B kt l cs ps rs g0s cands then
    (kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax).orElse
      fun _ ↦ kySupIndepBranch Fc ks m n j g M zN gs A B kt l cs
  else
    (kySupIndepBranch Fc ks m n j g M zN gs A B kt l cs).orElse fun _ ↦
      kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax

/-- `kyDecideRCSup` with local certificates by search modulo `p`. -/
def kyDecideR3Sup (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  kyDecideRCSup Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ searchCert fK n) ps bound rs g0s
    cands kmax

/-- `kyDecideRCSup` with local torsion certificates, complete candidate list and height level `R`. -/
def kyDecideRLSup (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (R : ℕ) : Option Bool :=
  kyDecideRCSup Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n) ps bound rs g0s
    (kyRelCands n R) R

/-- `kyDecideRCSup` answers whenever `kyDecideRC3F` does. -/
lemma kyDecideRCSup_isSome (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) (b : Bool)
    (h : kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax =
      some b) :
    ∃ b', kyDecideRCSup Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax =
      some b' := by
  unfold kyDecideRCSup
  split_ifs
  · rw [h]; exact ⟨b, rfl⟩
  · cases kySupIndepBranch Fc ks m n j g M zN gs A B kt l cs with
    | none => rw [Option.orElse_none, h]; exact ⟨b, rfl⟩
    | some b' => exact ⟨b', rfl⟩

universe u

variable {Fc ks lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 4000000 in
-- combines kySupIndep_not_elementary and kyDecideRC3F_correct across both heuristic orders
/-- **Unconditional correctness of `kyDecideRCSup`**: every answer is correct without any extra
hypotheses or axioms. -/
theorem kyDecideRCSup_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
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
    (hdec : kyDecideRCSup Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax =
      some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
      b = true := by
  have hSup : ∀ b', kySupIndepBranch Fc ks m n j g M zN gs A B kt l cs = some b' →
      (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
        b' = true) := fun b' hb' ↦ by
    obtain ⟨rfl, f, hf, hcert⟩ := kySupIndepBranch_spec hb'
    simp only [Bool.false_eq_true, iff_false]
    exact T.kySupIndep_not_elementary hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ
      hgen B kt l cs f hf hcert
  unfold kyDecideRCSup at hdec
  split_ifs at hdec
  · rcases h3F : kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax
      with _ | b1
    · rw [h3F, Option.orElse_none] at hdec
      exact hSup b hdec
    · rw [h3F, Option.orElse_some, Option.some.injEq] at hdec
      subst hdec
      exact T.kyDecideRC3F_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen
        B kt l cs ps bound rs g0s cands kmax b1 h3F
  · rcases hS : kySupIndepBranch Fc ks m n j g M zN gs A B kt l cs with _ | b1
    · rw [hS, Option.orElse_none] at hdec
      exact T.kyDecideRC3F_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen
        B kt l cs ps bound rs g0s cands kmax b hdec
    · rw [hS, Option.orElse_some, Option.some.injEq] at hdec
      subst hdec
      exact hSup b1 hS

set_option maxHeartbeats 8000000 in
-- lifts ky_decided_rel3F and discharges every non-isotrivial independence case via MKTsup
open Classical in
/-- **Conditional eventual decision relative to `MKTsup`**: under the explicit Manin-kernel
hypothesis `hMKT : MKTsup Fc ks`, every non-isotrivial superelliptic curve (`dC A ≠ 0`) with
independent residue classes is certified by `kySupIndepBranch`, leaving only isotrivial curves
outside `ky3OK` (`A` has all constant coefficients). -/
theorem ky_decided_relSup (hMKT : MKTsup Fc ks)
    (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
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
      (∃ b, kyDecideRLSup Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R =
          some b ∧
        (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
          b = true)) ∨
      ((krZ Fc ks lv m n A = none ∧ ∃ ℓ, ℓ.Prime ∧ ℓ ∣ n ∧ (krZ Fc ks lv m ℓ A).isSome) ∨
        (∃ z, krZ Fc ks lv m n A = some z ∧ (∃ k < n,
          kyZeroQ Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs k = some none) ∧
          kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs ≠ some none) ∨
        ((A.all fun c ↦ (MO Fc ks m).isZero ((MO Fc ks m).deriv c)) = true ∧
          ¬ HasElementaryIntegral
            (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ∧
          ∃ z, krZ Fc ks lv m n A = some z ∧ ∀ g0 ∈ g0s,
            powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] →
            (∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)),
              ∀ N av, 1 ≤ N →
                ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
                  (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
                  (kyRMult m n j M cs zN gs f N av) 1) ∧
            ky3OK Fc ks m n j M g A B kt l cs zN gs z g0 = false)) := by
  obtain ⟨rs, B0, h⟩ := T.ky_decided_rel3F hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ
    hθ hgen B kt l cs hn1 hj0 hjn hjc hr0 hok hF g0s hg0
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  obtain ⟨R0, hR⟩ := h Bd hBd
  refine ⟨R0, fun R hR' ↦ ?_⟩
  rcases hR R hR' with ⟨b, hb, -⟩ | h1 | h2 | ⟨hne, z, hz, hall⟩
  · obtain ⟨b', hb'⟩ := kyDecideRCSup_isSome Fc ks lv m n j g M zN gs A B kt l cs _ _ _ rs g0s _ R
      b hb
    exact Or.inl ⟨b', hb', T.kyDecideRCSup_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos
      hcop θ hθ hgen B kt l cs _ _ rs g0s _ R b' hb'⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · have hacc' : (!(decide (1 < n) && decide (0 < j) && decide (j < n) &&
        decide (Nat.Coprime j n))) = false := by
      simp only [decide_eq_true hn1, decide_eq_true hj0, decide_eq_true hjn,
        decide_eq_true hjc]
      rfl
    by_cases hcst : kyConst Fc ks m n j g A B kt l cs = true
    · by_cases hiso : (A.all fun c ↦ (MO Fc ks m).isZero ((MO Fc ks m).deriv c)) = true
      · exact Or.inr (Or.inr (Or.inr ⟨hiso, hne, z, hz, hall⟩))
      · have hnoniso : !(A.all fun c ↦ (MO Fc ks m).isZero ((MO Fc ks m).deriv c)) = true := by
          simpa using hiso
        obtain ⟨g0, hg0m, hg0c⟩ := hg0 z hz
        obtain ⟨⟨f, hf, hnr⟩, -⟩ := hall g0 hg0m hg0c
        have hcert := hMKT m n j M g A B kt l cs zN gs z g0 f hn1 hj0 hjn hjc hok hcst (hF hcst)
          hnoniso hnr
        have hbr : kySupIndepBranch Fc ks m n j g M zN gs A B kt l cs = some false := by
          unfold kySupIndepBranch
          rw [if_neg (by rw [hacc']; decide), if_neg hr0, if_neg (by simp [hok]),
            if_neg (by simp [hcst]), if_neg (by simp [hF hcst]),
            if_pos (List.any_eq_true.mpr ⟨f, hf, hcert⟩)]
        have hSup_some : ∃ b', kyDecideRLSup Fc ks lv m n j g M zN gs A B kt l cs
            (primesBelow Bd) Bd rs g0s R = some b' := by
          unfold kyDecideRLSup kyDecideRCSup
          split_ifs
          · cases kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
              (primesBelow Bd) Bd rs g0s (kyRelCands n R) R with
            | none => rw [Option.orElse_none, hbr]; exact ⟨false, rfl⟩
            | some b' => exact ⟨b', rfl⟩
          · rw [hbr]; exact ⟨false, rfl⟩
        obtain ⟨b', hb'⟩ := hSup_some
        exact Or.inl ⟨b', hb', T.kyDecideRCSup_correct hmon hdeg m hn hc hk n j M zN gs A hsqc
          hdegpos hcop θ hθ hgen B kt l cs _ _ rs g0s _ R b' hb'⟩
    · have hC_some : (kyDecideC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
          (primesBelow Bd) Bd rs).isSome := by
        unfold kyDecideC
        dsimp only
        rw [if_neg (by rw [hacc']; decide), if_neg hr0, if_neg (by simp [hok]),
          if_pos (by simpa using hcst)]
        rfl
      have h3F_some : ∃ b, kyDecideRL3F Fc ks lv m n j g M zN gs A B kt l cs
          (primesBelow Bd) Bd rs g0s R = some b := by
        unfold kyDecideRL3F kyDecideRC3F
        split_ifs
        · exact orElse3_isSome (Or.inr (Or.inl hC_some))
        · exact orElse3_isSome (Or.inr (Or.inl hC_some))
      obtain ⟨b, hb⟩ := h3F_some
      obtain ⟨b', hb'⟩ := kyDecideRCSup_isSome Fc ks lv m n j g M zN gs A B kt l cs _ _ _ rs g0s
        _ R b hb
      exact Or.inl ⟨b', hb', T.kyDecideRCSup_correct hmon hdeg m hn hc hk n j M zN gs A hsqc
        hdegpos hcop θ hθ hgen B kt l cs _ _ rs g0s _ R b' hb'⟩

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- One component `q₁ θʲ` (`0 < j < n`) below an exponential, decided with `kyDecideR3Sup`. -/
def rootCompERSup (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK Fc m n)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (g : LC m) (A : GPoly (LC m)) (q1 : LC (m + 1)) (cq : List (LC m)) (ps : List ℕ) (bound : ℕ)
    (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  let O := MO Fc K m
  let sA := stripG O A q1.2.length q1.2
  match divLins Fc m K cq sA.1 with
  | none => none
  | some D1 =>
    let st := stripG O (tX Fc K m) D1.length D1
    if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
    if cq.length = 0 then
      krDecide Fc K lv m n j A (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero)))) st.2 sA.2
        ps bound rs
    else
      kyDecideR3Sup Fc K lv m n j g M zN gs A (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero))))
        st.2 sA.2 cq ps bound rs g0s cands kmax

/-- **The front end for `∫ ∑_{j<n} eⱼ θʲ`, `θⁿ = a`, with poles and superelliptic Picard–Fuchs
Manin certificates.** -/
def frontRootSumXSup (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (es : List EE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ))
    (kmax : ℕ) (N : ℕ) : Option Bool :=
  match (rspE a es pls).nodesOf.length with
  | 0 => none
  | m + 1 =>
    let E := rspE a es pls
    let K := ksOf Fc E
    let lv := lvOf Fc E
    let O := MO Fc K m
    if !(curveShape Fc && certC Fc K lv (m + 1)) then none else
    match comp Fc E.nodesOf K (m + 1) a, comp Fc E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some f0 =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ Nat.gcd n (degG O A) ≠ 1 ∨ n = 0 ∨
        n < es.length then none else
      let dj : ℕ → Option Bool := fun j ↦
        match comp Fc E.nodesOf K (m + 1) (es.getD j (EE.cst 0)),
          allSomeL ((pls.getD j []).map fun c ↦ comp Fc E.nodesOf K m c) with
        | some q, some cq =>
          if es.getD j (EE.cst 0) = EE.cst 0 then some true else
          match K m with
          | .prim η => rootComp Fc m K lv M n j zN (gss.getD j []) η A q cq ps bound rs
          | .exp g =>
            rootCompERSup Fc m K lv M n j zN (gss.getD j []) g A q cq ps bound rs g0s cands kmax
        | _, _ => none
      match elM Fc K lv (m + 1) f0 N,
        allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j) with
      | some b0, some bs => some (b0 && bs.all id)
      | _, _ => none
    | _, _ => none

/-- **The front end for `∫ s`, `s` rational in `θ`, `θⁿ = a`, with `frontRootSumXSup`.** -/
def frontRootAutoXSup (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (kmax : ℕ) (N : ℕ) : Option Bool :=
  if compsAgree Fc (rspE a es pls) n (s.splitN n a) es then
    frontRootSumXSup Fc M n zN a es pls gss ps bound rs g0s cands kmax N
  else none

universe u

variable {Fc} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `rootCompERSup` is correct.** -/
theorem rootCompERSup_spec (T : MTower Fc ks Cc L) (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK Fc m n)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (q1 : LC (m + 1)) (cq : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) (b : Bool)
    (hb : rootCompERSup Fc m ks lv M n j zN gs g A q1 cq ps bound rs g0s cands kmax = some b) :
    HasElementaryIntegral (T.ev (m + 1) q1 * θ ^ j) ↔ b = true := by
  classical
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  unfold rootCompERSup at hb
  dsimp only at hb
  have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m hTm) q) := fun q ↦
    (T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q).symm
  have hsA := stripG_spec (MO Fc ks m) (T.MP m hTm) A q1.2.length q1.2
  rcases hD1 : divLins Fc m ks cq (stripG (MO Fc ks m) A q1.2.length q1.2).1 with _ | D1
  · rw [hD1] at hb; cases hb
  rw [hD1] at hb
  dsimp only at hb
  have hdl := divLins_spec T m hTm cq _ D1 hD1
  have hq2 : T.evP m q1.2 = T.evP m A ^ (stripG (MO Fc ks m) A q1.2.length q1.2).2 *
      (T.evP m (prodLinG Fc ks m cq) * T.evP m D1) := by
    rw [haev q1.2, hsA, map_mul, map_pow, ← haev, ← haev, hdl]
  by_cases hd3 : degG (MO Fc ks m) (stripG (MO Fc ks m) (tX Fc ks m) D1.length D1).1 ≠ 0 ∨
      GPoly.isZero (MO Fc ks m) (stripG (MO Fc ks m) (tX Fc ks m) D1.length D1).1 = true
  · rw [if_pos hd3] at hb; cases hb
  rw [if_neg hd3] at hb
  push Not at hd3
  obtain ⟨hcv, hcne⟩ := evP_const T m hTm _ hd3.1 (by simpa using hd3.2)
  have hst := stripG_spec (MO Fc ks m) (T.MP m hTm) (tX Fc ks m) D1.length D1
  have hD1v : T.evP m D1 = T.ts m ^ (stripG (MO Fc ks m) (tX Fc ks m) D1.length D1).2 *
      T.ev m ((stripG (MO Fc ks m) (tX Fc ks m) D1.length D1).1.getD 0 (MO Fc ks m).zero) := by
    rw [haev D1, hst, map_mul, map_pow, T.toPoly_tX m hTm, aeval_X, ← haev, hcv]
  have hscale := ev_pair_scale T m hTm q1 (kxDen Fc ks m A
    (stripG (MO Fc ks m) (tX Fc ks m) D1.length D1).2
    (stripG (MO Fc ks m) A q1.2.length q1.2).2 cq) _ hcne (by
    rw [hq2, hD1v]
    simp only [kxDen, haev (GPoly.mul _ _ _), GPoly.toPoly_mul, map_mul, ← haev,
      T.evP_monoG m hTm, T.evP_powG m hTm]
    ring)
  rw [hscale]
  by_cases h0 : cq.length = 0
  · rw [if_pos h0] at hb
    obtain rfl := List.length_eq_zero_iff.mp h0
    have hden : T.evP m (kxDen Fc ks m A (stripG (MO Fc ks m) (tX Fc ks m) D1.length D1).2
        (stripG (MO Fc ks m) A q1.2.length q1.2).2 []) =
        T.ts m ^ (stripG (MO Fc ks m) (tX Fc ks m) D1.length D1).2 *
          T.evP m A ^ (stripG (MO Fc ks m) A q1.2.length q1.2).2 := by
      simp only [kxDen, haev (GPoly.mul _ _ _), GPoly.toPoly_mul, map_mul, ← haev,
        T.evP_monoG m hTm, T.evP_powG m hTm]
      rw [show prodLinG Fc ks m [] = [(MO Fc ks m).one] from rfl, evP_single Fc T m,
        T.ev_one_code m hTm, mul_one]
    rw [show ∀ (B Dn : GPoly (LC m)), T.ev (m + 1) ((B, Dn) : LC (m + 1)) =
      T.evP m B / T.evP m Dn from fun _ _ ↦ rfl, hden]
    exact T.krDecide_correct hmon hdeg m hn hc hk n j A hsqc hdegpos hcop θ hθ hgen _ _ _ ps bound
      rs b hb
  · rw [if_neg h0] at hb
    exact T.kyDecideRCSup_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen
      _ _ _ cq ps bound rs g0s cands kmax b hb

/-- **Every answer of `frontRootSumXSup` is correct.** -/
theorem frontRootSumXSup_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (es : List EE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ))
    (kmax : ℕ) (N : ℕ) (b : Bool)
    (hb : frontRootSumXSup Fc M n zN a es pls gss ps bound rs g0s cands kmax N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es pls).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootSumXSup at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es pls).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es pls).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs :
      (curveShape Fc && certC Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1)) =
        true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es pls)) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  rcases hqa : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 :
      comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) (es.getD 0 (EE.cst 0))
    with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  have hva := comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr a qa hqa
  by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = false := by
    simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
    ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
      (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m) A) = true ∨
      degG (MO Fc (ksOf Fc (rspE a es pls)) m) A = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es pls)) m) A) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, hgcd, hn0, _⟩ := hd2
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m) A = true := by
    simpa using hsq
  have hdegpos' : 0 < degG (MO Fc (ksOf Fc (rspE a es pls)) m) A := by omega
  have hnpos : 0 < n := by omega
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  set dj : ℕ → Option Bool := fun j ↦
    match comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1)
        (es.getD j (EE.cst 0)),
      allSomeL ((pls.getD j []).map fun c ↦
        comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) m c) with
    | some q, some cq =>
      if es.getD j (EE.cst 0) = EE.cst 0 then some true else
      match ksOf Fc (rspE a es pls) m with
      | .prim η => rootComp Fc m (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) M n j zN
          (gss.getD j []) η A q cq ps bound rs
      | .exp g => rootCompERSup Fc m (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) M n j zN
          (gss.getD j []) g A q cq ps bound rs g0s cands kmax
    | _, _ => none with hdj
  rcases hb0 : elM Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1) f0 N with _ | b0
  · rw [hb0] at hb; cases hb
  rcases hbs : allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j)
    with _ | bs
  · rw [hb0, hbs] at hb; cases hb
  rw [hb0, hbs] at hb
  obtain rfl := (Option.some.inj hb).symm
  obtain ⟨hbl, hbget⟩ := allSomeL_spec false _ bs hbs
  simp only [List.length_map, List.length_range] at hbl hbget
  have hdjs : ∀ j < n, j ≠ 0 → dj j = some (bs.getD j false) := by
    intro j hjn hj0
    simpa [List.getD_eq_getElem?_getD, List.getElem?_range hjn, hj0] using hbget j hjn
  have hbs0 : bs.getD 0 false = true := by
    have := hbget 0 hnpos
    simpa [List.getD_eq_getElem?_getD, List.getElem?_range hnpos] using this.symm
  have hcomp : ∀ j, 0 < j → j < n → ∃ bj, dj j = some bj ∧
      (HasElementaryIntegral (evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
        bj = true) := by
    intro j hj0 hjn
    have hbj := hdjs j hjn (by omega)
    refine ⟨_, hbj, ?_⟩
    have hbj' := hbj
    simp only [hdj] at hbj'
    rcases hq : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1)
      (es.getD j (EE.cst 0)) with _ | q
    · rw [hq] at hbj'; cases hbj'
    rcases hcq : allSomeL ((pls.getD j []).map fun c ↦
      comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) m c) with _ | cq
    · rw [hq, hcq] at hbj'; cases hbj'
    rw [hq, hcq] at hbj'
    dsimp only at hbj'
    by_cases hz : es.getD j (EE.cst 0) = EE.cst 0
    · rw [if_pos hz] at hbj'
      rw [← Option.some.inj hbj', hz]
      simp only [evE, Rat.cast_zero, zero_mul, iff_true]
      simpa using hasElementaryIntegral_of_deriv (0 : L)
    rw [if_neg hz] at hbj'
    rw [← comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr _ q hq]
    rcases hkk : ksOf Fc (rspE a es pls) m with η | g
    · have hkη := hkk
      simp only [hkk] at hbj'
      exact (rootComp_spec T hmon hdeg m hn hc hkη M n j hj0 hjn zN _ A hsqc hdegpos' hgcd θ hθA
        hgen q cq ps bound rs _ hbj').1
    · have hkg := hkk
      simp only [hkk] at hbj'
      exact rootCompERSup_spec T hmon hdeg m hn hc hkg M n j zN _ A hsqc hdegpos' hgcd θ hθA
        hgen q cq ps bound rs g0s cands kmax _ hbj'
  have hθmem : θ ^ n ∈ T.F (m + 1) := by
    rw [hθA, ← T.sem_poly_code m hTr]
    exact SetLike.coe_mem _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨X ^ n - C ⟨θ ^ n, hθmem⟩, monic_X_pow_sub_C _ hn0, ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C]
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have hs0 := elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen f0 N b0 hb0
  have hT'v : algebraMap (T.F (m + 1)) L (T'.ev (m + 1) f0) = T.ev (m + 1) f0 :=
    hT'ev (m + 1) le_rfl f0
  have hv0 := comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr _ f0 hf0
  have h0 : HasElementaryIntegral (T.ev (m + 1) f0) ↔ b0 = true := by
    rw [← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
    exact hs0.1
  rw [Bool.and_eq_true, all_id_iff, hbl]
  constructor
  · intro hf
    set cs : ℕ → LC (m + 1) := fun j ↦
      (comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1)
        (es.getD j (EE.cst 0))).getD f0 with hcsdef
    have hcsv : ∀ j < n,
        T.ev (m + 1) (cs j) = evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) := by
      intro j hjn
      by_cases hj0 : j = 0
      · subst hj0
        simp only [hcsdef, hf0, Option.getD_some]
        exact hv0
      · have hbj' := hdjs j hjn hj0
        simp only [hdj] at hbj'
        rcases hq : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1)
          (es.getD j (EE.cst 0)) with _ | q
        · rw [hq] at hbj'; cases hbj'
        simp only [hcsdef, hq, Option.getD_some]
        exact comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr _ q hq
    have hf' : HasElementaryIntegral (∑ j ∈ Finset.range n, T.ev (m + 1) (cs j) * θ ^ j) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcsv j (Finset.mem_range.mp hj)]]
      exact hf
    have hcomps := T.kl_componentsW hmon hdeg m hn hc A n hnpos hsqc hdegpos' θ hθA hgen cs hf'
    refine ⟨?_, fun j hjm ↦ ?_⟩
    · have := hcomps 0 hnpos
      rw [pow_zero, mul_one, hcsv 0 hnpos, ← hv0] at this
      exact h0.mp this
    · have hjn : j < n := hjm
      by_cases hj0 : j = 0
      · rw [hj0]; exact hbs0
      · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjn
        have := hcomps j hjn
        rw [hcsv j hjn] at this
        rw [hdjs j hjn hj0] at hbj
        rw [Option.some.inj hbj]
        exact hiff.mp this
  · rintro ⟨h0t, hall⟩
    refine HasElementaryIntegral.sum _ _ fun j hjm ↦ ?_
    have hjn := Finset.mem_range.mp hjm
    by_cases hj0 : j = 0
    · subst hj0
      rw [pow_zero, mul_one, ← hv0]
      exact h0.mpr h0t
    · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjn
      rw [hdjs j hjn hj0] at hbj
      exact hiff.mpr (Option.some.inj hbj ▸ hall j hjn)

/-- What an answer of `frontRootSumXSup` certifies about `a`. -/
lemma frontRootSumXSup_data (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (es : List EE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ))
    (kmax : ℕ) (N : ℕ) (b : Bool)
    (hb : frontRootSumXSup Fc M n zN a es pls gss ps bound rs g0s cands kmax N = some b) :
    ∃ (m : ℕ) (qa : LC (m + 1)), (rspE a es pls).nodesOf.length = m + 1 ∧
      certC Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1) = true ∧
      comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) a = some qa ∧
      degG (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = 0 ∧
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
          ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
            (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) = true ∧
      0 < degG (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
          ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
            (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) ∧ 0 < n := by
  classical
  unfold frontRootSumXSup at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es pls).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es pls).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb
  dsimp only at hb
  by_cases hcs :
      (curveShape Fc && certC Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1)) =
        true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.mp hcs
  rcases hqa : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 :
      comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) (es.getD 0 (EE.cst 0))
    with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m)
      (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
        ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero))))) = true ∨
      degG (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
          ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
            (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es pls)) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
          ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
            (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero))))) ≠ 1 ∨ n = 0 ∨
      n < es.length
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, -, hn0, -⟩ := hd2
  exact ⟨m, qa, hlen, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hsq,
    Nat.pos_of_ne_zero hdegpos, Nat.pos_of_ne_zero hn0⟩

/-- **Every answer of `frontRootAutoXSup` is correct.** -/
theorem frontRootAutoXSup_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (kmax : ℕ) (N : ℕ) (b : Bool)
    (hb : frontRootAutoXSup Fc M n zN a s es pls gss ps bound rs g0s cands kmax N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es pls).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rspE a es pls).nodesOf θ s) ↔ b = true := by
  classical
  unfold frontRootAutoXSup at hb
  split_ifs at hb with hag
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootSumXSup_data M n zN a es pls gss ps bound rs g0s cands kmax N b hb
  have hTn : T.n = m + 1 := by rw [hn]; exact hlen
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es pls)) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ n = T.evP m (qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul
      ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  have hsplit := SE.splitN_spec T _ n hn0 a θ hθ (T.F T.n).toSubfield (evE_mem T _)
    (fun w hw h0 ↦ theta_indep T m hTr _ hsqc hdegpos n hn0 θ hθA w
      (fun i ↦ by rw [← hTn]; exact hw i) h0) s
  have hag' := compsAgree_spec (rspE a es pls) n (s.splitN n a) es hag T m hlen hTr
  have hsum : evS T (rspE a es pls).nodesOf θ s = ∑ j ∈ range n,
      evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) * θ ^ j := by
    rw [hsplit]
    unfold valV
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hag' j (Finset.mem_range.mp hj)]
  rw [hsum]
  exact frontRootSumXSup_sound hmon hdeg M n zN a es pls gss ps bound rs g0s cands kmax N b hb T
    hn θ hθ hgen

end Curves.MT.Front

/-! ### Weil Jacobian-order proposal for superelliptic curves over `𝔽_p` (untrusted) -/

namespace Sup

namespace WeilHint

/-- Horner evaluation of `fr` at `x ∈ 𝔽_p`. -/
def evalModP (p : ℕ) (fr : Array ℕ) (x : ℕ) : ℕ := Id.run do
  let mut acc := 0
  for s in [0:fr.size] do
    let i := fr.size - 1 - s
    acc := (acc * x + fr[i]!) % p
  return acc

/-- Find `(a, b)` such that `T² − b T − a` has no root in `𝔽_p` (hence is irreducible). -/
def findIrr2 (p : ℕ) : ℕ × ℕ := Id.run do
  for b in [0:p] do
    for a in [1:p] do
      let mut hasRoot := false
      for t in [0:p] do
        if (t * t + (p - b) * t + (p - a)) % p == 0 then
          hasRoot := true
          break
      if !hasRoot then return (a, b)
  return (1, 1)

/-- Multiplication in `𝔽_p[T]/(T² − b T − a)`. -/
def mulF2 (p a b : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  let d2 := x.2 * y.2 % p
  ((x.1 * y.1 + a * d2) % p, (x.1 * y.2 + x.2 * y.1 + b * d2) % p)

/-- Exponentiation in `𝔽_p[T]/(T² − b T − a)`. -/
def powF2 (p a b : ℕ) (x : ℕ × ℕ) (e : ℕ) : ℕ × ℕ := Id.run do
  let mut r : ℕ × ℕ := (1, 0)
  let mut base := x
  let mut exp := e
  for _ in [0:64] do
    if exp == 0 then break
    if exp % 2 == 1 then r := mulF2 p a b r base
    base := mulF2 p a b base base
    exp := exp / 2
  return r

/-- Horner evaluation of `fr ∈ 𝔽_p[X]` at `x ∈ 𝔽_{p²}`. -/
def evalF2 (p a b : ℕ) (fr : Array ℕ) (x : ℕ × ℕ) : ℕ × ℕ := Id.run do
  let mut acc : ℕ × ℕ := (0, 0)
  for s in [0:fr.size] do
    let i := fr.size - 1 - s
    let prod := mulF2 p a b acc x
    acc := ((prod.1 + fr[i]!) % p, prod.2)
  return acc

/-- Find `(a, b)` such that `T³ − b T − a` has no root in `𝔽_p` (hence is irreducible). -/
def findIrr3 (p : ℕ) : ℕ × ℕ := Id.run do
  for b in [0:p] do
    for a in [1:p] do
      let mut hasRoot := false
      for t in [0:p] do
        let t3 := t * t % p * t % p
        if (t3 + (p - b) * t + (p - a)) % p == 0 then
          hasRoot := true
          break
      if !hasRoot then return (a, b)
  return (1, 1)

/-- Multiplication in `𝔽_p[T]/(T³ − b T − a)` (`T³ = a + b T`, `T⁴ = a T + b T²`). -/
def mulF3 (p a b : ℕ) (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d0 := x.1 * y.1
  let d1 := x.1 * y.2.1 + x.2.1 * y.1
  let d2 := x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
  let d3 := (x.2.1 * y.2.2 + x.2.2 * y.2.1) % p
  let d4 := x.2.2 * y.2.2 % p
  ((d0 + a * d3) % p, (d1 + b * d3 + a * d4) % p, (d2 + b * d4) % p)

/-- Exponentiation in `𝔽_p[T]/(T³ − b T − a)`. -/
def powF3 (p a b : ℕ) (x : ℕ × ℕ × ℕ) (e : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let mut r : ℕ × ℕ × ℕ := (1, 0, 0)
  let mut base := x
  let mut exp := e
  for _ in [0:64] do
    if exp == 0 then break
    if exp % 2 == 1 then r := mulF3 p a b r base
    base := mulF3 p a b base base
    exp := exp / 2
  return r

/-- Horner evaluation of `fr ∈ 𝔽_p[X]` at `x ∈ 𝔽_{p³}`. -/
def evalF3 (p a b : ℕ) (fr : Array ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := Id.run do
  let mut acc : ℕ × ℕ × ℕ := (0, 0, 0)
  for s in [0:fr.size] do
    let i := fr.size - 1 - s
    let prod := mulF3 p a b acc x
    acc := ((prod.1 + fr[i]!) % p, prod.2.1, prod.2.2)
  return acc

/-- `#Jac_C(𝔽_p)` for a smooth superelliptic curve `yⁿ = fr(x)` (`gcd(n, d) = 1`) of genus `g ≤ 3`
by counting `#C(𝔽_{p^k})` (`1 ≤ k ≤ g`) and applying Newton's identities + functional equation. -/
def jacOrder (p n d : ℕ) (fr : Array ℕ) : Option ℕ := Id.run do
  if p < 2 || n < 2 || d < 1 then return none
  let g := ((n - 1) * (d - 1)) / 2
  if g == 0 then return some 1
  let g1 := Nat.gcd n (p - 1)
  let e1 := (p - 1) / g1
  let mut c1 := 0
  for x in [0:p] do
    let v := evalModP p fr x
    if v == 0 then c1 := c1 + 1
    else if Cantor.powMod p v e1 == 1 then c1 := c1 + g1
  let N1 := 1 + c1
  if g == 1 then return some N1
  let S1 : Int := (p : Int) + 1 - (N1 : Int)
  let (a2i, b2i) := findIrr2 p
  let q2 := p * p
  let g2 := Nat.gcd n (q2 - 1)
  let e2 := (q2 - 1) / g2
  let mut c2 := 0
  for x0 in [0:p] do
    for x1 in [0:p] do
      let v := evalF2 p a2i b2i fr (x0, x1)
      if v == (0, 0) then c2 := c2 + 1
      else if powF2 p a2i b2i v e2 == (1, 0) then c2 := c2 + g2
  let N2 := 1 + c2
  let S2 : Int := (q2 : Int) + 1 - (N2 : Int)
  let a1 : Int := -S1
  let a2 : Int := -(a1 * S1 + S2) / 2
  let pI : Int := p
  if g == 2 then
    let J := 1 + a1 + a2 + pI * a1 + pI * pI
    return if 0 < J then some J.toNat else none
  if g == 3 && p ≤ 43 then
    let (a3i, b3i) := findIrr3 p
    let q3 := q2 * p
    let g3 := Nat.gcd n (q3 - 1)
    let e3 := (q3 - 1) / g3
    let mut c3 := 0
    for x0 in [0:p] do
      for x1 in [0:p] do
        for x2 in [0:p] do
          let v := evalF3 p a3i b3i fr (x0, x1, x2)
          if v == (0, 0, 0) then c3 := c3 + 1
          else if powF3 p a3i b3i v e3 == (1, 0, 0) then c3 := c3 + g3
    let N3 := 1 + c3
    let S3 : Int := (q3 : Int) + 1 - (N3 : Int)
    let a3 : Int := -(a2 * S1 + a1 * S2 + S3) / 3
    let J := 1 + a1 + a2 + a3 + pI * a2 + pI * pI * a1 + pI * pI * pI
    return if 0 < J then some J.toNat else none
  return none

/-- Positive divisors of `J` that are `≤ maxOrd`, in strictly increasing order. -/
def divisorsUpTo (J maxOrd : ℕ) : List ℕ := Id.run do
  if J == 0 then return []
  let mut small : Array ℕ := #[]
  let mut large : Array ℕ := #[]
  for d in [1 : min J maxOrd + 1] do
    if d * d > J then break
    if J % d == 0 then
      small := small.push d
      let q := J / d
      if q != d && q ≤ maxOrd then large := large.push q
  return small.toList ++ large.toList.reverse

/-- Find the reduced order `m_p ≤ maxOrd` of `pts` on `yⁿ = fr(x)` mod `p` by testing only
divisors of `#Jac(𝔽_p)` via `kerTest` + `colsNG`. -/
def orderAtP (p : ℕ) [Fact p.Prime] (fr : CPoly (ZMod p)) (n d : ℕ)
    (pts : List (ZMod p × ZMod p × ℕ)) (maxOrd : ℕ) : Option ℕ :=
  let sumMu := (pts.map fun q ↦ q.2.2).sum
  let test (m : ℕ) : Bool :=
    decide (1 ≤ m) &&
      kerTest p (colsNG fr n d (pts.map fun q ↦ (q.1, q.2.1, m * q.2.2)) (m * sumMu))
  let frN := ((CPoly.trim fr).map ZMod.val).toArray
  match jacOrder p n d frN with
  | some J => (divisorsUpTo J maxOrd).find? test
  | none => ((List.range (min maxOrd 80)).map (· + 1)).find? test

/-- Collect at most `np` good primes with reduced orders `≤ maxOrd`, stopping early once `np`
good primes have been found. -/
def collectOrds {K : Type*} [Field K] [DecidableEq K]
    (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)
    (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) (np maxOrd : ℕ) :
    List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc.reverse
  | p :: ps, acc =>
    if np ≤ acc.length then acc.reverse
    else if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      let α : Fin l.length → K := fun q ↦ (l.get q).1
      let β : Fin l.length → K := fun q ↦ (l.get q).2.1
      if goodPrime redAt cp fK n α β p then
        match redAt p with
        | some R =>
          match orderAtP p (fK.map R.red) n (fK.length - 1)
              (l.map fun q ↦ (R.red q.1, R.red q.2.1, q.2.2)) maxOrd with
          | some m => collectOrds redAt cp fK n l np maxOrd ps ((p, m) :: acc)
          | none => collectOrds redAt cp fK n l np maxOrd ps acc
        | none => collectOrds redAt cp fK n l np maxOrd ps acc
      else collectOrds redAt cp fK n l np maxOrd ps acc
    else collectOrds redAt cp fK n l np maxOrd ps acc

/-- **Weil-zeta torsion hint** (untrusted) for any superelliptic curve `yⁿ = fK(x)` with
`gcd(n, deg fK) = 1`: uses `Cantor.hint` when `n = 2`, and `jacOrder` + divisor `kerTest` for
`n ≥ 3` (or fallback). -/
def hint {K : Type*} [Field K] [DecidableEq K]
    (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)
    (ps : List ℕ) (np maxOrd : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  if n = 2 ∧ fK.length % 2 = 0 then
    Cantor.hint redAt cp ps np maxOrd fK n l
  else
    let ords := collectOrds redAt cp fK n l np maxOrd ps []
    let best := fun (os : List (ℕ × ℕ)) ↦
      os.foldl (fun (b : Option (ℕ × ℕ)) o ↦
        match b with
        | none => some o
        | some b => if o.2 < b.2 then some o else some b) none
    match best ords with
    | none => none
    | some o1 =>
      match best (ords.filter (· != o1)) with
      | none => none
      | some o2 => some (o1.1, o2.1, o1.2, o2.2)

end WeilHint

/-- Certificate provider trying `searchCert` first, falling back to `localCert` at small primes. -/
def fastCert {K : Type*} [Field K] [DecidableEq K] (fK : CPoly K) (n : ℕ) : CertProv K :=
  fun p _ R _ α ↦
    (searchCert fK n p R α).orElse fun _ ↦
      if p ≤ 37 then localCert fK n p R α else none

/-- `supPtsFrontO` accelerated with `torsOracleF` + `WeilHint.hint`. -/
def supPtsFrontHW (M f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) :
    Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        let red := nfRedAt (M := M) (M.map Rat.num)
        let fK := liftK (K := NF M) f
        let cp := fastCert fK n
        superFrontPtsF fK n ζ
          (torsOr
            (torsOracleF red cp (WeilHint.hint red cp (primesBelow B) 3 600 fK n) fK n)
            (torsOr (torsOracle red (primesBelow B) B fK n) (torsSearch fK n 2)))
          (nfRoots M) (nfNth M n) (A.map (liftK (K := NF M))) (liftK (K := NF M) D)
      else none
    | none => none
  else none

/-- `supMobFrontO` accelerated with `torsOracleF` + `WeilHint.hint`. -/
def supMobFrontHW (M e f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ) :
    Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        let red := nfRedAt (M := M) (M.map Rat.num)
        superFrontMobF (liftK (K := NF M) f) n ζ
          (fun P ↦
            let cp := fastCert P n
            torsOr
              (torsOracleF red cp (WeilHint.hint red cp (primesBelow B) 3 600 P n) P n)
              (torsOr (torsOracle red (primesBelow B) B P n) (torsSearch P n 2)))
          (nfRoots M) (nfNth M n) (NFC.mk M e) (A.map (liftK (K := NF M)))
          (liftK (K := NF M) D)
      else none
    | none => none
  else none

section SpecHW

open Differential IntermediateField EllAlgo EllQuad Jac NFC

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `supPtsFrontHW`**: every answer is unconditionally correct. -/
theorem supPtsFrontHW_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool)
    (h : supPtsFrontHW M f n A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsFrontHW at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])).2
  split at h
  swap
  · cases h
  split_ifs at h with hz
  obtain ⟨hn, hζ⟩ := hz
  rw [superFrontPtsF_eq] at h
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ n = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  have hspec := superFrontPts_spec hC x y hx ι (liftK (K := NF M) f) hn hyK hgen
    (isPrimRoot_spec hn hζ) _
    (fun hsq hcop ↦ torsOr_spec
      (torsOracleF_spec (nfRedAt (M := M) (M.map Rat.num)) _
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ hsq hcop)
      (torsOr_spec
        (torsOracle_spec (nfRedAt (M := M) (M.map Rat.num))
          (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)
        (torsSearch_spec _ hn 2))) _ _ _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

/-- **Correctness of `supMobFrontHW`**: every answer is unconditionally correct. -/
theorem supMobFrontHW_specI (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M e f : CPoly ℚ) (n : ℕ) (hy : y ^ n = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc) (ans : Bool)
    (h : supMobFrontHW M e f n A D B = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supMobFrontHW at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  split at h
  swap
  · cases h
  split_ifs at h with hz
  obtain ⟨hn, hζ⟩ := hz
  rw [superFrontMobF_eq] at h
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ n = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  have hspec := superFrontMob_spec hC x y hx ι (liftK (K := NF M) f) hn hyK hgen
    (isPrimRoot_spec hn hζ) _
    (fun P hsq hcop ↦ torsOr_spec
      (torsOracleF_spec (nfRedAt (M := M) (M.map Rat.num)) _
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ hsq hcop)
      (torsOr_spec
        (torsOracle_spec (nfRedAt (M := M) (M.map Rat.num))
          (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) (primesBelow B) B hsq hcop)
        (torsSearch_spec P hn 2))) _ _
    (NFC.mk M e) _ _ ans h
  rw [hspec]
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simp only [hA, map_liftK_comp]

end SpecHW

end Sup

/-! ### Expression-tree wrappers for `supPtsFrontHW` / `supMobFrontHW` and `KumCert.runHW` -/

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- Poles at finite points, Weil-hinted torsion oracle first. -/
def kumSupPtsHW (M p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supPtsFrontHW M p n AD.1 AD.2 B

/-- Möbius-transformed superelliptic front end at `e₀`, Weil-hinted torsion oracle first. -/
def kumSupMobHW (M e₀ p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supMobFrontHW M e₀ p n AD.1 AD.2 B

theorem kumSupPtsHW_spec (M p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) (ans : Bool)
    (h : kumSupPtsHW M p n e B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  have hM : Irreducible (toPoly M) := by unfold supPtsFrontHW at hf; exact irred_of_dite hf
  exact kum_transfer n p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsFrontHW_specI hC x y hx M p n hy hg A D B (@ι0) ans hf) T hn hgen

theorem kumSupMobHW_spec (M e₀ p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) (ans : Bool)
    (h : kumSupMobHW M e₀ p n e B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  have hM : Irreducible (toPoly M) := by unfold supMobFrontHW at hf; exact irred_of_dite hf
  exact kum_transfer n p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supMobFrontHW_specI hC x y hx M e₀ p n hy hg A D B (@ι0) ans hf) T hn hgen

/-- Run a `KumCert` with `kumSupPtsHW` and `kumSupMobHW` on superelliptic front ends. -/
def KumCert.runHW : KumCert → ℕ → CPoly ℚ → EE → Option Bool
  | .front (.supPts M B), n, p, e => kumSupPtsHW M p n e (max B 120)
  | .front (.supMob M e₀ B), n, p, e => kumSupMobHW M e₀ p n e (max B 120)
  | .front (.supPtsO M B), n, p, e => kumSupPtsHW M p n e (max B 120)
  | .front (.supMobO M e₀ B), n, p, e => kumSupMobHW M e₀ p n e (max B 120)
  | .quotT U V C RX RY kx ky n' p' e' inner, n, p, e =>
    if quotCheckT n p (ksOf (kumC n p) e) e U V C RX RY kx ky n' p' e' then inner.runHW n' p' e'
    else none
  | c, n, p, e => c.run n p e

/-- **Soundness of `KumCert.runHW`** across all fields and `quotT` subfields. -/
theorem KumCert.soundAllHW (c : KumCert) : ∀ (n : ℕ) (p : CPoly ℚ) (e : EE) (ans : Bool),
    c.runHW n p e = some ans →
    ∀ (Cc L : Type u) [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
      [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
      (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L), T.n = 0 → (∀ z : L, z ∈ T.F 0) →
      (ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e)) := by
  induction c with
  | front f =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    cases f with
    | supPts M B => exact kumSupPtsHW_spec M p n e (max B 120) ans h T hn hgen
    | supMob M e₀ B => exact kumSupMobHW_spec M e₀ p n e (max B 120) ans h T hn hgen
    | supPtsO M B => exact kumSupPtsHW_spec M p n e (max B 120) ans h T hn hgen
    | supMobO M e₀ B => exact kumSupMobHW_spec M e₀ p n e (max B 120) ans h T hn hgen
    | hypPts M B => exact (KumCert.front (.hypPts M B)).soundAll n p e ans h Cc L T hn hgen
    | hypMob M e₀ B => exact (KumCert.front (.hypMob M e₀ B)).soundAll n p e ans h Cc L T hn hgen
  | quotT U V C RX RY kx ky n' p' e' inner ih =>
    intro n p e ans h Cc L _ _ _ _ _ _ _ _ T hn hgen
    simp only [KumCert.runHW] at h
    split_ifs at h with hc
    exact kum_quotT n p e U V C RX RY kx ky n' p' e' hc ans
      (fun {Cc' L'} _ _ _ _ _ _ _ _ T' hn' hg' ↦ ih n' p' e' ans h Cc' L' T' hn' hg') T hgen
  | fast => exact KumCert.fast.soundAll
  | genus0 a b cc => exact (KumCert.genus0 a b cc).soundAll
  | conic => exact KumCert.conic.soundAll
  | sub U V C RX RY n' p' A D f => exact (KumCert.sub U V C RX RY n' p' A D f).soundAll
  | quot U V C RV RX RY kx ky n' p' A D f =>
    exact (KumCert.quot U V C RV RX RY kx ky n' p' A D f).soundAll
  | ratSub U C A D => exact (KumCert.ratSub U C A D).soundAll
  | anti A => exact (KumCert.anti A).soundAll
  | antiR A => exact (KumCert.antiR A).soundAll

/-- Raw curve runner for `KumCert.runHW`. -/
def certRNHW (c : KumCert) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    c.runHW n p t
  else none

theorem rawSoundN_certHW (c : KumCert) : RawSoundN.{u} (certRNHW c) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNHW at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree n hn p hsq hdeg t hnf d
    (fun T hn' hg' ↦ c.soundAllHW n p t d h K F T hn' hg') hC hconst x y hx hy hgen

/-- `KS.searchKS` run through `KumCert.runHW`. -/
def kumSearchAnsHW (n : ℕ) (p : CPoly ℚ) (e : EE) :
    Option {b : Bool // ∃ c : KumCert, c.runHW n p e = some b} :=
  KS.searchKS n p e {b : Bool // ∃ c : KumCert, c.runHW n p e = some b} fun c ↦
    if c.propose then
      match h : c.runHW n p e with
      | some b => some ⟨b, c, h⟩
      | none => none
    else none

/-- Raw curve decider using `kumSearchAnsHW`. -/
def searchRNHW (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    (kumSearchAnsHW n p t).map Subtype.val
  else none

theorem rawSoundN_searchRNHW : RawSoundN.{u} searchRNHW := by
  intro n p t d h
  unfold searchRNHW at h
  split_ifs at h with hok
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, hc⟩ := b.2
  refine rawSoundN_certHW c n p t b.1 ?_
  unfold certRNHW
  simp only [hok, ↓reduceIte]
  exact hc

/-- Pseudo-elliptic split (`KF.splitCand`) followed by `searchRNHW`. -/
def kfRNHW (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  match KF.splitCand n p t with
  | some _ => splitRN KF.splitCand searchRNHW n p t
  | none => searchRNHW n p t

theorem rawSoundN_kfRNHW : RawSoundN.{u} kfRNHW := by
  intro n p t d h
  unfold kfRNHW at h
  split at h
  · exact rawSoundN_splitRN _ _ rawSoundN_searchRNHW n p t d h
  · exact rawSoundN_searchRNHW n p t d h

end Curves.MT.Front

/-! ### Unified `Uni.UOK` deciders `uDecideRPSup`, `uDecideSupHW`, `uDecideKYSup`, `uDecideKYSupF` -/

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- `frontRootAutoXSup` over `ℚ(ζₙ)` for `n = 3, 4, 6`. -/
def rootXSuprun (n : ℕ) (ae : EE) (s : SE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) : Option Bool :=
  if n = 3 then
    frontRootAutoXSup (lineC [0, -1]) [1, 1, 1] 3 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 3) 6 N
  else if n = 4 then
    frontRootAutoXSup (lineC [0, -1]) [1, 0, 1] 4 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 4) 6 N
  else if n = 6 then
    frontRootAutoXSup (lineC [0, -1]) [1, -1, 1] 6 [0, 1] ae s es pls gss ps 30 (fun _ ↦ 2) g0s
      (relCandsL 6) 6 N
  else none

/-- Verified runner for a cube, fourth, or sixth root over a tower with poles, using
`frontRootAutoXSup` (Picard–Fuchs Manin independence + Mordell–Weil relation search). -/
def runRootTowerXSup (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) (e : UE) :
    Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root n aU) e).bind fun s ↦
    if towerOK n aU e ae s (rspE ae es pls) then rootXSuprun n ae s es pls gss g0s ps N else none

universe u

/-- **Unconditional correctness of `runRootTowerXSup`.** -/
theorem runRootTowerXSup_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (n : ℕ) (aU : UE) (es : List EE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (g0s : List (CPoly ℚ)) (ps : List ℕ) (N : ℕ) (e : UE)
    (ans : Bool) (h : runRootTowerXSup n aU es pls gss g0s ps N e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootTowerXSup at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n aU e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  unfold rootXSuprun at h
  split_ifs at h with h3 h4 h6
  · have hrun := h
    subst h3
    exact (frontRootAutoXSup_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 1, 1] 3 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ 6 N ans hrun T hTn (ρ (.root 3 aU)) hθ hgen).symm
  · have hrun := h
    subst h4
    exact (frontRootAutoXSup_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 0, 1] 4 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ 6 N ans hrun T hTn (ρ (.root 4 aU)) hθ hgen).symm
  · have hrun := h
    subst h6
    exact (frontRootAutoXSup_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, -1, 1] 6 [0, 1]
      ae s es pls gss ps 30 (fun _ ↦ 2) g0s _ 6 N ans hrun T hTn (ρ (.root 6 aU)) hθ hgen).symm

/-- **The superelliptic tower decider on a unified expression**, using `rootPCands` and
`runRootTowerXSup`. -/
def uDecideRPSup (e : UE) : Option Bool :=
  (rootPCands e).findSome? fun c ↦ runRootTowerXSup c.n c.aU c.es c.pls c.gss c.g0s c.ps 8 e

/-- **`uDecideRPSup` is unconditionally correct.** -/
theorem uDecideRPSup_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideRPSup e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact runRootTowerXSup_spec _ _ _ _ _ _ _ 8 e ans hc hC x ρ hx hR hG

theorem uDecideRPSup_ok : UOK uDecideRPSup :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideRPSup_spec e ans h hC hc x ρ hx hR hG

/-- **One radical of a polynomial decided via `kfRNHW` (Weil-hinted superelliptic front ends).** -/
def uDecideSupHW (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run kfRNHW e
  | _ => none

/-- **`uDecideSupHW` is unconditionally correct.** -/
theorem uDecideSupHW_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideSupHW e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSupHW at h
  split at h
  · exact Prep.run_spec _ rawSoundN_kfRNHW _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem uDecideSupHW_ok : UOK uDecideSupHW :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideSupHW_spec e ans h hC hc x ρ hx hR hG

/-- Constant-base superelliptic curve chain: residue-free `uDecideSG`, cubic projection `cubeD`,
`uDecideOR`, and Weil-hinted `uDecideSupHW`. -/
def supCurveChain : UE → Option Bool :=
  orD uDecideSG (orD cubeD (orD uDecideOR uDecideSupHW))

theorem supCurveChain_ok : UOK supCurveChain :=
  orD_ok SG_ok (orD_ok cubeD_ok (orD_ok uDecideOR_ok uDecideSupHW_ok))

/-- **Unified `UOK` decider for mixed superelliptic-exponential and algebraic superelliptic
integrals**: tries the `v = exp x` curve chain `uDecideE0G supCurveChain`, then the non-constant
Picard–Fuchs Manin tower decider `uDecideRPSup`, then `supCurveChain` directly in `x`. -/
def uDecideKYSup : UE → Option Bool :=
  orD (uDecideE0G supCurveChain) (orD uDecideRPSup supCurveChain)

/-- **`uDecideKYSup` satisfies `Uni.UOK`.** -/
theorem uDecideKYSup_ok : UOK uDecideKYSup :=
  orD_ok (uDecideE0G_ok supCurveChain supCurveChain_ok)
    (orD_ok uDecideRPSup_ok supCurveChain_ok)

/-- **`uDecideKYSup` is unconditionally correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKYSup_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideKYSup e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  uDecideKYSup_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **`uDecideKYSup` with dependent exponential/root normalization (`exp(k*x) ↦ exp(x)^k`)**,
sound in the function semantics `RealizesF`. -/
def uDecideKYSupF (e : UE) : Option Bool :=
  (uDecideKYSup e).orElse fun _ ↦
    if depOK e then uDecideKYSup (normDep e) else none

/-- **Every answer of `uDecideKYSupF` is unconditionally correct under `RealizesF`.** -/
theorem uDecideKYSupF_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideKYSupF e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKYSupF at h
  rcases h1 : uDecideKYSup e with _ | b
  · rw [h1, Option.orElse_none] at h
    split_ifs at h with hd
    obtain ⟨ρ', hR', hG', hv'⟩ := normDep_spec e hd x ρ hRF hG
    rw [← hv']
    exact uDecideKYSup_spec (normDep e) ans h hC hconst x ρ' hx hR' hG'
  · rw [h1, Option.orElse_some, Option.some.injEq] at h
    subst h
    exact uDecideKYSup_spec e b h1 hC hconst x ρ hx hRF.1 hG

end Uni
