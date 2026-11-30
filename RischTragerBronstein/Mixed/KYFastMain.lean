import RischTragerBronstein.Mixed.KYIndep3Main
import RischTragerBronstein.Mixed.KYColFast

/-!
# A faster order for the decision with relations and independence certificates

`kyDecideRC3` runs `kyDecideC` (torsion oracles), then the independence certificates `kyIndep3`,
then the Mordell–Weil relation branch. On the cube roots over `eˣ` of `tests/slow.txt` this takes
from 35 s (a relation exists) to more than an hour (independent classes, the torsion stage).
`kyDecideRC3F` runs the same three branches, each answer correct, in an order chosen by an
untrusted modular test, with a faster relation branch:

* **the relation branch `kyRelBranchF`**: the relation branch of `kyDecideRC` with the columns by
  the adjugate (`kySolveRCF = kySolveRC`, `KYColFast.lean`), first with the candidates `(N, a)`
  whose relation holds modulo two primes of good reduction (`kyRelFilt`: the columns of the
  principality test, on the data reduced modulo `p`, are rank deficient over `𝔽_p`; untrusted,
  only an order), then with all the candidates (each failing candidate costs a full
  linear-algebra test over `Kₘ ⊗ N`, about 0.2 s; the tool has 38 candidates per component);
* **the order** (`kyRelFirst`): if some candidate passes the modular test, the relation branch,
  `kyDecideC`, the independence branch; otherwise the independence branch (height certificates
  over `ℚ`, below a second), `kyDecideC`, the relation branch.

Results:

* **`kyDecideRC3F_correct`**: every answer is correct (`kyIndepBranch_spec` with `ky_rel_neg`,
  `kyDecideRC_correct`, `kyRelBranch_correct` through `kyRelBranchF_eq`);
* **`kyDecideRC3F_isSome`**: `kyDecideRC3F` answers whenever `kyDecideRC3` does;
* **`ky_decided_rel3F`**: the eventual-answer theorem `ky_decided_rel3` for `kyDecideRL3F`.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

section Filter

variable (m n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ)
  (gs : List (CPoly ℚ)) (z : LC m) (g0 : CPoly ℚ)

/-- The data of the principality tests reduced modulo a prime `p`: `A` and the points over the
poles and over `t = 0`. -/
structure KYRed where
  p : ℕ
  hp : Fact p.Prime
  fA : CPoly (ZMod p)
  pts : List (ZMod p × ZMod p)

/-- The reduced data at `p`, if `Kₘ ⊗ N` has a reduction there. -/
def kyRedAt (rs : ℕ → ℕ) (p : ℕ) : Option KYRed :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    (redAtNFM Fc m M rs p).map fun R ↦
      ⟨p, ⟨hp⟩, (kyFA Fc m M A).map R.red, List.ofFn fun i : Fin (cs.length * n + n) ↦
        (R.red (kyRAl Fc ks m n M cs i), R.red (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i))⟩
  else none

/-- The reduced data at the first `k` primes of `ps` where they exist. -/
def kyRedFirst (rs : ℕ → ℕ) : ℕ → List ℕ → List KYRed
  | 0, _ => []
  | _, [] => []
  | k + 1, p :: ps =>
    match kyRedAt Fc ks m n j M g A B kt l cs zN gs z g0 rs p with
    | some r => r :: kyRedFirst rs k ps
    | none => kyRedFirst rs (k + 1) ps

/-- The principality test of the relation candidate `(N, a)` for the component `f` on reduced
data (an order heuristic: `true` if the reduced columns are rank deficient). -/
def kyRelTest (r : KYRed) (d f N : ℕ) (a : List ℕ) : Bool :=
  haveI := r.hp
  let mq := kyRMult m n j M cs zN gs f N a
  let Γ := List.ofFn fun i : Fin (cs.length * n + n) ↦
    ((r.pts.getD i (0, 0)).1, (r.pts.getD i (0, 0)).2, 1 * mq i)
  let cols := colsN r.fA n d Γ (1 * ∑ q, mq q)
  !rankFull cols.length cols

/-- **The candidates first tried** (untrusted): those whose relation holds modulo two primes of
`ps` for some component. -/
def kyRelFilt (ps : List ℕ) (rs : ℕ → ℕ) (cands : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  let comps := (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)
  let reds := kyRedFirst Fc ks m n j M g A B kt l cs zN gs z g0 rs 2 ps
  let d := (kyFA Fc m M A).length - 1
  cands.filter fun c ↦ c.1 != 0 &&
    comps.any fun f ↦ reds.all fun r ↦ kyRelTest m n j M cs zN gs r d f c.1 c.2

end Filter

/-- **The relation branch with the filtered candidates first** and the columns by the adjugate. -/
def kyRelBranchF (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0 : CPoly ℚ) (cands : List (ℕ × List ℕ)) : Option Bool :=
  if !(decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n)) then none
  else if cs.length = 0 then none
  else if !kxOK Fc ks m A B kt l cs then none
  else if !kyConst Fc ks m n j g A B kt l cs then none
  else if !kyFieldOK Fc ks m n j g A B kt l cs M zN gs then none
  else
    match krZ Fc ks lv m n A with
    | none => none
    | some z =>
      if kyKap Fc ks m n A z = 0 then none
      else if !decide (powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z]) then none
      else
        match kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) cpf ps bound rs with
        | some none =>
          (kySolveRCF Fc ks lv m n j g M zN gs A B kt l cs z g0
            (kyRelFilt Fc ks m n j M g A B kt l cs zN gs z g0 ps rs cands)).orElse fun _ ↦
          kySolveRCF Fc ks lv m n j g M zN gs A B kt l cs z g0 cands
        | _ => none

/-- `kyRelBranchF` is the relation branch with the filtered candidates, then with all. -/
lemma kyRelBranchF_eq (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0 : CPoly ℚ) (cands : List (ℕ × List ℕ)) :
    kyRelBranchF Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0 cands =
      match krZ Fc ks lv m n A with
      | none => none
      | some z =>
        (kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0
          (kyRelFilt Fc ks m n j M g A B kt l cs zN gs z g0 ps rs cands)).orElse fun _ ↦
        kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0 cands := by
  unfold kyRelBranchF kyRelBranch
  simp only [kySolveRCF_eq]
  rcases hz : krZ Fc ks lv m n A with _ | z
  · split_ifs <;> rfl
  · simp only
    split_ifs <;> try rfl
    rcases kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) cpf ps bound rs with _ | _ | _ <;> rfl

/-- The independence branch over the candidates `γ₀`. -/
def kyIndepS (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (g0s : List (CPoly ℚ)) (kmax : ℕ) : Option Bool :=
  g0s.findSome? fun g0 ↦ kyIndepBranch Fc ks lv m n j g M zN gs A B kt l cs g0 kmax

/-- The relation branch `kyRelBranchF` over the candidates `γ₀`. -/
def kyRelS (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) : Option Bool :=
  g0s.findSome? fun g0 ↦ kyRelBranchF Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0 cands

/-- **The order heuristic** (untrusted): the relation branch first when some candidate relation
holds modulo two primes (`kyRelFilt` non-empty at the first `γ₀` with `γ₀ⁿ = κ`), else the
independence branch first. -/
def kyRelFirst (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (ps : List ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) : Bool :=
  if !kyFieldOK Fc ks m n j g A B kt l cs M zN gs then false else
  match krZ Fc ks lv m n A with
  | none => false
  | some z =>
    match g0s.find? (fun g0 ↦ decide (powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z])) with
    | none => false
    | some g0 => !(kyRelFilt Fc ks m n j M g A B kt l cs zN gs z g0 ps rs cands).isEmpty

/-- **The decision with relations and independence certificates, in a faster order**: when a
candidate relation holds modulo two primes, the relation branch (filtered candidates, columns by
the adjugate), `kyDecideC`, the independence branch; otherwise the independence branch,
`kyDecideC`, the relation branch. -/
def kyDecideRC3F (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  if kyRelFirst Fc ks lv m n j g M zN gs A B kt l cs ps rs g0s cands then
    ((kyRelS Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands).orElse fun _ ↦
      kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs).orElse fun _ ↦
      kyIndepS Fc ks lv m n j g M zN gs A B kt l cs g0s kmax
  else
    ((kyIndepS Fc ks lv m n j g M zN gs A B kt l cs g0s kmax).orElse fun _ ↦
      kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs).orElse fun _ ↦
      kyRelS Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands

lemma orElse3_some {x y z : Option Bool} {b : Bool}
    (h : (x.orElse fun _ ↦ y).orElse (fun _ ↦ z) = some b) : x = some b ∨ y = some b ∨ z = some b := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp_all [Option.orElse]

lemma orElse3_isSome {x y z : Option Bool} (h : x.isSome ∨ y.isSome ∨ z.isSome) :
    ∃ b, (x.orElse fun _ ↦ y).orElse (fun _ ↦ z) = some b := by
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;> simp_all [Option.orElse]

/-- `kyDecideRC3F` with certificates by search modulo `p`. -/
def kyDecideR3F (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) : Option Bool :=
  kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ searchCert fK n) ps bound rs g0s
    cands kmax

/-- `kyDecideRC3F` with local torsion certificates, the complete candidate list and height level
`R`. -/
def kyDecideRL3F (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (R : ℕ) : Option Bool :=
  kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n) ps bound rs g0s
    (kyRelCands n R) R

/-- **`kyDecideRC3F` answers whenever `kyDecideRC3` does.** -/
lemma kyDecideRC3F_isSome (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (kmax : ℕ) (b : Bool)
    (h : kyDecideRC3 Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax = some b) :
    ∃ b', kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax =
      some b' := by
  -- one of the three branches answers
  have hone : (kyIndepS Fc ks lv m n j g M zN gs A B kt l cs g0s kmax).isSome ∨
      (kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs).isSome ∨
      (kyRelS Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands).isSome := by
    unfold kyDecideRC3 at h
    rcases hC : kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs with _ | bC
    · rw [hC] at h
      simp only at h
      rcases hI : kyIndepS Fc ks lv m n j g M zN gs A B kt l cs g0s kmax with _ | bI
      · unfold kyIndepS at hI
        rw [hI, Option.orElse_none] at h
        right; right
        obtain ⟨g0, hg0m, hg0⟩ := List.exists_of_findSome?_eq_some h
        have hF : (kyRelBranchF Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0
            cands).isSome := by
          rw [kyRelBranchF_eq]
          rcases hz : krZ Fc ks lv m n A with _ | z
          · exfalso
            unfold kyRelBranch at hg0
            split_ifs at hg0
            rw [hz] at hg0
            exact absurd hg0 (by simp)
          · simp only
            rw [hg0]
            cases kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0
              (kyRelFilt Fc ks m n j M g A B kt l cs zN gs z g0 ps rs cands) <;> rfl
        unfold kyRelS
        rw [List.findSome?_isSome_iff]
        exact ⟨g0, hg0m, hF⟩
      · left; rfl
    · right; left; rfl
  unfold kyDecideRC3F
  split_ifs
  · exact orElse3_isSome (by tauto)
  · exact orElse3_isSome (by tauto)

universe u

variable {Fc ks lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 4000000 in
/-- **The decision with the independence certificates first is correct.** -/
theorem kyDecideRC3F_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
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
    (hdec : kyDecideRC3F Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands kmax =
      some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
      b = true := by
  -- every branch is correct
  have hI : ∀ b, kyIndepS Fc ks lv m n j g M zN gs A B kt l cs g0s kmax = some b →
      (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
        b = true) := fun b hb ↦ by
    obtain ⟨g0, -, hg0⟩ := List.exists_of_findSome?_eq_some hb
    obtain ⟨rfl, hn1, hj0, hjn, hjc, hok, hcst, hF, z, hz, hg0c, f, hf, hcert⟩ :=
      kyIndepBranch_spec hg0
    simp only [Bool.false_eq_true, iff_false]
    exact T.ky_rel_neg hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt l cs
      hn1 hj0 hjn hjc hok hcst hF z hz g0 hg0c f hf (kyIndep3_sound Fc ks hcert)
  have hC : ∀ b, kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs = some b →
      (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
        b = true) := fun b hb ↦ by
    have h1' : kyDecideRC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands =
        some b := by
      unfold kyDecideRC; rw [hb]
    exact T.kyDecideRC_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B
      kt l cs ps bound rs g0s cands b h1'
  have hR : ∀ b, kyRelS Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands = some b →
      (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
        b = true) := fun b hb ↦ by
    obtain ⟨g0, -, hg0⟩ := List.exists_of_findSome?_eq_some hb
    rw [kyRelBranchF_eq] at hg0
    rcases hz : krZ Fc ks lv m n A with _ | z
    · rw [hz] at hg0; exact absurd hg0 (by simp)
    · rw [hz] at hg0
      simp only at hg0
      rcases h1 : kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0
          (kyRelFilt Fc ks m n j M g A B kt l cs zN gs z g0 ps rs cands) with _ | b1
      · rw [h1, Option.orElse_none] at hg0
        exact T.kyRelBranch_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen
          B kt l cs ps bound rs g0 cands b hg0
      · rw [h1, Option.orElse_some] at hg0
        cases hg0
        exact T.kyRelBranch_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen
          B kt l cs ps bound rs g0 _ _ h1
  unfold kyDecideRC3F at hdec
  split_ifs at hdec
  · rcases orElse3_some hdec with h | h | h
    · exact hR b h
    · exact hC b h
    · exact hI b h
  · rcases orElse3_some hdec with h | h | h
    · exact hI b h
    · exact hC b h
    · exact hR b h

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The eventual-answer theorem for the faster order**: `ky_decided_rel3` with `kyDecideRL3F`
in place of `kyDecideRL3` (same exceptions). -/
theorem ky_decided_rel3F (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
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
      (∃ b, kyDecideRL3F Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R =
          some b ∧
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
  obtain ⟨rs, B0, h⟩ := T.ky_decided_rel3 hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ
    hθ hgen B kt l cs hn1 hj0 hjn hjc hr0 hok hF g0s hg0
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  obtain ⟨R0, hR⟩ := h Bd hBd
  refine ⟨R0, fun R hR' ↦ ?_⟩
  rcases hR R hR' with ⟨b, hb, -⟩ | h2
  · obtain ⟨b', hb'⟩ := kyDecideRC3F_isSome Fc ks lv m n j g M zN gs A B kt l cs _ _ _ rs g0s _ R
      b hb
    exact Or.inl ⟨b', hb', T.kyDecideRC3F_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos
      hcop θ hθ hgen B kt l cs _ _ rs g0s _ R b' hb'⟩
  · exact Or.inr h2

end MTower

end Curves.MT
