import RischTragerBronstein.Mixed.Ell3PM
import RischTragerBronstein.Mixed.IndepQ

/-!
# Independence certificates on `Y² = X³ + B` over `ℚ` for the cube-root relation question

Executable arithmetic on point codes `Option (ℚ × ℚ)` of `W : Y² = X³ + B` (`addQ`, `negQ`,
`nsmulQ`, `zsmulQ`, with specifications against Mathlib's group law: `addQ_spec`, …), the torsion
search `torsQ`, and the certificate

`cert3 k B U V E = recQ U E ∨ recQ V E ∨ (E torsion ∧ (recQ1 U ∨ recQ1 V))`

(`recQ`, `recQ1`: Néron–Tate height certificates over `ℚ`, `IndepQ`).

* **`cert3_sound`**: a passing certificate excludes `3(N U + αE) = 3(N V + βE) = 0` for all
  `N ≥ 1`, `α, β ∈ ℤ`;
* **`cert3_complete`**: if no `N ≥ 1`, `α, β` give `N U + αE = N V + βE = 0`, the certificate
  passes at every large level (Northcott, through `recQ_complete`, `recQ1_complete`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine FFHeight

namespace Ell3

section Arith

variable (B : ℚ)

/-- Addition of point codes on `Y² = X³ + B`. -/
def addQ : Option (ℚ × ℚ) → Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none, q => q
  | some p, none => some p
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 ∧ y1 = -y2 then none
    else
      let ℓ := if x1 = x2 then 3 * x1 ^ 2 / (y1 - -y1) else (y1 - y2) / (x1 - x2)
      let x3 := ℓ ^ 2 - x1 - x2
      some (x3, -(ℓ * (x3 - x1) + y1))

/-- Negation of point codes. -/
def negQ : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none => none
  | some (x, y) => some (x, -y)

/-- `k P`. -/
def nsmulQ : ℕ → Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | 0, _ => none
  | k + 1, p => addQ (nsmulQ k p) p

/-- `n P`. -/
def zsmulQ (n : ℤ) (p : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  if 0 ≤ n then nsmulQ n.toNat p else negQ (nsmulQ (-n).toNat p)

lemma relC_some {x y : ℚ} {P : (WS B).Point} (h : RelC 0 B (some (x, y)) P) :
    ∃ hP, P = Point.some x y hP := by
  rcases P with _ | ⟨x', y', hP⟩
  · exact absurd h (by simp [RelC])
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨hP, rfl⟩

lemma relC_none {P : (WS B).Point} (h : RelC 0 B none P) : P = 0 := by
  rcases P with _ | ⟨x', y', hP⟩
  · rfl
  · exact absurd h (by simp [RelC])

lemma addQ_spec {p q : Option (ℚ × ℚ)} {P Q : (WS B).Point} (hp : RelC 0 B p P)
    (hq : RelC 0 B q Q) : RelC 0 B (addQ p q) (P + Q) := by
  rcases p with _ | ⟨x1, y1⟩
  · rw [relC_none B hp, zero_add]; exact hq
  rcases q with _ | ⟨x2, y2⟩
  · rw [relC_none B hq, add_zero]; exact hp
  obtain ⟨h1, rfl⟩ := relC_some B hp
  obtain ⟨h2, rfl⟩ := relC_some B hq
  by_cases hxy : x1 = x2 ∧ y1 = -y2
  · rw [Point.add_of_Y_eq hxy.1 (by rw [ws_negY]; exact hxy.2)]
    simp only [addQ, if_pos hxy]
    trivial
  · have hxy' : ¬(x1 = x2 ∧ y1 = (WS B).negY x2 y2) := by rw [ws_negY]; exact hxy
    rw [Point.add_some hxy']
    simp only [addQ, if_neg hxy]
    refine ⟨?_, ?_⟩
    · by_cases hx : x1 = x2
      · have hy : y1 ≠ (WS B).negY x2 y2 := fun h ↦ hxy' ⟨hx, h⟩
        rw [slope_of_Y_ne hx hy]
        simp [hx, FFHeight.shortF, negY]
      · rw [slope_of_X_ne hx]
        simp [hx, FFHeight.shortF]
    · by_cases hx : x1 = x2
      · have hy : y1 ≠ (WS B).negY x2 y2 := fun h ↦ hxy' ⟨hx, h⟩
        rw [slope_of_Y_ne hx hy]
        simp [hx, FFHeight.shortF, negY, addY, negAddY, addX]
      · rw [slope_of_X_ne hx]
        simp [hx, FFHeight.shortF, negY, addY, negAddY, addX]

lemma negQ_spec {p : Option (ℚ × ℚ)} {P : (WS B).Point} (hp : RelC 0 B p P) :
    RelC 0 B (negQ p) (-P) := by
  rcases p with _ | ⟨x, y⟩
  · rw [relC_none B hp, neg_zero]; trivial
  obtain ⟨h, rfl⟩ := relC_some B hp
  rw [Point.neg_some]
  exact ⟨rfl, by rw [ws_negY]⟩

lemma nsmulQ_spec {p : Option (ℚ × ℚ)} {P : (WS B).Point} (hp : RelC 0 B p P) :
    ∀ k : ℕ, RelC 0 B (nsmulQ k p) (k • P)
  | 0 => by rw [zero_smul]; trivial
  | k + 1 => by rw [succ_nsmul]; exact addQ_spec B (nsmulQ_spec hp k) hp

lemma zsmulQ_spec {p : Option (ℚ × ℚ)} {P : (WS B).Point} (hp : RelC 0 B p P) (n : ℤ) :
    RelC 0 B (zsmulQ n p) (n • P) := by
  unfold zsmulQ
  split_ifs with hn
  · have := nsmulQ_spec B hp n.toNat
    rwa [← natCast_zsmul, Int.toNat_of_nonneg hn] at this
  · have := negQ_spec B (nsmulQ_spec B hp (-n).toNat)
    rwa [← natCast_zsmul, Int.toNat_of_nonneg (by omega), ← neg_zsmul, neg_neg] at this

lemma relC_unique {p : Option (ℚ × ℚ)} {P Q : (WS B).Point} (hP : RelC 0 B p P)
    (hQ : RelC 0 B p Q) : P = Q := by
  rcases p with _ | ⟨x, y⟩
  · rw [relC_none B hP, relC_none B hQ]
  · obtain ⟨h1, rfl⟩ := relC_some B hP
    obtain ⟨h2, rfl⟩ := relC_some B hQ
    rfl

lemma isNone_iff {p : Option (ℚ × ℚ)} {P : (WS B).Point} (hP : RelC 0 B p P) :
    p.isNone = true ↔ P = 0 := by
  rcases p with _ | ⟨x, y⟩
  · simp [relC_none B hP]
  · obtain ⟨h, rfl⟩ := relC_some B hP
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
    exact fun h0 ↦ by cases h0

/-- The torsion search: `k E = 0` for some `1 ≤ k ≤ kmax`. -/
def torsQ (kmax : ℕ) (p : Option (ℚ × ℚ)) : Bool :=
  (List.range kmax).any fun k ↦ (nsmulQ (k + 1) p).isNone

lemma torsQ_sound {kmax : ℕ} {p : Option (ℚ × ℚ)} {P : (WS B).Point} (hP : RelC 0 B p P)
    (h : torsQ kmax p = true) : ∃ k : ℕ, 0 < k ∧ k • P = 0 := by
  simp only [torsQ, List.any_eq_true, List.mem_range] at h
  obtain ⟨k, -, hk⟩ := h
  exact ⟨k + 1, by omega, (isNone_iff B (nsmulQ_spec B hP (k + 1))).mp hk⟩

lemma torsQ_complete {p : Option (ℚ × ℚ)} {P : (WS B).Point} (hP : RelC 0 B p P) {k : ℕ}
    (hk : 0 < k) (h0 : k • P = 0) : ∀ kmax, k ≤ kmax → torsQ kmax p = true := by
  intro kmax hkm
  simp only [torsQ, List.any_eq_true, List.mem_range]
  refine ⟨k - 1, by omega, ?_⟩
  rw [isNone_iff B (nsmulQ_spec B hP (k - 1 + 1))]
  rw [show k - 1 + 1 = k by omega]; exact h0

end Arith

/-! ### The certificate -/

/-- **The independence certificate.** -/
def cert3 (kmax : ℕ) (B : ℚ) (pU pV pE : Option (ℚ × ℚ)) : Bool :=
  recQ kmax 0 B pU pE || recQ kmax 0 B pV pE ||
    (torsQ kmax pE && (recQ1 kmax 0 B pU || recQ1 kmax 0 B pV))

section Cert

variable {B : ℚ} (hB : B ≠ 0) {pU pV pE : Option (ℚ × ℚ)} {U V E : (WS B).Point}
  (hU : RelC 0 B pU U) (hV : RelC 0 B pV V) (hE : RelC 0 B pE E)

local notation "cI" => (fun a b : ℚ ↦ Classical.propDecidable (a = b))

lemma disc0 (hB : B ≠ 0) : 4 * (0 : ℚ) ^ 3 + 27 * B ^ 2 ≠ 0 := by
  have : B ^ 2 ≠ 0 := pow_ne_zero _ hB
  intro h; apply this; linarith

include hB in
/-- Independence from the two-point certificate (Rat instance). -/
lemma indep_of_recQ {k : ℕ} {p q : Option (ℚ × ℚ)} {P Q : (WS B).Point} (hP : RelC 0 B p P)
    (hQ : RelC 0 B q Q) (h : recQ k 0 B p q = true) :
    ∀ m n : ℤ, m • P = n • Q → m = 0 ∧ n = 0 := by
  intro m n hmn
  have hI := recQ_sound k 0 B p q h (disc0 hB)
  exact hI P Q hP hQ m n ((inst_irrel (W := WS B) instDecidableEqRat cI P Q m n).mp hmn)

include hB in
lemma nt_of_recQ1 {k : ℕ} {p : Option (ℚ × ℚ)} {P : (WS B).Point} (hP : RelC 0 B p P)
    (h : recQ1 k 0 B p = true) : ∀ n : ℤ, n • P = 0 → n = 0 := by
  intro n hn
  have hI := recQ1_sound k 0 B p h (disc0 hB)
  exact hI P hP n ((inst_irrel0 (W := WS B) instDecidableEqRat cI P n).mp hn)

include hB hU hV hE in
/-- **Soundness**: a passing certificate excludes `3(N U + αE) = 3(N V + βE) = 0`. -/
theorem cert3_sound {kmax : ℕ} (h : cert3 kmax B pU pV pE = true) (N : ℕ) (hN : 1 ≤ N)
    (α β : ℤ) : ¬((3 : ℤ) • ((N : ℤ) • U + α • E) = 0 ∧ (3 : ℤ) • ((N : ℤ) • V + β • E) = 0) := by
  rintro ⟨h1, h2⟩
  have e1 : (3 * (N : ℤ)) • U = (-(3 * α)) • E := by
    rw [smul_add, smul_smul, smul_smul] at h1
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact h1
  have e2 : (3 * (N : ℤ)) • V = (-(3 * β)) • E := by
    rw [smul_add, smul_smul, smul_smul] at h2
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact h2
  simp only [cert3, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (hc | hc) | ⟨ht, hc | hc⟩
  · have := (indep_of_recQ hB hU hE hc _ _ e1).1; omega
  · have := (indep_of_recQ hB hV hE hc _ _ e2).1; omega
  · obtain ⟨k, hk, hk0⟩ := torsQ_sound B hE ht
    have hk0' : (k : ℤ) • E = 0 := by rw [natCast_zsmul]; exact hk0
    have : ((k : ℤ) * (3 * N)) • U = 0 := by
      rw [mul_smul, e1, smul_comm, hk0', smul_zero]
    have := nt_of_recQ1 hB hU hc _ this
    have : (k : ℤ) * (3 * N) ≠ 0 := by positivity
    contradiction
  · obtain ⟨k, hk, hk0⟩ := torsQ_sound B hE ht
    have hk0' : (k : ℤ) • E = 0 := by rw [natCast_zsmul]; exact hk0
    have : ((k : ℤ) * (3 * N)) • V = 0 := by
      rw [mul_smul, e2, smul_comm, hk0', smul_zero]
    have := nt_of_recQ1 hB hV hc _ this
    have : (k : ℤ) * (3 * N) ≠ 0 := by positivity
    contradiction

lemma recQ_mono {k k' : ℕ} {a b : ℚ} {p q : Option (ℚ × ℚ)} (hk : k ≤ k')
    (h : recQ k a b p q = true) : recQ k' a b p q = true := by
  rcases p with _ | ⟨x1, y1⟩ <;> rcases q with _ | ⟨x2, y2⟩ <;> simp only [recQ] at h ⊢ <;>
    try exact absurd h (by decide)
  simp only [List.any_eq_true, List.mem_range] at h ⊢
  obtain ⟨i, hi, hc⟩ := h
  exact ⟨i, by omega, hc⟩

lemma recQ1_mono {k k' : ℕ} {a b : ℚ} {p : Option (ℚ × ℚ)} (hk : k ≤ k')
    (h : recQ1 k a b p = true) : recQ1 k' a b p = true := by
  rcases p with _ | ⟨x1, y1⟩ <;> simp only [recQ1] at h ⊢ <;> try exact absurd h (by decide)
  simp only [List.any_eq_true, List.mem_range] at h ⊢
  obtain ⟨i, hi, hc⟩ := h
  exact ⟨i, by omega, hc⟩

include hB hU hV hE in
/-- **Completeness**: without a relation `N U + αE = N V + βE = 0` (`N ≥ 1`), the certificate
passes at every large level. -/
theorem cert3_complete
    (hno : ∀ N : ℕ, 1 ≤ N → ∀ α β : ℤ, ¬((N : ℤ) • U + α • E = 0 ∧ (N : ℤ) • V + β • E = 0)) :
    ∃ K0, ∀ k, K0 ≤ k → cert3 k B pU pV pE = true := by
  by_cases htor : ∃ k : ℕ, 0 < k ∧ k • E = 0
  · obtain ⟨k, hk, hk0⟩ := htor
    have hk0' : (k : ℤ) • E = 0 := by rw [natCast_zsmul]; exact hk0
    -- `U` or `V` has infinite order
    have hnt : (∀ n : ℤ, n • U = 0 → n = 0) ∨ (∀ n : ℤ, n • V = 0 → n = 0) := by
      by_contra hc
      push_neg at hc
      obtain ⟨⟨a, haU, ha0⟩, ⟨b, hbV, hb0⟩⟩ := hc
      apply hno (a * b).natAbs (by have := Int.natAbs_pos.mpr (mul_ne_zero ha0 hb0); omega) 0 0
      have e : ((a * b).natAbs : ℤ) = a * b * (if 0 ≤ a * b then 1 else -1) := by
        split_ifs with hs
        · rw [mul_one]; exact Int.natAbs_of_nonneg hs
        · rw [mul_neg_one]; exact Int.ofNat_natAbs_of_nonpos (by omega)
      rw [e]
      set s : ℤ := if 0 ≤ a * b then 1 else -1
      refine ⟨?_, ?_⟩
      · rw [zero_smul, add_zero, show a * b * s = (b * s) * a by ring, mul_smul, haU, smul_zero]
      · rw [zero_smul, add_zero, show a * b * s = (a * s) * b by ring, mul_smul, hbV, smul_zero]
    have hU' := fun n ↦ (inst_irrel0 (W := WS B) instDecidableEqRat cI U n)
    have hV' := fun n ↦ (inst_irrel0 (W := WS B) instDecidableEqRat cI V n)
    rcases hnt with hnt | hnt
    · obtain ⟨K0, hK0⟩ := recQ1_complete 0 B pU U (disc0 hB) hU
        (fun n hn ↦ hnt n ((hU' n).mpr hn))
      refine ⟨max K0 k, fun k' hk' ↦ ?_⟩
      simp only [cert3, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨torsQ_complete B hE hk hk0 k' (by omega), Or.inl (hK0 k' (by omega))⟩
    · obtain ⟨K0, hK0⟩ := recQ1_complete 0 B pV V (disc0 hB) hV
        (fun n hn ↦ hnt n ((hV' n).mpr hn))
      refine ⟨max K0 k, fun k' hk' ↦ ?_⟩
      simp only [cert3, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨torsQ_complete B hE hk hk0 k' (by omega), Or.inr (hK0 k' (by omega))⟩
  · push_neg at htor
    have hEnt : ∀ n : ℤ, n • E = 0 → n = 0 := by
      intro n hn
      by_contra hn0
      apply htor n.natAbs (Int.natAbs_pos.mpr hn0)
      rw [← natCast_zsmul]
      rcases Int.natAbs_eq n with h | h
      · rw [← h]; exact hn
      · rw [show ((n.natAbs : ℕ) : ℤ) = -n by omega, neg_smul, hn, neg_zero]
    -- `(U, E)` or `(V, E)` independent
    have hind : (∀ m n : ℤ, m • U = n • E → m = 0 ∧ n = 0) ∨
        (∀ m n : ℤ, m • V = n • E → m = 0 ∧ n = 0) := by
      by_contra hc
      push_neg at hc
      obtain ⟨⟨a, b, hab, hab0⟩, ⟨c, d, hcd, hcd0⟩⟩ := hc
      have ha : a ≠ 0 := by
        intro ha0; rw [ha0, zero_smul] at hab
        exact hab0 ha0 (hEnt b hab.symm)
      have hc0 : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hcd
        exact hcd0 hc0 (hEnt d hcd.symm)
      apply hno (a * c).natAbs (by have := Int.natAbs_pos.mpr (mul_ne_zero ha hc0); omega)
        (-(b * c * (if 0 ≤ a * c then 1 else -1))) (-(a * d * (if 0 ≤ a * c then 1 else -1)))
      have e : ((a * c).natAbs : ℤ) = a * c * (if 0 ≤ a * c then 1 else -1) := by
        split_ifs with hs
        · rw [mul_one]; exact Int.natAbs_of_nonneg hs
        · rw [mul_neg_one]; exact Int.ofNat_natAbs_of_nonpos (by omega)
      rw [e]
      set s : ℤ := if 0 ≤ a * c then 1 else -1
      refine ⟨?_, ?_⟩
      · rw [show a * c * s = (c * s) * a by ring, mul_smul, hab, smul_smul,
          show -(b * c * s) = -(c * s * b) by ring, neg_smul, add_neg_cancel]
      · rw [show a * c * s = (a * s) * c by ring, mul_smul, hcd, smul_smul,
          show -(a * d * s) = -(a * s * d) by ring, neg_smul, add_neg_cancel]
    rcases hind with hi | hi
    · obtain ⟨K0, hK0⟩ := recQ_complete 0 B pU pE U E (disc0 hB) hU hE
        (fun m n hmn ↦ hi m n ((inst_irrel (W := WS B) instDecidableEqRat cI U E m n).mpr hmn))
      exact ⟨K0, fun k hk ↦ by simp [cert3, hK0 k hk]⟩
    · obtain ⟨K0, hK0⟩ := recQ_complete 0 B pV pE V E (disc0 hB) hV hE
        (fun m n hmn ↦ hi m n ((inst_irrel (W := WS B) instDecidableEqRat cI V E m n).mpr hmn))
      exact ⟨K0, fun k hk ↦ by simp [cert3, hK0 k hk]⟩

end Cert

end Ell3
