import RischTragerBronstein.Mixed.MTRelC

/-!
# Mixed towers over a curve: rational coefficients in the structure theorem, the radical test
(a274, package Q1)

* `mix_structure_rat`: on a certified tower, an element `Z = ev V` GIVEN BY A CODE whose
  derivative is a constant combination of logarithmic derivatives of elements of `Kₘ` is
  `∑ qᵢ gᵢ + κ` with RATIONAL `qᵢ` (those of `relQC`) and a constant `κ`. (For an arbitrary
  element of `Kₘ` the coefficients are constants only: `π log x`. A code has its coordinates in
  the tower over `ℚ`, and the relations among them are defined over `ℚ`: `mrel_complete`.)
* `radC lv m a`: the test "the exponential of `a` is a radical over `Kₘ`": `some (n, u)` with
  `n ≥ 1`, `u ≠ 0` and `u′/u = n a′` (`radC_sound`), and `radC_isSome_iff`: it answers exactly
  when such `n`, `u ∈ Kₘ` exist (Risch's criterion, by the structure theorem `mix_structure`).
  It is the test of the certificate: `radC_isSome_iff_cert`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

/-- `uᵏ` on codes. -/
def powCode {α : Type} (O : COps α) (u : α) : ℕ → α
  | 0 => O.one
  | k + 1 => O.mul (powCode O u k) u

/-- `uⁿ` on codes, `n` an integer. -/
def zpowCode {α : Type} (O : COps α) (u : α) (n : ℤ) : α :=
  if 0 ≤ n then powCode O u n.toNat else O.inv (powCode O u n.natAbs)

/-- `∏ uᵢ^{nᵢ}` on codes. -/
def prodZC {α : Type} (O : COps α) : List α → List ℤ → α
  | u :: us, n :: ns => O.mul (zpowCode O u n) (prodZC O us ns)
  | _, _ => O.one

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- **The radical test**: `some (n, u)` when the exponential of `a` is an `n`-th root of the
element `u` of `Kₘ` up to a constant factor. -/
def radC (m : ℕ) (a : LC m) : Option (ℕ × LC m) :=
  (expRelC Fc ks m a).map fun R ↦ (R.d, prodZC (MO Fc ks m) (unitGC Fc ks lv m) R.ns)

/-- The logarithmic derivative of a product of integer powers. -/
lemma logDeriv_zipProd {K : Type*} [Field K] [Differential K] {α : Type*} (f : α → K) (d : α) :
    ∀ (us : List α) (ns : List ℤ), (∀ i < us.length, f (us.getD i d) ≠ 0) →
      (List.zipWith (fun u (n : ℤ) ↦ f u ^ n) us ns).prod ≠ 0 ∧
        logDeriv (List.zipWith (fun u (n : ℤ) ↦ f u ^ n) us ns).prod =
          (List.zipWith (fun u (n : ℤ) ↦ (n : K) * logDeriv (f u)) us ns).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | u :: us, n :: ns, h => by
    have hu : f u ≠ 0 := h 0 (by simp)
    obtain ⟨h0, hl⟩ := logDeriv_zipProd f d us ns fun i hi ↦ by
      have := h (i + 1) (by simpa using hi)
      simpa using this
    rw [List.zipWith_cons_cons, List.prod_cons, List.zipWith_cons_cons, List.sum_cons]
    refine ⟨mul_ne_zero (zpow_ne_zero _ hu) h0, ?_⟩
    rw [logDeriv_mul _ _ (zpow_ne_zero _ hu) h0, hl]
    congr 1
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, logDeriv_pow, Int.cast_natCast]
    · rw [zpow_neg, zpow_natCast, ← one_div, logDeriv_div _ _ one_ne_zero (pow_ne_zero k hu),
        logDeriv_one, logDeriv_pow, Int.cast_neg, Int.cast_natCast]
      ring

universe u

variable {Fc ks} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma ev_mulC (m : ℕ) (h : T.Tr m) (a b : LC m) :
    T.ev m ((MO Fc ks m).mul a b) = T.ev m a * T.ev m b := by
  rw [← T.sem_MP m h, (T.MP m h).sem_mul, IntermediateField.coe_mul, T.sem_MP, T.sem_MP]

lemma ev_invC (m : ℕ) (h : T.Tr m) (a : LC m) :
    T.ev m ((MO Fc ks m).inv a) = (T.ev m a)⁻¹ := by
  rw [← T.sem_MP m h, (T.MP m h).sem_inv, IntermediateField.coe_inv, T.sem_MP]

lemma ev_powCode (m : ℕ) (h : T.Tr m) (u : LC m) :
    ∀ k : ℕ, T.ev m (powCode (MO Fc ks m) u k) = T.ev m u ^ k
  | 0 => by rw [powCode, T.ev_oneC m h, pow_zero]
  | k + 1 => by rw [powCode, T.ev_mulC m h, ev_powCode m h u k, pow_succ]

lemma ev_zpowCode (m : ℕ) (h : T.Tr m) (u : LC m) (n : ℤ) :
    T.ev m (zpowCode (MO Fc ks m) u n) = T.ev m u ^ n := by
  unfold zpowCode
  split_ifs with h0
  · rw [T.ev_powCode m h]
    conv_rhs => rw [← Int.toNat_of_nonneg h0]
    rw [zpow_natCast]
  · have hk : n = -(n.natAbs : ℤ) := by omega
    rw [T.ev_invC m h, T.ev_powCode m h]
    conv_rhs => rw [hk]
    rw [zpow_neg, zpow_natCast]

lemma ev_prodZC (m : ℕ) (h : T.Tr m) : ∀ (us : List (LC m)) (ns : List ℤ),
    T.ev m (prodZC (MO Fc ks m) us ns) =
      (List.zipWith (fun u (n : ℤ) ↦ T.ev m u ^ n) us ns).prod
  | [], _ => by simp [prodZC, T.ev_oneC m h]
  | _ :: _, [] => by simp [prodZC, T.ev_oneC m h]
  | u :: us, n :: ns => by
    rw [prodZC, T.ev_mulC m h, T.ev_zpowCode m h, ev_prodZC m h us ns, List.zipWith_cons_cons,
      List.prod_cons]

include T in
lemma deriv_algebraMap_mul (c : Cc) (g : L) :
    (algebraMap Cc L c * g)′ = algebraMap Cc L c * g′ := by
  rw [Derivation.leibniz, deriv_algebraMap, T.hC, map_zero, smul_zero, add_zero, smul_eq_mul]

/-- **Soundness of the radical test**: `n ≥ 1`, `u ≠ 0`, `u′/u = n a′`. -/
theorem radC_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (a : LC m)
    (n : ℕ) (u : LC m) (h : radC Fc ks lv m a = some (n, u)) :
    0 < n ∧ T.ev m u ≠ 0 ∧ logDeriv (T.ev m u) = (n : L) * (T.ev m a)′ := by
  have hTr := (T.mspecs hmon hdeg lv m hm hc).hyp.tr
  unfold radC at h
  obtain ⟨R, hR, hRe⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRe
  obtain ⟨hd, hln, heq, hκ⟩ := T.expRelC_sound m hTr a R hR
  obtain ⟨hlu, hu⟩ := T.unitGC_spec lv m hTr
  have hU := T.unitX_logDeriv hmon hdeg lv m hm hc
  obtain ⟨h0, hl⟩ := logDeriv_zipProd (T.ev m) (MO Fc ks m).zero (unitGC Fc ks lv m) R.ns
    fun i hi ↦ by
      rw [hlu] at hi
      rw [hu i hi]
      exact (hU i hi).1
  rw [T.ev_prodZC m hTr]
  refine ⟨hd, h0, ?_⟩
  rw [hl, NestTower.zipWith_sum_range _ (MO Fc ks m).zero 0 _ _ (by rw [hlu, hln]), hlu]
  have hsum : ∑ i ∈ Finset.range m,
      ((R.ns.getD i 0 : ℤ) : L) * logDeriv (T.ev m ((unitGC Fc ks lv m).getD i (MO Fc ks m).zero)) =
      ∑ i ∈ Finset.range m, ((R.ns.getD i 0 : ℤ) : L) * (T.genX i)′ :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hu i (Finset.mem_range.mp hi), (hU i (Finset.mem_range.mp hi)).2]
  rw [hsum]
  have hd' := congrArg (fun z : L ↦ z′) heq
  simp only [map_add, map_sum, T.deriv_natCast_mul, T.deriv_intCast_mul, hκ, add_zero] at hd'
  exact hd'.symm

/-- **The structure theorem with rational coefficients**, for an element given by a code: if
`(ev V)′` is a constant combination of logarithmic derivatives of non-zero elements of `Kₘ`
(certified tower), then `ev V = ∑ qᵢ gᵢ + κ` with the rational `qᵢ` of `relQC` and `κ`
constant. -/
theorem mix_structure_rat (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (V : LC m)
    {ι : Type} (s : Finset ι) (c : ι → Cc) (u : ι → L) (hu : ∀ i ∈ s, u i ∈ T.F m ∧ u i ≠ 0)
    (hd : (T.ev m V)′ = ∑ i ∈ s, algebraMap Cc L (c i) * logDeriv (u i)) :
    ∃ (qs : List ℚ) (κ : Cc), relQC Fc ks m ((MO Fc ks m).deriv V) = some qs ∧
      T.ev m V = ∑ i ∈ Finset.range m, ((qs.getD i 0 : ℚ) : L) * T.genX i +
        algebraMap Cc L κ := by
  have hH := (T.mspecs hmon hdeg lv m hm hc).hyp
  have hTr := hH.tr
  obtain ⟨q, κ, hZ⟩ := T.mix_structure m hH (T.ev m V) (T.ev_mem m V) s c u hu hd
  have hD : T.ev m ((MO Fc ks m).deriv V) =
      ∑ i ∈ Finset.range m, algebraMap Cc L (q i) * (T.genX i)′ := by
    rw [T.ev_deriv m hTr, hZ, map_add, map_sum, deriv_algebraMap, T.hC, map_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ T.deriv_algebraMap_mul _ _
  obtain ⟨qs, hqs⟩ := Option.isSome_iff_exists.mp (T.relQC_complete m hTr _ q hD)
  obtain ⟨-, hs⟩ := T.relQC_sound m hTr _ qs hqs
  have h0 : (T.ev m V - ∑ i ∈ Finset.range m, ((qs.getD i 0 : ℚ) : L) * T.genX i)′ = 0 := by
    rw [map_sub, ← T.ev_deriv m hTr, hs, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ (T.deriv_ratCast_mul _ _).symm
  obtain ⟨κ', hκ'⟩ := T.hconst _ h0
  exact ⟨qs, κ', hqs, by rw [hκ']; ring⟩

/-- **The radical test answers exactly when the exponential of `a` is a radical over `Kₘ`**:
when some `u ≠ 0` in `Kₘ` and `n ≥ 1` have `u′/u = n a′` (certified tower). -/
theorem radC_isSome_iff (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (a : LC m) :
    (radC Fc ks lv m a).isSome = true ↔
      ∃ (n : ℕ) (u : L), 0 < n ∧ u ∈ T.F m ∧ u ≠ 0 ∧ logDeriv u = (n : L) * (T.ev m a)′ := by
  have hH := (T.mspecs hmon hdeg lv m hm hc).hyp
  have hTr := hH.tr
  constructor
  · intro hs
    obtain ⟨⟨n, u⟩, hr⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hn, hu0, hl⟩ := T.radC_sound hmon hdeg lv m hm hc a n u hr
    exact ⟨n, T.ev m u, hn, T.ev_mem m u, hu0, hl⟩
  · rintro ⟨n, u, hn, hum, hu0, hl⟩
    have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hZm : (n : L) * T.ev m a ∈ T.F m := mul_mem (_root_.natCast_mem (T.F m) n) (T.ev_mem m a)
    obtain ⟨q, κ, hZ⟩ := T.mix_structure m hH ((n : L) * T.ev m a) hZm
      (Finset.univ : Finset Unit) (fun _ ↦ 1) (fun _ ↦ u) (fun _ _ ↦ ⟨hum, hu0⟩) (by
        rw [T.deriv_natCast_mul, ← hl]
        simp)
    have hD : T.ev m ((MO Fc ks m).deriv a) = ∑ i ∈ Finset.range m,
        algebraMap Cc L (q i * (algebraMap ℚ Cc (n : ℚ))⁻¹) * (T.genX i)′ := by
      have h1 := congrArg (fun z : L ↦ z′) hZ
      simp only [map_add, map_sum, T.deriv_natCast_mul, T.deriv_algebraMap_mul, deriv_algebraMap,
        T.hC, map_zero, add_zero] at h1
      rw [T.ev_deriv m hTr]
      have e : ∀ i ∈ Finset.range m,
          algebraMap Cc L (q i * (algebraMap ℚ Cc (n : ℚ))⁻¹) * (T.genX i)′ =
            (n : L)⁻¹ * (algebraMap Cc L (q i) * (T.genX i)′) := fun i _ ↦ by
        rw [map_mul, map_inv₀, algebraMap_rat_L]
        push_cast
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← h1]
      field_simp
    have hs := T.relQC_complete m hTr _ _ hD
    unfold radC expRelC
    rw [Option.isSome_map, Option.isSome_map]
    exact hs

/-- The radical test is the failure of the certificate of an exponential level. -/
theorem radC_isSome_iff_cert (lv : (m : ℕ) → LC m) {m : ℕ} {a : LC m} (hk : ks m = .exp a) :
    (radC Fc ks lv m a).isSome = true ↔ certLevel Fc ks lv m = false := by
  unfold radC
  rw [Option.isSome_map, ← Bool.not_eq_true (certLevel Fc ks lv m), certLevel_exp_iff Fc ks lv hk,
    ← Option.not_isSome_iff_eq_none, not_not]

end MTower

end Curves.MT
