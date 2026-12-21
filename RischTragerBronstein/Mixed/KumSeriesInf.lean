import RischTragerBronstein.Mixed.KumSeries

/-!
# The coefficient criterion at `t = ∞` (a190)

`Mixed/KumSeries.lean` refutes `∫ B θʲ/(tᵏ Aˡ)`, `θⁿ = A(t)`, `t = exp g`, along a branch over
`t = 0`, which needs `A(0)` to be a constant times an `n`-th power one level down. Here the same
at `t = ∞`, for `n ∣ N`, `deg A ≤ N` (the case left open by the hypothesis `gcd(n, deg A) = 1`
of `krDecideC`): with `τ = 1/t` (an exponential, `τ′ = −g′ τ`) and `θ₁ = θ τ^{N/n}`,

`θ₁ⁿ = A*(τ)`, `A*` the reflected polynomial `τᴺ A(1/τ)`,
`B θʲ/(tᵏ Aˡ) = B* θ₁ʲ/(τ^{k'} A*ˡ)`, `k' + N l + k = M + (N/n) j`, `B* = τᴹ B(1/τ)`,

the same shape over the same field `Fₘ(t, θ) = Fₘ(τ, θ₁)`, and `coeff_criterion` applies to it:
`1/√(e^{2x} + eˣ + log x)` (`A(0) = log x` is not a square, the leading coefficient is).

* `krSerInf`, `krSerInf_correct`: the checker and its correctness for every certificate;
* `krSerAuto2`, `krSerAuto2_correct`: `t = 0` first, then `t = ∞`, on proposed certificates.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX IntermediateField

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The reflected polynomial code `tᴺ P(1/t)`. -/
def reflG (m N : ℕ) (P : GPoly (LC m)) : GPoly (LC m) :=
  (List.range (N + 1)).map fun i ↦ P.getD (N - i) (MO Fc ks m).zero

/-- **The checker of the coefficient criterion at `t = ∞`** for `∫ B θʲ/(tᵏ Aˡ)`, `θⁿ = A`,
`t = exp g` on top: `deg A ≤ n e`, `deg B ≤ M`, `k' + n e l + k = M + e j`, the reflected
`A* = t^{n e} A(1/t)` squarefree of positive degree with `A*(0) ≠ 0`, and the certificate of
`krSer` for `B* θ₁ʲ/(τ^{k'} A*ˡ)`, the equation of index `i` being `V′ + (k' − i) g′ V = Rᵢ`.
`e`, `M`, `k'`, `P`, `R`, `κ`, `K`, `i` are untrusted. -/
def krSerInf (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (e M kt' : ℕ) (κ : ℚ)
    (K i : ℕ) (P R : GPoly (LC m)) : Bool :=
  let O := MO Fc ks m
  let A' := reflG Fc ks m (n * e) A
  let B' := reflG Fc ks m M B
  decide (0 < n) && decide (A.length ≤ n * e + 1) && decide (B.length ≤ M + 1) &&
    decide (kt' + n * e * l + kt = M + e * j) &&
    GPoly.squarefreeCheck O A' && decide (0 < degG O A') &&
    decide (κ ≠ 0) && decide (i ≤ K) && decide (i ≠ kt') &&
    !O.isZero (A'.getD 0 O.zero) &&
    lowZero Fc ks m K (GPoly.sub O A' (GPoly.smul O (mcst Fc ks m κ) (powG O P n))) &&
    lowZero Fc ks m K (GPoly.sub O (GPoly.mul O R (powG O A' l)) (GPoly.mul O B' (powG O P j))) &&
    !rdeOKFr Fc ks lv m (serFr Fc ks m g kt' i) (redL Fc ks m (R.getD i O.zero))

/-- **The negative decision at `t = ∞`** on the proposed certificate (`krSerPropose` on the
reflected data, with `−g`): `some false`, or `none`. -/
def krSerInfAuto (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  let O := MO Fc ks m
  let N := A.length - 1
  if n = 0 ∨ N % n ≠ 0 ∨ A.length = 0 then none else
  let e := N / n
  let M := max (B.length - 1) (N * l + kt - e * j)
  let kt' := M + e * j - (N * l + kt)
  let A' := reflG Fc ks m (n * e) A
  let B' := reflG Fc ks m M B
  if !(GPoly.squarefreeCheck O A') then none else
  match krSerPropose Fc ks lv m n j (redL Fc ks m (O.neg g)) A' B' kt' l (kt' + 4) with
  | some c =>
    if krSerInf Fc ks lv m n j g A B kt l e M kt' c.1 (kt' + 4) c.2.1 c.2.2.1 c.2.2.2 then
      some false
    else none
  | none => none

/-- **The coefficient criterion on proposed certificates**: at `t = 0`, then at `t = ∞`. -/
def krSerAuto2 (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  (krSerAuto Fc ks lv m n j g A B kt l).orElse fun _ ↦ krSerInfAuto Fc ks lv m n j g A B kt l

namespace MTower

variable {Fc} {ks} {lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

lemma toPoly_reflG (m : ℕ) (h : T.Tr m) (N : ℕ) (P : GPoly (LC m)) (hP : P.length ≤ N + 1) :
    GPoly.toPoly (T.MP m h) (reflG Fc ks m N P) = reflect N (GPoly.toPoly (T.MP m h) P) := by
  ext i
  rw [coeff_reflect, T.coeff_toPoly_getD m h, T.coeff_toPoly_getD m h]
  by_cases hi : i ≤ N
  · rw [revAt_le hi]
    simp [reflG, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (Nat.lt_succ_of_le hi)]
  · have hi' : N + 1 ≤ i := by omega
    have hr : revAt N i = i := if_neg hi
    rw [hr]
    simp [reflG, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr
      (show P.length ≤ i by omega), List.getElem?_eq_none_iff.mpr
      (show (List.range (N + 1)).length ≤ i by simpa using hi')]

lemma evP_reflG (m : ℕ) (h : T.Tr m) (N : ℕ) (P : GPoly (LC m)) (hP : P.length ≤ N + 1)
    (ht : T.ts m ≠ 0) :
    aeval (T.ts m)⁻¹ (GPoly.toPoly (T.MP m h) (reflG Fc ks m N P)) =
      T.evP m P * (T.ts m)⁻¹ ^ N := by
  have hdeg : (GPoly.toPoly (T.MP m h) P).natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [T.coeff_toPoly_getD m h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none_iff.mpr (by omega), Option.getD_none, (T.MP m h).sem_zero]
  let _ : Invertible (T.ts m) := invertibleOfNonzero ht
  have h1 := eval₂_reflect_mul_pow (algebraMap (T.F m) L) (T.ts m) N
    (GPoly.toPoly (T.MP m h) P) hdeg
  rw [invOf_eq_inv] at h1
  rw [T.toPoly_reflG m h N P hP, aeval_def,
    ← T.aeval_toPoly (T.MP m h) (T.sem_MP m h) P, aeval_def, ← h1, mul_assoc, ← mul_pow,
    mul_inv_cancel₀ ht, one_pow, mul_one]

set_option maxHeartbeats 1600000 in
-- the transfer of the coefficient criterion at infinity to the tower
/-- **`krSerInf` is correct, for every certificate**: when it answers `true`, `∫ B θʲ/(tᵏ Aˡ)`
is not elementary, for every realization of the tower and every `n`-th root `θ` of `A`
generating the field. -/
theorem krSerInf_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l e M kt' : ℕ) (κ : ℚ) (K i : ℕ) (P R : GPoly (LC m))
    (hchk : krSerInf Fc ks lv m n j g A B kt l e M kt' κ K i P R = true) :
    ¬HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) := by
  classical
  intro hf
  unfold krSerInf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn0, hAl⟩, hBl⟩, hkk⟩, hsqc'⟩, hdeg'⟩, hκ⟩, hiK⟩, hikt⟩, ha0⟩, hl1⟩, hl2⟩,
    hrde⟩ := hchk
  obtain ⟨E, _, _, _, TE, θE, s, ζ, ι, sI, c, u, v, hTEn, hθE, hsn, hs', -, -, hcd, hu, hv, heq⟩ :=
    T.kr_lift m hn n hn0 A θ hθ hgen B kt l j hf κ hκ
  have MS := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : TE.Tr (m + 1) := MS.hyp.tr
  have hTm : TE.Tr m := hTr.of_succ
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have MSm := TE.mspecs hmon hdeg lv m (by omega) hcm
  have hsq : Squarefree (GPoly.toPoly (TE.MP m hTm) A) :=
    GPoly.squarefreeCheck_sound (TE.MP m hTm) hsqc
  have hdegA : 0 < (GPoly.toPoly (TE.MP m hTm) A).natDegree := by
    rw [← degG_eq (TE.MP m hTm) A]; exact hdegpos
  have hx0 := TE.krS_hx m hTr A hsq hdegA n hn0 θE hθE (by omega) hk
  have htr : Transcendental (TE.F m) (TE.ts m) := hTr m (Nat.lt_succ_self m)
  have ht0 : TE.ts m ≠ 0 := fun h0 ↦ htr (h0 ▸ isAlgebraic_zero)
  set t := TE.ts m with htd
  have ht' : t′ = algebraMap (TE.F m) E (TE.val m g)′ * t := by
    have h := hx0
    change t′ = aeval t (Polynomial.C (TE.val m g)′ * X) at h
    rw [h, map_mul, aeval_C, aeval_X]
  -- the reflected curve
  set A' := reflG Fc ks m (n * e) A with hA'
  set B' := reflG Fc ks m M B with hB'
  have hsq' : Squarefree (GPoly.toPoly (TE.MP m hTm) A') :=
    GPoly.squarefreeCheck_sound (TE.MP m hTm) hsqc'
  have hdegA' : 0 < (GPoly.toPoly (TE.MP m hTm) A').natDegree := by
    rw [← degG_eq (TE.MP m hTm) A']; exact hdeg'
  have hevA : aeval t⁻¹ (GPoly.toPoly (TE.MP m hTm) A') = TE.evP m A * t⁻¹ ^ (n * e) :=
    TE.evP_reflG m hTm (n * e) A hAl ht0
  have hevB : aeval t⁻¹ (GPoly.toPoly (TE.MP m hTm) B') = TE.evP m B * t⁻¹ ^ M :=
    TE.evP_reflG m hTm M B hBl ht0
  let S : SuperData (TE.F m) E :=
    { x := t⁻¹
      y := θE * t⁻¹ ^ e
      n := n
      p := GPoly.toPoly (TE.MP m hTm) A'
      htr := fun h ↦ htr (by simpa using h.inv)
      hn := hn0
      hsq := hsq'
      hp := hdegA'
      hy := by rw [hevA, mul_pow, hθE, ← pow_mul, mul_comm e n]
      hnC := by exact_mod_cast hn0.ne' }
  have hx : S.x′ = aeval S.x (Polynomial.C (-(TE.val m g)′) * X) := by
    change (t⁻¹)′ = aeval t⁻¹ (Polynomial.C (-(TE.val m g)′) * X)
    rw [map_mul, aeval_C, aeval_X, Derivation.leibniz_inv, ht', map_neg]
    simp only [smul_eq_mul]
    field_simp
  -- the field is the same
  have hmem : ∀ w ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE}, w ∈ (TE.F m)⟮S.x⟯⟮S.y⟯ := by
    set T₁ := (TE.F m)⟮S.x⟯⟮S.y⟯
    have hxm : S.x ∈ T₁ :=
      IntermediateField.algebraMap_mem T₁ (⟨S.x, mem_adjoin_simple_self _ _⟩ : (TE.F m)⟮S.x⟯)
    have htm : t ∈ T₁ := by
      have := inv_mem hxm
      change (t⁻¹)⁻¹ ∈ T₁ at this
      rwa [inv_inv] at this
    have hle : ∀ w ∈ (TE.F m)⟮t⟯, w ∈ (TE.F m)⟮S.x⟯ := by
      have : (TE.F m)⟮t⟯ ≤ (TE.F m)⟮S.x⟯ := by
        rw [adjoin_simple_le_iff]
        have := inv_mem (mem_adjoin_simple_self (TE.F m) S.x)
        change (t⁻¹)⁻¹ ∈ _ at this
        rwa [inv_inv] at this
      exact fun w hw ↦ this hw
    have hxT : ∀ w ∈ TE.F (m + 1), w ∈ T₁ := fun w hw ↦
      IntermediateField.algebraMap_mem T₁
        (⟨w, hle w ((TE.mem_F_succ).mp hw)⟩ : (TE.F m)⟮S.x⟯)
    have hθT : θE ∈ T₁ := by
      have hy : S.y ∈ T₁ := mem_adjoin_simple_self _ _
      have : θE = S.y * t ^ e := by
        change θE = θE * t⁻¹ ^ e * t ^ e
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, mul_one]
      rw [this]
      exact mul_mem hy (pow_mem htm e)
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact hθT
    | algebraMap w => exact hxT _ w.2
    | add w₁ w₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂
    | inv w _ h₁ => exact inv_mem h₁
  -- the constant `ⁿ√κ` in `Fₘ`
  obtain ⟨c0, hc0⟩ := TE.hconst s hs'
  set sF : TE.F m := ⟨s, hc0 ▸ TE.const_mem m c0⟩ with hsFd
  have hsF : sF ^ n = ((κ : ℚ) : TE.F m) := Subtype.ext (by simpa using hsn)
  have hsF' : sF′ = 0 := Subtype.ext (by rw [MTower.coe_deriv]; simpa using hs')
  have hκF : (TE.MP m hTm).sem (mcst Fc ks m κ) = sF ^ n := by rw [TE.sem_mcst m hTm, hsF]
  have h1 := TE.lowZero_spec m hTm K _ hl1
  have h2 := TE.lowZero_spec m hTm K _ hl2
  simp only [GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_smul, toPoly_powG_XE, hκF] at h1 h2
  have hp0 : (GPoly.toPoly (TE.MP m hTm) A').coeff 0 ≠ 0 := by
    rw [TE.coeff_toPoly_getD m hTm]
    intro h0
    rw [← (TE.MP m hTm).isZero_iff] at h0
    rw [h0] at ha0; exact Bool.noConfusion ha0
  -- the integrand in the reflected coordinates
  have hxx : t⁻¹ ^ M * t⁻¹ ^ (e * j) = t⁻¹ ^ kt' * t⁻¹ ^ (n * e * l) * t⁻¹ ^ kt := by
    rw [← pow_add, ← pow_add, ← pow_add, hkk]
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht0
  have heq' : aeval S.x (GPoly.toPoly (TE.MP m hTm) B') /
      (S.x ^ kt' * aeval S.x S.p ^ l) * S.y ^ j = v′ + ∑ i ∈ sI, c i * logDeriv (u i) := by
    rw [← heq]
    change aeval t⁻¹ (GPoly.toPoly (TE.MP m hTm) B') /
      (t⁻¹ ^ kt' * aeval t⁻¹ (GPoly.toPoly (TE.MP m hTm) A') ^ l) * (θE * t⁻¹ ^ e) ^ j =
      TE.evP m B / (t ^ kt * TE.evP m A ^ l) * θE ^ j
    rw [hevA, hevB]
    generalize TE.evP m B = b₀
    generalize TE.evP m A = a₀
    calc b₀ * t⁻¹ ^ M / (t⁻¹ ^ kt' * (a₀ * t⁻¹ ^ (n * e)) ^ l) * (θE * t⁻¹ ^ e) ^ j
        = b₀ * (a₀ ^ l)⁻¹ * θE ^ j *
          ((t⁻¹ ^ M * t⁻¹ ^ (e * j)) * (t⁻¹ ^ kt')⁻¹ * (t⁻¹ ^ (n * e * l))⁻¹) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, mul_inv, mul_inv]
          ring
      _ = b₀ * (a₀ ^ l)⁻¹ * θE ^ j * t⁻¹ ^ kt := by
          rw [hxx]
          have h1 : t⁻¹ ^ kt' ≠ 0 := pow_ne_zero _ hti
          have h2 : t⁻¹ ^ (n * e * l) ≠ 0 := pow_ne_zero _ hti
          field_simp
      _ = b₀ / (t ^ kt * a₀ ^ l) * θE ^ j := by
          rw [div_eq_mul_inv, mul_inv, inv_pow]
          ring
  obtain ⟨V, hV⟩ := S.coeff_criterion (-(TE.val m g)′) hx (TE.keS_constC m) sF hsF'
    (GPoly.toPoly (TE.MP m hTm) P) (GPoly.toPoly (TE.MP m hTm) R)
    (GPoly.toPoly (TE.MP m hTm) B') kt' l j K i hiK hikt hp0 h1 h2 sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, hmem _ (hu i hi).2⟩) v (hmem _ hv) heq'
  have hsol : rdeOKFr Fc ks lv m (serFr Fc ks m g kt' i)
      (redL Fc ks m (R.getD i (MO Fc ks m).zero)) = true := by
    refine (TE.rdeOKFr_iff m hTm _ (MSm.rde _ (TE.serFr_ok m hTm g kt' i)) _).mp ⟨V, ?_⟩
    rw [TE.sem_serFr m hTm g kt' i, TE.sem_redL' m hTm, ← TE.coeff_toPoly_getD m hTm, ← hV]
    have hval : TE.val m g = (TE.MP m hTm).sem g := Subtype.ext (TE.sem_MP m hTm g).symm
    rw [hval]
    push_cast
    ring
  rw [hsol] at hrde
  exact Bool.noConfusion hrde

/-- **`krSerAuto2` is correct**: its answer (always `false`) is the decision. -/
theorem krSerAuto2_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (b : Bool)
    (hdec : krSerAuto2 Fc ks lv m n j g A B kt l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  unfold krSerAuto2 at hdec
  cases h0 : krSerAuto Fc ks lv m n j g A B kt l with
  | some b' =>
    rw [h0] at hdec
    obtain rfl : b' = b := Option.some.inj hdec
    exact T.krSerAuto_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ hgen B kt l _ h0
  | none =>
    rw [h0] at hdec
    change krSerInfAuto Fc ks lv m n j g A B kt l = some b at hdec
    unfold krSerInfAuto at hdec
    simp only at hdec
    split_ifs at hdec with h1 h2
    split at hdec
    · split_ifs at hdec with hchk
      obtain rfl := (Option.some.inj hdec).symm
      exact ⟨fun hf ↦ absurd hf (T.krSerInf_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ
        hgen B kt l _ _ _ _ _ _ _ _ hchk), fun h ↦ Bool.noConfusion h⟩
    · cases hdec

end MTower

end Curves.MT
