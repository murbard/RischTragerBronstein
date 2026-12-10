import RischTragerBronstein.Mixed.Tan4Codes

/-!
# Hermite reduction at the top of the tower, fraction-free (a114)

A denominator `D = τᵏ sdᵐ` (`m ≥ 2`, up to a constant of the level below) is reduced to a simple
pole at `sd`, one order at a time, with polynomial codes only (no division by codes). From
`Bⱼ / (cⱼ τᵏ sdʲ)` the search (`hStepF`, untrusted) solves `ũ Mⱼ ≡ −q Bⱼ (mod sd)`,
`Mⱼ = (j − 1) τᵏ ∂sd` (`solveMod`), and takes the exact quotient `ℓᵉ (q Bⱼ + ũ Mⱼ) = Q sd`
(`exactQ`); with `p = q cⱼ` the next remainder is

  `Bⱼ₋₁ = p Q − ℓᵉ τᵏ (p ∂ũ − p′ ũ)`, `cⱼ₋₁ = p² ℓᵉ`, the rational part `ũ / (p sdʲ⁻¹)`

(a division step when `sd | Bⱼ`: `Bⱼ₋₁ = Q`, `cⱼ₋₁ = cⱼ ℓᵉ`). **The check of a step is the one
congruence** `ℓᵉ (q Bⱼ + ũ Mⱼ) = Q sd` (`hOK`); the next remainder is computed (`hNext`) and its
value proved by algebra (`hstep_field`, `hRun_spec`). `hInitOK`: the reading `B/D` of a summand is
`Bₘ / (cₘ τᵏ sdᵐ)`; `hPreG`: the summands of a tree, each with its chain, the last remainders over
the common denominator `c τᴷ sd` (`hPreG_spec`). The sum of the last remainders is tested by
`remLogOK` (`= c₀ (Pₙ′/Pₙ − P_d′/P_d)`, elementary) or by `nChkS` (`nChk` with the scalar `c` in
the denominator: a non-constant residue, not elementary).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace GPoly

variable {α : Type*} (O : COps α)

/-- `pᵏ`. -/
def powP (p : GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => mul O (powP p k) p

/-- One Hermite step (all found by the search, none trusted): `ũ`, `q`, and the exact quotient
`ℓᵉ (q Bⱼ + ũ Mⱼ) = Q sd`, `Mⱼ = (j − 1) τᵏ ∂sd`. -/
structure HStep (α : Type*) where
  u : GPoly α
  q : α
  Q : GPoly α
  e : ℕ
  /-- a division step: `ℓᵉ Bⱼ = Q sd`, no rational part -/
  dv : Bool

/-- `Mⱼ = (j − 1) τᵏ ∂sd`. -/
def hM (w sd : GPoly α) (k j : ℕ) : GPoly α :=
  smul O (O.natCast (j - 1)) (shiftX O k (derivT O w sd))

/-- The next remainder: `Bⱼ₋₁ = p Q − ℓᵉ τᵏ (p ∂ũ − p′ ũ)`, `cⱼ₋₁ = p² ℓᵉ`, `p = q cⱼ`
(a division: `Bⱼ₋₁ = Q`, `cⱼ₋₁ = cⱼ ℓᵉ`). -/
def hNext (w sd : GPoly α) (k : ℕ) (cj : α) (s : HStep α) : GPoly α × α :=
  let p := O.mul s.q cj
  let le := powC O (lead O (trim O sd)) s.e
  if s.dv then (s.Q, O.mul cj le) else
  (sub O (smul O p s.Q)
      (smul O le (shiftX O k (sub O (smul O p (derivT O w s.u)) (smul O (O.deriv p) s.u)))),
    O.mul (O.mul p p) le)

/-- **The check of a step**: `q ≠ 0` and the congruence `ℓᵉ (q Bⱼ + ũ Mⱼ) = Q sd`. -/
def hOK (w sd : GPoly α) (k j : ℕ) (Bj : GPoly α) (s : HStep α) : Bool :=
  if s.dv then congChk O Bj sd s.Q s.e else
  !O.isZero s.q && congChk O (add O (smul O s.q Bj) (mul O s.u (hM O w sd k j))) sd s.Q s.e

/-- **The chain** from the order `j`: the last remainder `B₁ / (c₁ τᵏ sd)` and the checks. -/
def hRun (w sd : GPoly α) (k : ℕ) : ℕ → GPoly α → α → List (HStep α) → GPoly α × α × Bool
  | _, B, c, [] => (B, c, true)
  | j, B, c, s :: ss =>
    let n := hNext O w sd k c s
    let r := hRun w sd k (j - 1) n.1 n.2 ss
    (r.1, r.2.1, hOK O w sd k j B s && r.2.2)

/-- One step of the search (not trusted); a division when `sd` divides `Bⱼ`. -/
def hStepF (w sd : GPoly α) (k j : ℕ) (Bj : GPoly α) : HStep α :=
  let pr := prem O Bj sd
  if isZero O pr.2.1 then { u := [], q := O.one, Q := pr.1, e := pr.2.2, dv := true }
  else
    let M := hM O w sd k j
    let s := solveMod O M (neg O Bj) sd
    let qe := exactQ O (add O (smul O s.2 Bj) (mul O s.1 M)) sd
    { u := s.1, q := s.2, Q := qe.1, e := qe.2, dv := false }

/-- The steps from the order `j` down to `2` (not trusted). -/
def hStepsF (w sd : GPoly α) (k : ℕ) : ℕ → GPoly α → α → List (HStep α)
  | 0, _, _ => []
  | 1, _, _ => []
  | j + 2, Bj, cj =>
    let s := hStepF O w sd k (j + 2) Bj
    if j = 0 then [s]
    else
      let n := hNext O w sd k cj s
      s :: hStepsF w sd k (j + 1) n.1 n.2

/-- The leading coefficient of `S`, `D = τᵏ S`. -/
def leadS (D : GPoly α) (k : ℕ) : α := lead O (trim O ((trim O D).drop k))

/-- The integrand `B/D` written as `Bₘ / (cₘ τᵏ sdᵐ)`: `Bₘ = ℓᵐ B`, `cₘ = ℓ_S`. -/
def hInit (B D sd : GPoly α) (k m : ℕ) : GPoly α × α :=
  (smul O (powC O (lead O (trim O sd)) m) B, leadS O D k)

/-- **The check of the reading** `ℓᵐ D = ℓ_S τᵏ sdᵐ`, `ℓ_S ≠ 0`. -/
def hInitOK (D sd : GPoly α) (k m : ℕ) : Bool :=
  !O.isZero (leadS O D k) &&
    isZero O (sub O (smul O (powC O (lead O (trim O sd)) m) D)
      (smul O (leadS O D k) (shiftX O k (powP O sd m))))

/-- **The search** (not trusted). -/
def hFind (w B D sd : GPoly α) (k m : ℕ) : List (HStep α) :=
  let i := hInit O B D sd k m
  hStepsF O w sd k m i.1 i.2

/-- **The elementary remainder**: `B₁ / (c₁ τᵏ sd) = c₀ (Pₙ′/Pₙ − P_d′/P_d)` multiplied out, with
`Pₙ, P_d ≠ 0` (`c₀ = 0`: the remainder is zero). -/
def remLogOK (w B : GPoly α) (c : α) (k : ℕ) (sd : GPoly α) (c0 : α) (Pn Pd : GPoly α) : Bool :=
  !isZero O Pn && !isZero O Pd &&
    isZero O (sub O (mul O B (mul O Pn Pd)) (smul O (O.mul c0 c)
      (shiftX O k (mul O sd (sub O (mul O (derivT O w Pn) Pd) (mul O Pn (derivT O w Pd)))))))

/-- **Several summands** (`tᵢ`, each with its `kᵢ` and its steps, `mᵢ = 1 + #stepsᵢ`): the sum
of the last remainders `B / (c τᴷ sd)` and the checks (`hInitOK`, `hRun`, `kᵢ ≤ K`); a summand
whose numerator is zero, or whose last remainder is zero (an exact derivative), adds nothing. -/
def hPreG (w sd : GPoly α) (K : ℕ) (rd : GenAnti.ME → GPoly α × GPoly α) :
    List GenAnti.ME → List (ℕ × List (HStep α)) → GPoly α × α × Bool
  | [], [] => ([], O.one, true)
  | t :: ts, (k, ss) :: ds =>
    let BD := rd t
    if isZero O BD.1 then hPreG w sd K rd ts ds else
    let i := hInit O BD.1 BD.2 sd k (ss.length + 1)
    let r := hRun O w sd k (ss.length + 1) i.1 i.2 ss
    let rest := hPreG w sd K rd ts ds
    if isZero O r.1 then (rest.1, rest.2.1, hInitOK O BD.2 sd k (ss.length + 1) && r.2.2 && rest.2.2)
    else
      (add O (smul O rest.2.1 (shiftX O (K - k) r.1)) (smul O r.2.1 rest.1), O.mul r.2.1 rest.2.1,
        hInitOK O BD.2 sd k (ss.length + 1) && r.2.2 && decide (k ≤ K) && rest.2.2)
  | _, _ => ([], O.one, false)

/-! ### The residue test of `B / (c τᵏ sd)` -/

/-- `T̃` with `q = c₂ c c₁`. -/
def nFindS (w B : GPoly α) (c : α) (k : ℕ) (sd : GPoly α) : NCert α :=
  let sdp := derivT O w sd
  let s0 := solveMod O sdp [O.one] sd
  let q0 := exactQ O (sub O (mul O s0.1 sdp) [s0.2]) sd
  let s1 := solveMod O (shiftX O k [O.one]) [O.one] sd
  let q1 := exactQ O (sub O (mul O s1.1 (shiftX O k [O.one])) [s1.2]) sd
  let bt := mul O s1.1 B
  let s2 := solveMod O sdp bt sd
  let q2 := exactQ O (sub O (mul O s2.1 sdp) (smul O s2.2 bt)) sd
  let pr := prem O (tTil O s2.1 sd (O.mul (O.mul s2.2 c) s1.2)) sd
  { k := k, sd := sd, u0 := s0.1, c0 := s0.2, Q0 := q0.1, e0 := q0.2,
    u1 := s1.1, c1 := s1.2, Q1 := q1.1, e1 := q1.2,
    u2 := s2.1, c2 := s2.2, Q2 := q2.1, e2 := q2.2, Qr := pr.1, Rm := pr.2.1, er := pr.2.2 }

/-- **The check** of a non-constant residue of `B / (c τᵏ sd)` (`k`, `sd` from the certificate). -/
def nChkS (w B : GPoly α) (c : α) (cc : NCert α) : Bool :=
  !isZero O cc.Rm && !O.isZero c && !O.isZero (cc.sd.headD O.zero) &&
    !O.isZero cc.c0 &&
      congChk O (sub O (mul O cc.u0 (derivT O w cc.sd)) [cc.c0]) cc.sd cc.Q0 cc.e0 &&
    !O.isZero cc.c1 &&
      congChk O (sub O (mul O cc.u1 (shiftX O cc.k [O.one])) [cc.c1]) cc.sd cc.Q1 cc.e1 &&
    !O.isZero cc.c2 &&
      congChk O (sub O (mul O cc.u2 (derivT O w cc.sd)) (smul O cc.c2 (mul O cc.u1 B))) cc.sd
        cc.Q2 cc.e2 &&
    remChk O (tTil O cc.u2 cc.sd (O.mul (O.mul cc.c2 c) cc.c1)) cc.sd cc.Qr cc.Rm cc.er &&
    decide ((trim O cc.Rm).length < (trim O cc.sd).length)

end GPoly

namespace GenAnti

/-- The summands of a tree (sums and negations flattened). -/
def meAdds : ME → List ME
  | .add a b => meAdds a ++ meAdds b
  | .neg a => (meAdds a).map .neg
  | .atom i => [.atom i]
  | .cst q => [.cst q]
  | .mul a b => [.mul a b]
  | .inv a => [.inv a]

lemma meAdds_ev {L : Type*} [Field L] [Differential L] [CharZero L] (g : ℕ → L) :
    ∀ e : ME, ((meAdds e).map (ME.ev g)).sum = e.ev g
  | .add a b => by simp [meAdds, ME.ev, meAdds_ev g a, meAdds_ev g b]
  | .neg a => by
    rw [meAdds, List.map_map, ME.ev, ← meAdds_ev g a]
    have : ∀ l : List ME, (l.map (ME.ev g ∘ ME.neg)).sum = -(l.map (ME.ev g)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih => simp [ih, ME.ev]; ring
    exact this _
  | .atom _ => by simp [meAdds]
  | .cst _ => by simp [meAdds]
  | .mul _ _ => by simp [meAdds]
  | .inv _ => by simp [meAdds]

end GenAnti

namespace GPoly

open IntermediateField

/-- **One step, in a field**: `b / (c T sⁿ⁺¹) − (u / (p sⁿ))′` is the next remainder, from the
congruence `ℓᵉ (q b + u N T s′) = Q s` (`p = q c`, `S = (sⁿ)′`, `s S = N sⁿ s′`). -/
lemma hstep_field {E : Type*} [Field E] (b s s' u u' q c p' le Qv T S sn : E) (N : ℕ)
    (hs : s ≠ 0) (hsn : sn ≠ 0) (hq : q ≠ 0) (hc : c ≠ 0) (hle : le ≠ 0) (hT : T ≠ 0)
    (hS : s * S = N * sn * s') (hcong : le * (q * b + u * (N * T * s')) = Qv * s) :
    b / (c * T * (sn * s)) - ((q * c * sn) * u' - u * (p' * sn + q * c * S)) / (q * c * sn) ^ 2 =
      (q * c * Qv - le * (T * (q * c * u' - p' * u))) / (q * c * (q * c) * le * T * sn) := by
  have hS' : S = N * sn * s' / s := by rw [eq_div_iff hs]; linear_combination hS
  have hQv : Qv = le * (q * b + u * (N * T * s')) / s := by
    rw [eq_div_iff hs]; linear_combination -hcong
  subst hS' hQv
  field_simp
  ring

lemma mul_deriv_pow {E : Type*} [Field E] [Differential E] (s : E) (N : ℕ) :
    s * (s ^ N)′ = N * s ^ N * s′ := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring

section Step

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]
variable {α : Type*} {O : COps α} (M : CField α F O)

lemma aeval_mem (t : E) (p : F[X]) : aeval t p ∈ F⟮t⟯ :=
  IntermediateField.algebra_adjoin_le_adjoin F {t} (aeval_mem_adjoin_singleton F t)

set_option maxHeartbeats 1600000 in
-- the values of the codes of a step, then `hstep_field`
/-- **The chain of Hermite steps**: the integrand `B / (c τᵏ sdᵐ)` (`m = 1 + #steps`) minus the
derivative of an element of `F⟮t⟯` is the last remainder `B₁ / (c₁ τᵏ sd)`. -/
theorem hRun_spec (t : E) (w sd : GPoly α) (k : ℕ) (ht : t′ = aeval t (toPoly M w))
    (hinj : ∀ p : GPoly α, aeval t (toPoly M p) = 0 → toPoly M p = 0) (ht0 : t ≠ 0)
    (hsd : toPoly M sd ≠ 0) :
    ∀ (ss : List (HStep α)) (B : GPoly α) (c : α), M.sem c ≠ 0 →
      (hRun O w sd k (ss.length + 1) B c ss).2.2 = true →
      ∃ y ∈ F⟮t⟯, aeval t (toPoly M B) / (algebraMap F E (M.sem c) * t ^ k *
          aeval t (toPoly M sd) ^ (ss.length + 1)) - y′ =
        aeval t (toPoly M (hRun O w sd k (ss.length + 1) B c ss).1) /
          (algebraMap F E (M.sem (hRun O w sd k (ss.length + 1) B c ss).2.1) * t ^ k *
            aeval t (toPoly M sd)) ∧
        M.sem (hRun O w sd k (ss.length + 1) B c ss).2.1 ≠ 0
  | [], B, c, hc, _ => ⟨0, zero_mem _, by simp [hRun], by simpa [hRun] using hc⟩
  | s :: ss, B, c, hc, h => by
    have hj : (s :: ss).length + 1 - 1 = ss.length + 1 := by simp
    simp only [hRun, hj, Bool.and_eq_true] at h ⊢
    obtain ⟨hs, hr⟩ := h
    set ℓ := M.sem (lead O (trim O sd)) with hℓ
    have hℓ0 : ℓ ≠ 0 := lead_ne_zero M hsd
    have hℓE : algebraMap F E ℓ ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hℓ0
    have hcE : algebraMap F E (M.sem c) ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc
    have hsE : aeval t (toPoly M sd) ≠ 0 := fun h0 ↦ hsd (hinj _ h0)
    have hpw : aeval t (toPoly M sd) ^ ((s :: ss).length + 1) =
        aeval t (toPoly M sd) ^ (ss.length + 1) * aeval t (toPoly M sd) := by
      rw [List.length_cons, pow_succ]
    set n := hNext O w sd k c s with hn
    cases hdv : s.dv
    swap
    · -- a division step
      simp only [hOK, hdv, if_true] at hs
      have hn' : n = (s.Q, O.mul c (powC O (lead O (trim O sd)) s.e)) := by
        simp only [hn, hNext, hdv, if_true]
      have hn20 : M.sem n.2 ≠ 0 := by
        rw [hn', M.sem_mul, sem_powC]; exact mul_ne_zero hc (pow_ne_zero _ hℓ0)
      obtain ⟨y, hy, hval, hlast⟩ := hRun_spec t w sd k ht hinj ht0 hsd ss n.1 n.2 hn20 hr
      refine ⟨y, hy, ?_, hlast⟩
      rw [← hval, hn', hpw]
      have e1 := congChk_spec M hs
      have e1' := congrArg (aeval t) e1
      simp only [map_mul, map_pow, aeval_C, ← hℓ] at e1'
      simp only [M.sem_mul, sem_powC, ← hℓ, map_mul, map_pow]
      congr 1
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hcE (pow_ne_zero _ ht0))
        (mul_ne_zero (pow_ne_zero _ hsE) hsE)) (mul_ne_zero (mul_ne_zero (mul_ne_zero hcE
          (pow_ne_zero _ hℓE)) (pow_ne_zero _ ht0)) (pow_ne_zero _ hsE))]
      linear_combination (algebraMap F E (M.sem c) * t ^ k *
        aeval t (toPoly M sd) ^ (ss.length + 1)) * e1'
    simp only [hOK, hdv, Bool.false_eq_true, if_false, Bool.and_eq_true,
      Bool.not_eq_true'] at hs
    obtain ⟨hq, hcong⟩ := hs
    have hq0 : M.sem s.q ≠ 0 := fun h0 ↦ by rw [(M.isZero_iff _).mpr h0] at hq; cases hq
    have hn2 : M.sem n.2 = (M.sem s.q * M.sem c) * (M.sem s.q * M.sem c) * ℓ ^ s.e := by
      simp only [hn, hNext, hdv, Bool.false_eq_true, if_false, M.sem_mul, sem_powC, hℓ]
    have hn20 : M.sem n.2 ≠ 0 := by
      rw [hn2]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 hc) (mul_ne_zero hq0 hc))
        (pow_ne_zero _ hℓ0)
    obtain ⟨y, hy, hval, hlast⟩ := hRun_spec t w sd k ht hinj ht0 hsd ss n.1 n.2 hn20 hr
    refine ⟨?_, ?_, ?_, hlast⟩
    · exact aeval t (toPoly M s.u) / (algebraMap F E (M.sem s.q * M.sem c) *
        aeval t (toPoly M sd) ^ (ss.length + 1)) + y
    · exact add_mem (div_mem (aeval_mem t _) (mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (aeval_mem t _) _))) hy
    rw [← hval]
    -- the values
    have hd : ∀ p : GPoly α, (aeval t (toPoly M p))′ = aeval t (toPoly M (derivT O w p)) :=
      fun p ↦ by rw [toPoly_derivT, deriv_aeval_eq_implicitDeriv t _ ht]
    have e1 := congChk_spec M hcong
    simp only [toPoly_add, toPoly_smul, toPoly_mul, hM, toPoly_shiftX] at e1
    have e1' := congrArg (aeval t) e1
    simp only [map_mul, map_add, map_pow, aeval_C, aeval_X, ← hd, M.sem_natCast,
      map_natCast] at e1'
    have hn1 : aeval t (toPoly M n.1) = algebraMap F E (M.sem s.q) * algebraMap F E (M.sem c) *
        aeval t (toPoly M s.Q) - algebraMap F E ℓ ^ s.e * (t ^ k *
          (algebraMap F E (M.sem s.q) * algebraMap F E (M.sem c) * (aeval t (toPoly M s.u))′ -
            (algebraMap F E (M.sem s.q) * algebraMap F E (M.sem c))′ *
              aeval t (toPoly M s.u))) := by
      simp only [hn, hNext, hdv, Bool.false_eq_true, if_false, toPoly_sub, toPoly_smul,
        toPoly_shiftX, map_sub, map_mul, map_pow, aeval_C, aeval_X, ← hd, M.sem_mul, sem_powC,
        M.sem_deriv, hℓ]
      rw [← deriv_algebraMap, map_mul]
    rw [hn1, hn2]
    have hmd := mul_deriv_pow (aeval t (toPoly M sd)) (ss.length + 1)
    have hlen : ((s :: ss).length + 1 - 1 : ℕ) = ss.length + 1 := by simp
    rw [hlen, ← hℓ] at e1'
    have key := hstep_field (aeval t (toPoly M B)) (aeval t (toPoly M sd))
      (aeval t (toPoly M sd))′ (aeval t (toPoly M s.u)) (aeval t (toPoly M s.u))′
      (algebraMap F E (M.sem s.q)) (algebraMap F E (M.sem c))
      (algebraMap F E (M.sem s.q) * algebraMap F E (M.sem c))′ (algebraMap F E ℓ ^ s.e)
      (aeval t (toPoly M s.Q)) (t ^ k) ((aeval t (toPoly M sd) ^ (ss.length + 1))′)
      (aeval t (toPoly M sd) ^ (ss.length + 1)) (ss.length + 1) hsE (pow_ne_zero _ hsE)
      ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hq0) hcE
      (pow_ne_zero _ hℓE) (pow_ne_zero _ ht0) hmd (by push_cast at e1' ⊢; linear_combination e1')
    rw [hpw, Derivation.map_add, Derivation.leibniz_div, Derivation.leibniz, map_mul]
    simp only [smul_eq_mul, map_mul, map_pow]
    linear_combination key

lemma toPoly_powP (p : GPoly α) : ∀ m, toPoly M (powP O p m) = toPoly M p ^ m
  | 0 => by simp [powP, M.sem_one]
  | m + 1 => by rw [powP, toPoly_mul, toPoly_powP p m, pow_succ]

/-- **The reading** `ℓᵐ D = ℓ_S τᵏ sdᵐ` (`hInitOK`): `B/D = Bₘ / (cₘ τᵏ sdᵐ)`. -/
theorem hInit_val (t : E) (ht0 : t ≠ 0)
    (hinj : ∀ p : GPoly α, aeval t (toPoly M p) = 0 → toPoly M p = 0)
    (B D sd : GPoly α) (k m : ℕ) (hsd : toPoly M sd ≠ 0) (h : hInitOK O D sd k m = true) :
    M.sem (hInit O B D sd k m).2 ≠ 0 ∧ toPoly M D ≠ 0 ∧
      aeval t (toPoly M B) / aeval t (toPoly M D) = aeval t (toPoly M (hInit O B D sd k m).1) /
        (algebraMap F E (M.sem (hInit O B D sd k m).2) * t ^ k * aeval t (toPoly M sd) ^ m) := by
  simp only [hInitOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hL, hz⟩ := h
  have hL0 : M.sem (leadS O D k) ≠ 0 := fun h0 ↦ by rw [(M.isZero_iff _).mpr h0] at hL; cases hL
  have hℓ0 : M.sem (lead O (trim O sd)) ≠ 0 := lead_ne_zero M hsd
  have e := (isZero_iff M _).mp hz
  simp only [toPoly_sub, toPoly_smul, toPoly_shiftX, toPoly_powP, sem_powC, sub_eq_zero] at e
  have hsE : aeval t (toPoly M sd) ≠ 0 := fun h0 ↦ hsd (hinj _ h0)
  have hLE : algebraMap F E (M.sem (leadS O D k)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr hL0
  have hℓE : algebraMap F E (M.sem (lead O (trim O sd))) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr hℓ0
  have e' := congrArg (aeval t) e
  simp only [map_mul, map_pow, aeval_C, aeval_X] at e'
  have hDE : aeval t (toPoly M D) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e'
    exact mul_ne_zero hLE (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hsE)) e'.symm
  refine ⟨hL0, fun h0 ↦ hDE (by rw [h0, map_zero]), ?_⟩
  simp only [hInit, toPoly_smul, sem_powC, map_mul, map_pow, aeval_C]
  rw [div_eq_div_iff hDE (mul_ne_zero (mul_ne_zero hLE (pow_ne_zero _ ht0)) (pow_ne_zero _ hsE))]
  linear_combination (-aeval t (toPoly M B)) * e'

set_option maxHeartbeats 1600000 in
-- each summand by `hInit_val`, `hRun_spec`, then the sum over a common denominator
/-- **Several summands**: the sum of the values minus the derivative of an element of `F⟮t⟯` is
`B / (c τᴷ sd)`. -/
theorem hPreG_spec (t : E) (w sd : GPoly α) (K : ℕ) (ht : t′ = aeval t (toPoly M w))
    (hinj : ∀ p : GPoly α, aeval t (toPoly M p) = 0 → toPoly M p = 0) (ht0 : t ≠ 0)
    (hsd : toPoly M sd ≠ 0) (rd : GenAnti.ME → GPoly α × GPoly α) (val : GenAnti.ME → E)
    (hrd : ∀ e, toPoly M (rd e).2 ≠ 0 ∧ val e = aeval t (toPoly M (rd e).1) /
      aeval t (toPoly M (rd e).2)) :
    ∀ (ts : List GenAnti.ME) (ds : List (ℕ × List (HStep α))),
      (hPreG O w sd K rd ts ds).2.2 = true →
      ∃ y ∈ F⟮t⟯, (ts.map val).sum - y′ = aeval t (toPoly M (hPreG O w sd K rd ts ds).1) /
          (algebraMap F E (M.sem (hPreG O w sd K rd ts ds).2.1) * t ^ K *
            aeval t (toPoly M sd)) ∧
        M.sem (hPreG O w sd K rd ts ds).2.1 ≠ 0
  | [], [], _ => ⟨0, zero_mem _, by simp [hPreG], by simp [hPreG, M.sem_one]⟩
  | [], _ :: _, h => by simp [hPreG] at h
  | _ :: _, [], h => by simp [hPreG] at h
  | t' :: ts, (k, ss) :: ds, h => by
    by_cases hz : isZero O (rd t').1 = true
    · simp only [hPreG, hz, if_true] at h ⊢
      obtain ⟨y, hy, hv, hc⟩ := hPreG_spec t w sd K ht hinj ht0 hsd rd val hrd ts ds h
      refine ⟨y, hy, ?_, hc⟩
      rw [List.map_cons, List.sum_cons, (hrd t').2, (isZero_iff M _).mp hz, map_zero, zero_div,
        zero_add, hv]
    simp only [hPreG, hz, Bool.false_eq_true, if_false] at h ⊢
    split_ifs at h ⊢ with hz2
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hinit, hrun⟩, hrest⟩ := h
      obtain ⟨hc, -, hfi⟩ := hInit_val M t ht0 hinj (rd t').1 (rd t').2 sd k (ss.length + 1)
        hsd hinit
      obtain ⟨y₁, hy₁, hv₁, -⟩ := hRun_spec M t w sd k ht hinj ht0 hsd ss _ _ hc hrun
      obtain ⟨y₂, hy₂, hv₂, hc₂⟩ := hPreG_spec t w sd K ht hinj ht0 hsd rd val hrd ts ds hrest
      refine ⟨y₁ + y₂, add_mem hy₁ hy₂, ?_, hc₂⟩
      rw [(isZero_iff M _).mp hz2, map_zero, zero_div] at hv₁
      rw [List.map_cons, List.sum_cons, (hrd t').2, hfi, Derivation.map_add, ← hv₂]
      linear_combination hv₁
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hinit, hrun⟩, hkK⟩, hrest⟩ := h
    obtain ⟨hc, -, hfi⟩ := hInit_val M t ht0 hinj (rd t').1 (rd t').2 sd k (ss.length + 1)
      hsd hinit
    obtain ⟨y₁, hy₁, hv₁, hc₁⟩ := hRun_spec M t w sd k ht hinj ht0 hsd ss _ _ hc hrun
    obtain ⟨y₂, hy₂, hv₂, hc₂⟩ := hPreG_spec t w sd K ht hinj ht0 hsd rd val hrd ts ds hrest
    refine ⟨y₁ + y₂, add_mem hy₁ hy₂, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, (hrd t').2, hfi, Derivation.map_add]
      have hsE : aeval t (toPoly M sd) ≠ 0 := fun h0 ↦ hsd (hinj _ h0)
      have hc₁E := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc₁
      have hc₂E := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc₂
      have hK : t ^ K = t ^ k * t ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' hkK]
      simp only [toPoly_add, toPoly_smul, toPoly_shiftX, map_add, map_mul, map_pow, aeval_C,
        aeval_X, M.sem_mul]
      have e1 := hv₁
      have e2 := hv₂
      rw [sub_eq_iff_eq_add] at e1 e2
      rw [e1, e2, hK]
      field_simp
      ring
    · rw [M.sem_mul]; exact mul_ne_zero hc₁ hc₂

end Step

end GPoly
