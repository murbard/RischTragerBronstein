import RischTragerBronstein.Mixed.NKProp193
import RischTragerBronstein.Mixed.NKTrace

/-!
# The non-Kummer front end over a logarithm: finite poles with residues, poles of higher order (a193)

`frontNKLogP ps es ds N` decides `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` for `θⁿ + ∑ᵢ aᵢ θⁱ = 0` over a tower
whose top generator `t` is a logarithm, the curve with a single place at infinity (`nkShape`),
beyond the residue-free class of `frontNKLogR` (a189):

* **logarithmic and polar parts are subtracted.** Unverified code (`P193.nkProp`) proposes
  logarithms `(c, U)` (`c ∈ ℚ`, `U` a polynomial in `θ`) and polar parts `(Wn, Wd)`; the function
  forms, with `θ′ = dθ(θ)` from the Bezout identity (`dThetaC`, `deriv_θ`), the quotient
  `Nu′/De′ = Nu/De − ∑ c U′/U − ∑ (Wn/Wd)′` (`nkSubC`, `nkSubC_spec`), and decides it by the
  checked route of a189 (`nkRun`: `nkRChk`, `nk_iffTVR`). Since `∑ c U′/U + ∑ (Wn/Wd)′` has an
  elementary integral whatever was proposed, `∫ Nu/De` is elementary iff `∫ Nu′/De′` is
  (`nkTry_sound`): the answer is certified in both directions.
* **the trace test** (`nkTrace`): when no proposal passes the checks (for instance a residue that
  is not a constant), the integrand is reduced to `∑ flⱼ θʲ` (checked, no condition on the poles)
  and, by `nk_trace_nec`, if `∫ Tr(f)/n` is not elementary (decided by `elMWFR` one level down)
  then `∫ f` is not elementary.

Theorems: `MTower.nkSubC_spec`, `nkRun_sound`, `nkRun_valid`, `nkTry_sound`, `nkTrace_sound`,
**`frontNKLogP_sound`**, **`frontNKLogP_valid`**, and `frontNKLineP_sound`, `frontNKLineP_valid`
over the line of the CLI.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

variable {α : Type} (O : COps α)

/-- `(U(θ))′` as a polynomial in `θ`, given `θ′ = dθ(θ)`. -/
def dPolyC (dθ U : GPoly α) : GPoly α :=
  GPoly.add O (GPoly.mapD O U) (GPoly.mul O (GPoly.derivX O U) dθ)

/-- `N/D − c U′/U` as a quotient. -/
def subLogC (dθ : GPoly α) (ND : GPoly α × GPoly α) (cU : ℚ × GPoly α) : GPoly α × GPoly α :=
  (GPoly.sub O (GPoly.mul O ND.1 cU.2)
    (GPoly.mul O (GPoly.mul O [P193.qC O cU.1] (dPolyC O dθ cU.2)) ND.2), GPoly.mul O ND.2 cU.2)

/-- `N/D − (Wn/Wd)′` as a quotient. -/
def subDerC (dθ : GPoly α) (ND : GPoly α × GPoly α) (W : GPoly α × GPoly α) :
    GPoly α × GPoly α :=
  (GPoly.sub O (GPoly.mul O ND.1 (GPoly.mul O W.2 W.2))
    (GPoly.mul O (GPoly.sub O (GPoly.mul O (dPolyC O dθ W.1) W.2)
      (GPoly.mul O W.1 (dPolyC O dθ W.2))) ND.2), GPoly.mul O ND.2 (GPoly.mul O W.2 W.2))

/-- `N/D − ∑ c U′/U − ∑ (Wn/Wd)′` as a quotient. -/
def nkSubC (dθ : GPoly α) (ND : GPoly α × GPoly α) (logs : List (ℚ × GPoly α))
    (ders : List (GPoly α × GPoly α)) : GPoly α × GPoly α :=
  ders.foldl (subDerC O dθ) (logs.foldl (subLogC O dθ) ND)

/-- (a209, untrusted) Divide `a` and `b` by `q` while both are divisible, `k` times at most; `g`
collects the factor taken out. -/
def divOut (q : GPoly α) : ℕ → GPoly α × GPoly α × GPoly α → GPoly α × GPoly α × GPoly α
  | 0, s => s
  | k + 1, (a, b, g) =>
    let ra := GPoly.divMod O a q
    let rb := GPoly.divMod O b q
    if GPoly.isZero O ra.2 && GPoly.isZero O rb.2 then divOut q k (ra.1, rb.1, GPoly.mul O g q)
    else (a, b, g)

lemma sem_qC {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O) (q : ℚ) :
    M.sem (P193.qC O q) = (q : K) := by
  unfold P193.qC
  rw [M.sem_mul, M.sem_inv, M.sem_natCast, MTower.sem_intC M, ← div_eq_mul_inv]
  exact (Rat.cast_def q).symm

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- (a209) **Cancel the factors `qs` of the proposal** in `Nu/De`, checked modulo the curve:
`Nu ≡ g Nu'`, `De ≡ g De'`, `g w ≡ 1`; otherwise the pair unchanged. (The subtraction `nkSubC`
multiplies the denominators without cancelling: `1/(x(y − 1)²)` minus its logarithmic and polar
parts has the denominator `x(y − 1)⁵` where `x(y − 1)²` is enough.) -/
def nkCanc (m : ℕ) (P : GPoly (LC (m + 1))) (qs : List (GPoly (LC (m + 1))))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) : GPoly (LC (m + 1)) × GPoly (LC (m + 1)) :=
  let O1 := MOr Fc ks (m + 1)
  if qs.isEmpty then ND else
  let r := qs.foldl (fun s q ↦ divOut O1 q 8 s) (ND.1, ND.2, [O1.one])
  let w := invModU O1 P r.2.2
  if zeroModR Fc ks m P (GPoly.sub O1 ND.1 (GPoly.mul O1 r.2.2 r.1)) &&
      zeroModR Fc ks m P (GPoly.sub O1 ND.2 (GPoly.mul O1 r.2.2 r.2.1)) &&
      zeroModR Fc ks m P (GPoly.sub O1 (GPoly.mul O1 r.2.2 w) [O1.one]) then (r.1, r.2.1)
  else ND

/-- (untrusted) The coordinates of `Nu · V` modulo `P`. -/
def nkFlU (m : ℕ) (P Nu V : GPoly (LC (m + 1))) (n : ℕ) : List (LC (m + 1)) :=
  let O1 := MOr Fc ks (m + 1)
  let B := remP O1 P (GPoly.mul O1 Nu V)
  (List.range n).map fun j ↦ B.getD j O1.zero

/-- **The checks of the trace test**: the shape of the curve, `De · V ≡ 1` and
`De · ∑ flⱼ Yʲ ≡ Nu` modulo the curve, the length of `fl`. -/
def nkTrChk (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De V : GPoly (LC (m + 1)))
    (fl : List (LC (m + 1))) : Bool :=
  let O1 := MOr Fc ks (m + 1)
  let P := nkPC Fc ks m Pp
  nkShape Fc ks m Pp &&
    zeroModR Fc ks m P (GPoly.sub O1 (GPoly.mul O1 De V) [O1.one]) &&
    zeroModR Fc ks m P (GPoly.sub O1 (GPoly.mul O1 De fl) Nu) && decide (fl.length = Pp.length)

end Codes

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma evθ_addR (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (A B : GPoly (LC (m + 1))) :
    T.evθ m h1 θ (GPoly.add (MOr Fc ks (m + 1)) A B) = T.evθ m h1 θ A + T.evθ m h1 θ B := by
  unfold evθ
  rw [GPoly.toPoly_add, map_add]

lemma evθ_qC (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (q : ℚ) :
    T.evθ m h1 θ [P193.qC (MOr Fc ks (m + 1)) q] = (q : L) := by
  rw [T.evθ_list m h1 θ]
  simp only [List.length_cons, List.length_nil, zero_add, Finset.range_one, Finset.sum_singleton,
    List.getD_cons_zero, pow_zero, mul_one]
  rw [sem_qC _ (T.MPr (m + 1) h1) q]
  push_cast; rfl

/-- `(U(θ))′ = (dPolyC dθ U)(θ)` when `θ′ = dθ(θ)`. -/
lemma evθ_dPolyC (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (dθ : GPoly (LC (m + 1)))
    (hθ' : θ′ = T.evθ m h1 θ dθ) (U : GPoly (LC (m + 1))) :
    T.evθ m h1 θ (dPolyC (MOr Fc ks (m + 1)) dθ U) = (T.evθ m h1 θ U)′ := by
  rw [T.deriv_evθ m h1 θ U, dPolyC, evθ_addR, evθ_mulR, hθ']

/-- The value of the proposed logarithmic part `∑ c U′/U`. -/
noncomputable def logsV (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L)
    (logs : List (ℚ × GPoly (LC (m + 1)))) : L :=
  (logs.map fun cU ↦ (cU.1 : L) * logDeriv (T.evθ m h1 θ cU.2)).sum

/-- The value of the proposed polar part `∑ (Wn/Wd)′`. -/
noncomputable def dersV (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L)
    (ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1)))) : L :=
  (ders.map fun W ↦ (T.evθ m h1 θ W.1 / T.evθ m h1 θ W.2)′).sum

lemma subLogs_spec (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (dθ : GPoly (LC (m + 1)))
    (hθ' : θ′ = T.evθ m h1 θ dθ) :
    ∀ (logs : List (ℚ × GPoly (LC (m + 1)))) (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))),
      T.evθ m h1 θ (logs.foldl (subLogC (MOr Fc ks (m + 1)) dθ) ND).2 ≠ 0 →
      T.evθ m h1 θ ND.2 ≠ 0 ∧ T.evθ m h1 θ ND.1 / T.evθ m h1 θ ND.2 =
        T.evθ m h1 θ (logs.foldl (subLogC (MOr Fc ks (m + 1)) dθ) ND).1 /
          T.evθ m h1 θ (logs.foldl (subLogC (MOr Fc ks (m + 1)) dθ) ND).2 + T.logsV m h1 θ logs
  | [], ND, h => ⟨h, by simp [logsV]⟩
  | cU :: l, ND, h => by
    obtain ⟨h2, e⟩ := subLogs_spec m h1 θ dθ hθ' l (subLogC (MOr Fc ks (m + 1)) dθ ND cU) h
    have hD : T.evθ m h1 θ (subLogC (MOr Fc ks (m + 1)) dθ ND cU).2 =
        T.evθ m h1 θ ND.2 * T.evθ m h1 θ cU.2 := by
      simp only [subLogC, evθ_mulR]
    have hN : T.evθ m h1 θ (subLogC (MOr Fc ks (m + 1)) dθ ND cU).1 =
        T.evθ m h1 θ ND.1 * T.evθ m h1 θ cU.2 -
          (cU.1 : L) * (T.evθ m h1 θ cU.2)′ * T.evθ m h1 θ ND.2 := by
      simp only [subLogC, evθ_subR, evθ_mulR, T.evθ_qC, T.evθ_dPolyC m h1 θ dθ hθ']
    rw [hD] at h2
    have hd := left_ne_zero_of_mul h2
    have hu := right_ne_zero_of_mul h2
    refine ⟨hd, ?_⟩
    rw [logsV, List.map_cons, List.sum_cons, ← logsV, List.foldl_cons, add_left_comm, ← e, hN, hD,
      logDeriv]
    field_simp
    ring

lemma subDers_spec (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (dθ : GPoly (LC (m + 1)))
    (hθ' : θ′ = T.evθ m h1 θ dθ) :
    ∀ (ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))))
      (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))),
      T.evθ m h1 θ (ders.foldl (subDerC (MOr Fc ks (m + 1)) dθ) ND).2 ≠ 0 →
      T.evθ m h1 θ ND.2 ≠ 0 ∧ T.evθ m h1 θ ND.1 / T.evθ m h1 θ ND.2 =
        T.evθ m h1 θ (ders.foldl (subDerC (MOr Fc ks (m + 1)) dθ) ND).1 /
          T.evθ m h1 θ (ders.foldl (subDerC (MOr Fc ks (m + 1)) dθ) ND).2 + T.dersV m h1 θ ders
  | [], ND, h => ⟨h, by simp [dersV]⟩
  | W :: l, ND, h => by
    obtain ⟨h2, e⟩ := subDers_spec m h1 θ dθ hθ' l (subDerC (MOr Fc ks (m + 1)) dθ ND W) h
    have hD : T.evθ m h1 θ (subDerC (MOr Fc ks (m + 1)) dθ ND W).2 =
        T.evθ m h1 θ ND.2 * (T.evθ m h1 θ W.2 * T.evθ m h1 θ W.2) := by
      simp only [subDerC, evθ_mulR]
    have hN : T.evθ m h1 θ (subDerC (MOr Fc ks (m + 1)) dθ ND W).1 =
        T.evθ m h1 θ ND.1 * (T.evθ m h1 θ W.2 * T.evθ m h1 θ W.2) -
          ((T.evθ m h1 θ W.1)′ * T.evθ m h1 θ W.2 - T.evθ m h1 θ W.1 * (T.evθ m h1 θ W.2)′) *
            T.evθ m h1 θ ND.2 := by
      simp only [subDerC, evθ_subR, evθ_mulR, T.evθ_dPolyC m h1 θ dθ hθ']
    rw [hD] at h2
    have hd := left_ne_zero_of_mul h2
    have hw := left_ne_zero_of_mul (right_ne_zero_of_mul h2)
    refine ⟨hd, ?_⟩
    rw [dersV, List.map_cons, List.sum_cons, ← dersV, List.foldl_cons, add_left_comm, ← e, hN, hD,
      Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring

/-- **The subtraction is exact**: if the new denominator does not vanish at `θ`, neither does the
old one, and `Nu/De = Nu′/De′ + ∑ c U′/U + ∑ (Wn/Wd)′`. -/
theorem nkSubC_spec (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (dθ : GPoly (LC (m + 1)))
    (hθ' : θ′ = T.evθ m h1 θ dθ) (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1)))
    (logs : List (ℚ × GPoly (LC (m + 1))))
    (ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))))
    (h : T.evθ m h1 θ (nkSubC (MOr Fc ks (m + 1)) dθ ND logs ders).2 ≠ 0) :
    T.evθ m h1 θ ND.2 ≠ 0 ∧ T.evθ m h1 θ ND.1 / T.evθ m h1 θ ND.2 =
      T.evθ m h1 θ (nkSubC (MOr Fc ks (m + 1)) dθ ND logs ders).1 /
        T.evθ m h1 θ (nkSubC (MOr Fc ks (m + 1)) dθ ND logs ders).2 +
        T.logsV m h1 θ logs + T.dersV m h1 θ ders := by
  unfold nkSubC at h ⊢
  obtain ⟨h2, e2⟩ := T.subDers_spec m h1 θ dθ hθ' ders _ h
  obtain ⟨h3, e3⟩ := T.subLogs_spec m h1 θ dθ hθ' logs ND h2
  refine ⟨h3, ?_⟩
  rw [e3, e2]
  ring

/-- The proposed logarithmic part has an elementary integral. -/
lemma logsV_elem (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) :
    ∀ logs : List (ℚ × GPoly (LC (m + 1))), HasElementaryIntegral (T.logsV m h1 θ logs)
  | [] => by simpa [logsV] using hasElementaryIntegral_of_deriv (0 : L)
  | cU :: l => by
    rw [logsV, List.map_cons, List.sum_cons, ← logsV]
    refine HasElementaryIntegral.add ?_ (logsV_elem m h1 θ l)
    by_cases hu : T.evθ m h1 θ cU.2 = 0
    · rw [hu, logDeriv, div_zero, mul_zero]
      simpa using hasElementaryIntegral_of_deriv (0 : L)
    · exact (hasElementaryIntegral_logDeriv _ hu).const_mul _
        (by rw [← map_ratCast (algebraMap Cc L) cU.1, deriv_algebraMap, T.hC, map_zero])

/-- The proposed polar part has an elementary integral. -/
lemma dersV_elem (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) :
    ∀ ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))),
      HasElementaryIntegral (T.dersV m h1 θ ders)
  | [] => by simpa [dersV] using hasElementaryIntegral_of_deriv (0 : L)
  | W :: l => by
    rw [dersV, List.map_cons, List.sum_cons, ← dersV]
    exact (hasElementaryIntegral_of_deriv _).add (dersV_elem m h1 θ l)

/-- (a209) **The cancellation is exact**: the value of the quotient is unchanged, and a
non-vanishing new denominator gives a non-vanishing old one. -/
theorem nkCanc_spec (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (P : GPoly (LC (m + 1)))
    (hP : T.evθ m h1 θ P = 0) (qs : List (GPoly (LC (m + 1))))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1)))
    (h : T.evθ m h1 θ (nkCanc Fc ks m P qs ND).2 ≠ 0) :
    T.evθ m h1 θ ND.2 ≠ 0 ∧ T.evθ m h1 θ ND.1 / T.evθ m h1 θ ND.2 =
      T.evθ m h1 θ (nkCanc Fc ks m P qs ND).1 / T.evθ m h1 θ (nkCanc Fc ks m P qs ND).2 := by
  unfold nkCanc at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hq hck
  · exact ⟨h, rfl⟩
  · simp only [Bool.and_eq_true] at hck
    obtain ⟨⟨h1c, h2c⟩, h3c⟩ := hck
    have e1 := T.zeroModR_sound m h1 θ _ _ hP h1c
    have e2 := T.zeroModR_sound m h1 θ _ _ hP h2c
    have e3 := T.zeroModR_sound m h1 θ _ _ hP h3c
    rw [evθ_subR, evθ_mulR, sub_eq_zero] at e1 e2
    rw [evθ_subR, evθ_mulR, evθ_oneR, sub_eq_zero] at e3
    have hg := left_ne_zero_of_mul_eq_one e3
    refine ⟨by rw [e2]; exact mul_ne_zero hg h, ?_⟩
    rw [e1, e2, mul_div_mul_left _ _ hg]
  · exact ⟨h, rfl⟩

/-- **The reduction of the trace test**: the denominator does not vanish at `θ` and the integrand
is `∑_{j<n} flⱼ θʲ`. -/
theorem nkTr_eq (m : ℕ) (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m)))
    (Nu De V : GPoly (LC (m + 1))) (fl : List (LC (m + 1)))
    (hchk : nkTrChk Fc ks m Pp Nu De V fl = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0) :
    T.evθ m h1 θ De ≠ 0 ∧ T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      ∑ j ∈ Finset.range Pp.length,
        ((T.MPr (m + 1) h1).sem (fl.getD j (MOr Fc ks (m + 1)).zero) : L) * θ ^ j := by
  simp only [nkTrChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨-, hV⟩, hB⟩, hl⟩ := hchk
  have hP : T.evθ m h1 θ (nkPC Fc ks m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  have e1 := T.zeroModR_sound m h1 θ _ _ hP hV
  have e2 := T.zeroModR_sound m h1 θ _ _ hP hB
  rw [evθ_subR, evθ_mulR, evθ_oneR] at e1
  rw [evθ_subR, evθ_mulR] at e2
  have hne : T.evθ m h1 θ De ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub] at e1
    exact one_ne_zero (neg_eq_zero.mp e1)
  refine ⟨hne, ?_⟩
  rw [← hl, ← T.evθ_list m h1 θ fl, div_eq_iff hne]
  linear_combination -e2

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- The antiderivative at level `m + 1`: the trace part, the exact part, the logarithms, the
polar parts. -/
structure PW (m : ℕ) where
  wτ : ADW (m + 1)
  wt : List ℚ × List (LC (m + 1))
  logs : List (ℚ × GPoly (LC (m + 1)))
  ders : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1)))

/-- The antiderivative with its level. -/
inductive NKPW where
  | mk (m : ℕ) (w : PW m)

/-- **The decision for a quotient of two codes** (the route of `nkRCore`, a189): the checks
`nkRChk`, the exact part, the trace part. -/
def nkRun (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ) :
    Option (Option (ADW (m + 1) × (List ℚ × List (LC (m + 1))))) :=
  let K := ksOf Fc E
  let P := nkPC Fc K m Pp
  let V := invModU (MOr Fc K (m + 1)) P ND.2
  let fD := nkRedR Fc K m P ND.1 V Pp.length
  let kU := nkResK Fc K m Pp fD.1 fD.2 Pp.length
  let s := traceCodes Fc K m P
  if !(nkRChk Fc K m Pp ND.1 ND.2 V fD.1 fD.2 kU.1 kU.2 s) then none else
  let τ := nkTau Fc K m Pp.length (nkFlR m fD.1 fD.2) s
  let c := nkCandV Fc K m Pp
  match exactTLSWF Fc K m η
      (fun n A0 q hh G0 ↦ primSysV Fc K m η (prdeC Fc K (lvOf Fc E) m) c.2.2.2 n A0 q hh G0)
      c.2.2.1 P c.1 c.2.1 (nkRest Fc K m (nkFlR m fD.1 fD.2) τ) [],
    elMWFR Fc K (lvOf Fc E) (m + 1) τ N with
  | some o1, some o0 => some (match o1, o0 with
    | some wt, some wτ => some (wτ, wt)
    | _, _ => none)
  | _, _ => none

/-- One proposal: subtract it and decide what is left. -/
def nkTry (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (dθ Nu De : GPoly (LC (m + 1))) (N : ℕ)
    (pr : List (ℚ × GPoly (LC (m + 1))) × List (GPoly (LC (m + 1)) × GPoly (LC (m + 1)))) :
    Option (Option (PW m)) :=
  (nkRun Fc m E η Pp (nkCanc Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
      (pr.1.map Prod.snd ++ pr.2.map Prod.snd)
      (nkSubC (MOr Fc (ksOf Fc E) (m + 1)) dθ (Nu, De) pr.1 pr.2)) N).map
    fun o ↦ o.map fun w ↦ ⟨w.1, w.2, pr.1, pr.2⟩

/-- **The trace test**: `some none` (not elementary) when the trace of the integrand has no
elementary integral. -/
def nkTrace (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) (N : ℕ) :
    Option (Option (PW m)) :=
  let K := ksOf Fc E
  let P := nkPC Fc K m Pp
  let V0 := invModU (MOr Fc K (m + 1)) P De
  let fl := nkFlU Fc K m P Nu V0 Pp.length
  if nkTrChk Fc K m Pp Nu De V0 fl then
    match elMWFR Fc K (lvOf Fc E) (m + 1)
        (nkTau Fc K m Pp.length fl (traceCodes Fc K m P)) N with
    | some none => some none
    | _ => none
  else none

/-- The proposals tried: the one of `P193.nkProp`, then none. -/
def nkProps (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) :
    List (List (ℚ × GPoly (LC (m + 1))) × List (GPoly (LC (m + 1)) × GPoly (LC (m + 1)))) :=
  let pr := P193.nkProp Fc (ksOf Fc E) m η Pp Nu De
  if pr.1.isEmpty && pr.2.isEmpty then [([], [])] else [pr, ([], [])]

/-- The decision once the coefficients are compiled. -/
def nkPBody (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) : Option (Option (PW m)) :=
  match dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with
  | none => none
  | some dθ =>
    match (nkProps Fc m E η Pp Nu De).findSome? (nkTry Fc m E η Pp dθ Nu De N) with
    | some r => some r
    | none => nkTrace Fc m E Pp Nu De N

/-- `frontNKLogP` once the height `m + 1` of the tower of `E` is known. -/
def nkPCore (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ) : Option (Option (PW m)) :=
  if !(curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) then none else
  match ksOf Fc E m with
  | .exp _ => none
  | .prim η =>
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) with
    | some Pp, some Nu, some De => nkPBody Fc m E η Pp Nu De N
    | _, _, _ => none

/-- **The front end for `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)`, `θⁿ + ∑ aᵢ θⁱ = 0`, over a logarithm, finite
poles with residues**: `some none` = not elementary, `some (some w)` = elementary with the
antiderivative. -/
def frontNKLogP (ps es ds : List EE) (N : ℕ) : Option (Option NKPW) :=
  match (nkE ps (es ++ ds)).nodesOf.length with
  | 0 => none
  | m + 1 => (nkPCore Fc m (nkE ps (es ++ ds)) ps es ds N).map fun o ↦ o.map (NKPW.mk m)

/-- What an answer of `nkRun` consists of. -/
lemma nkRun_inv (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ)
    (o : Option (ADW (m + 1) × (List ℚ × List (LC (m + 1)))))
    (hb : nkRun Fc m E η Pp ND N = some o) :
    ∃ V fp D k U,
      nkRChk Fc (ksOf Fc E) m Pp ND.1 ND.2 V fp D k U
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true ∧
      ∃ o1 o0,
        exactTLSWF Fc (ksOf Fc E) m η
          (fun n A0 q hh G0 ↦ primSysV Fc (ksOf Fc E) m η (prdeC Fc (ksOf Fc E) (lvOf Fc E) m)
            (nkCandV Fc (ksOf Fc E) m Pp).2.2.2 n A0 q hh G0)
          (nkCandV Fc (ksOf Fc E) m Pp).2.2.1 (nkPC Fc (ksOf Fc E) m Pp)
          (nkCandV Fc (ksOf Fc E) m Pp).1 (nkCandV Fc (ksOf Fc E) m Pp).2.1
          (nkRest Fc (ksOf Fc E) m (nkFlR m fp D) (nkTau Fc (ksOf Fc E) m Pp.length
            (nkFlR m fp D) (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)))) [] =
            some o1 ∧
        elMWFR Fc (ksOf Fc E) (lvOf Fc E) (m + 1) (nkTau Fc (ksOf Fc E) m Pp.length
          (nkFlR m fp D) (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N =
            some o0 ∧
        o = (match o1, o0 with
          | some wt, some wτ => some (wτ, wt)
          | _, _ => none) := by
  unfold nkRun at hb
  dsimp only at hb
  split_ifs at hb with hchk
  refine ⟨_, _, _, _, _, by simpa using hchk, ?_⟩
  split at hb
  swap
  · cases hb
  rename_i o1 o0 hex hτ
  exact ⟨o1, o0, hex, hτ, (Option.some.inj hb).symm⟩

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- A root of the curve is integral over the top level. -/
lemma nkθ_integral {ks : (m : ℕ) → KindC m} (T : MTower Fc ks Cc L) (m : ℕ)
    (Pp : List (GPoly (LC m))) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0) :
    IsIntegral (T.F (m + 1)) θ := by
  have hmem : ∀ i, T.evP m (Pp.getD i []) ∈ T.F (m + 1) := fun i ↦ T.evP_mem m (T.ev_mem m) _
  refine ⟨polyF (fun i ↦ (⟨T.evP m (Pp.getD i []), hmem i⟩ : T.F (m + 1))) Pp.length,
    polyF_monic _ _, ?_⟩
  rw [← eval_map, polyF_eval_map]
  exact hθ

/-- **The trace part is decided by `elMWFR`** (in the subtower, `L` algebraic over it). -/
lemma tauP_iff {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m} (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (hsh : curveShape Fc = true) (m : ℕ)
    (T : MTower Fc ks Cc L) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) (θ : L)
    (hθi : IsIntegral (T.F (m + 1)) θ)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (τ : LC (m + 1)) (N : ℕ) (o0 : Option (ADW (m + 1)))
    (hτ : elMWFR Fc ks lv (m + 1) τ N = some o0) :
    HasElementaryIntegral (T.ev (m + 1) τ) ↔ o0.isSome = true := by
  classical
  obtain ⟨N', hN'⟩ := T.elMWFR_elM hmon hdeg hsh (m + 1) hn hc (m + 1) le_rfl _ N o0 hτ
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have h0 : HasElementaryIntegral (T.ev (m + 1) τ) ↔ HasElementaryIntegral (T'.ev (m + 1) τ) := by
    rw [← hasElementaryIntegral_isAlgebraic_iff halg]
    rw [show algebraMap (T.F (m + 1)) L (T'.ev (m + 1) τ) = T.ev (m + 1) τ from
      hT'ev (m + 1) le_rfl τ]
  rw [h0, (elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen _ N' _ hN').1]

/-- **Every answer of `nkRun` is correct.** -/
theorem nkRun_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ)
    (o : Option (ADW (m + 1) × (List ℚ × List (LC (m + 1)))))
    (hb : nkRun Fc m E η Pp ND N = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    T.evθ m hTr θ ND.2 ≠ 0 ∧
      (HasElementaryIntegral (T.evθ m hTr θ ND.1 / T.evθ m hTr θ ND.2) ↔ o.isSome = true) := by
  classical
  obtain ⟨V, fp, D, k, U, hchk, o1, o0, hex, hτ, rfl⟩ := nkRun_inv Fc m E η Pp ND N o hb
  refine ⟨(T.nkR_eq m hTr Pp ND.1 ND.2 V fp D k U _ hchk θ hθ).1, ?_⟩
  rw [T.nkR_iff hmon hdeg m hn hc hk hTr Pp ND.1 ND.2 V fp D k U _ hchk θ hθ hgen _ _ _ _ o1 hex,
    tauP_iff hmon hdeg hsh m T hn hc θ (nkθ_integral T m Pp θ hθ) hgen _ N o0 hτ]
  cases o1 <;> cases o0 <;> simp

/-- **Every antiderivative returned by `nkRun` is valid.** -/
theorem nkRun_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ)
    (wτ : ADW (m + 1)) (wt : List ℚ × List (LC (m + 1)))
    (hb : nkRun Fc m E η Pp ND N = some (some (wτ, wt)))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ τ : LC (m + 1), T.ValidW (m + 1) τ wτ ∧
      T.evθ m hTr θ ND.1 / T.evθ m hTr θ ND.2 =
        T.ev (m + 1) τ + (∑ i ∈ Finset.range Pp.length,
          T.ev (m + 1) (wt.2.getD i (MOr Fc (ksOf Fc E) (m + 1)).zero) * θ ^ i)′ := by
  classical
  obtain ⟨V, fp, D, k, U, hchk, o1, o0, hex, hτ, ho⟩ := nkRun_inv Fc m E η Pp ND N _ hb
  rcases o1 with _ | wt'
  · cases ho
  rcases o0 with _ | wτ'
  · cases ho
  simp only [Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  have hE0 := T.isElementary_alg hmon hdeg (m + 1) hn hc θ (nkθ_integral T m Pp θ hθ) hgen 0
    (Nat.zero_le _)
  exact ⟨_, T.elMWFR_validE hmon hdeg hsh (m + 1) hn hc hE0 (m + 1) le_rfl _ N _ hτ,
    T.nkR_valid hmon hdeg m hn hc hk hTr Pp ND.1 ND.2 V fp D k U _ hchk θ hθ _ _ _ _ _ hex⟩

/-- **Every answer of `nkTry` is correct, whatever is proposed.** -/
theorem nkTry_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (dθ Nu De : GPoly (LC (m + 1))) (N : ℕ)
    (pr : List (ℚ × GPoly (LC (m + 1))) × List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))))
    (o : Option (PW m)) (hb : nkTry Fc m E η Pp dθ Nu De N pr = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (hθ' : θ′ = T.evθ m hTr θ dθ) :
    T.evθ m hTr θ De ≠ 0 ∧
      (HasElementaryIntegral (T.evθ m hTr θ Nu / T.evθ m hTr θ De) ↔ o.isSome = true) := by
  unfold nkTry at hb
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨hne, hiff⟩ := nkRun_sound hmon hdeg hsh m E η Pp _ N o' ho' T hn hc hk hTr θ hθ hgen
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  obtain ⟨hne', e0⟩ := T.nkCanc_spec m hTr θ _ hP _ _ hne
  obtain ⟨hD, e⟩ := T.nkSubC_spec m hTr θ dθ hθ' (Nu, De) pr.1 pr.2 hne'
  refine ⟨hD, ?_⟩
  change HasElementaryIntegral (T.evθ m hTr θ (Nu, De).1 / T.evθ m hTr θ (Nu, De).2) ↔ _
  rw [e, e0, hasElementaryIntegral_add_iff_left (T.dersV_elem m hTr θ pr.2),
    hasElementaryIntegral_add_iff_left (T.logsV_elem m hTr θ pr.1), hiff]
  cases o' <;> simp

/-- **Every antiderivative returned by `nkTry` is valid**: a valid `elMWFR` witness for the trace
part `τ`, and `Nu(θ)/De(θ) = τ + (∑ₖ Yₖ θᵏ)′ + ∑ c U′/U + ∑ (Wn/Wd)′`. -/
theorem nkTry_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (dθ Nu De : GPoly (LC (m + 1))) (N : ℕ)
    (pr : List (ℚ × GPoly (LC (m + 1))) × List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))))
    (w : PW m) (hb : nkTry Fc m E η Pp dθ Nu De N pr = some (some w))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (hθ' : θ′ = T.evθ m hTr θ dθ) :
    ∃ τ : LC (m + 1), T.ValidW (m + 1) τ w.wτ ∧
      T.evθ m hTr θ Nu / T.evθ m hTr θ De =
        T.ev (m + 1) τ + (∑ i ∈ Finset.range Pp.length,
          T.ev (m + 1) (w.wt.2.getD i (MOr Fc (ksOf Fc E) (m + 1)).zero) * θ ^ i)′ +
        T.logsV m hTr θ w.logs + T.dersV m hTr θ w.ders := by
  unfold nkTry at hb
  obtain ⟨o', ho', hoe⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨w', rfl, rfl⟩ := Option.map_eq_some_iff.mp hoe
  obtain ⟨hne, -⟩ := nkRun_sound hmon hdeg hsh m E η Pp _ N _ ho' T hn hc hk hTr θ hθ hgen
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  obtain ⟨hne', e0⟩ := T.nkCanc_spec m hTr θ _ hP _ _ hne
  obtain ⟨-, e⟩ := T.nkSubC_spec m hTr θ dθ hθ' (Nu, De) pr.1 pr.2 hne'
  obtain ⟨τ, hv, e'⟩ := nkRun_valid hmon hdeg hsh m E η Pp _ N w'.1 w'.2 ho' T hn hc hk hTr θ hθ
    hgen
  refine ⟨τ, hv, ?_⟩
  change T.evθ m hTr θ (Nu, De).1 / T.evθ m hTr θ (Nu, De).2 = _
  rw [e, e0, e']

/-- **The trace test is correct**: its only answer is "not elementary". -/
theorem nkTrace_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (o : Option (PW m))
    (hb : nkTrace Fc m E Pp Nu De N = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    o = none ∧ T.evθ m hTr θ De ≠ 0 ∧
      ¬ HasElementaryIntegral (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkTrace at hb
  dsimp only at hb
  split_ifs at hb with hchk
  split at hb
  swap
  · cases hb
  rename_i hτ
  obtain ⟨hne, e⟩ := T.nkTr_eq m hTr Pp Nu De _ _ hchk θ hθ
  refine ⟨(Option.some.inj hb).symm, hne, fun hf ↦ ?_⟩
  have hshp : nkShape Fc (ksOf Fc E) m Pp = true := by
    simp only [nkTrChk, Bool.and_eq_true] at hchk
    exact hchk.1.1.1
  rw [e] at hf
  have h1 := T.nk_trace_nec hmon hdeg m hn hc Pp hshp θ hθ hgen _ hTr hf
  rw [tauP_iff hmon hdeg hsh m T hn hc θ (nkθ_integral T m Pp θ hθ) hgen _ N _ hτ] at h1
  simp at h1

/-- **Every answer of `nkPBody` is correct.** -/
theorem nkPBody_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (o : Option (PW m))
    (hb : nkPBody Fc m E η Pp Nu De N = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    T.evθ m hTr θ De ≠ 0 ∧
      (HasElementaryIntegral (T.evθ m hTr θ Nu / T.evθ m hTr θ De) ↔ o.isSome = true) := by
  unfold nkPBody at hb
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  rcases hd : dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with _ | dθ
  · rw [hd] at hb; cases hb
  rw [hd] at hb
  dsimp only at hb
  have hθ' := T.deriv_θ m hTr θ _ hP dθ hd
  rcases hf : (nkProps Fc m E η Pp Nu De).findSome? (nkTry Fc m E η Pp dθ Nu De N) with _ | r
  · rw [hf] at hb
    dsimp only at hb
    obtain ⟨rfl, hne, hnot⟩ := nkTrace_sound hmon hdeg hsh m E Pp Nu De N o hb T hn hc hTr θ hθ hgen
    exact ⟨hne, by simpa using hnot⟩
  · rw [hf] at hb
    obtain rfl := Option.some.inj hb
    obtain ⟨pr, -, hpr⟩ := List.exists_of_findSome?_eq_some hf
    exact nkTry_sound hmon hdeg hsh m E η Pp dθ Nu De N pr _ hpr T hn hc hk hTr θ hθ hgen hθ'

/-- **Every antiderivative returned by `nkPBody` is valid.** -/
theorem nkPBody_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (w : PW m)
    (hb : nkPBody Fc m E η Pp Nu De N = some (some w))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ τ : LC (m + 1), T.ValidW (m + 1) τ w.wτ ∧
      T.evθ m hTr θ Nu / T.evθ m hTr θ De =
        T.ev (m + 1) τ + (∑ i ∈ Finset.range Pp.length,
          T.ev (m + 1) (w.wt.2.getD i (MOr Fc (ksOf Fc E) (m + 1)).zero) * θ ^ i)′ +
        T.logsV m hTr θ w.logs + T.dersV m hTr θ w.ders := by
  unfold nkPBody at hb
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  rcases hd : dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with _ | dθ
  · rw [hd] at hb; cases hb
  rw [hd] at hb
  dsimp only at hb
  have hθ' := T.deriv_θ m hTr θ _ hP dθ hd
  rcases hf : (nkProps Fc m E η Pp Nu De).findSome? (nkTry Fc m E η Pp dθ Nu De N) with _ | r
  · rw [hf] at hb
    dsimp only at hb
    obtain ⟨h0, -, -⟩ := nkTrace_sound hmon hdeg hsh m E Pp Nu De N _ hb T hn hc hTr θ hθ hgen
    cases h0
  · rw [hf] at hb
    obtain rfl := Option.some.inj hb
    obtain ⟨pr, -, hpr⟩ := List.exists_of_findSome?_eq_some hf
    exact nkTry_valid hmon hdeg hsh m E η Pp dθ Nu De N pr w hpr T hn hc hk hTr θ hθ hgen hθ'

/-- What an answer of `nkPCore` consists of. -/
lemma nkPCore_inv (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ) (o : Option (PW m))
    (hb : nkPCore Fc m E ps es ds N = some o) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
    ∃ η, ksOf Fc E m = .prim η ∧ ∃ Pp Nu De,
      allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp ∧
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some Nu ∧
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some De ∧
      nkPBody Fc m E η Pp Nu De N = some o := by
  unfold nkPCore at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true
  swap
  · rw [ite_cond_eq_true _ _ (by rw [Bool.not_eq_true']; simpa using hcs)] at hb; cases hb
  rw [ite_cond_eq_false _ _ (by rw [hcs]; simp)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  refine ⟨hsh, hc, ?_⟩
  split at hb
  · cases hb
  rename_i η hkη
  refine ⟨η, hkη, ?_⟩
  split at hb
  swap
  · cases hb
  rename_i Pp Nu De hPp hNu hDe
  exact ⟨Pp, Nu, De, hPp, hNu, hDe, hb⟩

/-- **Every answer of `nkPCore` is correct.** -/
theorem nkPCore_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (o : Option (PW m)) (hb : nkPCore Fc m E ps es ds N = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      o.isSome = true := by
  classical
  obtain ⟨hsh, hc, η, hkη, Pp, Nu, De, hPp, hNu, hDe, hbody⟩ := nkPCore_inv m E ps es ds N o hb
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  rw [← hNe, ← hDe']
  exact (nkPBody_sound hmon hdeg hsh m E η Pp Nu De N o hbody T hn hc hkη hTr θ hθ' hgen).2

/-- **Every antiderivative returned by `nkPCore` is valid**: the denominator does not vanish, and
`num(θ)/den(θ) = τ + (∑ₖ Yₖ θᵏ)′ + ∑ c U′/U + ∑ (Wn/Wd)′` with a valid witness for `∫ τ`. -/
theorem nkPCore_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (w : PW m) (hb : nkPCore Fc m E ps es ds N = some (some w))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ (hTr : T.Tr (m + 1)) (τ : LC (m + 1)), T.ValidW (m + 1) τ w.wτ ∧
      (∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (m + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (m + 1) (w.wt.2.getD i (MOr Fc (ksOf Fc E) (m + 1)).zero) * θ ^ i)′ +
        T.logsV m hTr θ w.logs + T.dersV m hTr θ w.ders := by
  classical
  obtain ⟨hsh, hc, η, hkη, Pp, Nu, De, hPp, hNu, hDe, hbody⟩ := nkPCore_inv m E ps es ds N _ hb
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  obtain ⟨τ, hv, e⟩ := nkPBody_valid hmon hdeg hsh m E η Pp Nu De N w hbody T hn hc hkη hTr θ hθ'
    hgen
  refine ⟨hTr, τ, hv, ?_⟩
  rw [← hNe, ← hDe', ← hPl]
  exact e

/-- **Every answer of `frontNKLogP` is correct**: for every realization `T` of the compiled tower
and every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ` generating `L` over it, the integrand
`(∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` has an elementary integral iff the answer is `some (some _)`. -/
theorem frontNKLogP_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ) (o : Option NKPW)
    (hb : frontNKLogP Fc ps es ds N = some o)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      o.isSome = true := by
  unfold frontNKLogP at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [nkPCore_sound hmon hdeg m _ ps es ds N o' ho' T hn θ hθ hgen]
  cases o' <;> simp

/-- **Every antiderivative returned by `frontNKLogP` is valid.** -/
theorem frontNKLogP_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (w : PW k') (hb : frontNKLogP Fc ps es ds N = some (some (.mk k' w)))
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ∃ (hTr : T.Tr (k' + 1)) (τ : LC (k' + 1)), T.ValidW (k' + 1) τ w.wτ ∧
      (∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (w.wt.2.getD i (MOr Fc (ksOf Fc (nkE ps (es ++ ds))) (k' + 1)).zero) *
            θ ^ i)′ +
        T.logsV k' hTr θ w.logs + T.dersV k' hTr θ w.ders := by
  unfold frontNKLogP at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  obtain ⟨o', ho', hoe⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨w', rfl, hw⟩ := Option.map_eq_some_iff.mp hoe
  cases hw
  exact nkPCore_valid hmon hdeg _ _ ps es ds N w ho' T hn θ hθ hgen

/-- **Every answer of `frontNKLogP` over the line of the CLI is correct.** -/
theorem frontNKLineP_sound (ps es ds : List EE) (N : ℕ) (o : Option NKPW)
    (hb : frontNKLogP nkLine ps es ds N = some o)
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      o.isSome = true :=
  frontNKLogP_sound (lineC_monic _) (lineC_deg _) ps es ds N o hb T hn θ hθ hgen

/-- **Every antiderivative returned by `frontNKLogP` over the line of the CLI is valid.** -/
theorem frontNKLineP_valid (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (w : PW k') (hb : frontNKLogP nkLine ps es ds N = some (some (.mk k' w)))
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ∃ (hTr : T.Tr (k' + 1)) (τ : LC (k' + 1)), T.ValidW (k' + 1) τ w.wτ ∧
      (∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (w.wt.2.getD i (MOr nkLine (ksOf nkLine (nkE ps (es ++ ds))) (k' + 1)).zero) *
            θ ^ i)′ +
        T.logsV k' hTr θ w.logs + T.dersV k' hTr θ w.ders :=
  frontNKLogP_valid (lineC_monic _) (lineC_deg _) ps es ds N k' w hb T hn θ hθ hgen

section Show

variable (Fc : BPoly ℚ)

/-- A polynomial in `theta` with coefficients of level `m + 1`, as a string. -/
def showθP (K : (m : ℕ) → KindC m) (m : ℕ) (p : GPoly (LC (m + 1))) : String :=
  joinSum ((List.range p.length).filterMap fun k ↦
    let c := p.getD k (MOr Fc K (m + 1)).zero
    if (MOr Fc K (m + 1)).isZero c then none
    else some (if k = 0 then "(" ++ showLC Fc K (m + 1) c ++ ")"
      else "(" ++ showLC Fc K (m + 1) c ++ ") theta^" ++ toString k))

/-- **The answer of `frontNKLogP` as strings**: the tower, the pieces of the trace part, the
exact part `∑ Yₖ θᵏ`, the logarithms and the polar parts. -/
def frontNKLogPShow (ps es ds : List EE) (N : ℕ) : List String :=
  match frontNKLogP Fc ps es ds N with
  | none => ["no answer"]
  | some none => ["not elementary"]
  | some (some (.mk m w)) =>
      let E := nkE ps (es ++ ds)
      "elementary; tower:" :: nodesRender E ++
      "antiderivative of the trace part = sum of the pieces:" ::
        ADW.render Fc (ksOf Fc E) N (m + 1) w.wτ ++
      ["exact part: " ++ joinSum ((List.range ps.length).filterMap fun k ↦
        if (MOr Fc (ksOf Fc E) (m + 1)).isZero
          (w.wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) then none
        else some ("(" ++ showLC Fc (ksOf Fc E) (m + 1)
          (w.wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) ++ ") theta^" ++ toString k))] ++
      (w.logs.map fun cU ↦ "logarithmic part: (" ++ toString cU.1 ++ ")*log(" ++
        showθP Fc (ksOf Fc E) m cU.2 ++ ")") ++
      (w.ders.map fun W ↦ "polar part: (" ++ showθP Fc (ksOf Fc E) m W.1 ++ ")/(" ++
        showθP Fc (ksOf Fc E) m W.2 ++ ")")

end Show

end Curves.MT.Front
