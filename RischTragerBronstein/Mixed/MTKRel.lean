import RischTragerBronstein.Mixed.MTKTower
import RischTragerBronstein.Mixed.MTKCols

/-!
# Mixed towers over `C(x)`, constants in a computable field `R`: constant linear relations

* `MCols Rk ks m vs`: columns over `R` of the constant system `∑ cⱼ vⱼ = 0` among values of
  level-`m` codes (`MCols_spec`);
* `mrel Rk ks m vs = nullBasis (MCols …)`: an `R`-basis of the relations, complete for constant
  coefficients in every realization (`mrel_sound`, `mrel_complete`) — the null space that the
  constant systems of the Risch equation and of limited integration need;
* `mrelQ Rk ks m vs = qrel (MCols …)`: a `ℚ`-basis of the relations **with rational coefficients**
  (`mrelQ_sound`, `mrelQ_complete`, `mrelQ_coeff0`) — the one that the certificate of an
  exponential level and the recognition of rational values need. For `R = ℚ` both are the same
  list (`mrelQ_rat`).

Generated from `Mixed/MTRel.lean` by `port/gen_rel.py` (level `m + 1` is the same text); the base
(`R(x)` instead of a curve) and the rational relations are new.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace MTK

open CPoly Sup Curves
open Tower.NestP

/-! ### Columns at every level -/

/-- Zero-denominator cleaning at level `0`. -/
def clean0 {Rk : Type} [Field Rk] [DecidableEq Rk] (v : GFrac Rk) : GFrac Rk :=
  if CPoly.isZero v.2 then (([] : CPoly Rk), ([1] : CPoly Rk)) else v

/-- **Columns of the constant system** `∑ cⱼ vⱼ = 0` over `R`, at level `m`. -/
def MCols (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] (ks : (m : ℕ) → KindC Rk m) : (m : ℕ) → List (LC Rk m) → List (CPoly Rk)
  | 0, vs => cross CPoly.mul [1] ((vs : List (GFrac Rk)).map clean0)
  | m + 1, vs =>
    let O := MO Rk ks m
    let N := cross (GPoly.mul O) [O.one] ((vs : List (GFrac (LC Rk m))).map fun v ↦
      if GPoly.isZero O v.2 then (([] : GPoly (LC Rk m)), [O.one]) else v)
    let K := (N.map List.length).foldr max 0
    let blocks := (List.range K).map fun k ↦ MCols Rk ks m (N.map fun p ↦ p.getD k O.zero)
    glueU vs.length (maxLen blocks) blocks

/-- **A basis of the constant relations** `∑ cⱼ vⱼ = 0` among level-`m` values. -/
def mrel (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] (ks : (m : ℕ) → KindC Rk m) (m : ℕ) (vs : List (LC Rk m)) : List (CPoly Rk) :=
  nullBasis (MCols Rk ks m vs)

lemma length_MCols (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] (ks : (m : ℕ) → KindC Rk m) :
    ∀ (m : ℕ) (vs : List (LC Rk m)), (MCols Rk ks m vs).length = vs.length
  | 0, vs => by
    simp only [MCols]
    rw [length_cross]
    exact List.length_map _
  | m + 1, vs => by
    simp only [MCols]
    rw [length_glueU]
    intro B hB
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hB
    rw [length_MCols Rk ks m, List.length_map, length_cross]
    exact List.length_map _

universe u

variable {Rk : Type} [Field Rk] [DecidableEq Rk] [CharZero Rk] {ks : (m : ℕ) → KindC Rk m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L] [Algebra Rk Cc]

namespace MTower

variable (T : MTower Rk ks Cc L)

/-- `(F m)[X] → F (m + 1)` on codes. -/
noncomputable def sigP (m : ℕ) (M : CField (LC Rk m) (T.F m) (MO Rk ks m)) (p : GPoly (LC Rk m)) :
    T.F (m + 1) := T.phi m (GPoly.toPoly M p)

/-- Zero-denominator cleaning at level `m + 1`. -/
def cleanS (m : ℕ) (v : GFrac (LC Rk m)) : GFrac (LC Rk m) :=
  if GPoly.isZero (MO Rk ks m) v.2 then (([] : GPoly (LC Rk m)), [(MO Rk ks m).one]) else v

lemma sigP_mul (m : ℕ) (M : CField (LC Rk m) (T.F m) (MO Rk ks m)) (a b) :
    T.sigP m M (GPoly.mul (MO Rk ks m) a b) = T.sigP m M a * T.sigP m M b := by
  simp only [sigP, GPoly.toPoly_mul, map_mul]

lemma sigP_one (m : ℕ) (M : CField (LC Rk m) (T.F m) (MO Rk ks m)) :
    T.sigP m M [(MO Rk ks m).one] = 1 := by
  simp only [sigP, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, M.sem_one, C_1,
    map_one]

lemma sum_sigP (m : ℕ) (M : CField (LC Rk m) (T.F m) (MO Rk ks m)) :
    ∀ (c : List Cc) (N : List (GPoly (LC Rk m))),
      (List.zipWith (fun c y ↦ c * T.sigP m M y) (c.map (algebraMap Cc (T.F (m + 1)))) N).sum =
        T.phi m (List.zipWith (fun c y ↦ C (algebraMap Cc (T.F m) c) * GPoly.toPoly M y) c N).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: cs, y :: N => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, map_add, map_mul,
      T.algebraMap_succ, sigP]
    rw [← sum_sigP m M cs N]
    rfl

lemma coeff_sum_toPoly (m : ℕ) (M : CField (LC Rk m) (T.F m) (MO Rk ks m)) (k : ℕ) :
    ∀ (c : List Cc) (N : List (GPoly (LC Rk m))),
      (List.zipWith (fun c y ↦ C (algebraMap Cc (T.F m) c) * GPoly.toPoly M y) c N).sum.coeff k =
        (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * M.sem v) c
          (N.map fun p ↦ p.getD k (MO Rk ks m).zero)).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: cs, y :: N => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, coeff_add, coeff_C_mul,
      coeff_toPoly_getD']
    rw [coeff_sum_toPoly m M k cs N]

lemma sum_zero_codes (m : ℕ) (M : CField (LC Rk m) (T.F m) (MO Rk ks m)) :
    ∀ (c : List Cc) (vs : List (LC Rk m)), (∀ v ∈ vs, v = (MO Rk ks m).zero) →
      (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * M.sem v) c vs).sum = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | c :: cs, v :: vs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, h v List.mem_cons_self, M.sem_zero,
      mul_zero, zero_add]
    exact sum_zero_codes m M cs vs fun w hw ↦ h w (List.mem_cons_of_mem _ hw)

lemma zipWith_map_left' {γ K : Type*} [Field K] (a : Cc → K) (f : γ → K) :
    ∀ (c : List Cc) (vs : List γ), (List.zipWith (fun c v ↦ a c * f v) c vs).sum =
      (List.zipWith (fun c v ↦ c * f v) (c.map a) vs).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: cs, v :: vs => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      zipWith_map_left' a f cs vs]

lemma zipWith_comp_map' {γ δ K : Type*} [Field K] (f : γ → K) (g : δ → K) (cl : γ → δ)
    (hfg : ∀ v, f v = g (cl v)) : ∀ (c : List K) (vs : List γ),
    (List.zipWith (fun c v ↦ c * f v) c vs).sum = (List.zipWith (fun c p ↦ c * g p) c (vs.map cl)).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: cs, v :: vs => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, hfg v,
      zipWith_comp_map' f g cl hfg cs vs]

lemma semS_clean (m : ℕ) (h : T.Tr (m + 1)) (v : GFrac (LC Rk m)) :
    (T.MP (m + 1) h).sem v = T.sigP m (T.MP m h.of_succ) (cleanS (Rk := Rk) (ks := ks) m v).1 /
      T.sigP m (T.MP m h.of_succ) (cleanS (Rk := Rk) (ks := ks) m v).2 := by
  refine (T.sem_MP_succ m h v).trans ?_
  unfold cleanS
  split_ifs with hz
  · rw [(GPoly.isZero_iff (T.MP m h.of_succ) _).mp hz]
    simp [sigP]
  · rfl

/-! ### The base `Cc(x)` -/

/-- A polynomial over `R` in `F 0`. -/
noncomputable def psiP (p : CPoly Rk) : T.F 0 :=
  T.phi0 ((CPoly.toPoly p).map (algebraMap Rk Cc))

lemma psiP_mul (a b : CPoly Rk) : T.psiP (CPoly.mul a b) = T.psiP a * T.psiP b := by
  simp only [psiP, toPoly_mul, Polynomial.map_mul, map_mul]

lemma psiP_one : T.psiP ([1] : CPoly Rk) = 1 := by
  simp [psiP, CPoly.toPoly]

lemma algebraMap_F0 (c : Cc) : algebraMap Cc (T.F 0) c = T.phi0 (C c) := by
  change _ = aeval T.gen0 (C c)
  rw [aeval_C]

lemma sum_psiP : ∀ (c : List Cc) (N : List (CPoly Rk)),
    (List.zipWith (fun c y ↦ c * T.psiP y) (c.map (algebraMap Cc (T.F 0))) N).sum =
      T.phi0 (lcombS (algebraMap Rk Cc) c N)
  | [], _ => by simp [lcombS]
  | _ :: _, [] => by simp [lcombS]
  | c :: cs, y :: N => by
    have ih := sum_psiP cs N
    simp only [lcombS, psiP] at ih
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, lcombS, map_add, map_mul,
      T.algebraMap_F0, psiP]
    rw [ih]

lemma sem_MP_zero_eq (h : T.Tr 0) (v : GFrac Rk) :
    (T.MP 0 h).sem v = T.psiP v.1 / T.psiP v.2 := T.sem_model00 v

lemma sem0_clean (h : T.Tr 0) (v : GFrac Rk) :
    (T.MP 0 h).sem v = T.psiP (clean0 v).1 / T.psiP (clean0 v).2 := by
  rw [T.sem_MP_zero_eq h]
  unfold clean0
  split_ifs with hz
  · have h0 : CPoly.toPoly v.2 = 0 := (isZero_iff _).mp hz
    simp [psiP, h0]
  · rfl

/-- **The constant system at level `m`**: for constants `c`, `∑ cⱼ vⱼ = 0` in `F m` iff the
`ℚ`-columns `MCols m vs` combine to `0`. -/
theorem MCols_spec : ∀ (m : ℕ) (h : T.Tr m) (vs : List (LC Rk m)) (c : List Cc),
    c.length = vs.length →
    ((List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * (T.MP m h).sem v) c vs).sum = 0 ↔
      lcombS (algebraMap Rk Cc) c (MCols Rk ks m vs) = 0)
  | 0, h, vs, c, hl => by
    have hinj : Function.Injective (T.phi0.comp (mapRingHom (algebraMap Rk Cc))) :=
      T.phi0_injective.comp (Polynomial.map_injective _ (algebraMap Rk Cc).injective)
    have hden : ∀ v ∈ ((vs : List (GFrac Rk)).map clean0), T.psiP v.2 ≠ 0 := by
      intro v hv
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      unfold clean0
      split_ifs with hz
      · rw [T.psiP_one]; exact one_ne_zero
      · exact (map_ne_zero_iff _ hinj).mpr fun h0 ↦ hz ((isZero_iff _).mpr h0)
    have hP := σ_prodD_ne_zero CPoly.mul [1] T.psiP T.psiP_mul T.psiP_one _ hden
    have key := sum_cross CPoly.mul [1] T.psiP T.psiP_mul T.psiP_one ((vs : List (GFrac Rk)).map clean0)
      (c.map (algebraMap Cc (T.F 0))) hden
    have e1 : (List.zipWith (fun c v ↦ algebraMap Cc (T.F 0) c * (T.MP 0 h).sem v) c vs).sum =
        (List.zipWith (fun c p ↦ c * (T.psiP p.1 / T.psiP p.2)) (c.map (algebraMap Cc (T.F 0)))
          ((vs : List (GFrac Rk)).map clean0)).sum :=
      (zipWith_map_left' (algebraMap Cc (T.F 0)) ((T.MP 0 h).sem) c vs).trans
        (zipWith_comp_map' (γ := GFrac Rk) (δ := GFrac Rk) _ _ clean0 (T.sem0_clean h) _ _)
    have e2 := T.sum_psiP c (cross CPoly.mul [1] ((vs : List (GFrac Rk)).map clean0))
    rw [e1]
    constructor
    · intro h0
      rw [h0, zero_mul, e2] at key
      exact (map_eq_zero_iff _ T.phi0_injective).mp key
    · intro h0
      have h0' : lcombS (algebraMap Rk Cc) c
          (cross CPoly.mul [1] ((vs : List (GFrac Rk)).map clean0)) = 0 := h0
      rw [e2, h0', map_zero] at key
      exact (mul_eq_zero.mp key.symm).resolve_right hP
  | m + 1, h, vs, c, hl => by
    set hm : T.Tr m := h.of_succ with hhm
    set M := T.MP m hm with hM
    have hinj := T.phi_injective (h m (by omega))
    have hden : ∀ v ∈ ((vs : List (GFrac (LC Rk m))).map (cleanS (Rk := Rk) (ks := ks) m)),
        T.sigP m M v.2 ≠ 0 := by
      intro v hv
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      unfold cleanS
      split_ifs with hz
      · rw [T.sigP_one]; exact one_ne_zero
      · exact (map_ne_zero_iff _ hinj).mpr fun h0 ↦ hz ((GPoly.isZero_iff M _).mpr h0)
    have hP := σ_prodD_ne_zero (GPoly.mul (MO Rk ks m)) [(MO Rk ks m).one] (T.sigP m M)
      (T.sigP_mul m M) (T.sigP_one m M) _ hden
    set N := cross (GPoly.mul (MO Rk ks m)) [(MO Rk ks m).one]
      ((vs : List (GFrac (LC Rk m))).map (cleanS (Rk := Rk) (ks := ks) m)) with hN
    have key := sum_cross (GPoly.mul (MO Rk ks m)) [(MO Rk ks m).one] (T.sigP m M)
      (T.sigP_mul m M) (T.sigP_one m M) ((vs : List (GFrac (LC Rk m))).map
        (cleanS (Rk := Rk) (ks := ks) m)) (c.map (algebraMap Cc (T.F (m + 1)))) hden
    have e1 : (List.zipWith (fun c v ↦ algebraMap Cc (T.F (m + 1)) c * (T.MP (m + 1) h).sem v)
        c vs).sum = (List.zipWith (fun c p ↦ c * (T.sigP m M p.1 / T.sigP m M p.2))
          (c.map (algebraMap Cc (T.F (m + 1))))
          ((vs : List (GFrac (LC Rk m))).map (cleanS (Rk := Rk) (ks := ks) m))).sum :=
      (zipWith_map_left' (algebraMap Cc (T.F (m + 1))) ((T.MP (m + 1) h).sem) c vs).trans
        (zipWith_comp_map' _ _ (cleanS (Rk := Rk) (ks := ks) m) (T.semS_clean m h) _ _)
    set Q := (List.zipWith (fun c y ↦ C (algebraMap Cc (T.F m) c) * GPoly.toPoly M y) c N).sum
      with hQ
    have e2 : (List.zipWith (fun c y ↦ c * T.sigP m M y) (c.map (algebraMap Cc (T.F (m + 1))))
        N).sum = T.phi m Q := T.sum_sigP m M c N
    have hstep : (List.zipWith (fun c v ↦ algebraMap Cc (T.F (m + 1)) c *
        (T.MP (m + 1) h).sem v) c vs).sum = 0 ↔ Q = 0 := by
      rw [e1]
      constructor
      · intro h0
        rw [h0, zero_mul, e2] at key
        exact (map_eq_zero_iff _ hinj).mp key
      · intro h0
        rw [e2, h0, map_zero] at key
        exact (mul_eq_zero.mp key.symm).resolve_right hP
    rw [hstep]
    have hNl : N.length = vs.length := by rw [hN, length_cross]; exact List.length_map _
    set K := (N.map List.length).foldr max 0 with hK
    have hlenK : ∀ p ∈ N, p.length ≤ K := fun p hp ↦ Tower.NestP.le_foldr_max _ _ (List.mem_map_of_mem hp)
    set blocks := (List.range K).map fun k ↦
      MCols Rk ks m (N.map fun p ↦ p.getD k (MO Rk ks m).zero) with hblocks
    have hcols : MCols Rk ks (m + 1) vs = glueU vs.length (maxLen blocks) blocks := rfl
    rw [hcols, lcombS_glueU _ _ _ c blocks (fun B hB ↦ ⟨by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hB
      rw [length_MCols, List.length_map, hNl], fun a ha ↦ le_maxLen blocks B hB a ha⟩)]
    rw [Polynomial.ext_iff]
    simp only [coeff_zero]
    constructor
    · intro h0 B hB
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hB
      have := h0 k
      rw [T.coeff_sum_toPoly m M k c N] at this
      exact (MCols_spec m hm _ c (by rw [List.length_map, hNl]; exact hl)).mp this
    · intro h0 k
      rw [T.coeff_sum_toPoly m M k c N]
      by_cases hk : k < K
      · exact (MCols_spec m hm _ c (by rw [List.length_map, hNl]; exact hl)).mpr
          (h0 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
      · refine T.sum_zero_codes m M c _ fun v hv ↦ ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        exact List.getD_eq_default _ _ (by have := hlenK p hp; omega)

/-- **Soundness of the relations**: every basis vector `w` gives `∑ⱼ w[j] vⱼ = 0`. -/
theorem mrel_sound (m : ℕ) (h : T.Tr m) (vs : List (LC Rk m)) (w : CPoly Rk)
    (hw : w ∈ mrel Rk ks m vs) :
    (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * (T.MP m h).sem v)
      ((List.range vs.length).map fun j ↦ algebraMap Rk Cc (w.getD j 0)) vs).sum = 0 := by
  rw [T.MCols_spec m h vs _ (by simp)]
  have h0 := nullBasis_sound (MCols Rk ks m vs) w hw
  rw [← length_MCols Rk ks m vs, lcombS_getD, lcombS_map_ns, h0, Polynomial.map_zero]

/-- **Completeness of the relations**: every relation with constant coefficients is a constant
combination of the basis vectors, componentwise. -/
theorem mrel_complete (m : ℕ) (h : T.Tr m) (vs : List (LC Rk m)) (c : List Cc)
    (hl : c.length = vs.length)
    (h0 : (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * (T.MP m h).sem v) c vs).sum = 0) :
    ∃ β : List Cc, ∀ j, c.getD j 0 = ∑ k ∈ Finset.range (mrel Rk ks m vs).length,
      β.getD k 0 * algebraMap Rk Cc (((mrel Rk ks m vs).getD k []).getD j 0) :=
  let ⟨β, _, hβ⟩ := nullBasis_coeffs (algebraMap Rk Cc) (MCols Rk ks m vs) c
    (by rw [length_MCols]; exact hl) ((T.MCols_spec m h vs c hl).mp h0)
  ⟨β, hβ⟩

end MTower

/-! ### Relations with rational coefficients -/

/-- `lcombS` of the coordinates of `w`, through any map `g` with `g 0 = 0`. -/
lemma lcombS_getD_map {R' S A : Type*} [Field R'] [DecidableEq R'] [Field S] [Zero A]
    (ι : R' →+* S) (g : A → S) (hg : g 0 = 0) : ∀ (cols : List (CPoly R')) (w : List A),
    lcombS ι ((List.range cols.length).map fun j ↦ g (w.getD j 0)) cols = lcombS ι (w.map g) cols
  | [], w => by simp [lcombS]
  | a :: as, w => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    cases w with
    | nil =>
      rw [lcombS_of_zero ι _ _ (by simp [hg])]
      simp [lcombS]
    | cons x w =>
      have ih := lcombS_getD_map ι g hg as w
      have e : ((fun j ↦ g ((x :: w).getD j 0)) ∘ Nat.succ) = fun j ↦ g (w.getD j 0) := by
        funext j; simp
      rw [e]
      simp only [List.getD_cons_zero, List.map_cons, lcombS, List.zipWith_cons_cons,
        List.sum_cons] at ih ⊢
      rw [ih]

/-- **A `ℚ`-basis of the relations with rational coefficients** `∑ qⱼ vⱼ = 0` among level-`m`
values. -/
def mrelQ (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] [HasQRel Rk]
    (ks : (m : ℕ) → KindC Rk m) (m : ℕ) (vs : List (LC Rk m)) : List (CPoly ℚ) :=
  qrel (MCols Rk ks m vs)

/-- Over `ℚ` the two bases are the same list. -/
lemma mrelQ_rat (ks : (m : ℕ) → KindC ℚ m) (m : ℕ) (vs : List (LC ℚ m)) :
    mrelQ ℚ ks m vs = mrel ℚ ks m vs := rfl

namespace MTower

variable [HasQRel Rk] (T : MTower Rk ks Cc L)

/-- **Soundness of the rational relations**: every basis vector `w` gives `∑ⱼ w[j] vⱼ = 0`. -/
theorem mrelQ_sound (m : ℕ) (h : T.Tr m) (vs : List (LC Rk m)) (w : CPoly ℚ)
    (hw : w ∈ mrelQ Rk ks m vs) :
    (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * (T.MP m h).sem v)
      ((List.range vs.length).map fun j ↦ algebraMap ℚ Cc (w.getD j 0)) vs).sum = 0 := by
  rw [T.MCols_spec m h vs _ (by simp), ← length_MCols Rk ks m vs,
    lcombS_getD_map (algebraMap Rk Cc) (algebraMap ℚ Cc) (map_zero _)]
  exact qrel_sound_ext (algebraMap Rk Cc) _ w hw

/-- **Completeness of the rational relations**: every relation with rational coefficients, in
any realization, is a rational combination of the basis vectors, componentwise. -/
theorem mrelQ_complete (m : ℕ) (h : T.Tr m) (vs : List (LC Rk m)) (q : List ℚ)
    (hl : q.length = vs.length)
    (h0 : (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * (T.MP m h).sem v)
      (q.map (algebraMap ℚ Cc)) vs).sum = 0) :
    ∃ β : List ℚ, ∀ j, q.getD j 0 = ∑ k ∈ Finset.range (mrelQ Rk ks m vs).length,
      β.getD k 0 * ((mrelQ Rk ks m vs).getD k []).getD j 0 :=
  qrel_complete_ext (algebraMap Rk Cc) (MCols Rk ks m vs) q (by rw [length_MCols]; exact hl)
    ((T.MCols_spec m h vs _ (by simpa using hl)).mp h0)

/-- **The shape of the exponential certificate**: if every basis vector of the rational relations
has first coordinate `0`, so has every relation with rational coefficients. -/
theorem mrelQ_coeff0 (m : ℕ) (h : T.Tr m) (vs : List (LC Rk m))
    (hcert : ∀ u ∈ mrelQ Rk ks m vs, u.getD 0 0 = 0) (q : List ℚ) (hl : q.length = vs.length)
    (h0 : (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * (T.MP m h).sem v)
      (q.map (algebraMap ℚ Cc)) vs).sum = 0) : q.getD 0 0 = 0 :=
  qrel_coeff_eq_zero (algebraMap Rk Cc) (MCols Rk ks m vs) 0 hcert q
    (by rw [length_MCols]; exact hl) ((T.MCols_spec m h vs _ (by simpa using hl)).mp h0)

end MTower

end MTK
