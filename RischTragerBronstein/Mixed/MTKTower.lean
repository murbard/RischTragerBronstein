import RischTragerBronstein.Mixed.MTFinal
import RischTragerBronstein.Mixed.QRel

/-!
# Mixed towers of logarithms and exponentials over `C(x)`, constants in a computable field

The tower of `Mixed/MTTower.lean` with two changes:

* the codes have their constants in a computable field `Rk` (`ℚ`, a number field `NFC.NF M`, …)
  instead of `ℚ`;
* the base is the **line** `Rk(x)` (codes `GFrac Rk`, operations `Curves.xOpsR Rk`), not a curve.

`LC Rk m`: codes of level `m`; `KindC Rk m`, `wKC`, `MO Rk ks m` (operations); `MTower Rk ks Cc L`: a
realization in `L` over constants `Cc ⊇ Rk` (`[Algebra Rk Cc]`), of height `n`: `x` transcendental
over `Cc` with `x′ = 1`, generators `tₘ` (`m < n`) with `tₘ′ = ηₘ` or `tₘ′ = aₘ′ tₘ`; `F m`,
`derivClosed`, and the models `MP m` (transcendence below `m`) agreeing with the evaluation.

Everything above level `0` is the text of `MTTower.lean`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace MTK

open CPoly Sup Curves

/-! ### Codes and operations -/

/-- Codes of level `m`: rational functions in `x` over `Rk`, then fractions level by level. -/
def LC (Rk : Type) : ℕ → Type
  | 0 => GFrac Rk
  | m + 1 => GFrac (LC Rk m)

/-- The kind of the level-`m` generator. -/
inductive KindC (Rk : Type) (m : ℕ) where
  | prim (η : LC Rk m)
  | exp (a : LC Rk m)

/-- The derivative of `tₘ`, as a polynomial in `tₘ`. -/
def wKC {Rk : Type} {m : ℕ} (O : COps (LC Rk m)) : KindC Rk m → GPoly (LC Rk m)
  | .prim η => [η]
  | .exp a => [O.zero, O.deriv a]

section Ops

variable (Rk : Type) [Field Rk] [DecidableEq Rk] (ks : (m : ℕ) → KindC Rk m)

/-- The operations of level `m`. -/
def MO : (m : ℕ) → COps (LC Rk m)
  | 0 => xOpsR Rk
  | m + 1 => (MO m).monomial (wKC (MO m) (ks m))

lemma MO_succ (m : ℕ) : MO Rk ks (m + 1) = (MO Rk ks m).monomial (wKC (MO Rk ks m) (ks m)) :=
  rfl

end Ops

/-! ### Evaluation -/

section Eval

variable {Rk : Type} {L : Type*} [Field L] [Differential L]

/-- The value of a code of level `m`, given the values of the base codes and the generators. -/
noncomputable def evL (M0 : LC Rk 0 → L) (ts : ℕ → L) : (m : ℕ) → LC Rk m → L
  | 0, q => M0 q
  | m + 1, q => (q.1.foldr (fun a acc ↦ evL M0 ts m a + ts m * acc) 0) /
      (q.2.foldr (fun a acc ↦ evL M0 ts m a + ts m * acc) 0)

/-- The value of a polynomial over level `m` at `tₘ`. -/
noncomputable def evPL (M0 : LC Rk 0 → L) (ts : ℕ → L) (m : ℕ) (p : GPoly (LC Rk m)) : L :=
  p.foldr (fun a acc ↦ evL M0 ts m a + ts m * acc) 0

lemma evL_succ (M0 : LC Rk 0 → L) (ts : ℕ → L) (m : ℕ) (q : LC Rk (m + 1)) :
    evL M0 ts (m + 1) q = evPL M0 ts m q.1 / evPL M0 ts m q.2 := rfl

/-- Evaluation commutes with ring maps. -/
lemma map_evL {L' : Type*} [Field L'] (j : L →+* L') (M0 : LC Rk 0 → L) (M0' : LC Rk 0 → L')
    (h0 : ∀ q, M0' q = j (M0 q)) (ts : ℕ → L) :
    ∀ (m : ℕ) (q : LC Rk m), evL M0' (fun i ↦ j (ts i)) m q = j (evL M0 ts m q)
  | 0, q => h0 q
  | m + 1, q => by
    have hf : ∀ l : List (LC Rk m),
        l.foldr (fun a acc ↦ evL M0' (fun i ↦ j (ts i)) m a + j (ts m) * acc) 0 =
          j (l.foldr (fun a acc ↦ evL M0 ts m a + ts m * acc) 0) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => rw [List.foldr_cons, List.foldr_cons, map_add, map_mul, ih,
          map_evL j M0 M0' h0 ts m a]
    simp only [evL, map_div₀, hf]

/-- The derivative of the level-`m` generator, given the values of the codes. -/
noncomputable def kderC {m : ℕ} (ev : LC Rk m → L) (t : L) : KindC Rk m → L
  | .prim η => ev η
  | .exp a => (ev a)′ * t

end Eval

/-- The value in `L` of a rational function over `Rk` at `x`. -/
noncomputable def sem0 (Rk : Type) [Field Rk] (Cc : Type*) {L : Type*} [Field Cc] [Field L]
    [Algebra Cc L] [Algebra Rk Cc] (x : L) (q : GFrac Rk) : L :=
  aeval x ((CPoly.toPoly q.1).map (algebraMap Rk Cc)) /
    aeval x ((CPoly.toPoly q.2).map (algebraMap Rk Cc))

universe u

/-- **A realization of the mixed tower of height `n`** over the line, in `L`, over the constants
`Cc ⊇ Rk`. -/
structure MTower (Rk : Type) [Field Rk] [DecidableEq Rk] (ks : (m : ℕ) → KindC Rk m)
    (Cc L : Type u) [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L] [Algebra Rk Cc] where
  x : L
  htrx : Transcendental Cc x
  hC : ∀ c : Cc, c′ = 0
  hx : x′ = 1
  n : ℕ
  ts : ℕ → L
  hts : ∀ m, n ≤ m → ts m = 0
  ht : ∀ m < n, (ts m)′ = kderC (evL (sem0 Rk Cc x) ts m) (ts m) (ks m)
  hts0 : ∀ m < n, ∀ a, ks m = .exp a → ts m ≠ 0
  hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)

namespace MTower

variable {Rk : Type} [Field Rk] [DecidableEq Rk] {ks : (m : ℕ) → KindC Rk m}
  {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L] [Algebra Rk Cc]
variable (T : MTower Rk ks Cc L)

/-- The value of a code. -/
noncomputable abbrev ev (m : ℕ) (q : LC Rk m) : L := evL (sem0 Rk Cc T.x) T.ts m q

/-- The value of a polynomial over level `m` at `tₘ`. -/
noncomputable abbrev evP (m : ℕ) (p : GPoly (LC Rk m)) : L :=
  evPL (sem0 Rk Cc T.x) T.ts m p

/-- The levels `F 0 = Cc(x)`, `F (m + 1) = F m (tₘ)`. -/
noncomputable def F : ℕ → IntermediateField Cc L
  | 0 => Cc⟮T.x⟯
  | m + 1 => (IntermediateField.adjoin (F m) {T.ts m}).restrictScalars Cc

lemma mem_F_succ {m : ℕ} {z : L} :
    z ∈ T.F (m + 1) ↔ z ∈ IntermediateField.adjoin (T.F m) {T.ts m} := Iff.rfl

lemma le_succ (m : ℕ) : T.F m ≤ T.F (m + 1) := fun z hz ↦
  (IntermediateField.adjoin (T.F m) {T.ts m}).algebraMap_mem (⟨z, hz⟩ : T.F m)

lemma F_mono {m k : ℕ} (h : m ≤ k) : T.F m ≤ T.F k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (T.le_succ _)

lemma ts_mem (m : ℕ) : T.ts m ∈ T.F (m + 1) :=
  (T.mem_F_succ).mpr (mem_adjoin_simple_self (T.F m) (T.ts m))

lemma const_mem (m : ℕ) (c : Cc) : algebraMap Cc L c ∈ T.F m := (T.F m).algebraMap_mem c

lemma x_mem : T.x ∈ T.F 0 := mem_adjoin_simple_self Cc T.x

lemma aeval_x_mem (P : Cc[X]) : aeval T.x P ∈ T.F 0 := by
  let _ := algebraAdjoinSimple (F := Cc) T.x
  rw [← algebraMap_adjoinSimple T.x P]
  exact (algebraMap Cc[X] Cc⟮T.x⟯ P).2

lemma sem0_mem (q : GFrac Rk) : sem0 Rk Cc T.x q ∈ T.F 0 :=
  div_mem (T.aeval_x_mem _) (T.aeval_x_mem _)

lemma evP_mem (m : ℕ) (hm : ∀ q, T.ev m q ∈ T.F m) (p : GPoly (LC Rk m)) :
    T.evP m p ∈ T.F (m + 1) := by
  induction p with
  | nil => exact zero_mem _
  | cons a p ih =>
    exact add_mem (T.le_succ m (hm a)) (mul_mem (T.ts_mem m) ih)

lemma ev_mem : ∀ (m : ℕ) (q : LC Rk m), T.ev m q ∈ T.F m
  | 0, q => T.sem0_mem q
  | m + 1, q => div_mem (T.evP_mem m (ev_mem m) _) (T.evP_mem m (ev_mem m) _)

/-- The value of a code of level `m`, in `F m`. -/
noncomputable def val (m : ℕ) (q : LC Rk m) : T.F m := ⟨T.ev m q, T.ev_mem m q⟩

/-- The derivation polynomial of `F m [tₘ]`, given the derivation of `F m` (`0` above the
height). -/
noncomputable def wPolyAux (m : ℕ) (hd : DerivClosed (T.F m)) : (T.F m)[X] :=
  letI := differentialOfDerivClosed hd
  if m < T.n then
    match ks m with
    | .prim η => C (T.val m η)
    | .exp a => C (T.val m a)′ * X
  else 0

lemma deriv_ts_aux (m : ℕ) (hd : DerivClosed (T.F m)) :
    (T.ts m)′ = aeval (T.ts m) (T.wPolyAux m hd) := by
  rw [wPolyAux]
  split_ifs with hm
  · have := T.ht m hm
    revert this
    cases ks m with
    | prim η => intro h; rw [h, aeval_C]; rfl
    | exp a => intro h; rw [h, map_mul, aeval_C, aeval_X]; rfl
  · rw [T.hts m (not_lt.mp hm), Derivation.map_zero, map_zero]

lemma derivClosed_zero : DerivClosed (T.F 0) :=
  derivClosed_adjoin_simple T.x (C 1) (by rw [T.hx, aeval_C, map_one])

/-- Every level is closed under the derivation. -/
theorem derivClosed : ∀ m, DerivClosed (T.F m)
  | 0 => T.derivClosed_zero
  | m + 1 => by
    letI := differentialOfDerivClosed (derivClosed m)
    letI := differentialAlgebra_of_derivClosed (derivClosed m)
    exact derivClosed_adjoin_simple (F := T.F m) (T.ts m) (T.wPolyAux m (derivClosed m))
      (T.deriv_ts_aux m _)

noncomputable instance instDifferentialF (m : ℕ) : Differential (T.F m) :=
  differentialOfDerivClosed (T.derivClosed m)

instance instDifferentialAlgebraF (m : ℕ) : DifferentialAlgebra (T.F m) L :=
  differentialAlgebra_of_derivClosed (T.derivClosed m)

lemma coe_deriv {m : ℕ} (z : T.F m) : ((z′ : T.F m) : L) = (z : L)′ := rfl

instance instCharZeroF (m : ℕ) : CharZero (T.F m) :=
  charZero_of_injective_algebraMap (algebraMap Cc (T.F m)).injective

instance instDifferentialAlgebraCcF (m : ℕ) : DifferentialAlgebra Cc (T.F m) :=
  ⟨fun c ↦ Subtype.ext (by
    rw [coe_deriv]
    exact deriv_algebraMap (A := Cc) (B := L) c)⟩

/-- The derivation polynomial of `F m [tₘ]`. -/
noncomputable def wPoly (m : ℕ) : (T.F m)[X] := T.wPolyAux m (T.derivClosed m)

lemma deriv_ts_aeval (m : ℕ) : (T.ts m)′ = aeval (T.ts m) (T.wPoly m) := T.deriv_ts_aux m _

lemma wPoly_prim {m : ℕ} (hm : m < T.n) {η : LC Rk m} (hk : ks m = .prim η) :
    T.wPoly m = C (T.val m η) := by
  rw [wPoly, wPolyAux, if_pos hm]
  split <;> simp_all

lemma wPoly_exp {m : ℕ} (hm : m < T.n) {a : LC Rk m} (hk : ks m = .exp a) :
    T.wPoly m = C (T.val m a)′ * X := by
  rw [wPoly, wPolyAux, if_pos hm]
  split <;> simp_all

/-- A transcendental generator is below the height. -/
lemma lt_of_transcendental {m : ℕ} (htr : Transcendental (T.F m) (T.ts m)) : m < T.n := by
  by_contra h
  apply htr
  rw [T.hts m (not_lt.mp h)]
  exact isAlgebraic_zero

/-- `F m[X] → F (m + 1)`, `X ↦ tₘ`. -/
noncomputable def phi (m : ℕ) : (T.F m)[X] →+* T.F (m + 1) :=
  eval₂RingHom (IntermediateField.inclusion (T.le_succ m)).toRingHom ⟨T.ts m, T.ts_mem m⟩

lemma coe_phi (m : ℕ) (P : (T.F m)[X]) : ((T.phi m P : T.F (m + 1)) : L) = aeval (T.ts m) P := by
  rw [phi, coe_eval₂RingHom, aeval_def]
  change (T.F (m + 1)).val.toRingHom _ = _
  rw [hom_eval₂]
  rfl

lemma phi_injective {m : ℕ} (htr : Transcendental (T.F m) (T.ts m)) :
    Function.Injective (T.phi m) := fun P Q h ↦ by
  have h' := congrArg (fun z : T.F (m + 1) ↦ (z : L)) h
  simp only [coe_phi] at h'
  exact transcendental_iff_injective.mp htr h'

lemma deriv_phi (m : ℕ) (P : (T.F m)[X]) :
    (T.phi m P)′ = T.phi m (implicitDeriv (T.wPoly m) P) := by
  apply Subtype.ext
  rw [coe_deriv, coe_phi, coe_phi]
  exact deriv_aeval_eq_implicitDeriv (T.ts m) (T.wPoly m) (T.deriv_ts_aeval m) P

lemma phi_C (m : ℕ) (z : T.F m) : T.phi m (C z) = IntermediateField.inclusion (T.le_succ m) z :=
  Subtype.ext (by rw [coe_phi, aeval_C]; rfl)

lemma algebraMap_succ (m : ℕ) (c : Cc) :
    algebraMap Cc (T.F (m + 1)) c = T.phi m (C (algebraMap Cc (T.F m) c)) := by
  rw [T.phi_C]; rfl

/-! ### The model of the base `Cc(x)` -/

/-- `x`, in `F 0`. -/
noncomputable def gen0 : T.F 0 := ⟨T.x, T.x_mem⟩

/-- `Cc[X] → F 0`, `X ↦ x`. -/
noncomputable def phi0 : Cc[X] →+* T.F 0 := (aeval T.gen0).toRingHom

lemma coe_phi0 (P : Cc[X]) : ((T.phi0 P : T.F 0) : L) = aeval T.x P := by
  change (T.F 0).val (aeval T.gen0 P) = _
  rw [← aeval_algHom_apply]
  rfl

lemma phi0_injective : Function.Injective T.phi0 := fun P Q h ↦ by
  have h' := congrArg (fun z : T.F 0 ↦ (z : L)) h
  simp only [coe_phi0] at h'
  exact transcendental_iff_injective.mp T.htrx h'

/-- The model of `Rk(x)` in `F 0`, before normalization. -/
noncomputable def model00 : CField (GFrac Rk) (T.F 0) ((COps.ofDecidableField Rk).monomial [1]) :=
  (CField.ofHom (algebraMap Rk Cc) T.hC).monomialVia [1] T.phi0
    (fun p hp ↦ T.phi0_injective (hp.trans (map_zero _).symm))
    (fun P ↦ Subtype.ext (by
      rw [coe_deriv, coe_phi0, coe_phi0]
      refine deriv_aeval_eq_implicitDeriv T.x _ ?_ P
      rw [toPoly_ofHom_list, T.hx]
      simp [CPoly.toPoly]))

lemma sem_model00 (q : GFrac Rk) :
    T.model00.sem q = T.phi0 ((CPoly.toPoly q.1).map (algebraMap Rk Cc)) /
      T.phi0 ((CPoly.toPoly q.2).map (algebraMap Rk Cc)) := by
  rw [model00, CField.sem_monomialVia, toPoly_ofHom_list, toPoly_ofHom_list]

lemma sem_model00_redFrac (q : GFrac Rk) :
    T.model00.sem (GPoly.redFrac (COps.ofDecidableField Rk) q) = T.model00.sem q := by
  set M0 := CField.ofHom (algebraMap Rk Cc) T.hC
  rw [sem_model00, sem_model00]
  by_cases ha : GPoly.toPoly M0 q.2 = 0
  · have hz : GPoly.isZero (COps.ofDecidableField Rk) q.2 = true := (GPoly.isZero_iff M0 _).mpr ha
    simp [GPoly.redFrac, hz]
  · obtain ⟨h1, h2⟩ := GPoly.redFrac_spec M0 q ha
    rw [toPoly_ofHom_list, toPoly_ofHom_list, toPoly_ofHom_list, toPoly_ofHom_list] at h1
    rw [toPoly_ofHom_list] at h2 ha
    have hne : ∀ Q : Cc[X], Q ≠ 0 → T.phi0 Q ≠ 0 := fun Q hQ h0 ↦
      hQ (T.phi0_injective (h0.trans (map_zero _).symm))
    have h1' := congrArg T.phi0 h1
    rw [map_mul, map_mul] at h1'
    rw [div_eq_div_iff (hne _ h2) (hne _ ha)]
    linear_combination h1'

/-- The model of the base codes in `F 0`. -/
noncomputable def model0 : CField (LC Rk 0) (T.F 0) (MO Rk ks 0) :=
  T.model00.normalizeBy _ T.sem_model00_redFrac

lemma coe_sem_model00 (q : GFrac Rk) : ((T.model00.sem q : T.F 0) : L) = sem0 Rk Cc T.x q := by
  rw [sem_model00, IntermediateField.coe_div, coe_phi0, coe_phi0]
  rfl

lemma sem_model0 (q : LC Rk 0) : ((T.model0.sem q : T.F 0) : L) = T.ev 0 q :=
  T.coe_sem_model00 q

/-! ### The models -/

/-- Transcendence of the generators below level `m`. -/
abbrev Tr (m : ℕ) : Prop := ∀ i < m, Transcendental (T.F i) (T.ts i)

lemma Tr.of_succ {m : ℕ} (h : T.Tr (m + 1)) : T.Tr m := fun i hi ↦ h i (by omega)

lemma aeval_toPoly {m : ℕ} (M : CField (LC Rk m) (T.F m) (MO Rk ks m))
    (hM : ∀ q, ((M.sem q : T.F m) : L) = T.ev m q) (p : GPoly (LC Rk m)) :
    aeval (T.ts m) (GPoly.toPoly M p) = T.evP m p := by
  induction p with
  | nil => simp [evP, evPL]
  | cons a p ih =>
    rw [GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X, ih]
    simp only [evP, evPL, List.foldr_cons]
    congr 1
    exact hM a

lemma toPoly_wKC_aux {m : ℕ} (hm : m < T.n) (M : CField (LC Rk m) (T.F m) (MO Rk ks m))
    (hM : ∀ q, ((M.sem q : T.F m) : L) = T.ev m q) :
    GPoly.toPoly M (wKC (MO Rk ks m) (ks m)) = T.wPoly m := by
  have hv : ∀ q, M.sem q = T.val m q := fun q ↦ Subtype.ext (hM q)
  rw [wPoly, wPolyAux, if_pos hm]
  cases ks m with
  | prim η =>
    simp only [wKC, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, hv]
  | exp a =>
    simp only [wKC, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, M.sem_zero,
      M.sem_deriv, C_0, zero_add, hv]
    rw [mul_comm]

/-- The models, agreeing with the evaluation. -/
noncomputable def MPs : (m : ℕ) → T.Tr m →
    {M : CField (LC Rk m) (T.F m) (MO Rk ks m) // ∀ q, ((M.sem q : T.F m) : L) = T.ev m q}
  | 0, _ => ⟨T.model0, T.sem_model0⟩
  | m + 1, h =>
    let M := (MPs m h.of_succ).1
    have hM := (MPs m h.of_succ).2
    have hw : GPoly.toPoly M (wKC (MO Rk ks m) (ks m)) = T.wPoly m :=
      T.toPoly_wKC_aux (T.lt_of_transcendental (h m (by omega))) M hM
    ⟨M.monomialVia (wKC (MO Rk ks m) (ks m)) (T.phi m)
      (fun p hp ↦ T.phi_injective (h m (by omega)) (hp.trans (map_zero _).symm))
      (fun P ↦ by rw [hw]; exact T.deriv_phi m P), fun q ↦ by
        change ((T.phi m (GPoly.toPoly M q.1) / T.phi m (GPoly.toPoly M q.2) :
          T.F (m + 1)) : L) = _
        rw [IntermediateField.coe_div, coe_phi, coe_phi, T.aeval_toPoly M hM, T.aeval_toPoly M hM]
        rfl⟩

/-- **The model of `F m`.** -/
noncomputable def MP (m : ℕ) (h : T.Tr m) : CField (LC Rk m) (T.F m) (MO Rk ks m) :=
  (T.MPs m h).1

lemma sem_MP (m : ℕ) (h : T.Tr m) (q : LC Rk m) :
    (((T.MP m h).sem q : T.F m) : L) = T.ev m q := (T.MPs m h).2 q

lemma sem_MP_F (m : ℕ) (h : T.Tr m) (q : LC Rk m) : (T.MP m h).sem q = T.val m q :=
  Subtype.ext (T.sem_MP m h q)

lemma sem_MP_succ (m : ℕ) (h : T.Tr (m + 1)) (q : LC Rk (m + 1)) :
    (T.MP (m + 1) h).sem q =
      T.phi m (GPoly.toPoly (T.MP m h.of_succ) q.1) /
        T.phi m (GPoly.toPoly (T.MP m h.of_succ) q.2) := rfl

lemma sem_MP_zero (h : T.Tr 0) (q : LC Rk 0) :
    (((T.MP 0 h).sem q : T.F 0) : L) = sem0 Rk Cc T.x q := T.sem_MP 0 h q

lemma toPoly_wKC (m : ℕ) (h : T.Tr m) (hm : m < T.n) :
    GPoly.toPoly (T.MP m h) (wKC (MO Rk ks m) (ks m)) = T.wPoly m :=
  T.toPoly_wKC_aux hm (T.MP m h) (T.sem_MP m h)

end MTower

end MTK
