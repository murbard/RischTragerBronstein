import RischTragerBronstein.Mixed.MTKSpecs
import RischTragerBronstein.Mixed.LTTransfer

/-!
# Mixed towers over a computable constant field: lifting and restricting realizations

`Mixed/MTTransfer.lean` for the towers over the line with constants in `Rk` (hand-written by a283:
the base is the line, so `curve_over_constants` and `restrictC` are replaced by direct arguments).

* `evL_congr`: the value of a level-`m` code only depends on `t₀, …, t_{m-1}`;
* `MTower.exists_lift`: a realization pushed into any differential extension `E` of `L`, over the
  constants of `E`. The constants of `E` are an `Rk`-algebra through `Cc → L → E`; that structure
  is part of the conclusion (it is not canonical), with the equation that characterizes it;
* `MTower.exists_sub`: the sub-tower of height `k`, realized inside the field `F k`, which it
  generates.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace MTK

open CPoly Sup

open scoped Curves.LT

universe u v

section Congr

variable {Rk : Type} [Field Rk] [DecidableEq Rk] {L : Type*} [Field L]

/-- **The value of a level-`m` code only depends on the generators below `m`.** -/
lemma evL_congr (M0 : LC Rk 0 → L) (ts ts' : ℕ → L) :
    ∀ (m : ℕ), (∀ i < m, ts i = ts' i) → ∀ q : LC Rk m, evL M0 ts m q = evL M0 ts' m q
  | 0, _, _ => rfl
  | m + 1, h, q => by
    have hm := h m (by omega)
    have ih := evL_congr M0 ts ts' m fun i hi ↦ h i (by omega)
    have hf : ∀ l : List (LC Rk m), l.foldr (fun a acc ↦ evL M0 ts m a + ts m * acc) 0 =
        l.foldr (fun a acc ↦ evL M0 ts' m a + ts' m * acc) 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ihl => rw [List.foldr_cons, List.foldr_cons, ihl, ih a, hm]
    simp only [evL, hf]

lemma kderC_map {L' : Type*} [Differential L] [Field L'] [Differential L']
    (ψ : L →+* L') (hψ : ∀ z, (ψ z)′ = ψ z′) {m : ℕ} (ev : LC Rk m → L) (t : L) :
    ∀ k : KindC Rk m, kderC (fun q ↦ ψ (ev q)) (ψ t) k = ψ (kderC ev t k)
  | .prim η => rfl
  | .exp a => by simp only [kderC, hψ, map_mul]

end Congr

variable {Rk : Type} [Field Rk] [DecidableEq Rk] {ks : (m : ℕ) → KindC Rk m}

section Lift

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L] [Algebra Rk Cc]

/-- **The realization in an extension**, over its constants. The structure of `Rk`-algebra of the
constants of `E` is the one through `Cc → L → E`. -/
theorem MTower.exists_lift (T : MTower Rk ks Cc L) (E : Type v) [Field E] [Differential E]
    [Algebra L E] [DifferentialAlgebra L E] [CharZero E] :
    ∃ (_ : Algebra Rk (constants E)) (T' : MTower Rk ks (constants E) E),
      (∀ q : Rk, algebraMap (constants E) E (algebraMap Rk (constants E) q) =
        algebraMap L E (algebraMap Cc L (algebraMap Rk Cc q))) ∧ T'.n = T.n ∧
      (∀ i, T'.ts i = algebraMap L E (T.ts i)) ∧
      (∀ m q, T'.ev m q = algebraMap L E (T.ev m q)) ∧
      (∀ m, ∀ z ∈ T.F m, algebraMap L E z ∈ T'.F m) := by
  set ψ := algebraMap L E with hψ
  have hψd : ∀ z : L, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
  have hCc : ∀ c : constants E, c′ = 0 := fun _ ↦ rfl
  have hconstE : ∀ c : Cc, (ψ (algebraMap Cc L c))′ = 0 := fun c ↦ by
    rw [hψd, deriv_algebraMap, T.hC, map_zero, map_zero]
  let φ : Cc →+* constants E :=
    { toFun := fun c ↦ ⟨ψ (algebraMap Cc L c), hconstE c⟩
      map_one' := by ext; simp
      map_mul' := fun u w ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun u w ↦ by ext; simp }
  have hφ : ∀ c : Cc, algebraMap (constants E) E (φ c) = ψ (algebraMap Cc L c) := fun _ ↦ rfl
  letI iA : Algebra Rk (constants E) := (φ.comp (algebraMap Rk Cc)).toAlgebra
  have hrh : (algebraMap (constants E) E).comp (algebraMap Rk (constants E)) =
      ψ.comp ((algebraMap Cc L).comp (algebraMap Rk Cc)) := RingHom.ext fun _ ↦ rfl
  have hxE : (ψ T.x)′ = 1 := by rw [hψd, T.hx, map_one]
  have hae : ∀ P : Rk[X], aeval (ψ T.x) (P.map (algebraMap Rk (constants E))) =
      ψ (aeval T.x (P.map (algebraMap Rk Cc))) := by
    intro P
    rw [aeval_def, aeval_def, eval₂_map, eval₂_map, hom_eval₂, hrh]
  have hsem : ∀ a, sem0 Rk (constants E) (ψ T.x) a = ψ (sem0 Rk Cc T.x a) := fun a ↦ by
    simp only [sem0, map_div₀, hae]
  have hev : ∀ m q, evL (sem0 Rk (constants E) (ψ T.x)) (fun i ↦ ψ (T.ts i)) m q =
      ψ (T.ev m q) := fun m q ↦ map_evL ψ _ _ hsem T.ts m q
  let T' : MTower Rk ks (constants E) E :=
    { x := ψ T.x
      htrx := transcendental_of_deriv_ne_zero hCc (by rw [hxE]; exact one_ne_zero)
      hC := hCc
      hx := hxE
      n := T.n
      ts := fun i ↦ ψ (T.ts i)
      hts := fun m hm ↦ by simp only [T.hts m hm, map_zero]
      ht := fun m hm ↦ by
        have e : evL (sem0 Rk (constants E) (ψ T.x)) (fun i ↦ ψ (T.ts i)) m =
            fun q ↦ ψ (T.ev m q) := funext (hev m)
        rw [e, kderC_map ψ hψd, hψd, T.ht m hm]
      hts0 := fun m hm a hk ↦ (map_ne_zero ψ).mpr (T.hts0 m hm a hk)
      hconst := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩ }
  have hmemT : ∀ m, ∀ z ∈ T.F m, ψ z ∈ T'.F m := by
    intro m
    induction m with
    | zero =>
      intro z hz
      let N : IntermediateField Cc L :=
        { carrier := {w | ψ w ∈ T'.F 0}
          mul_mem' := fun {a b} ha hb ↦ by
            change ψ (a * b) ∈ T'.F 0; rw [map_mul]; exact mul_mem ha hb
          one_mem' := by change ψ 1 ∈ T'.F 0; rw [map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            change ψ (a + b) ∈ T'.F 0; rw [map_add]; exact add_mem ha hb
          zero_mem' := by change ψ 0 ∈ T'.F 0; rw [map_zero]; exact zero_mem _
          algebraMap_mem' := fun c ↦ by
            change ψ (algebraMap Cc L c) ∈ T'.F 0
            rw [← hφ]; exact (T'.F 0).algebraMap_mem (φ c)
          inv_mem' := fun a ha ↦ by
            change ψ a⁻¹ ∈ T'.F 0; rw [map_inv₀]; exact inv_mem ha }
      have hle : Cc⟮T.x⟯ ≤ N := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w rfl
        exact T'.x_mem
      exact hle hz
    | succ m ih =>
      intro z hz
      let N : IntermediateField (T.F m) L :=
        { carrier := {w | ψ w ∈ T'.F (m + 1)}
          mul_mem' := fun {a b} ha hb ↦ by
            change ψ (a * b) ∈ T'.F (m + 1); rw [map_mul]; exact mul_mem ha hb
          one_mem' := by change ψ 1 ∈ T'.F (m + 1); rw [map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            change ψ (a + b) ∈ T'.F (m + 1); rw [map_add]; exact add_mem ha hb
          zero_mem' := by change ψ 0 ∈ T'.F (m + 1); rw [map_zero]; exact zero_mem _
          algebraMap_mem' := fun f ↦ T'.le_succ m (ih f f.2)
          inv_mem' := fun a ha ↦ by
            change ψ a⁻¹ ∈ T'.F (m + 1); rw [map_inv₀]; exact inv_mem ha }
      have hle : IntermediateField.adjoin (T.F m) {T.ts m} ≤ N := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w rfl
        exact T'.ts_mem m
      exact hle ((T.mem_F_succ).mp hz)
  exact ⟨iA, T', fun _ ↦ rfl, rfl, fun _ ↦ rfl, hev, hmemT⟩

end Lift

/-! ### The sub-tower of height `k` inside `F k` -/

section Sub

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L] [Algebra Rk Cc]

/-- **The sub-tower of height `k`**, realized inside the field `F k`; it generates `F k`. -/
theorem MTower.exists_sub (T : MTower Rk ks Cc L) (k : ℕ) (hk : k ≤ T.n) :
    ∃ T' : MTower Rk ks Cc (T.F k), T'.n = k ∧
      (∀ m ≤ k, ∀ q, ((T'.ev m q : T.F k) : L) = T.ev m q) ∧
      (∀ z : T.F k, z ∈ T'.F k) ∧ (∀ i < k, ((T'.ts i : T.F k) : L) = T.ts i) := by
  have hx0 : T.x ∈ T.F k := T.F_mono (Nat.zero_le k) T.x_mem
  set x' : T.F k := ⟨T.x, hx0⟩ with hx'def
  have hx' : x'′ = 1 := Subtype.ext (by rw [MTower.coe_deriv]; exact T.hx)
  set j := algebraMap (T.F k) L with hj
  have hjd : ∀ z : T.F k, (j z)′ = j z′ := fun z ↦ rfl
  have hae : ∀ P : Cc[X], j (aeval x' P) = aeval T.x P := fun P ↦ by
    rw [aeval_def, aeval_def, hom_eval₂]
    rfl
  have hsem0 : ∀ a, sem0 Rk Cc T.x a = j (sem0 Rk Cc x' a) := fun a ↦ by
    simp only [sem0, map_div₀, hae]
  set ts' : ℕ → T.F k := fun i ↦ if h : i < k then
    ⟨T.ts i, T.F_mono (by omega : i + 1 ≤ k) (T.ts_mem i)⟩ else 0 with hts'
  have hts'j : ∀ i < k, j (ts' i) = T.ts i := fun i hi ↦ by
    simp only [hts', dif_pos hi]; rfl
  have hev : ∀ m ≤ k, ∀ q, j (evL (sem0 Rk Cc x') ts' m q) = T.ev m q := by
    intro m hm q
    rw [← map_evL j _ _ hsem0 ts' m q]
    exact evL_congr _ _ _ m (fun i hi ↦ hts'j i (by omega)) q
  let T' : MTower Rk ks Cc (T.F k) :=
    { x := x'
      htrx := transcendental_of_deriv_ne_zero T.hC (by rw [hx']; exact one_ne_zero)
      hC := T.hC
      hx := hx'
      n := k
      ts := ts'
      hts := fun m hm ↦ by simp only [hts', dif_neg (show ¬m < k by omega)]
      ht := fun m hm ↦ by
        apply j.injective
        have e : (fun q ↦ j (evL (sem0 Rk Cc x') ts' m q)) = T.ev m :=
          funext (hev m hm.le)
        rw [← hjd, ← kderC_map j hjd, e, hts'j m hm, T.ht m (by omega)]
      hts0 := fun m hm a hk h0 ↦ T.hts0 m (by omega) a hk (by
        rw [← hts'j m hm, h0, map_zero])
      hconst := fun z hz ↦ by
        obtain ⟨c, hc⟩ := T.hconst (z : L) (by rw [← MTower.coe_deriv, hz]; rfl)
        exact ⟨c, Subtype.ext hc⟩ }
  have hgen : ∀ m ≤ k, ∀ z : T.F k, (z : L) ∈ T.F m → z ∈ T'.F m := by
    intro m
    induction m with
    | zero =>
      intro _ z hz
      let N : IntermediateField Cc L :=
        { carrier := {w | ∃ h : w ∈ T.F k, (⟨w, h⟩ : T.F k) ∈ T'.F 0}
          mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨mul_mem ha hb, mul_mem ha' hb'⟩
          one_mem' := ⟨one_mem _, one_mem _⟩
          add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨add_mem ha hb, add_mem ha' hb'⟩
          zero_mem' := ⟨zero_mem _, zero_mem _⟩
          algebraMap_mem' := fun c ↦ ⟨(T.F k).algebraMap_mem c, (T'.F 0).algebraMap_mem c⟩
          inv_mem' := fun a ⟨ha, ha'⟩ ↦ ⟨inv_mem ha, inv_mem ha'⟩ }
      have hle : Cc⟮T.x⟯ ≤ N := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w rfl
        exact ⟨hx0, T'.x_mem⟩
      obtain ⟨h, h'⟩ := hle hz
      exact h'
    | succ m ih =>
      intro hm z hz
      let N : IntermediateField (T.F m) L :=
        { carrier := {w | ∃ h : w ∈ T.F k, (⟨w, h⟩ : T.F k) ∈ T'.F (m + 1)}
          mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨mul_mem ha hb, mul_mem ha' hb'⟩
          one_mem' := ⟨one_mem _, one_mem _⟩
          add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨add_mem ha hb, add_mem ha' hb'⟩
          zero_mem' := ⟨zero_mem _, zero_mem _⟩
          algebraMap_mem' := fun f ↦ ⟨T.F_mono (by omega) f.2,
            T'.le_succ m (ih (by omega) ⟨f, T.F_mono (by omega) f.2⟩ f.2)⟩
          inv_mem' := fun a ⟨ha, ha'⟩ ↦ ⟨inv_mem ha, inv_mem ha'⟩ }
      have hle : IntermediateField.adjoin (T.F m) {T.ts m} ≤ N := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w rfl
        refine ⟨T.F_mono (by omega : m + 1 ≤ k) (T.ts_mem m), ?_⟩
        have : (⟨T.ts m, T.F_mono (by omega : m + 1 ≤ k) (T.ts_mem m)⟩ : T.F k) = T'.ts m := by
          change _ = ts' m
          simp only [hts', dif_pos (show m < k by omega)]
        rw [this]
        exact T'.ts_mem m
      obtain ⟨h, h'⟩ := hle ((T.mem_F_succ).mp hz)
      exact h'
  exact ⟨T', rfl, fun m hm q ↦ hev m hm q, fun z ↦ hgen k le_rfl z z.2, hts'j⟩

end Sub

end MTK
