import RischTragerBronstein.Mixed.Tan4PtRoute

/-!
# Two arguments in a denominator: the integrand written as one fraction (a119)

`(D′ + x D)/D`, `(N + D²)/D²`: the numerator is split over the denominator and the factors equal
to the denominator are cancelled (`splitT`); the value is preserved when the cancelled
denominators are not zero (`splitT_val`), which is checked on their codes over the four levels
(`t4_ne0`); the split tree is decided by `t4SumP` (`D′/D` by its logarithm, `x` by the deciders
of sums of exponentials).

* `t4_eqv`: a zero test of the codes of `tf − tf′` over `R(x)(v)(τ₁)(τ₂)` proves `tf = tf′`;
  `t4_ne0`: a non-zero code proves a non-zero value;
* `splitT` (`cancelD`, `splitFrac`); `t4PairS`, `t4PairS_spec` (the split tree padded with
  `0 · n` for the four nodes, `t4SumP_ok`); `t4DecideS`, `t4DecideS_ok`;
* `t4SumS = t4DecideS`, then `t4SumP`; `t4SumS_ok`; `tDecideT4R = runTrigN t4SumS`,
  `tDecideT4R_spec`, `tDecideT4R_tok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace T4

open GenAnti GPoly

section Eqv

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {L : Type} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

set_option maxHeartbeats 3200000 in
-- the model of the four levels, then the zero test
/-- **A checked equality**: a zero test of the codes of `tf − tf′` over the model of
`R(x)(v)(τ₁)(τ₂)` proves that the two trees have the same value. -/
theorem t4_eqv (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) (iR : R) (x κ : L) (hx : x′ = 1)
    (hι : ι iR = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : L) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : L) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ L) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ L) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₂)
    (tf tf' : ME)
    (hz : (O4 iR pq tb₁ tb₂).isZero ((O4 iR pq tb₁ tb₂).add (tf.comp (O4 iR pq tb₁ tb₂)
      (at4 iR pq tb₁)) ((O4 iR pq tb₁ tb₂).neg (tf'.comp (O4 iR pq tb₁ tb₂) (at4 iR pq tb₁)))) =
        true) :
    tf.ev (g4 x v t₁ κ t₂) = tf'.ev (g4 x v t₁ κ t₂) := by
  have hκ' : κ′ = 0 := by rw [← hι]; exact hιc iR
  obtain ⟨-, -, htrv, htr1, htr2⟩ := tower_cert x hx κ hκ hκ' pq hpq v hv0 hv l₁ l₂ t₁ t₂
    ht₁0 ht₂0 ht₁ ht₂ hcert
  have hd : ∀ e : L, (κ * e)′ = κ * e′ := fun e ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  have ht₁' : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁ := by rw [ht₁, hb₁, hd]
  obtain ⟨M3, hT3, hat3, -, hηc⟩ := models3 (toConst ι hιc) iR x κ hx hι pq v hv t₁ tb₁ ht₁'
    htrv htr1
  have ht4 : t₂′ = (GPoly.toPoly M3 (w4 iR pq tb₁ tb₂)).eval t₂ := by
    rw [w4, toPoly_two, M3.sem_zero, hηc, hb₂, hd, ht₂]
    ring
  have htr4 := htr_of M3 (Fl x [t₁, v]) hT3 htr2
  set M4 := stepMod M3 (w4 iR pq tb₁ tb₂) t₂ ht4 htr4 with hM4
  have hat : ∀ n, M4.sem (at4 iR pq tb₁ n) = g4 x v t₁ κ t₂ n := by
    intro n
    unfold at4
    split_ifs with h4
    · subst h4
      rw [hM4, sem_tv]
      rfl
    · rw [hM4, sem_lift, hat3, g4_ne _ _ _ _ _ n h4]
  have h := (M4.isZero_iff _).mp hz
  rw [M4.sem_add, M4.sem_neg, sem_comp M4 (at4 iR pq tb₁) (g4 x v t₁ κ t₂) hat,
    sem_comp M4 (at4 iR pq tb₁) (g4 x v t₁ κ t₂) hat] at h
  linear_combination h

set_option maxHeartbeats 3200000 in
-- the model of the four levels, then the zero test
/-- **A checked non-zero value**: a tree whose code over `R(x)(v)(τ₁)(τ₂)` is not zero. -/
theorem t4_ne0 (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) (iR : R) (x κ : L) (hx : x′ = 1)
    (hι : ι iR = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : L) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : L) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ L) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ L) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₂)
    (tf : ME)
    (hz : (O4 iR pq tb₁ tb₂).isZero (tf.comp (O4 iR pq tb₁ tb₂) (at4 iR pq tb₁)) = false) :
    tf.ev (g4 x v t₁ κ t₂) ≠ 0 := by
  have hκ' : κ′ = 0 := by rw [← hι]; exact hιc iR
  obtain ⟨-, -, htrv, htr1, htr2⟩ := tower_cert x hx κ hκ hκ' pq hpq v hv0 hv l₁ l₂ t₁ t₂
    ht₁0 ht₂0 ht₁ ht₂ hcert
  have hd : ∀ e : L, (κ * e)′ = κ * e′ := fun e ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  have ht₁' : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁ := by rw [ht₁, hb₁, hd]
  obtain ⟨M3, hT3, hat3, -, hηc⟩ := models3 (toConst ι hιc) iR x κ hx hι pq v hv t₁ tb₁ ht₁'
    htrv htr1
  have ht4 : t₂′ = (GPoly.toPoly M3 (w4 iR pq tb₁ tb₂)).eval t₂ := by
    rw [w4, toPoly_two, M3.sem_zero, hηc, hb₂, hd, ht₂]
    ring
  have htr4 := htr_of M3 (Fl x [t₁, v]) hT3 htr2
  set M4 := stepMod M3 (w4 iR pq tb₁ tb₂) t₂ ht4 htr4 with hM4
  have hat : ∀ n, M4.sem (at4 iR pq tb₁ n) = g4 x v t₁ κ t₂ n := by
    intro n
    unfold at4
    split_ifs with h4
    · subst h4
      rw [hM4, sem_tv]
      rfl
    · rw [hM4, sem_lift, hat3, g4_ne _ _ _ _ _ n h4]
  intro h0
  rw [← sem_comp M4 (at4 iR pq tb₁) (g4 x v t₁ κ t₂) hat] at h0
  rw [(M4.isZero_iff _).mpr h0] at hz
  cases hz

end Eqv

end T4

end Differential

namespace Uni

open CPoly GenAnti Differential.T4 UE Biquad GPoly T4S

/-- `t = d · t′` for a product `t` (not trusted). -/
def cancelM (d : UE) : UE → Option UE
  | .mul a b =>
    if a = d then some b else if b = d then some a else
    match cancelM d a with
    | some a' => some (.mul a' b)
    | none => (cancelM d b).map fun b' ↦ .mul a b'
  | .neg a => if a = d then some (.cst (-1)) else (cancelM d a).map .neg
  | _ => none

/-- `t = d · t′` syntactically (a factor `d` of a product), `t′` (not trusted). -/
def cancelD (d : UE) (t : UE) : Option UE :=
  if t = d then some (.cst 1) else cancelM d t

/-- The summands of a sum (additions only; a negated sum stays one summand). -/
def addsT : UE → List UE
  | .add a b => addsT a ++ addsT b
  | t => [t]

/-- The pieces of `n/d`: the summands of `n` without the factor `d` over `d` (one fraction), the
others with the factor `d` cancelled (not trusted). -/
def fracPieces (n d : UE) : List UE :=
  let nc := (addsT n).filter fun s ↦ (cancelD d s).isNone
  (if nc.isEmpty then [] else [.mul (sumT4 nc) (.inv d)]) ++ (addsT n).filterMap (cancelD d)

/-- A fraction `n/d` with `n` a sum, a summand of which has the factor `d`: the summands of `n`
over `d`, the factors `d` cancelled (not trusted). -/
def splitFrac (t : UE) : List UE :=
  match t with
  | .mul n (.inv d) =>
    if (addsT n).length ≤ 1 || !(addsT n).any (fun s ↦ (cancelD d s).isSome) then [t]
    else fracPieces n d
  | .mul (.inv d) n =>
    if (addsT n).length ≤ 1 || !(addsT n).any (fun s ↦ (cancelD d s).isSome) then [t]
    else fracPieces n d
  | _ => [t]

/-- **The split tree** (its value is that of `e` when the cancelled denominators are not zero:
`splitT_val`). -/
def splitT (e : UE) : UE := sumT4 ((adds e).flatMap splitFrac)

/-- The denominator of a fraction split by `splitFrac`. -/
def fracDen (t : UE) : Option UE :=
  match t with
  | .mul n (.inv d) =>
    if (addsT n).length ≤ 1 || !(addsT n).any (fun s ↦ (cancelD d s).isSome) then none else some d
  | .mul (.inv d) n =>
    if (addsT n).length ≤ 1 || !(addsT n).any (fun s ↦ (cancelD d s).isSome) then none else some d
  | _ => none

/-- The denominators of the split fractions (to be checked not zero). -/
def splitDens (e : UE) : List UE := (adds e).filterMap fracDen

section SplitVal

variable {F : Type*} [Field F] (x : F) (ρ : UE → F)

lemma cancelM_val (d : UE) : ∀ t t' : UE, cancelM d t = some t' →
    UE.val x ρ t = UE.val x ρ d * UE.val x ρ t'
  | .mul a b, t', h => by
    unfold cancelM at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      rw [UE.val, h1]
    · obtain rfl := Option.some.inj h
      rw [UE.val, h2, mul_comm]
    · split at h
      · rename_i a' ha
        obtain rfl := Option.some.inj h
        rw [UE.val, UE.val, cancelM_val d a a' ha]
        ring
      · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [UE.val, UE.val, cancelM_val d b b' hb]
        ring
  | .neg a, t', h => by
    unfold cancelM at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      rw [UE.val, UE.val, h1]
      push_cast
      ring
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [UE.val, UE.val, cancelM_val d a a' ha]
      ring
  | .x, _, h => by simp [cancelM] at h
  | .cst _, _, h => by simp [cancelM] at h
  | .add _ _, _, h => by simp [cancelM] at h
  | .inv _, _, h => by simp [cancelM] at h
  | .root _ _, _, h => by simp [cancelM] at h
  | .exp _, _, h => by simp [cancelM] at h
  | .log _, _, h => by simp [cancelM] at h
  | .atan _, _, h => by simp [cancelM] at h

lemma cancelD_val (d t t' : UE) (h : cancelD d t = some t') :
    UE.val x ρ t = UE.val x ρ d * UE.val x ρ t' := by
  unfold cancelD at h
  split_ifs at h with h1
  · obtain rfl := Option.some.inj h
    rw [h1, UE.val]
    push_cast
    ring
  · exact cancelM_val x ρ d t t' h

lemma addsT_val : ∀ e : UE, ((addsT e).map (UE.val x ρ)).sum = UE.val x ρ e
  | .add a b => by simp [addsT, UE.val, addsT_val a, addsT_val b]
  | .x => by simp [addsT]
  | .cst _ => by simp [addsT]
  | .mul _ _ => by simp [addsT]
  | .neg _ => by simp [addsT]
  | .inv _ => by simp [addsT]
  | .root _ _ => by simp [addsT]
  | .exp _ => by simp [addsT]
  | .log _ => by simp [addsT]
  | .atan _ => by simp [addsT]

lemma part_val (d : UE) (hd : UE.val x ρ d ≠ 0) : ∀ ss : List UE,
    (ss.map (UE.val x ρ)).sum * (UE.val x ρ d)⁻¹ =
      UE.val x ρ (sumT4 (ss.filter fun s ↦ (cancelD d s).isNone)) * (UE.val x ρ d)⁻¹ +
        ((ss.filterMap (cancelD d)).map (UE.val x ρ)).sum
  | [] => by simp [sumT4, UE.val]
  | s :: ss => by
    have ih := part_val d hd ss
    cases hc : cancelD d s with
    | none =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hc, Option.isNone_none,
        if_true, List.filterMap_cons, sumT4, UE.val]
      rw [add_mul, ih]
      ring
    | some t' =>
      have hfm : (s :: ss).filterMap (cancelD d) = t' :: ss.filterMap (cancelD d) := by
        simp [List.filterMap_cons, hc]
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hc, Option.isNone_some,
        Bool.false_eq_true, if_false, hfm]
      rw [add_mul, ih, cancelD_val x ρ d s t' hc]
      field_simp
      ring

lemma pieces_val (n d : UE) (hd : UE.val x ρ d ≠ 0) :
    ((fracPieces n d).map (UE.val x ρ)).sum = UE.val x ρ n * (UE.val x ρ d)⁻¹ := by
  rw [← addsT_val x ρ n, part_val x ρ d hd, fracPieces, List.map_append, List.sum_append]
  congr 1
  split_ifs with he
  · rw [List.isEmpty_iff.mp he]
    simp [sumT4, UE.val]
  · simp [UE.val]

lemma splitFrac_val (t : UE) (hd : ∀ d, fracDen t = some d → UE.val x ρ d ≠ 0) :
    ((splitFrac t).map (UE.val x ρ)).sum = UE.val x ρ t := by
  unfold splitFrac
  split
  · rename_i n d
    split_ifs with h1
    · simp
    · have hd' := hd d (by simp [fracDen, h1])
      rw [pieces_val x ρ n d hd', UE.val, UE.val]
  · rename_i d n _
    split_ifs with h1
    · simp
    · have hd' := hd d (by simp [fracDen, h1])
      rw [pieces_val x ρ n d hd', UE.val, UE.val, mul_comm]
  · simp

/-- **The split preserves the value** when the cancelled denominators are not zero. -/
lemma flat_val : ∀ l : List UE, (∀ t ∈ l, ∀ d, fracDen t = some d → UE.val x ρ d ≠ 0) →
    ((l.flatMap splitFrac).map (UE.val x ρ)).sum = (l.map (UE.val x ρ)).sum
  | [], _ => by simp
  | t :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      splitFrac_val x ρ t (h t List.mem_cons_self),
      flat_val l fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')]

theorem splitT_val (e : UE) (hd : ∀ d ∈ splitDens e, UE.val x ρ d ≠ 0) :
    UE.val x ρ (splitT e) = UE.val x ρ e := by
  rw [splitT, sumT4_val, flat_val x ρ _ fun t ht d hdt ↦ hd d
    (List.mem_filterMap.mpr ⟨t, ht, hdt⟩), adds_val]

end SplitVal

/-- **One fraction split**: the reading of `t4PairX`, the cancelled denominators not zero over
the four levels, then `t4SumP` on the split tree padded with the nodes. -/
def t4PairS (a1 n₁ n₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (kArg n₂).bind fun r₂ ↦
    (rd2 (.exp a1) r₁).bind fun l₁ ↦ (rd2 (.exp a1) r₂).bind fun l₂ ↦
    (toME2 (.exp a1) r₁).bind fun tb₁ ↦ (toME2 (.exp a1) r₂).bind fun tb₂ ↦
      if !CPoly.isZero (CPoly.deriv pq) &&
          indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) &&
          (splitT e).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
          (splitDens e).all (fun d ↦ ((toME4 (.exp a1) n₁ n₂ d).map fun td ↦
            !(O4 iRf pq tb₁ tb₂).isZero (td.comp (O4 iRf pq tb₁ tb₂) (at4 iRf pq tb₁))).getD
              false) then
        t4SumP (.add (splitT e) (zsum [UT.kap, UE.exp a1, n₁, n₂]))
      else none
  else none

/-- **The first order**: `t4PairS` with `τ₂ = n₂` on top, when the split changes the tree. -/
def t4DecideS (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
          !decide (splitT e = e) then
        t4PairS a1 n₁ n₂ e
      else none
    | _ => none
  | _ => none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the values of the nodes, `t4_eqv`, then `t4SumP_ok` on the padded split tree
theorem t4PairS_spec (a1 n₁ n₂ e : UE) (ans : Bool)
    (h : t4PairS a1 n₁ n₂ e = some ans)
    (hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂)
    (hκm : UT.kap ∈ e.nodes) (hbm : UE.exp a1 ∈ e.nodes) (h1m : n₁ ∈ e.nodes)
    (h2m : n₂ ∈ e.nodes) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [t4PairS, dif_neg hf] at h
    cases h
  rw [t4PairS, dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨pq, hpq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, hr₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l₁, hl₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l₂, hl₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tb₁, htb₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tb₂, htb₂, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hok : (!CPoly.isZero (CPoly.deriv pq) &&
      indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) &&
      (splitT e).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
      (splitDens e).all (fun d ↦ ((toME4 (.exp a1) n₁ n₂ d).map fun td ↦
        !(O4 iRf pq tb₁ tb₂).isZero (td.comp (O4 iRf pq tb₁ tb₂) (at4 iRf pq tb₁))).getD
          false)) = true
  swap
  · rw [if_neg hok] at h
    cases h
  rw [if_pos hok] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdp, hcert⟩, hsubn⟩, hdens⟩ := hok
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι iRf = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  have hd : ∀ w : E, (ρ UT.kap * w)′ = ρ UT.kap * w′ := fun w ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  -- the base
  obtain ⟨hvd, hv0⟩ := hR.2.1 a1 hbm
  have hav : UE.val x ρ a1 = aeval x (CPoly.toPoly pq) := polyOf_val x ρ a1 pq hpq
  have hv : (ρ (.exp a1))′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * ρ (.exp a1) := by
    rw [hvd, hav, deriv_aeval_rat x hx, CPoly.toPoly_deriv]
  have hpq0 : CPoly.toPoly (CPoly.deriv pq) ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff _).mpr h0] at hdp
    exact Bool.noConfusion hdp
  -- the two exponentials
  have hn₁ := kArg_spec n₁ r₁ hr₁
  have hn₂ := kArg_spec n₂ r₂ hr₂
  have htd : ∀ (n r : UE) (l : List (CPoly ℚ)), n = .exp (.mul UT.kap r) → n ∈ e.nodes →
      rd2 (.exp a1) r = some l → (ρ n)′ = ρ UT.kap *
        (evV (algebraMap ℚ E) x (ρ (.exp a1)) l)′ * ρ n ∧ ρ n ≠ 0 := by
    intro n r l hn hm hl
    subst hn
    obtain ⟨h1, h2⟩ := hR.2.1 _ hm
    refine ⟨?_, h2⟩
    rw [h1, ← rd2_val x ρ (.exp a1) r l hl]
    exact congrArg (· * ρ _) (hd _)
  obtain ⟨ht₁, ht₁0⟩ := htd n₁ r₁ l₁ hn₁ h1m hl₁
  obtain ⟨ht₂, ht₂0⟩ := htd n₂ r₂ l₂ hn₂ h2m hl₂
  have hb : ∀ (r : UE) (tb : ME) (l : List (CPoly ℚ)), toME2 (.exp a1) r = some tb →
      rd2 (.exp a1) r = some l → tb.ev (g2 x (ρ (.exp a1)) (ρ UT.kap)) =
        evV (algebraMap ℚ E) x (ρ (.exp a1)) l := fun r tb l h₁ h₂ ↦ by
    rw [toME2_val x ρ (.exp a1) _ rfl rfl r tb h₁, rd2_val x ρ (.exp a1) r l h₂]
  -- the field
  have gen : ∀ z : E, z ∈ Subfield.closure (insert x (insert (ρ (.exp a1)) (insert (ρ n₁)
      (insert (ρ n₂) {c : E | c′ = 0})))) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl rfl)
    · rcases hnodes s hs with rfl | rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr hκ'))))
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  -- the cancelled denominators are not zero, the two values are equal
  have heq : UE.val x ρ e = UE.val x ρ (splitT e) := by
    refine (splitT_val x ρ e fun d hd ↦ ?_).symm
    have h1 := hdens d hd
    cases htd : toME4 (.exp a1) n₁ n₂ d with
    | none => rw [htd] at h1; cases h1
    | some td =>
      rw [htd, Option.map_some, Option.getD_some, Bool.not_eq_true'] at h1
      rw [← toME4_val x ρ (.exp a1) n₁ n₂ (g4 x (ρ (.exp a1)) (ρ n₁) (ρ UT.kap) (ρ n₂)) rfl rfl
        rfl rfl rfl d td htd]
      exact t4_ne0 ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
        (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
        (hb r₂ tb₂ l₂ htb₂ hl₂) td h1
  -- the padded split tree
  set pad := zsum [UT.kap, UE.exp a1, n₁, n₂] with hpad
  have hpadm : ∀ n ∈ [UT.kap, UE.exp a1, n₁, n₂], n ∈ e.nodes := by
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> assumption
  have hsub : ∀ s ∈ (UE.add (splitT e) pad).nodes, s ∈ e.nodes := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hsubn s hs
    · obtain ⟨n, hn, hsn⟩ := zsum_nodes _ s hs
      exact nodes_closed e n (hpadm n hn) s hsn
  have hsup : ∀ s ∈ e.nodes, s ∈ (UE.add (splitT e) pad).nodes := by
    intro s hs
    refine List.mem_append_right _ (mem_zsum_nodes _ s ?_ s (self_mem_nodesU e s hs))
    rcases hnodes s hs with rfl | rfl | rfl | rfl <;> simp
  have hv2 : UE.val x ρ (.add (splitT e) pad) = UE.val x ρ e := by
    rw [UE.val, hpad, zsum_val, add_zero, heq]
  rw [← hv2]
  exact t4SumP_ok _ ans h Kc E hC hconst x ρ hx (realizes_mono hsub hR) (gen_sub hG hsup)

/-- **`t4DecideS` is correct.** -/
theorem t4DecideS_ok : UOK t4DecideS := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold t4DecideS at h
  split at h
  · rename_i a1 _
    split at h
    · rename_i n₁ n₂ hns
      split at h
      swap
      · cases h
      rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        at hok
      obtain ⟨⟨⟨hall, hκm⟩, hbm⟩, -⟩ := hok
      have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂ := by
        intro s hs
        have := hall s hs
        tauto
      have hnsm : ∀ N ∈ xbNs a1 e, N ∈ e.nodes := fun N hN ↦ by
        rw [xbNs] at hN
        have h1 := (List.mem_filter.mp hN).1
        rw [expNodes, List.mem_dedup] at h1
        exact (List.mem_filter.mp h1).1
      have h1m : n₁ ∈ e.nodes := hnsm n₁ (by rw [hns]; simp)
      have h2m : n₂ ∈ e.nodes := hnsm n₂ (by rw [hns]; simp)
      exact t4PairS_spec a1 n₁ n₂ e ans h hnodes hκm hbm h1m h2m hC hconst x ρ hx hR hG
    · cases h
  · cases h

end Spec

/-- **Sums, one fraction split**: `t4DecideS` (when a numerator has a summand with the factor of
its denominator), then `t4SumP`. -/
def t4SumS (e : UE) : Option Bool := (t4DecideS e).orElse fun _ ↦ t4SumP e

theorem t4SumS_ok : UOK t4SumS := t4DecideS_ok.orElse t4SumP_ok

/-- `runTrigN` with `t4SumS`. -/
def tDecideT4R (bs : List UE) (e : UTN) : Option Bool := runTrigN t4SumS bs e

section SpecR

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Sines and cosines of two arguments in a denominator** (a119: the residue read at a point,
several logarithms, one fraction split): an answer of `tDecideT4R` is the decision, in every
differential field generated over its constants by `x`, the values `S j`, `C j` of the sines and
the cosines of the arguments `bⱼ` (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values
of the other nodes. -/
theorem tDecideT4R_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideT4R bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : UE.Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec t4SumS t4SumS_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end SpecR

theorem tDecideT4R_tok : TOK tDecideT4R :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideT4R_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
