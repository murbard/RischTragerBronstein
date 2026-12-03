import RischTragerBronstein.Mixed.QuartPoint
import RischTragerBronstein.Mixed.QuartPointProp

/-!
# Quartics one pole at a time (a105): the transfer and the route

* `supPtsQC_facts`, `supPtsQP_spec`: what a `true` of the check and of the route carries;
* **`kum_transferQP`**: the field of `supPtsQC_soundF` is built in the proof only — the poles of
  the model and of the quartic in `ℚ̄`, a square root of `f` (resp. `q`) at each, a root of `M₁`,
  all in one number field (`NFC.exists_nf`), then `kum_transfer`;
* `kumSupPtsQP`, **`kumSupPtsQP_spec`**, `certRNQP`, **`rawSoundN_certQP`**, `Uni.uDecideSHQP`
  (on the model, for any data of the bridge), **`uDecideSHQP_spec`**, `Uni.uDecideQ4P` (the
  quartic on a83's cubic model, `biratRun`), **`uDecideQ4P_spec`**, `Uni.uDecideCQP`
  (`g(exp x)` as `g(v)/v`), **`uDecideCQP_spec`**. Every answer is *not elementary*.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

open QP

set_option maxHeartbeats 1000000 in
lemma supPtsQC_facts {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {d : QD} {t : QT}
    {B np maxOrd : ℕ} (h : supPtsQC f A D d t B np maxOrd = true) :
    squarefreeCheck (nbPartK f D) = true ∧ squarefreeCheck d.Sq = true ∧
      Kron.irredQ t.M1 = true := by
  unfold supPtsQC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hsqS⟩, _⟩, _⟩, hsqq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩ := hchk
  refine ⟨hsqS, hsqq, ?_⟩
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  assumption

lemma supPtsQP_spec {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {d : QD}
    {cap PB B np maxOrd maxOrd8 : ℕ} (h : supPtsQP f A D d cap PB B np maxOrd maxOrd8 = true) :
    ∃ (t : QT) (mo : ℕ), supPtsQC f A D d t B np mo = true := by
  unfold supPtsQP at h
  simp only at h
  split_ifs at h with h0
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨STZ, -, hST⟩ := List.any_eq_true.mp h
  split_ifs at hST with h1
  split at hST
  · cases hST
  split at hST
  · cases hST
  exact ⟨_, _, hST⟩

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti Differential

universe u

set_option maxHeartbeats 4000000 in
/-- **The transfer**: a `true` of `supPtsQC` on the data of `⟦e⟧` means *not elementary* in every
realization (the number field with the poles of the model and of the quartic, their ordinates
and a root of `M₁` exists in `ℚ̄`; it is never computed). -/
theorem kum_transferQP {Cc L' : Type u} [Field Cc] [Field L'] [Algebra Cc L'] [Differential Cc]
    [Differential L'] [DifferentialAlgebra Cc L'] [CharZero Cc] [CharZero L']
    (p : CPoly ℚ) (e : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hd : kumData 2 p e = some (A, D)) (d : QD) (t : QT) (B np maxOrd : ℕ)
    (h : supPtsQC p A D d t B np maxOrd = true)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L') (hn : T.n = 0)
    (hgen : ∀ z : L', z ∈ T.F 0) :
    false = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  classical
  obtain ⟨hsqS, hsqq, hM1q⟩ := supPtsQC_facts h
  set S := nbPartK p D with hS_def
  have hSsq : Squarefree (toPoly S) := squarefreeCheck_sound hsqS
  have hqsq : Squarefree (toPoly d.Sq) := squarefreeCheck_sound hsqq
  have hM1 : Irreducible (toPoly t.M1) := Kron.irredQ_sound t.M1 hM1q
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_aeval_eq_zero QB (toPoly t.M1)
    (degree_pos_of_irreducible hM1).ne'
  set SQ : QB[X] := (toPoly S).map (algebraMap ℚ QB) with hSQ
  have hnd : SQ.roots.Nodup :=
    nodup_roots (PerfectField.separable_iff_squarefree.mpr hSsq).map
  set R : Finset QB := SQ.roots.toFinset with hR
  set SQq : QB[X] := (toPoly d.Sq).map (algebraMap ℚ QB) with hSQq
  have hndq : SQq.roots.Nodup :=
    nodup_roots (PerfectField.separable_iff_squarefree.mpr hqsq).map
  set Rq : Finset QB := SQq.roots.toFinset with hRq
  have ht : ∀ r : QB, ∃ t : QB, t * t = aeval r (toPoly p) := fun r ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (aeval r (toPoly p))
    exact ⟨z, hz.symm⟩
  choose tq htq using ht
  have htQ : ∀ r : QB, ∃ t : QB, t * t = aeval r (toPoly d.q) := fun r ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (aeval r (toPoly d.q))
    exact ⟨z, hz.symm⟩
  choose tQ htQ' using htQ
  obtain ⟨M, hM, θ, hθ, hrep⟩ :=
    NFC.exists_nf (insert γ ((R ∪ R.image tq) ∪ (Rq ∪ Rq.image tQ)))
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set ρ : NF M →+* QB := rho M hθ with hρ
  have hρi : Function.Injective ρ := rho_injective M hθ
  have hρQ : ρ.comp (algebraMap ℚ (NF M)) = algebraMap ℚ QB := RingHom.ext_rat _ _
  -- the poles of the model
  set m := R.card with hm
  set rr : Fin m → QB := fun i ↦ (R.equivFin.symm i : QB) with hrr
  have hrrR : ∀ i, rr i ∈ R := fun i ↦ (R.equivFin.symm i).2
  have hrr_inj : Function.Injective rr := fun i j hij ↦
    R.equivFin.symm.injective (Subtype.ext hij)
  have hmemA : ∀ i, rr i ∈ insert γ ((R ∪ R.image tq) ∪ (Rq ∪ Rq.image tQ)) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (hrrR i)))
  have hmemB : ∀ i, tq (rr i) ∈ insert γ ((R ∪ R.image tq) ∪ (Rq ∪ Rq.image tQ)) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrrR i))))
  set a : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemA i)) with ha_def
  have ha : ∀ i, ρ (a i) = rr i := fun i ↦ Classical.choose_spec (hrep _ (hmemA i))
  set b : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemB i)) with hb_def
  have hb : ∀ i, ρ (b i) = tq (rr i) := fun i ↦ Classical.choose_spec (hrep _ (hmemB i))
  have hainj : Function.Injective a := fun i j hij ↦ hrr_inj (by rw [← ha, ← ha, hij])
  set κ : NF M := algebraMap ℚ (NF M) (toPoly S).leadingCoeff with hκ
  have hSa : (toPoly S).map (algebraMap ℚ (NF M)) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)) := by
    apply Polynomial.map_injective ρ hρi
    rw [Polynomial.map_map, hρQ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ha]
    have hspl : SQ.Splits := IsAlgClosed.splits SQ
    conv_lhs => rw [show (toPoly S).map (algebraMap ℚ QB) = SQ from rfl, hspl.eq_prod_roots]
    have hlc : SQ.leadingCoeff = ρ κ := by
      rw [hSQ, leadingCoeff_map, hκ, ← RingHom.comp_apply, hρQ]
    rw [hlc]
    congr 1
    have h1 : (SQ.roots.map fun r ↦ X - Polynomial.C r).prod =
        ∏ r ∈ R, (X - Polynomial.C r) := by
      rw [Finset.prod_eq_multiset_prod, hR, Multiset.toFinset_val, hnd.dedup]
    rw [h1, ← Finset.prod_coe_sort R]
    exact (Equiv.prod_comp R.equivFin.symm (fun r : R ↦ X - Polynomial.C (r : QB))).symm
  have hbsq : ∀ i, b i * b i = aeval (a i) (toPoly p) := fun i ↦ by
    apply hρi
    rw [map_mul, hb, htq, map_aeval_rat, ha]
  -- the poles of the quartic
  set m' := Rq.card with hm'
  set rq : Fin m' → QB := fun i ↦ (Rq.equivFin.symm i : QB) with hrq
  have hrqR : ∀ i, rq i ∈ Rq := fun i ↦ (Rq.equivFin.symm i).2
  have hrq_inj : Function.Injective rq := fun i j hij ↦
    Rq.equivFin.symm.injective (Subtype.ext hij)
  have hmemC : ∀ i, rq i ∈ insert γ ((R ∪ R.image tq) ∪ (Rq ∪ Rq.image tQ)) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (hrqR i)))
  have hmemD : ∀ i, tQ (rq i) ∈ insert γ ((R ∪ R.image tq) ∪ (Rq ∪ Rq.image tQ)) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrqR i))))
  set α : Fin m' → NF M := fun i ↦ Classical.choose (hrep _ (hmemC i)) with hα_def
  have hα : ∀ i, ρ (α i) = rq i := fun i ↦ Classical.choose_spec (hrep _ (hmemC i))
  set β : Fin m' → NF M := fun i ↦ Classical.choose (hrep _ (hmemD i)) with hβ_def
  have hβ : ∀ i, ρ (β i) = tQ (rq i) := fun i ↦ Classical.choose_spec (hrep _ (hmemD i))
  have hαinj : Function.Injective α := fun i j hij ↦ hrq_inj (by rw [← hα, ← hα, hij])
  set κq : NF M := algebraMap ℚ (NF M) (toPoly d.Sq).leadingCoeff with hκq
  have hSqa : (toPoly d.Sq).map (algebraMap ℚ (NF M)) =
      Polynomial.C κq * ∏ i, (X - Polynomial.C (α i)) := by
    apply Polynomial.map_injective ρ hρi
    rw [Polynomial.map_map, hρQ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hα]
    have hspl : SQq.Splits := IsAlgClosed.splits SQq
    conv_lhs => rw [show (toPoly d.Sq).map (algebraMap ℚ QB) = SQq from rfl, hspl.eq_prod_roots]
    have hlc : SQq.leadingCoeff = ρ κq := by
      rw [hSQq, leadingCoeff_map, hκq, ← RingHom.comp_apply, hρQ]
    rw [hlc]
    congr 1
    have h1 : (SQq.roots.map fun r ↦ X - Polynomial.C r).prod =
        ∏ r ∈ Rq, (X - Polynomial.C r) := by
      rw [Finset.prod_eq_multiset_prod, hRq, Multiset.toFinset_val, hndq.dedup]
    rw [h1, ← Finset.prod_coe_sort Rq]
    exact (Equiv.prod_comp Rq.equivFin.symm (fun r : Rq ↦ X - Polynomial.C (r : QB))).symm
  have hβsq : ∀ i, β i * β i = aeval (α i) (toPoly d.q) := fun i ↦ by
    apply hρi
    rw [map_mul, hβ, htQ', map_aeval_rat, hα]
  obtain ⟨δ, hδ⟩ := hrep γ (Finset.mem_insert_self _ _)
  have hδ0 : ∃ δ : NF M, aeval δ (toPoly t.M1) = 0 :=
    ⟨δ, hρi (by rw [map_aeval_rat, hδ, hγ, map_zero])⟩
  refine kum_transfer 2 p e A D hd M (Kron.irredQ_sound M hM) false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦ ?_) T hn hgen
  let ι : NF M →+* Kc := ι0
  exact iff_of_false (by simp) (supPtsQC_soundF hC x y hx ι p hy hg A D d t B np maxOrd
    a hainj κ hSa b hbsq α hαinj κq hSqa β hβsq hδ0 h)

/-- **On the model `y² = p`, the pair of a pole of the quartic**: `supPtsQP`; answers only *not
elementary*. -/
def kumSupPtsQP (d : QD) (p : CPoly ℚ) (e : EE) (cap PB B np maxOrd maxOrd8 : ℕ) :
    Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    if supPtsQP p AD.1 AD.2 d cap PB B np maxOrd maxOrd8 then some false else none

theorem kumSupPtsQP_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (d : QD) (p : CPoly ℚ) (e : EE) (cap PB B np maxOrd maxOrd8 : ℕ) (ans : Bool)
    (h : kumSupPtsQP d p e cap PB B np maxOrd maxOrd8 = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split_ifs at hf with hs
  cases hf
  obtain ⟨t, mo, hpc⟩ := supPtsQP_spec hs
  exact kum_transferQP p e A D hd d t B np mo hpc T hn hgen

/-- **The raw run** on the model (a square root of odd degree with constant coefficients). -/
def certRNQP (d : QD) (cap PB B np maxOrd maxOrd8 : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) :
    Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsQP d p t cap PB B np maxOrd maxOrd8
  else none

theorem rawSoundN_certQP (d : QD) (cap PB B np maxOrd maxOrd8 : ℕ) :
    RawSoundN.{u} (certRNQP d cap PB B np maxOrd maxOrd8) := by
  intro n p t ans h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNQP at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩ := hok
  subst hn
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf ans
    (fun T hn' hg' ↦ kumSupPtsQP_spec d p t cap PB B np maxOrd maxOrd8 ans h T hn' hg') hC hconst
    x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front Differential Sup

/-- **On the cubic model of a quartic, the pair of a pole of the quartic** (the data of the
bridge `d` given; any `d` is sound): the field of one point of the quartic of degree at most 8,
the certificate prime below 5000, the primes below 400 of good reduction (the first 12 with a
reduced order at most 400). -/
def uDecideSHQP (d : QD) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNQP d 8 5000 400 12 400 MO8) e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHQP` is correct**, whatever the data of the bridge. -/
theorem uDecideSHQP_spec (d : QD) (e : UE) (ans : Bool) (h : uDecideSHQP d e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHQP at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certQP d 8 5000 400 12 400 MO8) _ e ans h hC hconst x ρ hx
      hR hG
  · cases h

/-- **A quartic with constant coefficients, one pole at a time**: a83's cubic model (the Möbius
centre off the poles, `QPP.quartPropP`), the data of the bridge from the model's expressions
(`QPP.qdOf`, the poles `S_q` of the quartic from its own canonical data), then `uDecideSHQP` on
the model (`biratRun`). -/
def uDecideQ4P (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q0 ↦
      let q := CPoly.trim q0
      (toEE (.root 2 a) e).bind fun tq ↦ (kumData 2 q tq).bind fun AD ↦
        let Sq := CPoly.trim (nbPartK q AD.2)
        (QPP.quartPropP q Sq (.root 2 a)).bind fun md ↦
          (QPP.qdOf q Sq (.root 2 a) md).bind fun d ↦
            biratRun (uDecideSHQP d) (.root 2 a) md.1 md.2.1 md.2.2.1 md.2.2.2.1 md.2.2.2.2 e
  | _ => none

/-- **`uDecideQ4P` is correct.** -/
theorem uDecideQ4P_spec (e : UE) (ans : Bool) (h : uDecideQ4P e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4P at h
  split at h
  · obtain ⟨q0, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tq, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨AD, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨md, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec (uDecideSHQP d)
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHQP_spec d e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`g(exp x)` on a constant quartic curve, one pole at a time** (`g(v)/v`, `uDecideE0G`):
answers only *not elementary*. -/
def uDecideCQP (e : UE) : Option Bool := uDecideE0G uDecideQ4P e

/-- **`uDecideCQP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCQP_spec (e : UE) (ans : Bool) (h : uDecideCQP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideQ4P
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideQ4P_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
