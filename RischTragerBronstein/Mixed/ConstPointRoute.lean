import RischTragerBronstein.Mixed.ConstPoint

/-!
# One pole at a time (a104): the transfer and the route

* `supPtsPC_facts`, `supPtsP_spec`: what a `true` of the check and of the route carries;
* **`kum_transferP`**: the field of `supPtsPC_soundF` is built in the proof only — the roots of
  `S` in `ℚ̄`, a square root of `f` at each, a root of `M₁`, all in one number field
  `ℚ[γ]/(M)` (`NFC.exists_nf`), then `kum_transfer`;
* `kumSupPtsP`, **`kumSupPtsP_spec`**, `certRNPP`, **`rawSoundN_certPP`**, `Uni.uDecideSHP`,
  **`uDecideSHP_spec`**, `Uni.uDecideCP` (`g(exp x)` as `g(v)/v`), **`uDecideCP_spec`**.
  Every answer is *not elementary*.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

set_option maxHeartbeats 1000000 in
lemma supPtsPC_facts {f : CPoly ℚ} {A : List (CPoly ℚ)} {D L ST M1 αr βr : CPoly ℚ}
    {SZ STZ fZ : List ℤ} {κS κT d : ℚ} {p : ℕ} {rs : List ℕ} {r0 B np maxOrd : ℕ}
    (h : supPtsPC f A D L ST M1 αr βr SZ STZ fZ κS κT d p rs r0 B np maxOrd = true) :
    squarefreeCheck (nbPartK f D) = true ∧ Kron.irredQ M1 = true := by
  unfold supPtsPC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hsqS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩ := hchk
  refine ⟨hsqS, ?_⟩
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

lemma supPtsP_spec {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ}
    {cap PB B np maxOrd maxOrd8 : ℕ} (h : supPtsP f A D cap PB B np maxOrd maxOrd8 = true) :
    ∃ (L ST M1 αr βr : CPoly ℚ) (SZ STZ fZ : List ℤ) (κS κT d : ℚ) (p : ℕ) (rs : List ℕ)
      (r0 mo : ℕ), supPtsPC f A D L ST M1 αr βr SZ STZ fZ κS κT d p rs r0 B np mo = true := by
  unfold supPtsP at h
  simp only at h
  split_ifs at h with h0
  split at h
  · cases h
  rename_i W T _
  split at h
  · cases h
  rename_i facs _
  obtain ⟨STZ, -, hST⟩ := List.any_eq_true.mp h
  split_ifs at hST with h1
  split at hST
  · cases hST
  rename_i M1 αr βr _
  split at hST
  · cases hST
  rename_i pr rs r0 _
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hST⟩

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti Differential

universe u

set_option maxHeartbeats 4000000 in
/-- **The transfer**: a `true` of `supPtsPC` on the data of `⟦e⟧` means *not elementary* in every
realization (the number field with the poles, their ordinates and a root of `M₁` exists in
`ℚ̄`; it is never computed). -/
theorem kum_transferP {Cc L' : Type u} [Field Cc] [Field L'] [Algebra Cc L'] [Differential Cc]
    [Differential L'] [DifferentialAlgebra Cc L'] [CharZero Cc] [CharZero L']
    (p : CPoly ℚ) (e : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hd : kumData 2 p e = some (A, D)) (L ST M1 αr βr : CPoly ℚ) (SZ STZ fZ : List ℤ)
    (κS κT d : ℚ) (pp : ℕ) (rs : List ℕ) (r0 B np maxOrd : ℕ)
    (h : supPtsPC p A D L ST M1 αr βr SZ STZ fZ κS κT d pp rs r0 B np maxOrd = true)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L') (hn : T.n = 0)
    (hgen : ∀ z : L', z ∈ T.F 0) :
    false = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  classical
  obtain ⟨hsqS, hM1q⟩ := supPtsPC_facts h
  set S := nbPartK p D with hS_def
  have hSsq : Squarefree (toPoly S) := squarefreeCheck_sound hsqS
  have hS0 : toPoly S ≠ 0 := hSsq.ne_zero
  have hM1 : Irreducible (toPoly M1) := Kron.irredQ_sound M1 hM1q
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_aeval_eq_zero QB (toPoly M1)
    (degree_pos_of_irreducible hM1).ne'
  set SQ : QB[X] := (toPoly S).map (algebraMap ℚ QB) with hSQ
  have hnd : SQ.roots.Nodup :=
    nodup_roots (PerfectField.separable_iff_squarefree.mpr hSsq).map
  set R : Finset QB := SQ.roots.toFinset with hR
  have ht : ∀ r : QB, ∃ t : QB, t * t = aeval r (toPoly p) := fun r ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (aeval r (toPoly p))
    exact ⟨z, hz.symm⟩
  choose tq htq using ht
  obtain ⟨M, hM, θ, hθ, hrep⟩ := NFC.exists_nf (insert γ (R ∪ R.image tq))
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set ρ : NF M →+* QB := rho M hθ with hρ
  have hρi : Function.Injective ρ := rho_injective M hθ
  set m := R.card with hm
  set rr : Fin m → QB := fun i ↦ (R.equivFin.symm i : QB) with hrr
  have hrrR : ∀ i, rr i ∈ R := fun i ↦ (R.equivFin.symm i).2
  have hrr_inj : Function.Injective rr := fun i j hij ↦
    R.equivFin.symm.injective (Subtype.ext hij)
  have hmemA : ∀ i, rr i ∈ insert γ (R ∪ R.image tq) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (hrrR i))
  have hmemB : ∀ i, tq (rr i) ∈ insert γ (R ∪ R.image tq) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrrR i)))
  set a : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemA i)) with ha_def
  have ha : ∀ i, ρ (a i) = rr i := fun i ↦ Classical.choose_spec (hrep _ (hmemA i))
  set b : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemB i)) with hb_def
  have hb : ∀ i, ρ (b i) = tq (rr i) := fun i ↦ Classical.choose_spec (hrep _ (hmemB i))
  obtain ⟨δ, hδ⟩ := hrep γ (Finset.mem_insert_self _ _)
  have hainj : Function.Injective a := fun i j hij ↦ hrr_inj (by rw [← ha, ← ha, hij])
  have hρQ : ρ.comp (algebraMap ℚ (NF M)) = algebraMap ℚ QB := RingHom.ext_rat _ _
  -- `S` over `ℚ[γ]/(M)`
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
  have hδ0 : ∃ δ : NF M, aeval δ (toPoly M1) = 0 :=
    ⟨δ, hρi (by rw [map_aeval_rat, hδ, hγ, map_zero])⟩
  refine kum_transfer 2 p e A D hd M (Kron.irredQ_sound M hM) false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦ ?_) T hn hgen
  let ι : NF M →+* Kc := ι0
  exact iff_of_false (by simp) (supPtsPC_soundF hC x y hx ι p hy hg A D L ST M1 αr βr SZ STZ fZ
    κS κT d pp rs r0 B np maxOrd a hainj κ hSa b hbsq hδ0 h)

/-- **On the curve `y² = p`, one pole at a time**: `supPtsP`; answers only *not elementary*. -/
def kumSupPtsP (p : CPoly ℚ) (e : EE) (cap PB B np maxOrd maxOrd8 : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    if supPtsP p AD.1 AD.2 cap PB B np maxOrd maxOrd8 then some false else none

theorem kumSupPtsP_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (cap PB B np maxOrd maxOrd8 : ℕ) (ans : Bool)
    (h : kumSupPtsP p e cap PB B np maxOrd maxOrd8 = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split_ifs at hf with hs
  cases hf
  obtain ⟨L', ST, M1, αr, βr, SZ, STZ, fZ, κS, κT, d, pp, rs, r0, mo, hpc⟩ := supPtsP_spec hs
  exact kum_transferP p e A D hd L' ST M1 αr βr SZ STZ fZ κS κT d pp rs r0 B np mo hpc T hn
    hgen

/-- **The raw run** on a square root of odd degree with constant coefficients, one pole at a
time. -/
def certRNPP (cap PB B np maxOrd maxOrd8 : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsP p t cap PB B np maxOrd maxOrd8
  else none

theorem rawSoundN_certPP (cap PB B np maxOrd maxOrd8 : ℕ) :
    RawSoundN.{u} (certRNPP cap PB B np maxOrd maxOrd8) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNPP at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩ := hok
  subst hn
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsP_spec p t cap PB B np maxOrd maxOrd8 d h T hn' hg') hC hconst x y hx hy
    hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front Differential

/-- The bound on the reduced orders over a field of degree more than 4. -/
def MO8 : ℕ := 400

/-- **One square root of odd degree with constant coefficients, one pole at a time**: the field
of one point of degree at most 8, the certificate prime below 5000, the primes below 400 of good
reduction of that field (the first 12 with a reduced order at most 400). -/
def uDecideSHP (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPP 8 5000 400 12 400 MO8) e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHP` is correct.** -/
theorem uDecideSHP_spec (e : UE) (ans : Bool) (h : uDecideSHP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHP at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPP 8 5000 400 12 400 MO8) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`g(exp x)` on a constant curve of odd degree, one pole at a time** (`g(v)/v`,
`uDecideE0G`): answers only *not elementary*. -/
def uDecideCP (e : UE) : Option Bool := uDecideE0G uDecideSHP e

/-- **`uDecideCP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCP_spec (e : UE) (ans : Bool) (h : uDecideCP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideSHP
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideSHP_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
