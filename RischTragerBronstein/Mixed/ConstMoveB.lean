import RischTragerBronstein.Mixed.ConstMove

/-!
# a101's route over the field of the poles with a bound on the orders (a122)

`uDecideCM` runs a101's torsion oracle over the field of the poles with orders up to `400` at the
candidate primes (`certRNPM 8 400 12 400`). On some quintics with mixed rational and quadratic
poles (`√(2e⁵ˣ − e⁴ˣ − 10e³ˣ − 5e²ˣ + 4eˣ − 4)/(e⁴ˣ − e²ˣ − 2)`) the search for a principal multiple
of a class of large order over that field does not end; with orders up to `mo` it gives up in
under a second. `uDecideCMB B mo` is `uDecideCM` with the bound `mo`; the proofs are a101's with the
parameter.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

/-- **An oracle capped by the degree of the divisor**: `none` when the multiplicities of the list
add up to more than `K0` (untrusted cost bound), else `t`. -/
def torsCap {K : Type*} (K0 : ℕ) (t : List (K × K × ℕ) → Option (Option ℕ)) :
    List (K × K × ℕ) → Option (Option ℕ) := fun l ↦
  if K0 < (l.map fun q ↦ q.2.2).sum then none else t l

lemma torsCap_spec {K : Type*} [Field K] {f : CPoly K} {n : ℕ} (K0 : ℕ)
    {t : List (K × K × ℕ) → Option (Option ℕ)} (h : TorsNegSpec f n t) :
    TorsNegSpec f n (torsCap K0 t) := by
  intro r α β mq hv hinj h'
  unfold torsCap at h'
  split_ifs at h' with hc
  exact h r α β mq hv hinj h'

/-- a101's `supPtsM` with both oracles capped by `torsCap K0`. -/
def supPtsMC (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd K0 : ℕ) : Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    superFrontPtsN (liftK (K := NF M) f) 2 (-1)
      (torsOrNeg (torsCap K0 (torsSubNFast M f 2 B np maxOrd))
        (torsMove (PM.propose M f) (torsCap K0 (torsSubNFast M f 2 B np maxOrd))
          (liftK (K := NF M) f) 2))
      (fun _ ↦ rts.map (NFC.mk M)) (PF.nthL M ods) (A.map (liftK (K := NF M)))
      (liftK (K := NF M) D) (List.range (Kron.degC M))
  else false

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`supPtsMC` is sound** (a101's proof of `supPtsM_sound` with the capped oracles). -/
theorem supPtsMC_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (rts ods : List (CPoly ℚ)) (B np maxOrd K0 : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc)
    (h : supPtsMC M f A D rts ods B np maxOrd K0 = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsMC at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).2
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ 2 = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hsub : TorsNegSpec (liftK (K := NF M) f) 2
      (torsCap K0 (torsSubNFast M f 2 B np maxOrd)) := by
    refine torsCap_spec K0 ?_
    rw [torsSubNFast_eq]; exact torsSubN_spec M f 2 B np maxOrd (by norm_num)
  have hspec := superFrontPtsN_sound hC x y hx ι (liftK (K := NF M) f) (by norm_num) hyK hgen
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) _
    (torsOrNeg_spec hsub (torsMove_spec (PM.propose M f) hsub)) _ _ _ _ _ h
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simpa only [hA, map_liftK_comp] using hspec

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- **On the curve `y² = p`**: `kumSupPtsM` with `supPtsMC`. -/
def kumSupPtsMC (p : CPoly ℚ) (e : EE) (cap B np maxOrd K0 : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    match PF.buildField cap p AD.2 with
    | some (M, rts, ods) =>
      if supPtsMC M p AD.1 AD.2 rts ods B np maxOrd K0 then some false else none
    | none => none

theorem kumSupPtsMC_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (cap B np maxOrd K0 : ℕ) (ans : Bool)
    (h : kumSupPtsMC p e cap B np maxOrd K0 = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split at hf
  swap
  · cases hf
  rename_i M rts ods _
  split_ifs at hf with hs
  cases hf
  have hM : Irreducible (toPoly M) := by
    unfold supPtsMC at hs
    split_ifs at hs with hM
    exact Kron.irredQ_sound M hM
  exact kum_transfer 2 p e A D hd M hM false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      iff_of_false (by simp) (supPtsMC_sound hC x y hx M p hy hg A D rts ods B np maxOrd K0
        (@ι0) hs)) T hn hgen

/-- **The raw run** with `supPtsMC`. -/
def certRNPMC (cap B np maxOrd K0 : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsMC p t cap B np maxOrd K0
  else none

theorem rawSoundN_certPMC (cap B np maxOrd K0 : ℕ) :
    RawSoundN.{u} (certRNPMC cap B np maxOrd K0) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNPMC at h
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
    (fun T hn' hg' ↦ kumSupPtsMC_spec p t cap B np maxOrd K0 d h T hn' hg') hC hconst x y hx hy
    hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- `uDecideSHM` with the bound `mo` on the orders. -/
def uDecideSHMB (B mo : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPM 8 B 12 mo) e
  | _ => none

/-- `uDecideSHMB` with the oracles capped by `torsCap K0`. -/
def uDecideSHMC (B mo K0 : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPMC 8 B 12 mo K0) e
  | _ => none

/-- `uDecideQ4M` with the bound `mo` on the orders. -/
def uDecideQ4MB (B mo : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
        biratRun (uDecideSHMB B mo) (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- `uDecideQ4MB` with `uDecideSHMC`. -/
def uDecideQ4MC (B mo K0 : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
        biratRun (uDecideSHMC B mo K0) (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- **`uDecideCMB` with the oracles capped** (`torsCap K0`: no oracle on a divisor of degree
above `K0`). -/
def uDecideCMC (B mo K0 : ℕ) (e : UE) : Option Bool :=
  uDecideE0G (fun e₀ ↦ (uDecideQ4MC B mo K0 e₀).orElse fun _ ↦ uDecideSHMC B mo K0 e₀) e

/-- **`uDecideCM` with the bound `mo` on the orders** (`g(v)/v`, `uDecideE0G`). -/
def uDecideCMB (B mo : ℕ) (e : UE) : Option Bool :=
  uDecideE0G (fun e₀ ↦ (uDecideQ4MB B mo e₀).orElse fun _ ↦ uDecideSHMB B mo e₀) e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHMB` is correct.** -/
theorem uDecideSHMB_spec (B mo : ℕ) (e : UE) (ans : Bool) (h : uDecideSHMB B mo e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHMB at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPM 8 B 12 mo) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideQ4MB` is correct.** -/
theorem uDecideQ4MB_spec (B mo : ℕ) (e : UE) (ans : Bool) (h : uDecideQ4MB B mo e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4MB at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec (uDecideSHMB B mo)
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHMB_spec B mo e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideCMB` is correct** (the shape of `uDecideS_spec`; it answers only *not
elementary*). -/
theorem uDecideCMB_spec (B mo : ℕ) (e : UE) (ans : Bool) (h : uDecideCMB B mo e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec (fun e₀ ↦ (uDecideQ4MB B mo e₀).orElse fun _ ↦ uDecideSHMB B mo e₀)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦ by
      rcases orElse_some_T h' with h1 | h1
      · exact uDecideQ4MB_spec B mo e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG'
      · exact uDecideSHMB_spec B mo e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

/-- **`uDecideSHMC` is correct.** -/
theorem uDecideSHMC_spec (B mo K0 : ℕ) (e : UE) (ans : Bool) (h : uDecideSHMC B mo K0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHMC at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPMC 8 B 12 mo K0) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideQ4MC` is correct.** -/
theorem uDecideQ4MC_spec (B mo K0 : ℕ) (e : UE) (ans : Bool) (h : uDecideQ4MC B mo K0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4MC at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec (uDecideSHMC B mo K0)
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHMC_spec B mo K0 e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideCMC` is correct** (the shape of `uDecideS_spec`; only *not elementary*). -/
theorem uDecideCMC_spec (B mo K0 : ℕ) (e : UE) (ans : Bool) (h : uDecideCMC B mo K0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec (fun e₀ ↦ (uDecideQ4MC B mo K0 e₀).orElse fun _ ↦ uDecideSHMC B mo K0 e₀)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦ by
      rcases orElse_some_T h' with h1 | h1
      · exact uDecideQ4MC_spec B mo K0 e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG'
      · exact uDecideSHMC_spec B mo K0 e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
