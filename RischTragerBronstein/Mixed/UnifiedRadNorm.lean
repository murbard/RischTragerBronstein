import RischTragerBronstein.Mixed.UnifiedInv
import RischTragerBronstein.Mixed.UnifiedHalf

/-!
# A radical of a rational function, normalized

`y = root(a, n)` with `a = N/D`. For polynomials `r₀`, `sn`, `sd` with `N sdⁿ = D r₀ snⁿ` (in
practice `N Dⁿ⁻¹ = r₀ snⁿ`, `sd = D`, `r₀` free of `n`-th powers), the element
`w = y sd/sn` of the field satisfies `wⁿ = r₀` and generates the same field. The expression with
`y ↦ w sn/sd` has the radical `root(r₀, n)` of a polynomial, and `uDecideS` decides it
(`uDecideRN_spec`): `1/√(1 + cos² x)` read in `tan(x/2)` has the radicand
`(2 + 2u⁴)/(1 + u²)²`, normalized to `√(2 + 2u⁴)·(1 + u²)/(1 + u²)²`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `y ↦ t` (`y` the only node). -/
def rnSig (y t : UE) : UE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add a b => (rnSig y t a).bind fun a' ↦ (rnSig y t b).map fun b' ↦ .add a' b'
  | .mul a b => (rnSig y t a).bind fun a' ↦ (rnSig y t b).map fun b' ↦ .mul a' b'
  | .neg a => (rnSig y t a).map .neg
  | .inv a => (rnSig y t a).map .inv
  | .root k a => if UE.root k a = y then some t else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma ofPolyU_nodes : ∀ l : CPoly ℚ, (ofPolyU l).nodes = []
  | [] => rfl
  | a :: l => by simp [ofPolyU, UE.nodes, ofPolyU_nodes l]

section Val

variable {E : Type*} [Field E] (x : E) (ρ ρ' : UE → E) (y t : UE)

lemma rnSig_val (ht : UE.val x ρ' t = ρ y) :
    ∀ (m m' : UE), rnSig y t m = some m' → UE.val x ρ' m' = UE.val x ρ m
  | .x, m', h => by obtain rfl := Option.some.inj h; rfl
  | .cst q, m', h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, m', h => by
    simp only [rnSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rnSig_val ht a a' ha, rnSig_val ht b b' hb]
  | .mul a b, m', h => by
    simp only [rnSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rnSig_val ht a a' ha, rnSig_val ht b b' hb]
  | .neg a, m', h => by
    simp only [rnSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rnSig_val ht a a' ha]
  | .inv a, m', h => by
    simp only [rnSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rnSig_val ht a a' ha]
  | .root k a, m', h => by
    simp only [rnSig] at h
    split_ifs at h with hk
    obtain rfl := Option.some.inj h
    rw [ht, ← hk]
    rfl
  | .exp _, m', h => by simp [rnSig] at h
  | .log _, m', h => by simp [rnSig] at h
  | .atan _, m', h => by simp [rnSig] at h

end Val

/-- `qⁿ` as a list polynomial. -/
def cpowN (q : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => CPoly.mul (cpowN q k) q

lemma P_cpowN {E : Type*} [Field E] [CharZero E] (x : E) (q : CPoly ℚ) :
    ∀ k : ℕ, P x (cpowN q k) = P x q ^ k
  | 0 => by simp [cpowN, P, CPoly.toPoly]
  | k + 1 => by rw [cpowN, P_mul, P_cpowN x q k, pow_succ]

/-- The new radical and the factor: `y = root(r₀, n) · sn/sd`. -/
def rnT (n : ℕ) (r₀ sn sd : CPoly ℚ) : UE :=
  .mul (.root n (ofPolyU r₀)) (.mul (ofPolyU sn) (.inv (ofPolyU sd)))

/-- **The decision after the normalization of the radical `root(a, n)`**, `a = N/D`, with the
certificate `r₀`, `sn`, `sd`. -/
def uDecideRN (search : UE → (α : Type) → (UCert → Option α) → Option α) (n : ℕ)
    (r₀ sn sd : CPoly ℚ) (a e : UE) : Option Bool :=
  (ratOf a).bind fun ND ↦
    (rnSig (.root n a) (rnT n r₀ sn sd) e).bind fun e' ↦
      if decide (0 < n) && !CPoly.isZero ND.2 && !CPoly.isZero sn && !CPoly.isZero sd &&
          CPoly.isZero (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
            (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) &&
          e.nodes.all (fun m ↦ decide (m = .root n a)) && decide (UE.root n a ∈ e.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = .root n (ofPolyU r₀))) &&
          decide (UE.root n (ofPolyU r₀) ∈ e'.nodes) then
        uDecideS (search e') e'
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the new radical
/-- **`uDecideRN` is correct**, for every search. -/
theorem uDecideRN_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (n : ℕ)
    (r₀ sn sd : CPoly ℚ) (a e : UE) (ans : Bool) (h : uDecideRN search n r₀ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRN at h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hD0⟩, hsn0⟩, hsd0⟩, hid⟩, hen⟩, hmem⟩, he'n⟩, hmem'⟩ := hchk
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 := fun q hq ↦
    P_ne_zero hC x hx q hq
  have hA : UE.val x ρ a = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a ND hND
  obtain ⟨r, hr⟩ : ∃ r : E, r = ρ (.root n a) := ⟨_, rfl⟩
  have hrn : r ^ n = P x ND.1 / P x ND.2 := by rw [hr, ← hA]; exact hR.1 n a hmem
  have hPD := hP _ hD0
  have hPsn := hP _ hsn0
  have hPsd := hP _ hsd0
  have hidP : P x ND.1 * P x sd ^ n = P x ND.2 * (P x r₀ * P x sn ^ n) := by
    have h0 := (CPoly.isZero_iff _).mp hid
    have : P x (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
        (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) = 0 := by unfold P; rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_mul, P_cpowN, P_cpowN] at this
    exact sub_eq_zero.mp this
  obtain ⟨w, hw⟩ : ∃ w : E, w = r * P x sd / P x sn := ⟨_, rfl⟩
  have hwn : w ^ n = P x r₀ := by
    rw [hw, div_pow, mul_pow, hrn]
    field_simp
    linear_combination hidP
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ w := ⟨_, rfl⟩
  have hvP : ∀ q : CPoly ℚ, UE.val x ρ' (ofPolyU q) = P x q := fun q ↦ ofPolyU_val x ρ' q
  have ht : UE.val x ρ' (rnT n r₀ sn sd) = ρ (.root n a) := by
    show ρ' _ * (UE.val x ρ' (ofPolyU sn) * (UE.val x ρ' (ofPolyU sd))⁻¹) = _
    rw [hvP, hvP, hρ', ← hr, hw]
    field_simp
  have hval : UE.val x ρ' e' = UE.val x ρ e := rnSig_val x ρ ρ' _ _ ht e e' he'
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun q hn' ↦ ?_⟩
    · have := he'n _ hn'
      injection this with h1 h2
      subst h1 h2
      rw [hvP, hρ']
      exact hwn
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
  have hG' : Gen Kc x ρ' e' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hxM : x ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    have hwM : w ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨_, hmem', by rw [hρ']⟩)
    have hqM : ∀ q : CPoly ℚ, P x q ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) := by
      intro q
      rw [← hvP q]
      exact val_mem_of_nodes x ρ' _ hxM (ofPolyU q) (by rw [ofPolyU_nodes]; intro n hn; cases hn)
    rintro v (rfl | ⟨m, hm, rfl⟩)
    · exact hxM
    · rw [hen m hm, ← hr]
      have : r = w * P x sn / P x sd := by rw [hw]; field_simp
      rw [this]
      exact div_mem (mul_mem hwM (hqM sn)) (hqM sd)
  have key := uDecideS_spec (search e') e' ans h hC hconst x ρ' hx hR' hG'
  rw [hval] at key
  exact key

/-- **`uDecideS`, then the normalized radical** with the certificate `cert e`
(`(n, r₀, sn, sd, a)`). -/
def uDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (uDecideS (search e) e).orElse fun _ ↦
    (cert e).bind fun c ↦ uDecideRN search c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 e

/-- **`uDecideX` is correct**, for every search and every certificate function. -/
theorem uDecideX_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideX search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideX at h
  rcases h1 : uDecideS (search e) e with _ | b
  · rw [h1] at h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp (by simpa using h)
    exact uDecideRN_spec search _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact uDecideS_spec (search e) e b h1 hC hconst x ρ hx hR hG

/-- **`hDecideG` with `uDecideX`.** -/
def hDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : TE) : Option Bool :=
  hDecideG (uDecideX search cert) e

/-- **`hDecideX` is correct**: in every differential field generated over its constants by `x`
(`x′ = 1`), `S`, `C` with `S′ = C`, `C′ = −S`, `S² + C² = 1`, and the values of the nodes. -/
theorem hDecideX_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : TE)
    (ans : Bool) (h : hDecideX search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  hDecideG_spec (uDecideX search cert)
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideX_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG') e ans h hC hconst x S C ρ hx
    hS hCd hSC hR hG

end Uni
