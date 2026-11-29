import RischTragerBronstein.Mixed.UnifiedSubE
import RischTragerBronstein.Computable.ResidueAnnihilator

/-!
# A radical of a polynomial of degree at most its order, after `s = 1/(x − r)`

For `yⁿ = p(x)` with `deg p ≤ n`, put `s = 1/(x − r)` and `z = y s`: then
`zⁿ = sⁿ p(r + 1/s) = h(s)`, the reversed polynomial of `p(x + r)`. A factor `(x − r)ᵏ` of `p`
disappears from `h`: `∛(x²(x+1))` becomes `z/s` with `z³ = 1 + s`, a squarefree radicand.

`uDecideInv`, `uDecideInv_spec`: the expression in `s` (variable `s`, derivation
`−(x − r)² d/dx`, the single node `z = root(h(s), n)` with the value `y s`) is decided by
`uDecideS`, and this is the decision for the original expression.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The polynomial expression with the coefficients `l`. -/
def ofPolyU : CPoly ℚ → UE
  | [] => .cst 0
  | a :: l => .add (.cst a) (.mul .x (ofPolyU l))

/-- The expression in `s = 1/(x − r)`: `x = r + 1/s`, the node `y` is `z/s`. -/
def invSig (r : ℚ) (y z : UE) : UE → Option UE
  | .x => some (.add (.cst r) (.inv .x))
  | .cst q => some (.cst q)
  | .add a b => (invSig r y z a).bind fun a' ↦ (invSig r y z b).map fun b' ↦ .add a' b'
  | .mul a b => (invSig r y z a).bind fun a' ↦ (invSig r y z b).map fun b' ↦ .mul a' b'
  | .neg a => (invSig r y z a).map .neg
  | .inv a => (invSig r y z a).map .inv
  | .root k a => if UE.root k a = y then some (.mul z (.inv .x)) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

section Val

variable {E : Type*} [Field E] [CharZero E]

lemma ofPolyU_val (x : E) (ρ : UE → E) : ∀ l : CPoly ℚ, UE.val x ρ (ofPolyU l) = P x l
  | [] => by simp [ofPolyU, UE.val, P_nil]
  | a :: l => by
    simp only [ofPolyU, UE.val, ofPolyU_val x ρ l]
    simp [P, toPoly_cons]

lemma P_append (t : E) (p q : CPoly ℚ) : P t (p ++ q) = P t p + t ^ p.length * P t q := by
  simp [P, toPoly_append]

lemma P_replicate_zero (t : E) : ∀ k : ℕ, P t (List.replicate k (0 : ℚ)) = 0
  | 0 => P_nil t
  | k + 1 => by
    have : P t (List.replicate (k + 1) (0 : ℚ)) = (0 : E) + t * P t (List.replicate k 0) := by
      simp [P, List.replicate_succ, toPoly_cons]
    rw [this, P_replicate_zero t k]
    ring

/-- The reversed polynomial: `rev(l)(t) · t = t^{len} · l(1/t)`. -/
lemma P_reverse (t : E) (ht : t ≠ 0) : ∀ l : CPoly ℚ,
    P t l.reverse * t = t ^ l.length * P t⁻¹ l
  | [] => by simp [P_nil]
  | a :: l => by
    have h1 : P t⁻¹ (a :: l) = (a : E) + t⁻¹ * P t⁻¹ l := by simp [P, toPoly_cons]
    have h2 : P t [a] = (a : E) := by simp [P, toPoly_cons]
    rw [List.reverse_cons, P_append, List.length_reverse, add_mul, P_reverse t ht l, h1, h2,
      List.length_cons]
    field_simp
    ring

/-- The shifted polynomial: `p(w + r)`. -/
lemma P_shift (w : E) (r : ℚ) (p : CPoly ℚ) : P w (compC p [r, 1]) = P (w + r) p := by
  unfold P
  rw [toPoly_compC, aeval_comp]
  congr 1
  simp [toPoly_cons]
  ring

lemma invSig_val (r : ℚ) (y z : UE) (x s : E) (ρ ρ' : UE → E) (hs0 : s ≠ 0)
    (hxs : (r : E) + s⁻¹ = x) (hy : UE.val x ρ y = UE.val s ρ' z * s⁻¹) :
    ∀ (m m' : UE), invSig r y z m = some m' → UE.val s ρ' m' = UE.val x ρ m
  | .x, m', h => by
    obtain rfl := Option.some.inj h
    simp only [UE.val]
    exact hxs
  | .cst q, m', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, m', h => by
    simp only [invSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, invSig_val r y z x s ρ ρ' hs0 hxs hy a a' ha,
      invSig_val r y z x s ρ ρ' hs0 hxs hy b b' hb]
  | .mul a b, m', h => by
    simp only [invSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, invSig_val r y z x s ρ ρ' hs0 hxs hy a a' ha,
      invSig_val r y z x s ρ ρ' hs0 hxs hy b b' hb]
  | .neg a, m', h => by
    simp only [invSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, invSig_val r y z x s ρ ρ' hs0 hxs hy a a' ha]
  | .inv a, m', h => by
    simp only [invSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, invSig_val r y z x s ρ ρ' hs0 hxs hy a a' ha]
  | .root k a, m', h => by
    simp only [invSig] at h
    split_ifs at h with hk
    obtain rfl := Option.some.inj h
    rw [hk, hy]
    rfl
  | .exp a, m', h => by simp [invSig] at h
  | .log a, m', h => by simp [invSig] at h
  | .atan a, m', h => by simp [invSig] at h

end Val

/-- **The expression in `s = 1/(x − r)`** for the radical `y = root(a, n)`, `a = p(x)` with
`deg p ≤ n`: the new node `z = root(h(s), n)` and the expression `−e(r + 1/s, z/s)/s²`. -/
def invRadE (r : ℚ) (n : ℕ) (a : UE) (p : CPoly ℚ) (e : UE) : Option (UE × UE) :=
  let L := compC p [r, 1]
  if L.length ≤ n + 1 then
    let z := UE.root n (ofPolyU (L ++ List.replicate (n + 1 - L.length) 0).reverse)
    (invSig r (.root n a) z e).map fun e' ↦ (z, .mul (.neg (.inv (.mul .x .x))) e')
  else none

/-- **The decision after `s = 1/(x − r)`**: the nodes of `e` are the radical `root(a, n)`, the
nodes of the new expression its image `z`; `uDecideS` on the new expression. -/
def uDecideInv (search : (α : Type) → (UCert → Option α) → Option α) (r : ℚ) (n : ℕ) (a e : UE) :
    Option Bool :=
  (polyOf a).bind fun p ↦
    (invRadE r n a p e).bind fun ze ↦
      if e.nodes.all (fun m ↦ decide (m = UE.root n a)) && decide (UE.root n a ∈ e.nodes) &&
          ze.2.nodes.all (fun m ↦ decide (m = ze.1)) && decide (ze.1 ∈ ze.2.nodes) then
        uDecideS search ze.2
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the realization in the variable `s`
/-- **`uDecideInv` is correct**, for every search. -/
theorem uDecideInv_spec (search : (α : Type) → (UCert → Option α) → Option α) (r : ℚ) (n : ℕ)
    (a e : UE) (ans : Bool) (h : uDecideInv search r n a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideInv at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, e''⟩, hze, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hen, hye⟩, hzn⟩, hze''⟩ := hchk
  unfold invRadE at hze
  dsimp only at hze
  split_ifs at hze with hlen
  obtain ⟨e', he', hpair⟩ := Option.map_eq_some_iff.mp hze
  obtain ⟨L, hL⟩ : ∃ L : CPoly ℚ, L = compC p [r, 1] := ⟨_, rfl⟩
  rw [← hL] at hlen he' hpair
  obtain ⟨hh, hhd⟩ : ∃ hh : CPoly ℚ, hh = (L ++ List.replicate (n + 1 - L.length) 0).reverse :=
    ⟨_, rfl⟩
  rw [← hhd] at he' hpair
  have hz : z = UE.root n (ofPolyU hh) := (congrArg Prod.fst hpair).symm
  have he'' : e'' = .mul (.neg (.inv (.mul .x .x))) e' := (congrArg Prod.snd hpair).symm
  -- `s = 1/(x − r)`
  have hxr : x - (r : E) ≠ 0 := by
    have := P_ne_zero hC x hx [-r, 1] (by simp [isZero])
    have e1 : P x [-r, 1] = x - (r : E) := by
      simp [P, toPoly_cons]
      ring
    rwa [e1] at this
  obtain ⟨s, hs⟩ : ∃ s : E, s = (x - (r : E))⁻¹ := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by rw [hs]; exact inv_ne_zero hxr
  have hsi : s⁻¹ = x - (r : E) := by rw [hs, inv_inv]
  have hxs : (r : E) + s⁻¹ = x := by rw [hsi]; ring
  obtain ⟨c, hc⟩ : ∃ c : E, c = -(x - (r : E)) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact neg_ne_zero.mpr (pow_ne_zero _ hxr)
  have hd : ∀ w : E, (rescale dE c).deriv w = c * w′ := fun w ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ w : E, (rescale dE c).deriv w = 0 → w ∈ Set.range (algebraMap Kc E) :=
    fun w hw ↦ by
      rw [hd] at hw
      exact hconst w ((mul_eq_zero.mp hw).resolve_left hc0)
  have hs1 : (rescale dE c).deriv s = 1 := by
    rw [hd, hs, Derivation.leibniz_inv]
    simp only [map_sub, hx, Differential.deriv_ratCast_L, sub_zero, smul_eq_mul, hc]
    field_simp
  -- the value of the new node: `y s`
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ ρ (.root n a) * s := ⟨_, rfl⟩
  have hyn := hR.1 n a hye
  rw [polyOf_val x ρ a p hp] at hyn
  have hPh : P s hh = s ^ n * P x p := by
    have h1 := P_reverse s hs0 (L ++ List.replicate (n + 1 - L.length) 0)
    rw [← hhd, List.length_append, List.length_replicate, P_append, P_replicate_zero, mul_zero,
      add_zero, hsi, hL, P_shift, sub_add_cancel,
      show (compC p [r, 1]).length + (n + 1 - (compC p [r, 1]).length) = n + 1 from by
        rw [← hL]; omega, pow_succ] at h1
    exact mul_right_cancel₀ hs0 (by rw [h1]; ring)
  have hzv : UE.val s ρ' z = ρ (.root n a) * s := by rw [hz, hρ']; rfl
  have hR' : @Realizes E _ _ (rescale dE c) s ρ' e'' := by
    refine ⟨fun k b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_,
      fun q hn hq Pp hPp ↦ ?_⟩
    · have hkz := hzn _ hn
      rw [hz] at hkz
      injection hkz with hk hb
      subst hk hb
      rw [ofPolyU_val, hPh, hρ', mul_pow, hyn]
      ring
    · have hkz := hzn _ hn
      rw [hz] at hkz
      cases hkz
    · have hkz := hzn _ hn
      rw [hz] at hkz
      cases hkz
    · have hkz := hzn _ hn
      rw [hz] at hkz
      cases hkz
    · have hkz := hzn _ hn
      rw [hz] at hkz
      cases hkz
  have hG' : Gen Kc s ρ' e'' := by
    intro w
    refine (adjoin_le_iff.mpr ?_) (hG w)
    have hsM : s ∈ adjoin Kc (insert s (ρ' '' {t | t ∈ e''.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    have hzM : ρ (.root n a) * s ∈ adjoin Kc (insert s (ρ' '' {t | t ∈ e''.nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨z, hze'', by rw [hρ']⟩)
    rintro v (rfl | ⟨m, hm, rfl⟩)
    · rw [← hxs]
      refine add_mem ?_ (inv_mem hsM)
      rw [← map_ratCast (algebraMap Kc E) r]
      exact IntermediateField.algebraMap_mem _ _
    · rw [hen m hm]
      have : ρ (.root n a) = ρ (.root n a) * s * s⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hs0, mul_one]
      rw [this]
      exact mul_mem hzM (inv_mem hsM)
  have hval' : UE.val s ρ' e' = UE.val x ρ e :=
    invSig_val r (.root n a) z x s ρ ρ' hs0 hxs
      (by rw [hzv, mul_assoc, mul_inv_cancel₀ hs0, mul_one]; rfl) e e' (by rw [hz]; exact he')
  have hval : UE.val s ρ' e'' = c * UE.val x ρ e := by
    rw [he'']
    show -(s * s)⁻¹ * UE.val s ρ' e' = _
    rw [hval', hc, mul_inv, hsi]
    ring
  have key := @uDecideS_spec Kc E _ _ _ _ (rescale dE c) hDA _ _ search e'' ans h hC hconst' s ρ'
    hs1 hR' hG'
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

end Uni
