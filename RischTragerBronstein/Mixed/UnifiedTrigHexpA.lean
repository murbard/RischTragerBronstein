import RischTragerBronstein.Mixed.UnifiedTrigHexp

/-!
# Sines and cosines over a tower of height 3 in the variable `v = e^{αx}`

`UnifiedTrigHexp.lean` reads `cos(eˣ) cos x` in the variable `v = eˣ`. Here the variable is any
exponential node `v = exp(α x + β)`, `α` a non-zero rational number: `cos(e^{−x}) cos x`,
`cos(e^{2x}) sin x`, `e^{−x} cos(e^{−x}) sin(3x)`. With the derivation `(α v)⁻¹ d/dx`,

    w = exp(c₀ + c x):  w′ = ((c/α)/v) w   (the power `v^{c/α}`),      τ = exp(a(v)):  τ′ = a′(v) τ,

the shape `expHexp` of `Tower.decide3` over `ℚ(i)(v)`, and `α x` is a logarithm of `v` over that
field (`Tower.decide3_expHexp_log`). In particular `cos(e^{−x}) cos x` needs no second
hyperexponential (`hexpHexp`): in `v = e^{−x}` the argument `e^{−x}` is the variable itself.

* `Uni.ehForA`, `Uni.ehDecideA` (`ehForA_spec`, `ehDecideA_spec`, `ehDecideA_ok`);
* **`Uni.tDecideEHA`** (`tDecideEHA_spec`): `runTrigN ehDecideA` under the gate `invOKA`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace UE

/-- A polynomial in `v`, the value of the node `nv`, with coefficients in `ℚ(κ)`, `κ` the node
`rκ`; no `x` outside `nv`. -/
def polyKvN (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ nv : UE) :
    UE → Option (CPoly (NFC.NF f))
  | .x => none
  | .cst q => some [((q : ℚ) : NFC.NF f)]
  | .add a b =>
    (polyKvN f rκ nv a).bind fun p ↦ (polyKvN f rκ nv b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b =>
    (polyKvN f rκ nv a).bind fun p ↦ (polyKvN f rκ nv b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyKvN f rκ nv a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyKvN f rκ nv a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .root n a => if UE.root n a = rκ then some [NFC.mk f [0, 1]] else none
  | .exp a => if UE.exp a = nv then some [0, 1] else none
  | .log _ => none
  | .atan _ => none

/-- The tree over the atoms `0 ↦ nv`, `1 ↦ n₁`, `2 ↦ n₂`, `3 ↦ κ`; no `x` outside `nv`. -/
def toMEvN (rκ nv n₁ n₂ : UE) : UE → Option ME
  | .x => none
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEvN rκ nv n₁ n₂ a).bind fun a' ↦ (toMEvN rκ nv n₁ n₂ b).bind fun b' ↦
      some (ME.add a' b')
  | .mul a b =>
    (toMEvN rκ nv n₁ n₂ a).bind fun a' ↦ (toMEvN rκ nv n₁ n₂ b).bind fun b' ↦
      some (ME.mul a' b')
  | .neg a => (toMEvN rκ nv n₁ n₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEvN rκ nv n₁ n₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 3) else none
  | .exp a =>
    if UE.exp a = nv then some (ME.atom 0)
    else if UE.exp a = n₁ then some (ME.atom 1)
    else if UE.exp a = n₂ then some (ME.atom 2)
    else none
  | .log _ => none
  | .atan _ => none

lemma polyKvN_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (rκ nv : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ rκ) :
    ∀ (a : UE) (p : CPoly (NFC.NF f)), polyKvN f rκ nv a = some p →
      val x ρ a = eval₂ ι (ρ nv) (toPoly p)
  | .x, p, h => by cases h
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyKvN_val x ρ f rκ nv ι hι a p₁ h₁, polyKvN_val x ρ f rκ nv ι hι b p₂ h₂,
      toPoly_add, eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyKvN_val x ρ f rκ nv ι hι a p₁ h₁, polyKvN_val x ρ f rκ nv ι hι b p₂ h₂,
      toPoly_mul, eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyKvN_val x ρ f rκ nv ι hι a p₁ h₁, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      rw [val, polyKvN_val x ρ f rκ nv ι hι a p₁ h₁, ← toPoly_trim p₁, hc]
      simp [CPoly.toPoly]
    · cases h
  | .root n a, p, h => by
    by_cases hr : UE.root n a = rκ
    · rw [polyKvN, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [val, hr, ← hι]
      simp [CPoly.toPoly]
    · rw [polyKvN, if_neg hr] at h
      cases h
  | .exp a, p, h => by
    by_cases ha : UE.exp a = nv
    · rw [polyKvN, if_pos ha] at h
      obtain rfl := Option.some.inj h
      rw [val, ha]
      simp [CPoly.toPoly]
    · rw [polyKvN, if_neg ha] at h
      cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

lemma toMEvN_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rκ nv n₁ n₂ : UE) (g : ℕ → E)
    (h0 : g 0 = ρ nv) (h1 : g 1 = ρ n₁) (h2 : g 2 = ρ n₂) (h3 : g 3 = ρ rκ) :
    ∀ (e : UE) (t : ME), toMEvN rκ nv n₁ n₂ e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by cases h
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvN_val x ρ rκ nv n₁ n₂ g h0 h1 h2 h3 a a' h₁,
      toMEvN_val x ρ rκ nv n₁ n₂ g h0 h1 h2 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvN_val x ρ rκ nv n₁ n₂ g h0 h1 h2 h3 a a' h₁,
      toMEvN_val x ρ rκ nv n₁ n₂ g h0 h1 h2 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvN_val x ρ rκ nv n₁ n₂ g h0 h1 h2 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvN_val x ρ rκ nv n₁ n₂ g h0 h1 h2 h3 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = rκ
    · rw [toMEvN, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h3]
    · rw [toMEvN, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases ha : UE.exp a = nv
    · rw [toMEvN, if_pos ha] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, ha, h0]
    · rw [toMEvN, if_neg ha] at h
      by_cases h1' : UE.exp a = n₁
      · rw [if_pos h1'] at h
        obtain rfl := Option.some.inj h
        rw [ME.ev, UE.val, h1', h1]
      · rw [if_neg h1'] at h
        by_cases h2' : UE.exp a = n₂
        · rw [if_pos h2'] at h
          obtain rfl := Option.some.inj h
          rw [ME.ev, UE.val, h2', h2]
        · rw [if_neg h2'] at h
          cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

end UE

/-- **The decision in `ℚ(i)(v)(w)(τ)`**, `v = exp av` with `av = β + α x` (`α` rational, not
zero), `w = exp a1` with `a1 = c₀ + c x` (`w′ = ((c/α)/v) w` for the derivation
`(α v)⁻¹ d/dx`), `τ = exp b` with `b ∈ ℚ(i)[v]`: the nodes of the expression are
`i = root(−1, 2)`, `exp av`, `exp a1`, `exp b`, and `x` occurs only in `exp av`. The integrand
in the variable `v` is `e/(α v)`. -/
def ehForA (av a1 b : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp a1, .exp b] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (polyK fIae UT.kap a1).bind fun p ↦
      (polyKvN fIae UT.kap (.exp av) b).bind fun a ↦
        match trim pv, trim p with
        | [_, α], [_, c] =>
          let r : ℚ := α.1.getD 0 0
          if α = ((r : ℚ) : NFC.NF fIae) ∧ r ≠ 0 then
            if (Tower.Tower3Spec.expHexp [c / α] [0, 1] [-(c / α), 1] a).certs then
              (toMEvN UT.kap (.exp av) (.exp a1) (.exp b) e).map fun t ↦
                Tower.decide3 (.expHexp [c / α] [0, 1] [-(c / α), 1] a)
                  (fun _ ↦ NFC.mk fIae [0, 1])
                  (ME.mul (ME.mul (ME.cst (1 / r)) (ME.inv (ME.atom 0))) t)
            else none
          else none
        | _, _ => none
    else none
  else none

/-- The first answer of a list. -/
def firstAns : List (Option Bool) → Option Bool
  | [] => none
  | some b :: _ => some b
  | none :: l => firstAns l

lemma firstAns_mem : ∀ (l : List (Option Bool)) (b : Bool), firstAns l = some b → some b ∈ l
  | [], _, h => by cases h
  | some b' :: _, b, h => by
    obtain rfl := Option.some.inj h
    exact List.mem_cons_self ..
  | none :: l, b, h => List.mem_cons_of_mem _ (firstAns_mem l b h)

/-- **`i`, a variable `exp(α x + β)`, a power `exp(c x)` and `exp(a(v))`** (`ehForA`, with the
three exponential nodes in every order). -/
def ehDecideA (e : UE) : Option Bool :=
  match expNodes e with
  | [.exp a, .exp b, .exp c] =>
    firstAns [ehForA a b c e, ehForA a c b e, ehForA b a c e, ehForA b c a e, ehForA c a b e,
      ehForA c b a e]
  | _ => none

/-- The denominators are monomials in the nodes, or expressions in one exponential of an
expression without node (the variable `v`): the gate of `tDecideEHA` (as `invOK`). -/
def invOKA : UE → Bool
  | .add a b => invOKA a && invOKA b
  | .mul a b => invOKA a && invOKA b
  | .neg a => invOKA a
  | .inv a =>
    (isMono a || (decide (a.nodes.dedup.length ≤ 1) && a.nodes.all fun s ↦
      match s with
      | .exp u => u.nodes.isEmpty
      | _ => false)) && invOKA a
  | _ => true

/-- **Sines and cosines of several arguments over `exp(α x + β)`** (`cos(e^{−x}) cos x`):
`runTrigN` with `ehDecideA`, under the gate `invOKA`. -/
def tDecideEHA (bs : List UE) (e : UTN) : Option Bool :=
  if invOKA (e.read bs) then runTrigN ehDecideA bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the rescaled derivation, then the number field `ℚ(i)` as a field of constants
theorem ehForA_spec (av a1 b e : UE) (ans : Bool) (h : ehForA av a1 b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold ehForA at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i α0 α c0 c htrimv htrim
    obtain ⟨r, hrdef⟩ : ∃ r : ℚ, r = α.1.getD 0 0 := ⟨_, rfl⟩
    simp only [← hrdef] at h
    split_ifs at h with hα hcert
    obtain ⟨hαr, hr0⟩ := hα
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    -- `i`
    have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) :=
      hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
    have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
    have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
      simp [fIae, CPoly.toPoly]
      push_cast at hκn
      linear_combination hκn
    obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
    have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
    have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
    -- the three exponentials
    have hV := hR.2.1 av (hmem _ (by simp))
    have hW := hR.2.1 a1 (hmem _ (by simp))
    have hT := hR.2.1 b (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV
    have hrE : ((r : ℚ) : E) ≠ 0 := Rat.cast_ne_zero.mpr hr0
    have hrE' : (((r : ℚ) : E))′ = 0 := deriv_ratCast_L r
    have hια : ι α = ((r : ℚ) : E) := by rw [hαr, map_ratCast]
    have hvd : (UE.val x ρ av)′ = ((r : ℚ) : E) := by
      rw [polyK_val x ρ fIae UT.kap ι hιg av pv hpv, deriv_eval₂_const ι hιc x hx,
        ← toPoly_trim pv, htrimv, ← hια]
      simp [CPoly.toPoly]
    have hV1 : V′ = ((r : ℚ) : E) * V := by rw [hV.1, hvd]
    have hV0 := hV.2
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (((r : ℚ) : E) * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero hrE hV0)
    -- the derivation `(α v)⁻¹ d/dx`
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
      @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
        change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
        rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
          hC k, map_zero, mul_zero])
    have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 →
        z ∈ Set.range (algebraMap Kc E) := fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero hrE hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = ((r : ℚ) : E) * x := ⟨_, rfl⟩
    have hθ : (rescale dE φ).deriv θ = V⁻¹ := by
      rw [hd, hθdef, Derivation.leibniz, hrE', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
    -- `w = exp(c₀ + c x)`
    have hav := polyK_val x ρ fIae UT.kap ι hιg a1 p hp
    have hder : (UE.val x ρ a1)′ = ι c := by
      rw [hav, deriv_eval₂_const ι hιc x hx, ← toPoly_trim p, htrim]
      simp [CPoly.toPoly]
    have hW1 : (rescale dE φ).deriv (ρ (.exp a1)) =
        eval₂ ι V (toPoly [c / α]) / eval₂ ι V (toPoly [0, 1]) * ρ (.exp a1) := by
      rw [hd, hW.1, hder]
      have e1 : eval₂ ι V (toPoly [c / α]) = ι c / ((r : ℚ) : E) := by
        simp [CPoly.toPoly, hια]
      have e2 : eval₂ ι V (toPoly ([0, 1] : CPoly (NFC.NF fIae))) = V := by
        simp [CPoly.toPoly]
      rw [e1, e2, hφdef]
      field_simp
    -- `τ = exp(a(v))`
    have hbv := polyKvN_val x ρ fIae UT.kap (.exp av) ι hιg b a ha
    rw [← hVdef] at hbv
    have hT1 : (rescale dE φ).deriv (ρ (.exp b)) =
        eval₂ ι V (derivative (toPoly a)) * ρ (.exp b) := by
      have h1 := @deriv_eval₂_const _ E _ _ (rescale dE φ) ι hιc' V hu (toPoly a)
      rw [← h1, hd, hd, hT.1, hbv]
      ring
    have gen : ∀ z : E, z ∈ adjoin Kc
        (insert θ ({V, ρ (.exp a1), ρ (.exp b)} : Set E)) := fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · have hθm : θ ∈ adjoin Kc (insert θ ({V, ρ (.exp a1), ρ (.exp b)} : Set E)) :=
          subset_adjoin Kc _ (Or.inl rfl)
        have hxe : w = (((r : ℚ) : E))⁻¹ * θ := by
          rw [hθdef]
          field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show ((((r : ℚ) : E))⁻¹)′ = 0 by
          rw [Derivation.leibniz_inv, hrE', smul_zero])
        rw [← hk]
        exact mul_mem (IntermediateField.algebraMap_mem _ k) hθm
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact IntermediateField.algebraMap_mem _ k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rw [← hVdef]
            exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
            · rw [List.mem_singleton.mp h4]
              exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr rfl)))
    letI : Differential (NFC.NF fIae) := ⟨0⟩
    have key := Tower.decide3_expHexp_log (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (dE := rescale dE φ) (hDA := hDA') (fun _ ↦ rfl) [c / α] [0, 1] [-(c / α), 1] a hcert
      hC hconst' ι V (ρ (.exp a1)) (ρ (.exp b)) θ hιc' hu hW1 hT1 hW.2 hT.2 hθ gen
      (fun _ ↦ NFC.mk fIae [0, 1])
      (ME.mul (ME.mul (ME.cst (1 / r)) (ME.inv (ME.atom 0))) t)
    have htv := toMEvN_val x ρ UT.kap (.exp av) (.exp a1) (.exp b)
      (Tower.envEE ι V (ρ (.exp a1)) (ρ (.exp b)) fun _ ↦ NFC.mk fIae [0, 1])
      hVdef rfl rfl hιg e t ht
    have hval : (ME.mul (ME.mul (ME.cst (1 / r)) (ME.inv (ME.atom 0))) t).ev
        (Tower.envEE ι V (ρ (.exp a1)) (ρ (.exp b)) fun _ ↦ NFC.mk fIae [0, 1]) =
        φ * UE.val x ρ e := by
      rw [← htv, hφdef]
      show ((1 / r : ℚ) : E) * V⁻¹ * _ = _
      push_cast
      field_simp
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

/-- **`ehDecideA` is correct** (the shape of `uDecideS_spec`). -/
theorem ehDecideA_spec (e : UE) (ans : Bool) (h : ehDecideA e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold ehDecideA at h
  split at h
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;>
      exact ehForA_spec _ _ _ e ans h1.symm hC hconst x ρ hx hR hG
  · cases h

theorem ehDecideA_ok : UOK ehDecideA :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    ehDecideA_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines over a tower of height 3 through `v = exp(α x + β)`**: an answer of
`tDecideEHA` is the decision, in every differential field generated over its constants by `x`,
the values `S j`, `C j` of the sines and the cosines of the arguments `bⱼ`
(`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values of the other nodes; the
reading through `exp(i bⱼ)`, the change of variable and the subfield are inside the theorem. -/
theorem tDecideEHA_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideEHA bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideEHA at h
  split_ifs at h
  exact runTrigN_spec ehDecideA ehDecideA_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

end Uni
