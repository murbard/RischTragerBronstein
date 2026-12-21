import RischTragerBronstein.Mixed.KumSearch
import RischTragerBronstein.Mixed.UnifiedConstCurve

/-!
# A radical curve twisted by a constant: `yⁿ = p(x)` read on `(κ y)ⁿ = λ p(x)` (a191)

`(2x² + 2x − 1)(3x⁴ − x³ − x² − 3x + 1)^{1/4}` (survey174 `g018`): `n = deg p = 4`, four places at
infinity with ordinates `y/x → iᵏ 3^{1/4}`, and residues there. The front end `supMobFrontA`
moves a root of `p` to infinity and then needs, in one number field, that root, `i`, and
`3^{1/4}` for the ordinates of the poles: degree `32`. But the ordinates are irrational only
because of the leading coefficient: on the twisted curve `y₁⁴ = 27 p(x)`, `y₁ = 27^{1/4} y`, the
leading coefficient is `3⁴` and the places at infinity are defined over `ℚ(i)`; the field of a
root and `i` (degree `8`) is enough. The integrand `R(x) y` is `27^{-1/4} R(x) y₁`: a constant
multiple.

* `EE.wt`: an expression homogeneous of weight `w` in `y`; **`evRaw_wt`**:
  `e(x, κ y) = κ^w e(x, y)`.
* `twistRN R lam Mk`: for a tree `t` homogeneous in `y`, the decision `R n (lam · p) t` on the
  twisted curve, when `Mk` is irreducible with a root `θ`, `θⁿ = lam` (checked in `ℚ[θ]/(Mk)`).
  **`rawSoundN_twist`**: `RawSoundN R → RawSoundN (twistRN R lam Mk)`. Proof: a realization of
  `yⁿ = p` is pushed into a finite extension whose constants contain `κ = θ` (`MTower.exists_nf`:
  the same elementary integrability); there `(x, κ y)` generates the same field and realizes the
  twisted curve, and `t(x, κ y) = κ^w t(x, y)` is a constant multiple.
* `certTwN B`: `lam = lcⁿ⁻¹` (the twisted leading coefficient is `lcⁿ`), the field of `ζₙ`, the
  ordinates of the rational poles and a root of `p` (`KS.rootField`, untrusted), the Möbius
  front end `supMob` there. **`rawSoundN_certTw`**.
* `Uni.uDecideTw191`, **`Uni.uDecideTw191_spec`**, `Uni.uDecideTw191_ok : UOK uDecideTw191`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- The weight in `y` of a homogeneous expression (`none`: not homogeneous by this reading). -/
def _root_.Curves.MT.Front.EE.wt : EE → Option ℤ
  | EE.x => some 0
  | EE.y => some 1
  | EE.cst _ => some 0
  | EE.add a b =>
    match a.wt, b.wt with
    | some u, some v => if u = v then some u else none
    | _, _ => none
  | EE.mul a b =>
    match a.wt, b.wt with
    | some u, some v => some (u + v)
    | _, _ => none
  | EE.neg a => a.wt
  | EE.inv a => a.wt.map fun u ↦ -u
  | EE.exp _ => none
  | EE.log _ => none

/-- **A homogeneous expression at `(x, κ y)`.** -/
lemma evRaw_wt {M : Type*} [Field M] (x y κ : M) (hκ : κ ≠ 0) :
    ∀ (t : EE) (w : ℤ), t.wt = some w → evRaw x (κ * y) t = κ ^ w * evRaw x y t
  | EE.x, w, h => by
    obtain rfl : (0 : ℤ) = w := Option.some.inj h
    simp [evRaw]
  | EE.y, w, h => by
    obtain rfl : (1 : ℤ) = w := Option.some.inj h
    simp [evRaw]
  | EE.cst c, w, h => by
    obtain rfl : (0 : ℤ) = w := Option.some.inj h
    simp [evRaw]
  | EE.add a b, w, h => by
    simp only [EE.wt] at h
    rcases ha : a.wt with _ | u
    · rw [ha] at h; cases h
    rcases hb : b.wt with _ | v
    · rw [ha, hb] at h; cases h
    rw [ha, hb] at h
    simp only [] at h
    split_ifs at h with huv
    obtain rfl := Option.some.inj h
    subst huv
    simp only [evRaw, evRaw_wt x y κ hκ a u ha, evRaw_wt x y κ hκ b u hb, mul_add]
  | EE.mul a b, w, h => by
    simp only [EE.wt] at h
    rcases ha : a.wt with _ | u
    · rw [ha] at h; cases h
    rcases hb : b.wt with _ | v
    · rw [ha, hb] at h; cases h
    rw [ha, hb] at h
    obtain rfl := Option.some.inj h
    simp only [evRaw, evRaw_wt x y κ hκ a u ha, evRaw_wt x y κ hκ b v hb, zpow_add₀ hκ]
    ring
  | EE.neg a, w, h => by
    simp only [evRaw, evRaw_wt x y κ hκ a w h, mul_neg]
  | EE.inv a, w, h => by
    simp only [EE.wt] at h
    obtain ⟨u, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [evRaw, evRaw_wt x y κ hκ a u ha, mul_inv, zpow_neg]
  | EE.exp _, w, h => by cases h
  | EE.log _, w, h => by cases h

/-- A non-zero constant factor does not change elementary integrability. -/
lemma hei_const_mul_iff {F : Type u} [Field F] [Differential F] [CharZero F]
    (k : constants F) (hk : k ≠ 0) (f : F) :
    HasElementaryIntegral ((k : F) * f) ↔ HasElementaryIntegral f := by
  have hk0 : (k : F) ≠ 0 := fun h ↦ hk (Subtype.ext h)
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul (k : F) k.2⟩
  have h2 := h.const_mul ((k⁻¹ : constants F) : F) (k⁻¹).2
  have e : ((k⁻¹ : constants F) : F) * ((k : F) * f) = f := by
    have : ((k⁻¹ : constants F) : F) * (k : F) = 1 := by
      have := congrArg (fun z : constants F ↦ (z : F)) (inv_mul_cancel₀ hk)
      simpa using this
    rw [← mul_assoc, this, one_mul]
  rwa [e] at h2

/-- **The decision on the twisted curve** `(κ y)ⁿ = lam · p(x)`, `κⁿ = lam`, for a tree
homogeneous in `y`. -/
def twistRN (R : ℕ → CPoly ℚ → EE → Option Bool) (lam : ℚ) (Mk : CPoly ℚ) (n : ℕ) (p : CPoly ℚ)
    (t : EE) : Option Bool :=
  if hM : Kron.irredQ Mk = true then
    haveI : Fact (Irreducible (toPoly Mk)) := ⟨Kron.irredQ_sound Mk hM⟩
    if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
        t.wt.isSome && (comp (kumC n p) t.nodesOf (ksOf (kumC n p) t) 0 t).isSome &&
        decide ((NFC.mk Mk [0, 1] : NF Mk) ^ n = ((lam : ℚ) : NF Mk)) && decide (lam ≠ 0) then
      R n (smul lam p) t
    else none
  else none

set_option maxHeartbeats 1600000 in
-- instances on the extension
/-- **The twist is sound.** -/
theorem rawSoundN_twist (R : ℕ → CPoly ℚ → EE → Option Bool) (hR : RawSoundN.{u} R) (lam : ℚ)
    (Mk : CPoly ℚ) : RawSoundN.{u} (twistRN R lam Mk) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold twistRN at h
  split_ifs at h with hM hok
  haveI : Fact (Irreducible (toPoly Mk)) := ⟨Kron.irredQ_sound Mk hM⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, hwt⟩, hcomp⟩, hκ⟩, hlam⟩ := hok
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hwt
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcomp
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  obtain ⟨T, hn0, hTx, hTy, hg⟩ := exists_mtower_of_raw hC hconst x y hx n hn p hsq hdeg hy hgen
    (ksOf (kumC n p) t)
  obtain ⟨L', _, _, _, T', ι, hn', hgen', hiff⟩ := T.exists_nf hn0 hg Mk
  have e1 : evRaw x y t = T.ev 0 c := by
    rw [comp_spec (kumC n p) T t.nodesOf 0 T.mixHyp_zero.tr t c hc, evE_eq_evRaw T _ t hnf, hTx,
      hTy]
  have e2 : T'.ev 0 c = evRaw T'.S.x T'.S.y t := by
    rw [comp_spec (kumC n p) T' t.nodesOf 0 T'.mixHyp_zero.tr t c hc, evE_eq_evRaw T' _ t hnf]
  rw [e1, hiff c, e2]
  set κ : constants L' := ι (NFC.mk Mk [0, 1]) with hκdef
  have hκn : κ ^ n = ((lam : ℚ) : constants L') := by
    rw [hκdef, ← map_pow, hκ, map_ratCast]
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hκn
    exact hlam (by exact_mod_cast hκn.symm)
  have hκL : (κ : L') ≠ 0 := fun h0 ↦ hκ0 (Subtype.ext h0)
  have hy' : ((κ : L') * T'.S.y) ^ n =
      aeval T'.S.x ((toPoly (smul lam p)).map (algebraMap ℚ (constants L'))) := by
    have hκnL : (κ : L') ^ n = ((lam : ℚ) : L') := by
      have := congrArg (fun z : constants L' ↦ (z : L')) hκn
      simpa using this
    rw [mul_pow, kumC_hy n hn p T', hκnL, toPoly_smul, Polynomial.map_mul, Polynomial.map_C,
      map_mul, aeval_C]
    congr 1
  have hgen'' : ∀ z : L', z ∈ (constants L')⟮T'.S.x⟯⟮(κ : L') * T'.S.y⟯ := by
    intro z
    have hz : z ∈ (constants L')⟮T'.S.x⟯⟮T'.S.y⟯ := hgen' z
    have hle : (constants L')⟮T'.S.x⟯⟮T'.S.y⟯ ≤ (constants L')⟮T'.S.x⟯⟮(κ : L') * T'.S.y⟯ := by
      rw [adjoin_simple_le_iff]
      have h1 : (κ : L') * T'.S.y ∈ (constants L')⟮T'.S.x⟯⟮(κ : L') * T'.S.y⟯ :=
        mem_adjoin_simple_self _ _
      have h2 : ((κ⁻¹ : constants L') : L') ∈ (constants L')⟮T'.S.x⟯⟮(κ : L') * T'.S.y⟯ := by
        have := ((constants L')⟮T'.S.x⟯⟮(κ : L') * T'.S.y⟯).algebraMap_mem
          (algebraMap (constants L') (constants L')⟮T'.S.x⟯ κ⁻¹)
        exact this
      have h3 := mul_mem h2 h1
      have e : ((κ⁻¹ : constants L') : L') * ((κ : L') * T'.S.y) = T'.S.y := by
        have : ((κ⁻¹ : constants L') : L') * (κ : L') = 1 := by
          have := congrArg (fun z : constants L' ↦ (z : L')) (inv_mul_cancel₀ hκ0)
          simpa using this
        rw [← mul_assoc, this, one_mul]
      rwa [e] at h3
    exact hle hz
  have hres := hR n (smul lam p) t d h (K := constants L') (F := L') T'.hC
    (fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩) T'.S.x ((κ : L') * T'.S.y) T'.hx hy' hgen''
  rw [hres, evRaw_wt _ _ _ hκL t w hw]
  have hpow : (κ : L') ^ w = ((κ ^ w : constants L') : L') := rfl
  rw [hpow]
  exact hei_const_mul_iff (κ ^ w) (zpow_ne_zero _ hκ0) _

/-- The cyclotomic polynomial of the front ends. -/
def cycTw (s : ℕ) : Option (CPoly ℚ) :=
  if s = 3 then some [1, 1, 1] else if s = 4 then some [1, 0, 1] else if s = 6 then some [1, -1, 1]
  else if s = 5 then some [1, 1, 1, 1, 1] else if s = 8 then some [1, 0, 0, 0, 1]
  else if s = 12 then some [1, 0, -1, 0, 1] else if s = 10 then some [1, -1, 1, -1, 1]
  else none

/-- The data of `certTwN` (untrusted): `lam = lcⁿ⁻¹`, an irreducible factor of `Xⁿ − lam`, the
field and the root of `lam · p` in it. -/
def twData (n : ℕ) (p : CPoly ℚ) (t : EE) : Option (ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ) :=
  let c := lead (trim p)
  if 3 ≤ n ∧ 1 < (trim p).length ∧ ((trim p).length - 1) % n = 0 ∧ (KS.qroot? n c).isNone ∧
      t.wt.isSome then
    let lam := c ^ (n - 1)
    let Mk := Kron.quickIrr (n + 1) ((-lam) :: (List.replicate (n - 1) 0 ++ [1]))
    let p' := smul lam p
    match cycTw n, kumData n p' t with
    | some M0, some AD =>
      let vals0 := ((KS.ptCands.filter fun a ↦
        Kron.evalC AD.2 a = 0 ∧ Kron.evalC p' a ≠ 0).dedup.map (Kron.evalC p')).dedup
      let M := if vals0.length ≤ 2 then KS.cycNth n vals0 M0 else M0
      (KS.rootField M p' 8).map fun Me ↦ (lam, Mk, Me.1, Me.2)
    | _, _ => none
  else none

/-- **`R(x) yʲ` on `yⁿ = p(x)`, `n ∣ deg p`, the leading coefficient not an `n`-th power**: the
Möbius front end on the twisted curve `y₁ⁿ = lcⁿ⁻¹ p(x)`. -/
def certTwN (B : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  match twData n p t with
  | some (lam, Mk, M, e₀) =>
    twistRN (certRN (KumCert.front (FrontSel.supMob M e₀ B))) lam Mk n p t
  | none => none

theorem rawSoundN_certTw (B : ℕ) : RawSoundN.{u} (certTwN B) := by
  intro n p t d h
  unfold certTwN at h
  split at h
  · next lam Mk M e₀ _ =>
    exact rawSoundN_twist _ (rawSoundN_cert _) lam Mk n p t d h
  · cases h

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **One radical `root(n, p)` of a polynomial with `n ∣ deg p` and a leading coefficient that is
not an `n`-th power, an integrand homogeneous in the radical**: decided on the curve twisted by
`lcⁿ⁻¹` (`certTwN`), with the Möbius front end over the field of `ζₙ` and a root of `p`. -/
def uDecideTw191 (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certTwN 80) e
  | _ => none

universe u

/-- **`uDecideTw191` is correct.** -/
theorem uDecideTw191_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideTw191 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideTw191 at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certTw 80) _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem uDecideTw191_ok : UOK uDecideTw191 :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideTw191_spec e ans h hC hconst x ρ hx hR hG

/-- The data of the decision of `uDecideTw191` (for the text of the answer; not trusted):
`(n, p, lam, Mk, M, e₀)`. -/
def twInfo (e : UE) : Option (ℕ × CPoly ℚ × ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ) :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    (polyOf a).bind fun p ↦ (toEE (.root n a) e).bind fun t ↦
      (twData n (trim p) t).map fun d ↦ (n, trim p, d.1, d.2.1, d.2.2.1, d.2.2.2)
  | _ => none

end Uni
