import RischTragerBronstein.Mixed.FrontSemReal277
import RischTragerBronstein.Mixed.FunSemRel277
import RischTragerBronstein.Mixed.HypReal228

/-!
# The normalization `normalize2` of exponentials and logarithms, for the functions (a277)

`EE.normalize2` (`Mixed/FrontExpr.lean`) rewrites `exp(a + b) = exp a exp b`,
`exp(n a) = (exp a)ⁿ`, `exp(log a) = a`, `log(a b) = log a + log b`, `log(1/a) = −log a`,
`log(exp a) = a`, then takes common generators `exp(u/D)`. The rules on logarithms are not
identities of the complex functions (`Log(a b) − Log a − Log b` and `Log(exp a) − a` are
multiples of `2πi`), and `exp(Log a) = a` fails where `a = 0`. Here the normalization is proved
to keep the function **near a point `z₀` where the rules applied are identities**:

* `ENok z₀ u` (for `expN u`): each `log a` consumed by `exp(log a) = a` has `a ≠ 0` near `z₀`;
* `LNok z₀ u` (for `logN u`): each product or inverse split has factors continuous at `z₀` with
  positive real values there, each `log(exp a) = a` an `a` continuous at `z₀` with a real value;
* `NOk z₀ e`: these conditions at every `exp`/`log` of `e` (on the normalized argument, as
  `EE.normalize` proceeds bottom-up);
* **`F_normalize`**, `F_commonExp` (an identity at every point), **`F_normalize2`**: under
  `NOk z₀ e` the function of `e.normalize2` is the function of `e` near `z₀`;
* **`line2_real`**: then the answer of the total integrator on `e.normalize2` is the truth about
  the elementary integrability of the function of `e` near `z₀` (for `z₀` good for both trees);
* `nChk t e` checks `NOk` at a rational point by the rational enclosures of `Uni.RM.gk`
  (`nChk_spec`); `line2Pt`, `line2Pt_spec`: the search for a point.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.style.longLine false

noncomputable section

namespace Uni.FSR

open Uni.RM Uni.GE UE Curves Curves.LT Curves.MT Curves.MT.Front

variable {z₀ : ℂ}

/-- **The function of a tree** (over the line `y = x`). -/
abbrev F (e : EE) : ℂ → ℂ := fv ov0 (ofEE e)

lemma F_pow (g : EE) (k : ℕ) (z : ℂ) : F (EE.pow g k) z = F g z ^ k := by
  induction k with
  | zero => simp [EE.pow, F, ofEE, fv]
  | succ k ih =>
    show F (EE.pow g k) z * F g z = _
    rw [ih, pow_succ]

lemma F_zpowE (g : EE) (k : ℤ) (z : ℂ) : F (EE.zpowE g k) z = F g z ^ k := by
  unfold EE.zpowE
  split_ifs with hk
  · rw [F_pow]
    conv_rhs => rw [← Int.toNat_of_nonneg hk]
    rw [zpow_natCast]
  · have hk' : k = -(k.natAbs : ℤ) := by omega
    conv_rhs => rw [hk']
    rw [zpow_neg, zpow_natCast]
    show (F (EE.pow g k.natAbs) z)⁻¹ = _
    rw [F_pow]

/-! ### `expN` -/

/-- **The rules of `expN u` are identities near `z₀`**: each `exp(log a) = a` has `a ≠ 0` near
`z₀` (the other rules hold everywhere). -/
inductive ENok (z₀ : ℂ) : EE → Prop
  | add {u v : EE} : ENok z₀ u → ENok z₀ v → ENok z₀ (EE.add u v)
  | neg {u : EE} : ENok z₀ u → ENok z₀ (EE.neg u)
  | mulInt {c : ℚ} {u : EE} : c.den = 1 → ENok z₀ u → ENok z₀ (EE.mul (EE.cst c) u)
  | log {u : EE} : (∀ᶠ z in 𝓝 z₀, F u z ≠ 0) → ENok z₀ (EE.log u)
  | other {u : EE} : EE.expN u = EE.exp u → ENok z₀ u

theorem F_expN {u : EE} (h : ENok z₀ u) :
    ∀ᶠ z in 𝓝 z₀, F (EE.expN u) z = Complex.exp (F u z) := by
  induction h with
  | @add u v _ _ ih1 ih2 =>
    filter_upwards [ih1, ih2] with z h1 h2
    show F (EE.expN u) z * F (EE.expN v) z = Complex.exp (F u z + F v z)
    rw [h1, h2, Complex.exp_add]
  | @neg u _ ih =>
    filter_upwards [ih] with z h1
    show (F (EE.expN u) z)⁻¹ = Complex.exp (-F u z)
    rw [h1, Complex.exp_neg]
  | @mulInt c u hc _ ih =>
    filter_upwards [ih] with z h1
    have he : EE.expN (EE.mul (EE.cst c) u) = EE.zpowE (EE.expN u) c.num := by
      rw [EE.expN.eq_3, if_pos hc]; rfl
    rw [he, F_zpowE, h1, ← Complex.exp_int_mul]
    congr 1
    show (c.num : ℂ) * F u z = ((c : ℚ) : ℂ) * F u z
    rw [Rat.cast_def c, hc, Nat.cast_one, div_one]
  | @log u h0 =>
    filter_upwards [h0] with z hz
    show F u z = Complex.exp (Complex.log (F u z))
    rw [Complex.exp_log hz]
  | @other u h =>
    rw [h]
    exact Eventually.of_forall fun z ↦ rfl

/-! ### `logN` -/

/-- **The rules of `logN u` are identities near `z₀`**: the factors of a product or the argument
of an inverse are continuous at `z₀` with positive real values there; the `a` of `log(exp a) = a`
is continuous at `z₀` with a real value there. -/
inductive LNok (z₀ : ℂ) : EE → Prop
  | mul {u v : EE} : LNok z₀ u → LNok z₀ v → RPos z₀ (ofEE u) → RPos z₀ (ofEE v) →
      LNok z₀ (EE.mul u v)
  | inv {u : EE} : LNok z₀ u → RPos z₀ (ofEE u) → LNok z₀ (EE.inv u)
  | exp {u : EE} : ContinuousAt (F u) z₀ → (F u z₀).im = 0 → LNok z₀ (EE.exp u)
  | other {u : EE} : EE.logN u = EE.log u → LNok z₀ u

theorem F_logN {u : EE} (h : LNok z₀ u) :
    ∀ᶠ z in 𝓝 z₀, F (EE.logN u) z = Complex.log (F u z) := by
  induction h with
  | @mul u v _ _ pu pv ih1 ih2 =>
    have hl := logProd_fv (z₀ := z₀) (p := .mul (ofEE u) (ofEE v))
      [(ofEE u, (1 : ℤ)), (ofEE v, (1 : ℤ))]
      (by
        intro ak hak
        rcases List.mem_cons.mp hak with rfl | hak
        · exact pu
        · rw [List.mem_singleton.mp hak]; exact pv)
      (Eventually.of_forall fun z ↦ by
        show fv ov0 (ofEE u) z * fv ov0 (ofEE v) z =
          fv ov0 (ofEE u) z ^ (1 : ℤ) * (fv ov0 (ofEE v) z ^ (1 : ℤ) * 1)
        rw [zpow_one, zpow_one, mul_one])
    filter_upwards [ih1, ih2, hl] with z h1 h2 h3
    have h3' : Complex.log (F u z * F v z) =
        ((1 : ℤ) : ℂ) * Complex.log (F u z) + (((1 : ℤ) : ℂ) * Complex.log (F v z) + 0) := h3
    rw [Int.cast_one, one_mul, one_mul, add_zero] at h3'
    show F (EE.logN u) z + F (EE.logN v) z = Complex.log (F u z * F v z)
    rw [h1, h2, h3']
  | @inv u _ pu ih =>
    have hl := logProd_fv (z₀ := z₀) (p := .inv (ofEE u)) [(ofEE u, (-1 : ℤ))]
      (by
        intro ak hak
        rw [List.mem_singleton.mp hak]; exact pu)
      (Eventually.of_forall fun z ↦ by
        show (fv ov0 (ofEE u) z)⁻¹ = fv ov0 (ofEE u) z ^ (-1 : ℤ) * 1
        rw [zpow_neg_one, mul_one])
    filter_upwards [ih, hl] with z h1 h3
    have h3' : Complex.log ((F u z)⁻¹) = ((-1 : ℤ) : ℂ) * Complex.log (F u z) + 0 := h3
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, add_zero] at h3'
    show -F (EE.logN u) z = Complex.log ((F u z)⁻¹)
    rw [h1, h3']
  | @exp u hc hi =>
    have hci : ContinuousAt (fun z ↦ (F u z).im) z₀ :=
      Complex.continuous_im.continuousAt.comp hc
    have hmem : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((F u z₀).im) := by
      rw [hi]; exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
    filter_upwards [hci.preimage_mem_nhds hmem] with z hz
    show F u z = Complex.log (Complex.exp (F u z))
    exact (Complex.log_exp hz.1 hz.2.le).symm
  | @other u h =>
    rw [h]
    exact Eventually.of_forall fun z ↦ rfl

/-! ### `normalize` -/

/-- **The rules applied by `normalize e` are identities near `z₀`.** -/
def NOk (z₀ : ℂ) : EE → Prop
  | EE.x => True
  | EE.y => True
  | EE.cst _ => True
  | EE.add a b => NOk z₀ a ∧ NOk z₀ b
  | EE.mul a b => NOk z₀ a ∧ NOk z₀ b
  | EE.neg a => NOk z₀ a
  | EE.inv a => NOk z₀ a
  | EE.exp a => NOk z₀ a ∧ ENok z₀ a.normalize
  | EE.log a => NOk z₀ a ∧ LNok z₀ a.normalize

/-- **`normalize` keeps the function near `z₀`**, where its rules are identities. -/
theorem F_normalize : ∀ e : EE, NOk z₀ e → ∀ᶠ z in 𝓝 z₀, F e.normalize z = F e z
  | EE.x, _ => Eventually.of_forall fun _ ↦ rfl
  | EE.y, _ => Eventually.of_forall fun _ ↦ rfl
  | EE.cst _, _ => Eventually.of_forall fun _ ↦ rfl
  | EE.add a b, h => by
    filter_upwards [F_normalize a h.1, F_normalize b h.2] with z h1 h2
    show F a.normalize z + F b.normalize z = F a z + F b z
    rw [h1, h2]
  | EE.mul a b, h => by
    filter_upwards [F_normalize a h.1, F_normalize b h.2] with z h1 h2
    show F a.normalize z * F b.normalize z = F a z * F b z
    rw [h1, h2]
  | EE.neg a, h => by
    filter_upwards [F_normalize a h] with z h1
    show -F a.normalize z = -F a z
    rw [h1]
  | EE.inv a, h => by
    filter_upwards [F_normalize a h] with z h1
    show (F a.normalize z)⁻¹ = (F a z)⁻¹
    rw [h1]
  | EE.exp a, h => by
    filter_upwards [F_normalize a h.1, F_expN h.2] with z h1 h2
    show F (EE.expN a.normalize) z = Complex.exp (F a z)
    rw [h2, h1]
  | EE.log a, h => by
    filter_upwards [F_normalize a h.1, F_logN h.2] with z h1 h2
    show F (EE.logN a.normalize) z = Complex.log (F a z)
    rw [h2, h1]

/-! ### `commonExp` -/

lemma lcm_fold_ne (l : List (ℚ × EE)) :
    l.foldr (fun p acc ↦ Nat.lcm p.1.den acc) 1 ≠ 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons]
    exact Nat.lcm_ne_zero p.1.den_nz ih

lemma den_dvd_fold (l : List (ℚ × EE)) :
    ∀ p ∈ l, p.1.den ∣ l.foldr (fun p acc ↦ Nat.lcm p.1.den acc) 1 := by
  induction l with
  | nil => intro p hp; cases hp
  | cons q l ih =>
    intro p hp
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih p h).trans (Nat.dvd_lcm_right _ _)

lemma atomDen_ne (atoms : List (ℚ × EE)) (u : EE) : EE.atomDen atoms u ≠ 0 := lcm_fold_ne _

lemma den_dvd_atomDen {atoms : List (ℚ × EE)} {c : ℚ} {u : EE} (h : (c, u) ∈ atoms) :
    c.den ∣ EE.atomDen atoms u :=
  den_dvd_fold _ (c, u) (List.mem_filter.mpr ⟨h, by simp⟩)

lemma mul_atomDen_den {atoms : List (ℚ × EE)} {c : ℚ} {u : EE} (h : (c, u) ∈ atoms) :
    (c * (EE.atomDen atoms u : ℚ)).den = 1 := by
  obtain ⟨k, hk⟩ := den_dvd_atomDen h
  have hd : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hkey : c * (EE.atomDen atoms u : ℚ) = ((c.num * (k : ℤ) : ℤ) : ℚ) := by
    have h1 : (c.num : ℚ) / (c.den : ℚ) * ((c.den : ℚ) * (k : ℚ)) = (c.num : ℚ) * (k : ℚ) := by
      field_simp
    rw [Rat.num_div_den c] at h1
    rw [hk]
    push_cast
    exact h1
  rw [hkey]
  exact Rat.den_intCast _

/-- **The common generators keep the function**, at every point, when the atoms of the
expression are among `atoms`: `exp(c u) = exp(u/D)^{c D}`, `c D` an integer. -/
theorem F_commonExp (atoms : List (ℚ × EE)) (e : EE) (z : ℂ) :
    (∀ p ∈ EE.expAtoms e, p ∈ atoms) → F (EE.commonExp atoms e) z = F e z := by
  induction e using EE.commonExp.induct (atoms := atoms) with
  | case1 a b iha ihb =>
    intro hs
    rw [EE.expAtoms] at hs
    show F (EE.commonExp atoms a) z + F (EE.commonExp atoms b) z = F a z + F b z
    rw [iha fun p hp ↦ hs p (List.mem_append_left _ hp),
      ihb fun p hp ↦ hs p (List.mem_append_right _ hp)]
  | case2 a b iha ihb =>
    intro hs
    rw [EE.expAtoms] at hs
    show F (EE.commonExp atoms a) z * F (EE.commonExp atoms b) z = F a z * F b z
    rw [iha fun p hp ↦ hs p (List.mem_append_left _ hp),
      ihb fun p hp ↦ hs p (List.mem_append_right _ hp)]
  | case3 a iha =>
    intro hs
    rw [EE.expAtoms] at hs
    show -F (EE.commonExp atoms a) z = -F a z
    rw [iha hs]
  | case4 a iha =>
    intro hs
    rw [EE.expAtoms] at hs
    show (F (EE.commonExp atoms a) z)⁻¹ = (F a z)⁻¹
    rw [iha hs]
  | case5 a iha =>
    intro hs
    rw [EE.expAtoms] at hs
    show Complex.log (F (EE.commonExp atoms a) z) = Complex.log (F a z)
    rw [iha hs]
  | case6 c u D hD ih =>
    intro hs
    rw [EE.expAtoms.eq_6] at hs
    have hu := ih fun p hp ↦ hs p (List.mem_cons_of_mem _ hp)
    have he : EE.commonExp atoms (EE.exp (EE.mul (EE.cst c) u)) =
        EE.exp (EE.mul (EE.cst c) (EE.commonExp atoms u)) := by
      rw [EE.commonExp]; exact if_pos hD
    rw [he]
    show Complex.exp (((c : ℚ) : ℂ) * F (EE.commonExp atoms u) z) =
      Complex.exp (((c : ℚ) : ℂ) * F u z)
    rw [hu]
  | case7 c u D hD ih =>
    intro hs
    rw [EE.expAtoms.eq_6] at hs
    have hu := ih fun p hp ↦ hs p (List.mem_cons_of_mem _ hp)
    have hmem : (c, u) ∈ atoms := hs _ (List.mem_cons_self ..)
    have he : EE.commonExp atoms (EE.exp (EE.mul (EE.cst c) u)) =
        EE.zpowE (EE.exp (EE.mul (EE.cst (1 / (EE.atomDen atoms u : ℚ))) (EE.commonExp atoms u)))
          (c * (EE.atomDen atoms u : ℚ)).num := by
      rw [EE.commonExp]; exact if_neg hD
    rw [he, F_zpowE]
    show Complex.exp (((1 / (EE.atomDen atoms u : ℚ) : ℚ) : ℂ) * F (EE.commonExp atoms u) z) ^
        (c * (EE.atomDen atoms u : ℚ)).num = Complex.exp (((c : ℚ) : ℂ) * F u z)
    rw [hu, ← Complex.exp_int_mul]
    congr 1
    have hk : (((c * (EE.atomDen atoms u : ℚ)).num : ℤ) : ℚ) = c * (EE.atomDen atoms u : ℚ) :=
      Rat.coe_int_num_of_den_eq_one (mul_atomDen_den hmem)
    have hkL : (((c * (EE.atomDen atoms u : ℚ)).num : ℤ) : ℂ) =
        (c : ℂ) * (EE.atomDen atoms u : ℂ) := by
      have := congrArg (fun q : ℚ ↦ (q : ℂ)) hk
      simpa using this
    have hDne : ((EE.atomDen atoms u : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (atomDen_ne atoms u)
    rw [hkL]
    push_cast
    field_simp
  | case8 u hne D hD ih =>
    intro hs
    rw [EE.expAtoms.eq_7 u hne] at hs
    have hu := ih fun p hp ↦ hs p (List.mem_cons_of_mem _ hp)
    have he : EE.commonExp atoms (EE.exp u) = EE.exp (EE.commonExp atoms u) := by
      rw [EE.commonExp.eq_7 atoms u hne]; exact if_pos hD
    rw [he]
    show Complex.exp (F (EE.commonExp atoms u) z) = Complex.exp (F u z)
    rw [hu]
  | case9 u hne D hD ih =>
    intro hs
    rw [EE.expAtoms.eq_7 u hne] at hs
    have hu := ih fun p hp ↦ hs p (List.mem_cons_of_mem _ hp)
    have he : EE.commonExp atoms (EE.exp u) =
        EE.pow (EE.exp (EE.mul (EE.cst (1 / (EE.atomDen atoms u : ℚ))) (EE.commonExp atoms u)))
          (EE.atomDen atoms u) := by
      rw [EE.commonExp.eq_7 atoms u hne]; exact if_neg hD
    rw [he, F_pow]
    show Complex.exp (((1 / (EE.atomDen atoms u : ℚ) : ℚ) : ℂ) * F (EE.commonExp atoms u) z) ^
        (EE.atomDen atoms u) = Complex.exp (F u z)
    rw [hu, ← Complex.exp_nat_mul]
    congr 1
    have hDne : ((EE.atomDen atoms u : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (atomDen_ne atoms u)
    push_cast
    field_simp
  | case10 t h1 h2 h3 h4 h5 h6 h7 =>
    intro _
    have he : EE.commonExp atoms t = t := by
      cases t with
      | x => rfl
      | y => rfl
      | cst c => rfl
      | add a b => exact absurd rfl (fun h ↦ h1 a b h)
      | mul a b => exact absurd rfl (fun h ↦ h2 a b h)
      | neg a => exact absurd rfl (fun h ↦ h3 a h)
      | inv a => exact absurd rfl (fun h ↦ h4 a h)
      | log a => exact absurd rfl (fun h ↦ h5 a h)
      | exp a => exact absurd rfl (fun h ↦ h7 a h)
    rw [he]

/-- **`normalize2` keeps the function near `z₀`**, where the rules of `normalize` are
identities. -/
theorem F_normalize2 (e : EE) (h : NOk z₀ e) : ∀ᶠ z in 𝓝 z₀, F e.normalize2 z = F e z := by
  filter_upwards [F_normalize e h] with z hz
  show F (EE.commonExp (EE.expAtoms e.normalize) e.normalize) z = F e z
  rw [F_commonExp _ _ z (fun p hp ↦ hp), hz]

/-- **The normalized integrand, for the functions**: at a point `z₀` good for `e` and for
`e.normalize2` where the rules applied by the normalization are identities (`NOk z₀ e`), the
answer of the total integrator on `e.normalize2` is the truth about the elementary
integrability of the function of `e` near `z₀`. No transcendence axiom. -/
theorem line2_real (e : EE) (hF : frontOK [0, -1] e.normalize2 = true)
    (hok : lineOK (ofEE e.normalize2) e.normalize2 = true) (hg : Good z₀ ov0 (ofEE e))
    (hg' : Good z₀ ov0 (ofEE e.normalize2)) (hn : NOk z₀ e) :
    (integrateTF [0, -1] e.normalize2 hF).isSome = true ↔
      HasElementaryIntegral (gR z₀ ov0 (ofEE e)) :=
  (line_real e.normalize2 hF hok hg').trans (hei_germ_eq' hg' hg (F_normalize2 e hn))

/-! ### The check at a rational point -/

/-- A real enclosure at `t`: the function is continuous at `t` with a real value. -/
theorem realChk_cont {t : ℚ} {g : UE} (h : Uni.FR.realChk t g = true) :
    ContinuousAt (fv ov0 g) (t : ℂ) ∧ (fv ov0 g (t : ℂ)).im = 0 := by
  unfold Uni.FR.realChk at h
  split at h
  · next lo hi hgk =>
    obtain ⟨-, han, v, hv, -, -⟩ :=
      gk_good (ov := ov0) (ovs := []) (t := t) (fun _ _ h ↦ by cases h) g _ hgk
    exact ⟨han.continuousAt, by rw [hv]; exact Complex.ofReal_im v⟩
  · cases h

/-- The check of `ENok`. -/
def eNchk (t : ℚ) : EE → Bool
  | EE.add u v => eNchk t u && eNchk t v
  | EE.neg u => eNchk t u
  | EE.mul a u => decide (EE.expN (EE.mul a u) = EE.exp (EE.mul a u)) ||
      (match a with
      | EE.cst c => decide (c.den = 1) && eNchk t u
      | _ => false)
  | EE.log u => Uni.HR.nzChk t (ofEE u)
  | EE.x => true
  | EE.y => true
  | EE.cst _ => true
  | EE.inv _ => true
  | EE.exp _ => true

theorem eNchk_spec {t : ℚ} : ∀ u : EE, eNchk t u = true → ENok (t : ℂ) u
  | EE.add u v, h => by
    simp only [eNchk, Bool.and_eq_true] at h
    exact .add (eNchk_spec u h.1) (eNchk_spec v h.2)
  | EE.neg u, h => by
    simp only [eNchk] at h
    exact .neg (eNchk_spec u h)
  | EE.mul a u, h => by
    simp only [eNchk, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact .other h
    · cases a with
      | cst c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .mulInt h.1 (eNchk_spec u h.2)
      | _ => simp at h
  | EE.log u, h => by
    simp only [eNchk] at h
    exact .log (Uni.HR.nzChk_spec h)
  | EE.x, _ => .other rfl
  | EE.y, _ => .other rfl
  | EE.cst _, _ => .other rfl
  | EE.inv _, _ => .other rfl
  | EE.exp _, _ => .other rfl

/-- The check of `LNok`. -/
def lNchk (t : ℚ) : EE → Bool
  | EE.mul u v => lNchk t u && lNchk t v && rposChk t (ofEE u) && rposChk t (ofEE v)
  | EE.inv u => lNchk t u && rposChk t (ofEE u)
  | EE.exp u => Uni.FR.realChk t (ofEE u)
  | EE.x => true
  | EE.y => true
  | EE.cst _ => true
  | EE.add _ _ => true
  | EE.neg _ => true
  | EE.log _ => true

theorem lNchk_spec {t : ℚ} : ∀ u : EE, lNchk t u = true → LNok (t : ℂ) u
  | EE.mul u v, h => by
    simp only [lNchk, Bool.and_eq_true] at h
    exact .mul (lNchk_spec u h.1.1.1) (lNchk_spec v h.1.1.2) (rposChk_spec h.1.2)
      (rposChk_spec h.2)
  | EE.inv u, h => by
    simp only [lNchk, Bool.and_eq_true] at h
    exact .inv (lNchk_spec u h.1) (rposChk_spec h.2)
  | EE.exp u, h => by
    simp only [lNchk] at h
    exact .exp (realChk_cont h).1 (realChk_cont h).2
  | EE.x, _ => .other rfl
  | EE.y, _ => .other rfl
  | EE.cst _, _ => .other rfl
  | EE.add _ _, _ => .other rfl
  | EE.neg _, _ => .other rfl
  | EE.log _, _ => .other rfl

/-- **The check of `NOk` at a rational point.** -/
def nChk (t : ℚ) : EE → Bool
  | EE.x => true
  | EE.y => true
  | EE.cst _ => true
  | EE.add a b => nChk t a && nChk t b
  | EE.mul a b => nChk t a && nChk t b
  | EE.neg a => nChk t a
  | EE.inv a => nChk t a
  | EE.exp a => nChk t a && eNchk t a.normalize
  | EE.log a => nChk t a && lNchk t a.normalize

theorem nChk_spec {t : ℚ} : ∀ e : EE, nChk t e = true → NOk (t : ℂ) e
  | EE.x, _ => trivial
  | EE.y, _ => trivial
  | EE.cst _, _ => trivial
  | EE.add a b, h => by
    simp only [nChk, Bool.and_eq_true] at h
    exact ⟨nChk_spec a h.1, nChk_spec b h.2⟩
  | EE.mul a b, h => by
    simp only [nChk, Bool.and_eq_true] at h
    exact ⟨nChk_spec a h.1, nChk_spec b h.2⟩
  | EE.neg a, h => by
    simp only [nChk] at h
    exact nChk_spec a h
  | EE.inv a, h => by
    simp only [nChk] at h
    exact nChk_spec a h
  | EE.exp a, h => by
    simp only [nChk, Bool.and_eq_true] at h
    exact ⟨nChk_spec a h.1, eNchk_spec _ h.2⟩
  | EE.log a, h => by
    simp only [nChk, Bool.and_eq_true] at h
    exact ⟨nChk_spec a h.1, lNchk_spec _ h.2⟩

/-- **The search for a point** good for the input `e` and for the normalized tree where the
rules of the normalization are identities, the normalized tree passing the node check. -/
def line2Pt (e : EE) : Option ℚ :=
  if lineOK (ofEE e.normalize2) e.normalize2 && decide (expDepth (ofEE e) ≤ 1) &&
      decide (expDepth (ofEE e.normalize2) ≤ 1) then
    linePts.find? fun t ↦
      goodChk [] t (ofEE e) && goodChk [] t (ofEE e.normalize2) && nChk t e
  else none

/-- **At the point found, the total integrator on the normalized tree decides the input
function.** -/
theorem line2Pt_spec {e : EE} {t : ℚ} (h : line2Pt e = some t)
    (hF : frontOK [0, -1] e.normalize2 = true) :
    (integrateTF [0, -1] e.normalize2 hF).isSome = true ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 (ofEE e)) := by
  unfold line2Pt at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some h
  simp only [Bool.and_eq_true] at h'
  exact line2_real e hF hc.1.1
    (goodChk_spec (ov := ov0) (fun _ _ h ↦ by cases h) h'.1.1)
    (goodChk_spec (ov := ov0) (fun _ _ h ↦ by cases h) h'.1.2)
    (nChk_spec e h'.2)

end Uni.FSR
