import RischTragerBronstein.Mixed.GermEq183
import RischTragerBronstein.Mixed.LogConstRw

/-!
# The logarithms of powers of one expression, over one of them: proved for the functions (a282)

The tool reads `log(c Bᵏ)` as `(k/k₁) log(c₁ B^k₁) + (1/k₁) log(c^k₁/c₁ᵏ)` (`a158MonoRead`:
`(3 log(5x¹⁷) + 2)¹⁹ (11 log(13x²³) + 7)` keeps one logarithm of `x` and one constant
logarithm), then writes the constant logarithms over one base (`Uni.cbRw`), and decides the
reading with `Uni.lamDecide`. The real identity is `Uni.RM.logMono_rv`, one logarithm at a
time and under hypotheses that the tool did not check by a proved test: the link between the
input and the reading was a comparison of floating-point values at sample points (`ueGuard`),
which fails for the inputs whose values exceed its cap.

Here the reading is a function of this file and a theorem about the complex functions near a
rational point:

* `monoOf B a = some (c, k)`: `a` is `c Bᵏ` structurally (a product of rational constants, of
  copies of the expression `B` and of inverses of such), `monoOf_fv`;
* `mrw B a₁ c₁ k₁ e`: every `log(a)` of `e` with `a = c Bᵏ`, `c > 0`, `k ≠ 0`, `a ≠ a₁`
  rewritten over `log(a₁)`, `a₁ = c₁ B^k₁`;
* **`mrw_fv`**: when `B` is continuous at `t` with a positive real value there (`RPos`,
  checked by `rposChk`: a rational enclosure), `e` and its reading have the same function near
  `t` (`Uni.GE.logProd_fv` twice);
* `cbRw_fv`: `Uni.cbRw b`, `b > 0`, keeps the complex function everywhere;
* **`monoRead_hei`**: when the checker `monoChk` passes at `t`, the input and the reading
  `cbRw b (mrw B a₁ c₁ k₁ e)` have an elementary integral together, each over the differential
  field generated over `ℂ` by the germs at `t` of `x` and of its own node functions
  (`Uni.GE.hei_germ_eq'`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`: the statement compares the two
fields of germs. The decision of `lamDecide` on the reading is a statement about the second
one (`Uni.RM.uok_real` with `lamDecide_ok`).
-/

open Filter Topology Differential

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.show false

namespace Uni.MR282

open Uni.RM Uni.GE

/-- **`a = c Bᵏ`, structurally**: `B` itself, a rational constant, a product, an inverse. -/
def monoOf (B : UE) : UE → Option (ℚ × ℤ)
  | .cst c => if UE.cst c = B then some (1, 1) else some (c, 0)
  | .mul a₁ a₂ =>
    if UE.mul a₁ a₂ = B then some (1, 1)
    else (monoOf B a₁).bind fun p₁ ↦ (monoOf B a₂).map fun p₂ ↦ (p₁.1 * p₂.1, p₁.2 + p₂.2)
  | .inv a₁ =>
    if UE.inv a₁ = B then some (1, 1) else (monoOf B a₁).map fun p₁ ↦ (p₁.1⁻¹, -p₁.2)
  | .x => if UE.x = B then some (1, 1) else none
  | .add a₁ a₂ => if UE.add a₁ a₂ = B then some (1, 1) else none
  | .neg a₁ => if UE.neg a₁ = B then some (1, 1) else none
  | .root n a₁ => if UE.root n a₁ = B then some (1, 1) else none
  | .exp a₁ => if UE.exp a₁ = B then some (1, 1) else none
  | .log a₁ => if UE.log a₁ = B then some (1, 1) else none
  | .atan a₁ => if UE.atan a₁ = B then some (1, 1) else none

/-- The first factor of a product that is not a constant, a product or an inverse (untrusted:
`monoOf` checks). -/
def baseOf : UE → Option UE
  | .cst _ => none
  | .mul a b => (baseOf a).orElse fun _ ↦ baseOf b
  | .inv a => baseOf a
  | a => some a

noncomputable section

theorem monoOf_fv (B : UE) (z : ℂ) (hz : fv ov0 B z ≠ 0) :
    ∀ (a : UE) (c : ℚ) (k : ℤ), monoOf B a = some (c, k) →
      fv ov0 a z = (c : ℂ) * fv ov0 B z ^ k := by
  have self : ∀ (a : UE) (c : ℚ) (k : ℤ), a = B → some ((1 : ℚ), (1 : ℤ)) = some (c, k) →
      fv ov0 a z = (c : ℂ) * fv ov0 B z ^ k := by
    intro a c k hB h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [hB, Rat.cast_one, one_mul, zpow_one]
  intro a
  induction a with
  | x =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    exact self _ c k hB h
  | cst q =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    · exact self _ c k hB h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      show (q : ℂ) = (q : ℂ) * fv ov0 B z ^ (0 : ℤ)
      rw [zpow_zero, mul_one]
  | add a b _ _ =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    exact self _ c k hB h
  | mul a b iha ihb =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    · exact self _ c k hB h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨c₁, k₁⟩, h₁, ⟨c₂, k₂⟩, h₂, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      show fv ov0 a z * fv ov0 b z = ((c₁ * c₂ : ℚ) : ℂ) * fv ov0 B z ^ (k₁ + k₂)
      rw [iha c₁ k₁ h₁, ihb c₂ k₂ h₂, zpow_add₀ hz]
      push_cast; ring
  | neg a _ =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    exact self _ c k hB h
  | inv a iha =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    · exact self _ c k hB h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨c₁, k₁⟩, h₁, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      show (fv ov0 a z)⁻¹ = ((c₁⁻¹ : ℚ) : ℂ) * fv ov0 B z ^ (-k₁)
      rw [iha c₁ k₁ h₁, mul_inv, zpow_neg]
      push_cast; ring
  | root n a _ =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    exact self _ c k hB h
  | exp a _ =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    exact self _ c k hB h
  | log a _ =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    exact self _ c k hB h
  | atan a _ =>
    intro c k h
    simp only [monoOf] at h
    split_ifs at h with hB
    exact self _ c k hB h

end

/-- **The reading of `log(c Bᵏ)` over `log(a₁)`**, `a₁ = c₁ B^k₁`: `(k/k₁) log(a₁) + (1/k₁)
log(c^k₁/c₁ᵏ)`, the constant logarithm left out when its argument is `1`. -/
def mterm (a₁ : UE) (c₁ : ℚ) (k₁ : ℤ) (c : ℚ) (k : ℤ) : UE :=
  if c ^ k₁ / c₁ ^ k = 1 then .mul (.cst ((k : ℚ) / k₁)) (.log a₁)
  else .add (.mul (.cst ((k : ℚ) / k₁)) (.log a₁))
    (.mul (.cst (1 / (k₁ : ℚ))) (.log (.cst (c ^ k₁ / c₁ ^ k))))

/-- **The logarithms of the powers of `B` written over `log(a₁)`.** -/
def mrw (B a₁ : UE) (c₁ : ℚ) (k₁ : ℤ) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (mrw B a₁ c₁ k₁ a) (mrw B a₁ c₁ k₁ b)
  | .mul a b => .mul (mrw B a₁ c₁ k₁ a) (mrw B a₁ c₁ k₁ b)
  | .neg a => .neg (mrw B a₁ c₁ k₁ a)
  | .inv a => .inv (mrw B a₁ c₁ k₁ a)
  | .root n a => .root n (mrw B a₁ c₁ k₁ a)
  | .exp a => .exp (mrw B a₁ c₁ k₁ a)
  | .log a =>
    if a = a₁ then .log a
    else
      match monoOf B a with
      | some (c, k) =>
        if 0 < c ∧ k ≠ 0 then mterm a₁ c₁ k₁ c k else .log (mrw B a₁ c₁ k₁ a)
      | none => .log (mrw B a₁ c₁ k₁ a)
  | .atan a => .atan (mrw B a₁ c₁ k₁ a)

noncomputable section

/-- The complex logarithm of a positive rational. -/
lemma clog_rat {q : ℚ} (hq : 0 < q) : Complex.log (q : ℂ) = ((Real.log (q : ℝ) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  rw [Complex.ofReal_log h0]
  norm_cast

/-- `log(c^k₁/c₁ᵏ) = k₁ log c − k log c₁` for positive rationals. -/
lemma clog_kappa {c c₁ : ℚ} (hc : 0 < c) (hc₁ : 0 < c₁) (k k₁ : ℤ) :
    Complex.log ((c ^ k₁ / c₁ ^ k : ℚ) : ℂ) =
      (k₁ : ℂ) * Complex.log (c : ℂ) - (k : ℂ) * Complex.log (c₁ : ℂ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc₁' : (0 : ℝ) < c₁ := by exact_mod_cast hc₁
  have hκ : 0 < c ^ k₁ / c₁ ^ k := div_pos (zpow_pos hc _) (zpow_pos hc₁ _)
  rw [clog_rat hκ, clog_rat hc, clog_rat hc₁]
  have : Real.log ((c ^ k₁ / c₁ ^ k : ℚ) : ℝ) =
      (k₁ : ℝ) * Real.log (c : ℝ) - (k : ℝ) * Real.log (c₁ : ℝ) := by
    push_cast
    rw [Real.log_div (zpow_ne_zero _ hc'.ne') (zpow_ne_zero _ hc₁'.ne'), Real.log_zpow,
      Real.log_zpow]
  rw [this]
  push_cast
  ring

lemma rpos_cst {z₀ : ℂ} {c : ℚ} (hc : 0 < c) : RPos z₀ (.cst c) :=
  ⟨continuousAt_const, (c : ℝ), by exact_mod_cast hc, by show (c : ℂ) = ((c : ℝ) : ℂ); norm_cast⟩

/-- **The logarithm of `c Bᵏ`** near a point where `B` is a positive real: `log c + k log B`. -/
lemma log_mono {z₀ : ℂ} {B a : UE} {c : ℚ} {k : ℤ} (hB : RPos z₀ B)
    (hm : monoOf B a = some (c, k)) (hc : 0 < c) :
    ∀ᶠ z in 𝓝 z₀, fv ov0 (.log a) z =
      Complex.log (c : ℂ) + (k : ℂ) * Complex.log (fv ov0 B z) := by
  obtain ⟨hcB, r, hr, hBr⟩ := hB
  have h0 : fv ov0 B z₀ ≠ 0 := by
    rw [hBr]; exact_mod_cast hr.ne'
  have hpos : ∀ ak ∈ [((UE.cst c), (1 : ℤ)), (B, k)], RPos z₀ ak.1 := by
    intro ak hak
    rcases List.mem_cons.mp hak with rfl | hak
    · exact rpos_cst hc
    · rw [List.mem_singleton.mp hak]; exact ⟨hcB, r, hr, hBr⟩
  have hp : ∀ᶠ z in 𝓝 z₀, fv ov0 a z = lprod [((UE.cst c), (1 : ℤ)), (B, k)] z := by
    filter_upwards [hcB.eventually_ne h0] with z hz
    rw [monoOf_fv B z hz a c k hm]
    show (c : ℂ) * fv ov0 B z ^ k = (c : ℂ) ^ (1 : ℤ) * (fv ov0 B z ^ k * 1)
    rw [zpow_one, mul_one]
  filter_upwards [logProd_fv (p := a) _ hpos hp] with z hz
  rw [hz]
  show ((1 : ℤ) : ℂ) * Complex.log (c : ℂ) + ((k : ℂ) * Complex.log (fv ov0 B z) + 0) = _
  rw [Int.cast_one, one_mul, add_zero]

/-- **`log(c Bᵏ)` over `log(c₁ B^k₁)`** as complex functions near a point where `B` is a
positive real. -/
theorem mterm_fv {z₀ : ℂ} {B a₁ a : UE} {c₁ c : ℚ} {k₁ k : ℤ} (hB : RPos z₀ B)
    (hm₁ : monoOf B a₁ = some (c₁, k₁)) (hc₁ : 0 < c₁) (hk₁ : k₁ ≠ 0)
    (hm : monoOf B a = some (c, k)) (hc : 0 < c) :
    ∀ᶠ z in 𝓝 z₀, fv ov0 (.log a) z = fv ov0 (mterm a₁ c₁ k₁ c k) z := by
  filter_upwards [log_mono hB hm hc, log_mono hB hm₁ hc₁] with z h h₁
  have hk' : (k₁ : ℂ) ≠ 0 := by exact_mod_cast hk₁
  have hκ := clog_kappa hc hc₁ k k₁
  have key : fv ov0 (.log a) z = (((k : ℚ) / k₁ : ℚ) : ℂ) * fv ov0 (.log a₁) z +
      ((1 / (k₁ : ℚ) : ℚ) : ℂ) * Complex.log ((c ^ k₁ / c₁ ^ k : ℚ) : ℂ) := by
    rw [h, h₁, hκ]
    push_cast
    field_simp
    ring
  unfold mterm
  split_ifs with h1
  · rw [key, h1, Rat.cast_one, Complex.log_one, mul_zero, add_zero]
    rfl
  · rw [key]
    rfl

/-- **The reading keeps the function** near a point where `B` is a positive real. -/
theorem mrw_fv {z₀ : ℂ} {B a₁ : UE} {c₁ : ℚ} {k₁ : ℤ} (hB : RPos z₀ B)
    (hm₁ : monoOf B a₁ = some (c₁, k₁)) (hc₁ : 0 < c₁) (hk₁ : k₁ ≠ 0) :
    ∀ e : UE, fv ov0 (mrw B a₁ c₁ k₁ e) =ᶠ[𝓝 z₀] fv ov0 e := by
  intro e
  induction e with
  | x => exact EventuallyEq.rfl
  | cst q => exact EventuallyEq.rfl
  | add a b iha ihb =>
    filter_upwards [iha, ihb] with z h1 h2
    show fv ov0 (mrw B a₁ c₁ k₁ a) z + fv ov0 (mrw B a₁ c₁ k₁ b) z = fv ov0 a z + fv ov0 b z
    rw [h1, h2]
  | mul a b iha ihb =>
    filter_upwards [iha, ihb] with z h1 h2
    show fv ov0 (mrw B a₁ c₁ k₁ a) z * fv ov0 (mrw B a₁ c₁ k₁ b) z = fv ov0 a z * fv ov0 b z
    rw [h1, h2]
  | neg a iha =>
    filter_upwards [iha] with z h1
    show -fv ov0 (mrw B a₁ c₁ k₁ a) z = -fv ov0 a z
    rw [h1]
  | inv a iha =>
    filter_upwards [iha] with z h1
    show (fv ov0 (mrw B a₁ c₁ k₁ a) z)⁻¹ = (fv ov0 a z)⁻¹
    rw [h1]
  | root n a iha =>
    filter_upwards [iha] with z h1
    show fv ov0 (mrw B a₁ c₁ k₁ a) z ^ ((n : ℂ)⁻¹) = fv ov0 a z ^ ((n : ℂ)⁻¹)
    rw [h1]
  | exp a iha =>
    filter_upwards [iha] with z h1
    show Complex.exp (fv ov0 (mrw B a₁ c₁ k₁ a) z) = Complex.exp (fv ov0 a z)
    rw [h1]
  | atan a iha =>
    filter_upwards [iha] with z h1
    show Complex.arctan (fv ov0 (mrw B a₁ c₁ k₁ a) z) = Complex.arctan (fv ov0 a z)
    rw [h1]
  | log a iha =>
    have hcong : fv ov0 (.log (mrw B a₁ c₁ k₁ a)) =ᶠ[𝓝 z₀] fv ov0 (.log a) := by
      filter_upwards [iha] with z h1
      show Complex.log (fv ov0 (mrw B a₁ c₁ k₁ a) z) = Complex.log (fv ov0 a z)
      rw [h1]
    unfold mrw
    split_ifs with ha
    · exact EventuallyEq.rfl
    · split
      · next c k hm =>
        split_ifs with hck
        · exact (show fv ov0 (.log a) =ᶠ[𝓝 z₀] fv ov0 (mterm a₁ c₁ k₁ c k) from
            mterm_fv hB hm₁ hc₁ hk₁ hm hck.1).symm
        · exact hcong
      · exact hcong

/-- The complex function of `cbLog b q`, `b > 0`: the logarithm of `q`. -/
lemma cbLog_fv {b : ℚ} (hb : 0 < b) (q : ℚ) (z : ℂ) :
    fv ov0 (cbLog b q) z = Complex.log (q : ℂ) := by
  unfold cbLog
  split
  · rename_i k _
    split_ifs with hk hk1
    · subst hk1
      rw [← hk, zpow_one]
      rfl
    · show ((k : ℚ) : ℂ) * Complex.log (b : ℂ) = Complex.log (q : ℂ)
      have hbk : 0 < b ^ k := zpow_pos hb k
      rw [← hk, clog_rat hbk, clog_rat hb]
      have : Real.log ((b ^ k : ℚ) : ℝ) = (k : ℝ) * Real.log (b : ℝ) := by
        push_cast
        rw [Real.log_zpow]
      rw [this]
      push_cast
      ring
    · rfl
  · rfl

/-- **`cbRw b`, `b > 0`, keeps the complex function** (`log(bᵏ) = k log b` for the principal
logarithm of positive numbers). -/
theorem cbRw_fv {b : ℚ} (hb : 0 < b) (z : ℂ) : ∀ e : UE, fv ov0 (cbRw b e) z = fv ov0 e z
  | .x => rfl
  | .cst _ => rfl
  | .add a c => by
    show fv ov0 (cbRw b a) z + fv ov0 (cbRw b c) z = fv ov0 a z + fv ov0 c z
    rw [cbRw_fv hb z a, cbRw_fv hb z c]
  | .mul a c => by
    show fv ov0 (cbRw b a) z * fv ov0 (cbRw b c) z = fv ov0 a z * fv ov0 c z
    rw [cbRw_fv hb z a, cbRw_fv hb z c]
  | .neg a => by
    show -fv ov0 (cbRw b a) z = -fv ov0 a z
    rw [cbRw_fv hb z a]
  | .inv a => by
    show (fv ov0 (cbRw b a) z)⁻¹ = (fv ov0 a z)⁻¹
    rw [cbRw_fv hb z a]
  | .root n a => by
    show fv ov0 (cbRw b a) z ^ ((n : ℂ)⁻¹) = fv ov0 a z ^ ((n : ℂ)⁻¹)
    rw [cbRw_fv hb z a]
  | .exp a => by
    show Complex.exp (fv ov0 (cbRw b a) z) = Complex.exp (fv ov0 a z)
    rw [cbRw_fv hb z a]
  | .log a => by
    cases a with
    | cst q => exact cbLog_fv hb q z
    | x => rfl
    | add a₁ a₂ =>
      show Complex.log (fv ov0 (cbRw b (.add a₁ a₂)) z) = Complex.log (fv ov0 (.add a₁ a₂) z)
      rw [cbRw_fv hb z (.add a₁ a₂)]
    | mul a₁ a₂ =>
      show Complex.log (fv ov0 (cbRw b (.mul a₁ a₂)) z) = Complex.log (fv ov0 (.mul a₁ a₂) z)
      rw [cbRw_fv hb z (.mul a₁ a₂)]
    | neg a₁ =>
      show Complex.log (fv ov0 (cbRw b (.neg a₁)) z) = Complex.log (fv ov0 (.neg a₁) z)
      rw [cbRw_fv hb z (.neg a₁)]
    | inv a₁ =>
      show Complex.log (fv ov0 (cbRw b (.inv a₁)) z) = Complex.log (fv ov0 (.inv a₁) z)
      rw [cbRw_fv hb z (.inv a₁)]
    | root n a₁ =>
      show Complex.log (fv ov0 (cbRw b (.root n a₁)) z) = Complex.log (fv ov0 (.root n a₁) z)
      rw [cbRw_fv hb z (.root n a₁)]
    | exp a₁ =>
      show Complex.log (fv ov0 (cbRw b (.exp a₁)) z) = Complex.log (fv ov0 (.exp a₁) z)
      rw [cbRw_fv hb z (.exp a₁)]
    | log a₁ =>
      show Complex.log (fv ov0 (cbRw b (.log a₁)) z) = Complex.log (fv ov0 (.log a₁) z)
      rw [cbRw_fv hb z (.log a₁)]
    | atan a₁ =>
      show Complex.log (fv ov0 (cbRw b (.atan a₁)) z) = Complex.log (fv ov0 (.atan a₁) z)
      rw [cbRw_fv hb z (.atan a₁)]
  | .atan a => by
    show Complex.arctan (fv ov0 (cbRw b a) z) = Complex.arctan (fv ov0 a z)
    rw [cbRw_fv hb z a]

end

/-- **The reading of the tool**: the logarithms over `log(a₁)`, then the constant logarithms
over the base `b`. -/
def monoRead (B a₁ : UE) (c₁ : ℚ) (k₁ : ℤ) (b : ℚ) (e : UE) : UE :=
  cbRw b (mrw B a₁ c₁ k₁ e)

/-- **The checker of the reading at the rational point `t`**: `a₁ = c₁ B^k₁` with `c₁ > 0`,
`k₁ ≠ 0`; the base `b > 0`; `B` has a positive rational enclosure at `t` (`rposChk`); the input
and the reading are good at `t` (`goodChk`). -/
def monoChk (t : ℚ) (B a₁ : UE) (c₁ : ℚ) (k₁ : ℤ) (b : ℚ) (e : UE) : Bool :=
  decide (monoOf B a₁ = some (c₁, k₁)) && decide (0 < c₁) && decide (k₁ ≠ 0) &&
    decide (0 < b) && rposChk t B && goodChk [] t e &&
    goodChk [] t (monoRead B a₁ c₁ k₁ b e)

/-- **The function of the reading is the function of the input** near `t`. -/
theorem monoRead_fv {t : ℚ} {B a₁ : UE} {c₁ : ℚ} {k₁ : ℤ} {b : ℚ} {e : UE}
    (h : monoChk t B a₁ c₁ k₁ b e = true) :
    fv ov0 e =ᶠ[𝓝 (t : ℂ)] fv ov0 (monoRead B a₁ c₁ k₁ b e) := by
  simp only [monoChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hc₁⟩, hk₁⟩, hb⟩, hB⟩, -⟩, -⟩ := h
  filter_upwards [mrw_fv (rposChk_spec hB) hm hc₁ hk₁ e] with z hz
  rw [monoRead, cbRw_fv hb z, hz]

/-- **The reading checked by `monoChk` is a reading of the function**: the input and the
reading have an elementary integral together, each over the differential field generated over
`ℂ` by the germs at `t` of `x` and of its own node functions. -/
theorem monoRead_hei {t : ℚ} {B a₁ : UE} {c₁ : ℚ} {k₁ : ℤ} {b : ℚ} {e : UE}
    (h : monoChk t B a₁ c₁ k₁ b e = true) :
    HasElementaryIntegral (gR (t : ℂ) ov0 e) ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 (monoRead B a₁ c₁ k₁ b e)) := by
  have h' := h
  simp only [monoChk, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨-, hg⟩, hg'⟩ := h'
  exact hei_germ_eq' (goodChk_spec (fun _ _ h ↦ by cases h) hg)
    (goodChk_spec (fun _ _ h ↦ by cases h) hg') (monoRead_fv h)

/-- **The search of the tool** (untrusted: `monoChk` checks): `a₁` the first logarithm of the
nodes whose argument is `c₁ B^k₁`, `B` its base (`baseOf`), `c₁ > 0`, `k₁ ≠ 0`. -/
def monoFind (e : UE) : Option (UE × UE × ℚ × ℤ) :=
  e.nodes.eraseDups.findSome? fun s ↦
    match s with
    | .log a =>
      match baseOf a with
      | some B =>
        match monoOf B a with
        | some (c, k) => if 0 < c ∧ k ≠ 0 then some (B, a, c, k) else none
        | none => none
      | none => none
    | _ => none

end Uni.MR282
