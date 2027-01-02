import RischTragerBronstein.Mixed.TrigRead295
import RischTragerBronstein.Mixed.UnifiedHalf

/-!
# (a295, round 18) A decision in `S = sin b`, `C = cos b` for `Uni.TE` is the decision for the function typed

The routes of the tool that write the input as an expression of `Uni.TE` (`PE.toTE`,
`PE.toTEsq`: `x`, `S`, `C` and nodes whose arguments may contain `S`, `C`, as `log(sin x)`)
expand the sines and the cosines of the multiples `k b` by the addition formulas (`csT`), with
the multiples computed by unverified code (`PE.xMult?`, `PE.x2Mult?`), and run a decider proved
in every differential field with `S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`.

* `TK`: the typed side, with `sin(k b)`, `cos(k b)` as constructors; `TK.toTE` its expansion by
  the addition formulas (the expression the decider is run on: the tool checks the equality);
  `TK.rdU b`, `TE.rdU b`: the readings through `τ = exp(i b)` as expressions of `Uni.UE`.
* `fv_toTE`: the function of the reading of the expansion is the function of the reading of
  the typed side, at every point (`csK_tau`).
* the model: the field of the germs at `z₀` of `Uni.LW.eT [b] (.u (te.rdU b))`, with
  `S = sinG`, `C = cosG` and the nodes of `te` realized by the nodes of its reading
  (`te_val`, `te_realizes`, `te_gen`).
* **`te_real`**: for a typed expression `a : Uni.RM.UET`, a decider `D` proved `TEOKb b D` with
  `D tk.toTE = some ans`, when `Uni.R290.rd t a.toUE (tk.rdU b)` passes and the expressions
  are good at `t`: `ans = true` iff the germ at `t` of the function typed has an elementary
  integral over the differential field generated over `ℂ` by the germs of `x` and of the nodes
  of `a.toUE`.

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential Filter Topology
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni.R295

open Uni Uni.RM Uni.GE Uni.HR Uni.LW Uni.R290

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

/-- **The typed side**: `x`, constants, the field operations, `sin(k b)`, `cos(k b)` and the
nodes. -/
inductive TK : Type
  | x : TK
  | cst (q : ℚ) : TK
  | add (a b : TK) : TK
  | mul (a b : TK) : TK
  | neg (a : TK) : TK
  | inv (a : TK) : TK
  | sinK (k : ℕ) : TK
  | cosK (k : ℕ) : TK
  | root (n : ℕ) (a : TK) : TK
  | exp (a : TK) : TK
  | log (a : TK) : TK
  | atan (a : TK) : TK
  deriving DecidableEq, Repr, Inhabited

/-- `(cos(k b), sin(k b))` as polynomials in `S`, `C`, by the addition formulas (the `csT` of
the tool). -/
def csT : ℕ → TE × TE
  | 0 => (.cst 1, .cst 0)
  | 1 => (.cos, .sin)
  | k + 2 =>
    (.add (.mul (csT (k + 1)).1 .cos) (.neg (.mul (csT (k + 1)).2 .sin)),
      .add (.mul (csT (k + 1)).2 .cos) (.mul (csT (k + 1)).1 .sin))

/-- The expansion by the addition formulas. -/
def TK.toTE : TK → TE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add a.toTE b.toTE
  | .mul a b => .mul a.toTE b.toTE
  | .neg a => .neg a.toTE
  | .inv a => .inv a.toTE
  | .sinK k => (csT k).2
  | .cosK k => (csT k).1
  | .root n a => .root n a.toTE
  | .exp a => .exp a.toTE
  | .log a => .log a.toTE
  | .atan a => .atan a.toTE

/-- The reading of `Uni.TE` through `τ = exp(i b)`. -/
def _root_.Uni.TE.rdU (b : UE) : TE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a c => .add (rdU b a) (rdU b c)
  | .mul a c => .mul (rdU b a) (rdU b c)
  | .neg a => .neg (rdU b a)
  | .inv a => .inv (rdU b a)
  | .sin => UTN.sinR (UT.tau b) 1
  | .cos => UTN.cosR (UT.tau b) 1
  | .root n a => .root n (rdU b a)
  | .exp a => .exp (rdU b a)
  | .log a => .log (rdU b a)
  | .atan a => .atan (rdU b a)

/-- The reading of the typed side through `τ = exp(i b)`: `sin(k b) = (τᵏ − 1/τᵏ)/(2i)`,
`cos(k b) = (τᵏ + 1/τᵏ)/2`. -/
def TK.rdU (b : UE) : TK → UE
  | .x => .x
  | .cst q => .cst q
  | .add a c => .add (rdU b a) (rdU b c)
  | .mul a c => .mul (rdU b a) (rdU b c)
  | .neg a => .neg (rdU b a)
  | .inv a => .inv (rdU b a)
  | .sinK k => UTN.sinR (UT.tau b) k
  | .cosK k => UTN.cosR (UT.tau b) k
  | .root n a => .root n (rdU b a)
  | .exp a => .exp (rdU b a)
  | .log a => .log (rdU b a)
  | .atan a => .atan (rdU b a)

/-! ### The functions: the expansion and the typed side -/

lemma fv_kap0 (z : ℂ) : fv ov0 UT.kap z = Complex.I := LW.fv_kap z

lemma fv_upow (t : UE) (z : ℂ) : ∀ k : ℕ, fv ov0 (UT.upow t k) z = fv ov0 t z ^ k
  | 0 => by simp [UT.upow, fv]
  | k + 1 => by simp only [UT.upow, fv, Pi.mul_apply, fv_upow t z k, pow_succ]

lemma fv_sinR (b : UE) (z : ℂ) (k : ℕ) : fv ov0 (UTN.sinR (UT.tau b) k) z =
    (2 * Complex.I)⁻¹ * (fv ov0 (UT.tau b) z ^ k - (fv ov0 (UT.tau b) z)⁻¹ ^ k) := by
  simp only [UTN.sinR, fv, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, fv_upow,
    fv_kap0, inv_pow]
  push_cast
  ring

lemma fv_cosR (b : UE) (z : ℂ) (k : ℕ) : fv ov0 (UTN.cosR (UT.tau b) k) z =
    (1 / 2) * (fv ov0 (UT.tau b) z ^ k + (fv ov0 (UT.tau b) z)⁻¹ ^ k) := by
  simp only [UTN.cosR, fv, Pi.mul_apply, Pi.add_apply, Pi.inv_apply, fv_upow, inv_pow]
  push_cast
  ring

/-- The functions of the readings of `csT k` are the pair `UT.csK` of the functions of the
readings of `S`, `C`. -/
lemma fv_csT (b : UE) (z : ℂ) : ∀ k : ℕ,
    fv ov0 (TE.rdU b (csT k).1) z =
        (UT.csK (fv ov0 (UTN.sinR (UT.tau b) 1) z) (fv ov0 (UTN.cosR (UT.tau b) 1) z) k).1 ∧
      fv ov0 (TE.rdU b (csT k).2) z =
        (UT.csK (fv ov0 (UTN.sinR (UT.tau b) 1) z) (fv ov0 (UTN.cosR (UT.tau b) 1) z) k).2
  | 0 => by simp [csT, TE.rdU, fv, UT.csK]
  | 1 => by simp [csT, TE.rdU, UT.csK]
  | k + 2 => by
    obtain ⟨h1, h2⟩ := fv_csT b z (k + 1)
    have hc : UT.csK (fv ov0 (UTN.sinR (UT.tau b) 1) z) (fv ov0 (UTN.cosR (UT.tau b) 1) z)
        (k + 2) = (_, _) := rfl
    rw [hc]
    constructor
    · show fv ov0 (TE.rdU b (csT (k + 1)).1) z * fv ov0 (UTN.cosR (UT.tau b) 1) z +
        -(fv ov0 (TE.rdU b (csT (k + 1)).2) z * fv ov0 (UTN.sinR (UT.tau b) 1) z) = _
      rw [h1, h2]; ring
    · show fv ov0 (TE.rdU b (csT (k + 1)).2) z * fv ov0 (UTN.cosR (UT.tau b) 1) z +
        fv ov0 (TE.rdU b (csT (k + 1)).1) z * fv ov0 (UTN.sinR (UT.tau b) 1) z = _
      rw [h1, h2]

/-- **The function of the reading of the expansion is the function of the reading of the typed
side**, at every point. -/
theorem fv_toTE (b : UE) : ∀ (tk : TK) (z : ℂ),
    fv ov0 (TE.rdU b tk.toTE) z = fv ov0 (tk.rdU b) z
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a c, z => by
    show fv ov0 (TE.rdU b a.toTE) z + fv ov0 (TE.rdU b c.toTE) z =
      fv ov0 (a.rdU b) z + fv ov0 (c.rdU b) z
    rw [fv_toTE b a z, fv_toTE b c z]
  | .mul a c, z => by
    show fv ov0 (TE.rdU b a.toTE) z * fv ov0 (TE.rdU b c.toTE) z =
      fv ov0 (a.rdU b) z * fv ov0 (c.rdU b) z
    rw [fv_toTE b a z, fv_toTE b c z]
  | .neg a, z => by
    show -fv ov0 (TE.rdU b a.toTE) z = -fv ov0 (a.rdU b) z
    rw [fv_toTE b a z]
  | .inv a, z => by
    show (fv ov0 (TE.rdU b a.toTE) z)⁻¹ = (fv ov0 (a.rdU b) z)⁻¹
    rw [fv_toTE b a z]
  | .sinK k, z => by
    have hA : ((2 * Complex.I)⁻¹ : ℂ) ^ 2 = -(1 / 2 : ℂ) ^ 2 := by
      rw [mul_inv, Complex.inv_I]
      linear_combination (1 / 4 : ℂ) * Complex.I_sq
    have h := csK_tau ((2 * Complex.I)⁻¹ : ℂ) (1 / 2) (fv ov0 (UT.tau b) z)
      (fv ov0 (UT.tau b) z)⁻¹ hA (by norm_num) k
    show fv ov0 (TE.rdU b (csT k).2) z = fv ov0 (UTN.sinR (UT.tau b) k) z
    rw [(fv_csT b z k).2, fv_sinR b z 1, fv_cosR b z 1, pow_one, pow_one, h, fv_sinR]
  | .cosK k, z => by
    have hA : ((2 * Complex.I)⁻¹ : ℂ) ^ 2 = -(1 / 2 : ℂ) ^ 2 := by
      rw [mul_inv, Complex.inv_I]
      linear_combination (1 / 4 : ℂ) * Complex.I_sq
    have h := csK_tau ((2 * Complex.I)⁻¹ : ℂ) (1 / 2) (fv ov0 (UT.tau b) z)
      (fv ov0 (UT.tau b) z)⁻¹ hA (by norm_num) k
    show fv ov0 (TE.rdU b (csT k).1) z = fv ov0 (UTN.cosR (UT.tau b) k) z
    rw [(fv_csT b z k).1, fv_sinR b z 1, fv_cosR b z 1, pow_one, pow_one, h, fv_cosR]
  | .root n a, z => by
    show fv ov0 (TE.rdU b a.toTE) z ^ ((n : ℂ)⁻¹) = fv ov0 (a.rdU b) z ^ ((n : ℂ)⁻¹)
    rw [fv_toTE b a z]
  | .exp a, z => by
    show Complex.exp (fv ov0 (TE.rdU b a.toTE) z) = Complex.exp (fv ov0 (a.rdU b) z)
    rw [fv_toTE b a z]
  | .log a, z => by
    show Complex.log (fv ov0 (TE.rdU b a.toTE) z) = Complex.log (fv ov0 (a.rdU b) z)
    rw [fv_toTE b a z]
  | .atan a, z => by
    show Complex.arctan (fv ov0 (TE.rdU b a.toTE) z) = Complex.arctan (fv ov0 (a.rdU b) z)
    rw [fv_toTE b a z]

/-! ### The nodes of the reading -/

lemma rdU_nodes_fwd (b : UE) : ∀ (m n : TE), n ∈ m.nodes → n.rdU b ∈ (m.rdU b).nodes
  | .x, _, h => by cases h
  | .cst _, _, h => by cases h
  | .sin, _, h => by cases h
  | .cos, _, h => by cases h
  | .add a c, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (rdU_nodes_fwd b a n h)
    · exact List.mem_append_right _ (rdU_nodes_fwd b c n h)
  | .mul a c, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (rdU_nodes_fwd b a n h)
    · exact List.mem_append_right _ (rdU_nodes_fwd b c n h)
  | .neg a, n, h => rdU_nodes_fwd b a n h
  | .inv a, n, h => rdU_nodes_fwd b a n h
  | .root k a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (rdU_nodes_fwd b a n h)
    · obtain rfl := List.mem_singleton.mp h
      exact List.mem_append_right _ (List.mem_singleton_self _)
  | .exp a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (rdU_nodes_fwd b a n h)
    · obtain rfl := List.mem_singleton.mp h
      exact List.mem_append_right _ (List.mem_singleton_self _)
  | .log a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (rdU_nodes_fwd b a n h)
    · obtain rfl := List.mem_singleton.mp h
      exact List.mem_append_right _ (List.mem_singleton_self _)
  | .atan a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (rdU_nodes_fwd b a n h)
    · obtain rfl := List.mem_singleton.mp h
      exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The nodes of `sin`, `cos` read: `i` and `τ`, when the argument has no node. -/
lemma sinR_cosR_nodes {b : UE} (hb : b.nodes = []) (s : UE)
    (h : s ∈ (UTN.sinR (UT.tau b) 1).nodes ∨ s ∈ (UTN.cosR (UT.tau b) 1).nodes) :
    s = UT.kap ∨ s = UT.tau b := by
  have hτ : (UT.tau b).nodes = [UT.kap, UT.tau b] := by
    simp [UT.tau, UT.kap, UE.nodes, hb]
  have hκ : UT.kap.nodes = [UT.kap] := by simp [UT.kap, UE.nodes]
  rcases h with h | h
  · simp only [UTN.sinR, UT.upow, UE.nodes, hτ, hκ, List.nil_append, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    tauto
  · simp only [UTN.cosR, UT.upow, UE.nodes, hτ, List.nil_append, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    tauto

lemma rdU_nodes_bwd {b : UE} (hb : b.nodes = []) : ∀ (m : TE) (s : UE), s ∈ (m.rdU b).nodes →
    s = UT.kap ∨ s = UT.tau b ∨ ∃ n ∈ m.nodes, s = n.rdU b
  | .x, _, h => by cases h
  | .cst _, _, h => by cases h
  | .sin, s, h => by
    rcases sinR_cosR_nodes hb s (Or.inl h) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | .cos, s, h => by
    rcases sinR_cosR_nodes hb s (Or.inr h) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | .add a c, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact (rdU_nodes_bwd hb a s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_left _ hn, e⟩)
    · exact (rdU_nodes_bwd hb c s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_right _ hn, e⟩)
  | .mul a c, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact (rdU_nodes_bwd hb a s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_left _ hn, e⟩)
    · exact (rdU_nodes_bwd hb c s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_right _ hn, e⟩)
  | .neg a, s, h => rdU_nodes_bwd hb a s h
  | .inv a, s, h => rdU_nodes_bwd hb a s h
  | .root k a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact (rdU_nodes_bwd hb a s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_left _ hn, e⟩)
    · exact Or.inr (Or.inr ⟨.root k a, List.mem_append_right _ (List.mem_singleton_self _),
        List.mem_singleton.mp h⟩)
  | .exp a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact (rdU_nodes_bwd hb a s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_left _ hn, e⟩)
    · exact Or.inr (Or.inr ⟨.exp a, List.mem_append_right _ (List.mem_singleton_self _),
        List.mem_singleton.mp h⟩)
  | .log a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact (rdU_nodes_bwd hb a s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_left _ hn, e⟩)
    · exact Or.inr (Or.inr ⟨.log a, List.mem_append_right _ (List.mem_singleton_self _),
        List.mem_singleton.mp h⟩)
  | .atan a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact (rdU_nodes_bwd hb a s h).imp id (Or.imp id fun ⟨n, hn, e⟩ ↦
        ⟨n, List.mem_append_left _ hn, e⟩)
    · exact Or.inr (Or.inr ⟨.atan a, List.mem_append_right _ (List.mem_singleton_self _),
        List.mem_singleton.mp h⟩)

/-- The value of an expression without node does not depend on the values of the nodes. -/
lemma val_noNodes {E : Type*} [Field E] (x : E) (ρ ρ' : UE → E) : ∀ b : UE, b.nodes = [] →
    UE.val x ρ b = UE.val x ρ' b
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a c, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [UE.val, val_noNodes x ρ ρ' a h.1, val_noNodes x ρ ρ' c h.2]
  | .mul a c, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [UE.val, val_noNodes x ρ ρ' a h.1, val_noNodes x ρ ρ' c h.2]
  | .neg a, h => by simp only [UE.val, val_noNodes x ρ ρ' a h]
  | .inv a, h => by simp only [UE.val, val_noNodes x ρ ρ' a h]
  | .root _ _, h => by simp [UE.nodes] at h
  | .exp _, h => by simp [UE.nodes] at h
  | .log _, h => by simp [UE.nodes] at h
  | .atan _, h => by simp [UE.nodes] at h

/-! ### The model -/

/-- The expression of the model: the reading of `te` and `τ = exp(i b)`. -/
def mT (b : UE) (te : TE) : UE := eT [b] (.u (te.rdU b))

lemma rdU_sub (b : UE) (te : TE) : ∀ s ∈ (te.rdU b).nodes, s ∈ (mT b te).nodes := by
  intro s hs
  simp only [mT, eT, UTN.shadow, UTN.core, UE.nodes, List.mem_append]
  exact Or.inl (Or.inr hs)

section Model

variable {z₀ : ℂ} {b : UE} {te : TE}

variable (z₀ b te) in
/-- `sin b` in the model. -/
def sT : RM.RF z₀ ov₀ (mT b te) := sinG z₀ [b] (.u (te.rdU b)) 0

variable (z₀ b te) in
/-- `cos b` in the model. -/
def cT : RM.RF z₀ ov₀ (mT b te) := cosG z₀ [b] (.u (te.rdU b)) 0

variable (z₀ b te) in
/-- The nodes of `Uni.TE` in the model: the nodes of their readings. -/
def ρT (n : TE) : RM.RF z₀ ov₀ (mT b te) := ρR z₀ ov₀ (mT b te) (n.rdU b)

/-- **In the model the value of an expression of `Uni.TE` is the value of its reading.** -/
theorem te_val (hg : Good z₀ ov₀ (mT b te)) : ∀ m : TE,
    TE.val (xR z₀ ov₀ (mT b te)) (sT z₀ b te) (cT z₀ b te) (ρT z₀ b te) m =
      UE.val (xR z₀ ov₀ (mT b te)) (ρR z₀ ov₀ (mT b te)) (m.rdU b)
  | .x => rfl
  | .cst _ => rfl
  | .add a c => by simp only [TE.val, TE.rdU, UE.val, te_val hg a, te_val hg c]
  | .mul a c => by simp only [TE.val, TE.rdU, UE.val, te_val hg a, te_val hg c]
  | .neg a => by simp only [TE.val, TE.rdU, UE.val, te_val hg a]
  | .inv a => by simp only [TE.val, TE.rdU, UE.val, te_val hg a]
  | .sin => by
    have h := val_read (e := UTN.u (te.rdU b)) hg (UTN.sinK 0 1) rfl
    simp only [UTN.val, UT.csK] at h
    refine Eq.symm (h.trans ?_)
    show 0 * cosG z₀ [b] (.u (te.rdU b)) 0 + 1 * sinG z₀ [b] (.u (te.rdU b)) 0 =
      sinG z₀ [b] (.u (te.rdU b)) 0
    ring
  | .cos => by
    have h := val_read (e := UTN.u (te.rdU b)) hg (UTN.cosK 0 1) rfl
    simp only [UTN.val, UT.csK] at h
    refine Eq.symm (h.trans ?_)
    show 1 * cosG z₀ [b] (.u (te.rdU b)) 0 - 0 * sinG z₀ [b] (.u (te.rdU b)) 0 =
      cosG z₀ [b] (.u (te.rdU b)) 0
    ring
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

/-- **The nodes of `te` are realized in the model.** -/
theorem te_realizes (hg : Good z₀ ov₀ (mT b te)) (hn : noCLog (mT b te) = true) :
    TE.Realizes (xR z₀ ov₀ (mT b te)) (sT z₀ b te) (cT z₀ b te) (ρT z₀ b te) te := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := realizes_R_noCLog _ hg hn
  refine ⟨fun n a h ↦ ?_, fun a h ↦ ?_, fun a h ↦ ?_, fun a h ↦ ?_, fun c h hc ↦ ?_⟩
  · rw [te_val hg a]
    exact h1 n (a.rdU b) (rdU_sub b te _ (rdU_nodes_fwd b te _ h))
  · rw [te_val hg a]
    exact h2 (a.rdU b) (rdU_sub b te _ (rdU_nodes_fwd b te _ h))
  · rw [te_val hg a]
    exact h3 (a.rdU b) (rdU_sub b te _ (rdU_nodes_fwd b te _ h))
  · rw [te_val hg a]
    exact h4 (a.rdU b) (rdU_sub b te _ (rdU_nodes_fwd b te _ h))
  · exact h5 c (rdU_sub b te _ (rdU_nodes_fwd b te _ h)) hc

/-- `τ = C + i S` in the model. -/
lemma tau_eq : ρR z₀ ov₀ (mT b te) (UT.tau b) =
    cT z₀ b te + algebraMap ℂ _ Complex.I * sT z₀ b te := by
  have h := A_I (z₀ := z₀) (bs := [b]) (e := UTN.u (te.rdU b))
  have h2 := two_B (z₀ := z₀) (bs := [b]) (e := UTN.u (te.rdU b))
  show tauG z₀ [b] (.u (te.rdU b)) 0 = cosG z₀ [b] (.u (te.rdU b)) 0 +
    algebraMap ℂ _ Complex.I * sinG z₀ [b] (.u (te.rdU b)) 0
  simp only [sinG, cosG]
  linear_combination (-(tauG z₀ [b] (.u (te.rdU b)) 0 - (tauG z₀ [b] (.u (te.rdU b)) 0)⁻¹)) * h
    - tauG z₀ [b] (.u (te.rdU b)) 0 * h2

/-- **The field of the model is generated** by `x`, `S`, `C` and the nodes of `te`. -/
theorem te_gen (hb : b.nodes = []) (hg : Good z₀ ov₀ (mT b te)) :
    TE.Gen ℂ (xR z₀ ov₀ (mT b te)) (sT z₀ b te) (cT z₀ b te) (ρT z₀ b te) te := by
  intro z
  have hz := gen_T' (bs := [b]) (e := UTN.u (te.rdU b)) hg z
  refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
  have hS : sT z₀ b te ∈ IntermediateField.adjoin ℂ (insert (xR z₀ ov₀ (mT b te))
      (insert (sT z₀ b te) (insert (cT z₀ b te) (ρT z₀ b te '' {t | t ∈ te.nodes})))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hC : cT z₀ b te ∈ IntermediateField.adjoin ℂ (insert (xR z₀ ov₀ (mT b te))
      (insert (sT z₀ b te) (insert (cT z₀ b te) (ρT z₀ b te '' {t | t ∈ te.nodes})))) :=
    IntermediateField.subset_adjoin _ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  rintro y (rfl | ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨s, hs, rfl⟩))
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  · obtain rfl : j = 0 := by simpa using hj
    exact hS
  · obtain rfl : j = 0 := by simpa using hj
    exact hC
  · have hs' : s ∈ (te.rdU b).nodes := by
      simpa [UTN.shadow, UTN.sumL, UTN.core, UE.nodes, hb] using hs
    rcases rdU_nodes_bwd hb te s hs' with rfl | rfl | ⟨n, hn, rfl⟩
    · have hκ := ρR_kap (z₀ := z₀) (bs := [b]) (e := UTN.u (te.rdU b)) hg (j := 0) (by simp)
      show ρR z₀ ov₀ (mT b te) UT.kap ∈ _
      rw [show ρR z₀ ov₀ (mT b te) UT.kap = algebraMap ℂ _ Complex.I from hκ]
      exact IntermediateField.algebraMap_mem _ _
    · show ρR z₀ ov₀ (mT b te) (UT.tau b) ∈ _
      rw [tau_eq]
      exact add_mem hC (mul_mem (IntermediateField.algebraMap_mem _ _) hS)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩)))

end Model

/-- **A decider of `Uni.TE` proved in every differential field** with `S′ = b′ C`,
`C′ = −b′ S`, `S² + C² = 1` (`b` an expression in `x` without node), constants `Kc`, the nodes
realized and the field generated: the shape of `hDecideX_spec` (`b = x`) and of
`sqDecideX_spec` (`b = x²`). -/
def TEOKb (b : UE) (D : TE → Option Bool) : Prop :=
  ∀ (e : TE) (ans : Bool), D e = some ans →
    ∀ (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
      [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
    (∀ c : Kc, c′ = 0) → (∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) →
    ∀ (x S C : E) (ρ : TE → E), x′ = 1 →
      S′ = (UE.val x (fun _ ↦ 0) b)′ * C → C′ = -((UE.val x (fun _ ↦ 0) b)′ * S) →
      S ^ 2 + C ^ 2 = 1 → TE.Realizes x S C ρ e → TE.Gen Kc x S C ρ e →
      (ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e))

/-- **A decision in `S = sin b`, `C = cos b` on `Uni.TE` is the decision for the function
typed**: `a` the typed expression (with `sin`, `cos`), `tk` the typed side with the multiples,
`D` run on its expansion `tk.toTE`. No transcendence hypothesis and no axiom beyond the three
standard ones: the model expression has no logarithm of a constant. -/
theorem te_real {D : TE → Option Bool} {b : UE} (hD : TEOKb b D) (hb : b.nodes = [])
    {a : UET} {tk : TK} {ans : Bool} {t : ℚ} (h : D tk.toTE = some ans)
    (hr : rd t a.toUE (tk.rdU b) = true) (hga : Good (t : ℂ) ov0 a.toUE)
    (hg : Good (t : ℂ) ov0 (mT b tk.toTE)) (hn : noCLog (mT b tk.toTE) = true) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 (tk.rdU b) := by
  let _ := cDiff
  have := DF_diffAlg (T (t : ℂ) ov₀ (mT b tk.toTE))
  have hS := sinG_deriv' (bs := [b]) (e := UTN.u (tk.toTE.rdU b)) hg 0 (by simp)
  have hCd := cosG_deriv' (bs := [b]) (e := UTN.u (tk.toTE.rdU b)) hg 0 (by simp)
  rw [show UTN.arg [b] 0 = b from rfl,
    val_noNodes _ _ (fun _ ↦ 0) b hb] at hS hCd
  have h1 := hD tk.toTE ans h ℂ (RM.RF (t : ℂ) ov₀ (mT b tk.toTE)) (fun _ ↦ rfl) (DF_const _)
    (xR (t : ℂ) ov₀ (mT b tk.toTE)) (sT (t : ℂ) b tk.toTE) (cT (t : ℂ) b tk.toTE)
    (ρT (t : ℂ) b tk.toTE) (xR_deriv _) hS hCd
    (sinG_cosG' (bs := [b]) (e := UTN.u (tk.toTE.rdU b)) hg 0 (by simp))
    (te_realizes hg hn) (te_gen hb hg)
  rw [te_val hg] at h1
  have h2 := hei_gR_nodes (e₁ := tk.toTE.rdU b) hg (rdU_sub b _)
  have hgU : Good (t : ℂ) ov0 (tk.toTE.rdU b) :=
    HR.good_of_nodes _ fun s hs ↦ good_of_node _ hg s (rdU_sub b _ s hs)
  have hf : fv ov0 a.toUE =ᶠ[𝓝 (t : ℂ)] fv ov0 (tk.toTE.rdU b) := by
    filter_upwards [rd_spec _ _ hr] with z hz
    rw [hz, fv_toTE]
  have h3 := hei_germ_eq' hga hgU hf
  refine ⟨h1.trans (h2.symm.trans h3.symm), ?_⟩
  filter_upwards [rd_spec _ _ hr] with z hz
  rw [← UET.fv_toUE a z, hz]

end Uni.R295

#print axioms Uni.R295.te_real
#print axioms Uni.R295.fv_toTE
#print axioms Uni.R295.te_gen
#print axioms Uni.R295.te_realizes
