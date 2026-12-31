import RischTragerBronstein.Mixed.FunSem
import RischTragerBronstein.Mixed.GermEq183

/-!
# `ExpLogRel`, `LogHomRel`, `LogExpRel` for the functions (a277)

`fsDecide` (`Mixed/FunSem.lean`) is correct in every differential field realizing the nodes of
its input that satisfies the three relations

* `ExpLogRel`: `d a = n log b` gives `exp(a)^d = bⁿ`;
* `LogHomRel`: `aᵐ = bⁿ` gives `m log a = n log b`;
* `LogExpRel`: `log(exp g) = g`.

Here they are proved in the field `RF z₀ ov0 e` of the functions (the germs at `z₀` of `z` and of
the node functions of `e`: complex exponential, principal logarithm; `Mixed/RealModel.lean`):

* **`expLogRel_R`**: at every point `z₀` good for `e`, without condition
  (`exp(n Log b) = bⁿ` for `b ≠ 0`);
* **`logHomRel_R`**: at a point good for `e` where the argument of every logarithm node of `e` has
  a positive real value (`LogPos z₀ e`);
* **`logExpRel_R`**: at a point good for `e` where the `g` of every node `log(exp g)` of `e` has a
  real value (`ExpReal z₀ e`).

The two conditions are needed: at a general good point `m Log a − n Log b` and `Log(exp g) − g`
are multiples of `2πi` that need not vanish (`2 Log(−1) ≠ Log 1`; `Log(exp(z)) ≠ z` near
`z₀ = 4i`). Both hold at a real point `t` where the arguments of the logarithms and of the roots
are positive (`Uni.RM.PosAt t e`): `logPos_of_posAt`, `expReal_of_posAt`, hence
`logHomRel_posAt`, `logExpRel_posAt`.

`fsPosChk t e` checks the two conditions at a rational point by the outward-rounded rational
enclosures of `Uni.RM.gk` (`fsPosChk_spec`); `fsPt e` is the first candidate point passing
`Uni.RM.goodChk` and `fsPosChk` (`fsPt_spec`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound` (these are identities of the
functions, no transcendence statement).
-/

open Filter Topology Set Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.style.longLine false

noncomputable section

namespace Uni.FR

open Uni.RM Uni.GE UE

variable {z₀ : ℂ}

/-! ### The conditions -/

/-- **The arguments of the logarithm nodes of `e` have positive real values at `z₀`.** -/
def LogPos (z₀ : ℂ) (e : UE) : Prop :=
  ∀ a, UE.log a ∈ e.nodes → ∃ r : ℝ, 0 < r ∧ fv ov0 a z₀ = (r : ℂ)

/-- **The `g` of the nodes `log(exp g)` of `e` have real values at `z₀`.** -/
def ExpReal (z₀ : ℂ) (e : UE) : Prop :=
  ∀ g, UE.log (.exp g) ∈ e.nodes → (fv ov0 g z₀).im = 0

lemma natCast_mer (k : ℕ) :
    ((k : Mer z₀)) = mk (fun _ ↦ (k : ℂ)) (MeromorphicAt.const _ z₀) := by
  rw [← Mer.algebraMap_eq, map_natCast]

lemma intCast_mer (k : ℤ) :
    ((k : Mer z₀)) = mk (fun _ ↦ (k : ℂ)) (MeromorphicAt.const _ z₀) := by
  rw [← Mer.algebraMap_eq, map_intCast]

lemma rpos_of {e a : UE} (hg : Good z₀ ov0 e) (hm : UE.log a ∈ e.nodes)
    (hp : ∃ r : ℝ, 0 < r ∧ fv ov0 a z₀ = (r : ℂ)) : RPos z₀ a := by
  have hgs : Good z₀ ov0 (.log a) := good_of_node e hg _ hm
  refine ⟨?_, hp⟩
  rcases hgs.2 with ⟨ha, _⟩ | ⟨c, _, rfl⟩
  · exact ha.continuousAt
  · show ContinuousAt (fun _ ↦ ((c : ℚ) : ℂ)) z₀
    exact continuousAt_const

/-- The argument of a logarithm node of an expression good at `z₀` does not vanish near `z₀`. -/
lemma log_arg_ne {e b : UE} (hg : Good z₀ ov0 e) (hb : UE.log b ∈ e.nodes) :
    ∀ᶠ z in 𝓝[≠] z₀, fv ov0 b z ≠ 0 := by
  have hgb : Good z₀ ov0 (.log b) := good_of_node e hg _ hb
  rcases hgb.2 with ⟨han, hs⟩ | ⟨c, hc, rfl⟩
  · exact eventually_nhdsWithin_of_eventually_nhds
      (han.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hs))
  · refine Eventually.of_forall fun z ↦ ?_
    show ((c : ℚ) : ℂ) ≠ 0
    exact_mod_cast hc

/-! ### The three relations -/

/-- **`ExpLogRel` holds in the field of the functions**, at every point good for `e`:
`d a = n log b` gives `exp(a)^d = exp(n log b) = bⁿ`. -/
theorem expLogRel_R (e : UE) (hg : Good z₀ ov0 e) :
    ExpLogRel (xR z₀ ov0 e) (ρR z₀ ov0 e) e := by
  intro a b ha hb n d _ hrel
  have hga : Good z₀ ov0 (.exp a) := good_of_node e hg _ ha
  have hgb : Good z₀ ov0 (.log b) := good_of_node e hg _ hb
  have hrel' := congrArg (fun z : Uni.RM.RF z₀ ov0 e ↦ (z : Mer z₀)) hrel
  push_cast at hrel'
  rw [val_R_coe e a (nodes_sub_exp ha), val_M a hga.1, ρR_coe hb, ρM_eq (mer _ hgb),
    natCast_mer, intCast_mer, mk_mul, mk_mul, mk_eq_mk] at hrel'
  apply Subtype.ext
  have hz : ∀ (u : Uni.RM.RF z₀ ov0 e) (k : ℤ),
      ((u ^ k : Uni.RM.RF z₀ ov0 e) : Mer z₀) = (u : Mer z₀) ^ k :=
    fun u k ↦ map_zpow₀ (DS (T z₀ ov0 e)).val.toRingHom u k
  push_cast
  rw [hz, ρR_coe ha, ρM_eq (mer _ hga), val_R_coe e b (nodes_sub_log hb), val_M b hgb.1,
    mk_pow, mk_zpow_eq, mk_eq_mk]
  filter_upwards [hrel', log_arg_ne hg hb] with z hzz hb0
  have hz' : (d : ℂ) * fv ov0 a z = (n : ℂ) * Complex.log (fv ov0 b z) := hzz
  show Complex.exp (fv ov0 a z) ^ d = fv ov0 b z ^ n
  rw [← Complex.exp_nat_mul, hz', Complex.exp_int_mul, Complex.exp_log hb0]

/-- **`LogHomRel` holds in the field of the functions** at a point good for `e` where the
arguments of the logarithm nodes have positive real values: `aᵐ = bⁿ` near `z₀` gives
`m Log a = n Log b` near `z₀` (both sides have their imaginary part in `(−π, π)` near `z₀`,
where it is `0`, and the same exponential). -/
theorem logHomRel_R (e : UE) (hg : Good z₀ ov0 e) (hp : LogPos z₀ e) :
    LogHomRel (xR z₀ ov0 e) (ρR z₀ ov0 e) e := by
  intro a b ha hb m n hrel
  have hga : Good z₀ ov0 (.log a) := good_of_node e hg _ ha
  have hgb : Good z₀ ov0 (.log b) := good_of_node e hg _ hb
  have hra : RPos z₀ a := rpos_of hg ha (hp a ha)
  have hrb : RPos z₀ b := rpos_of hg hb (hp b hb)
  have hrel' := congrArg (fun z : Uni.RM.RF z₀ ov0 e ↦ (z : Mer z₀)) hrel
  push_cast at hrel'
  rw [val_R_coe e a (nodes_sub_log ha), val_R_coe e b (nodes_sub_log hb), val_M a hga.1,
    val_M b hgb.1, mk_pow, mk_pow, mk_eq_mk] at hrel'
  apply Subtype.ext
  push_cast
  rw [ρR_coe ha, ρR_coe hb, ρM_eq (mer _ hga), ρM_eq (mer _ hgb), natCast_mer, natCast_mer,
    mk_mul, mk_mul, mk_eq_mk]
  have e1 := lsum_ev [(a, (m : ℤ))] (fun ak hak ↦ by
    rw [List.mem_singleton.mp hak]; exact hra)
  have e2 := lsum_ev [(b, (n : ℤ))] (fun ak hak ↦ by
    rw [List.mem_singleton.mp hak]; exact hrb)
  filter_upwards [hrel', eventually_nhdsWithin_of_eventually_nhds e1,
    eventually_nhdsWithin_of_eventually_nhds e2] with z hzz h1 h2
  obtain ⟨h11, h12, h13⟩ := h1
  obtain ⟨h21, h22, h23⟩ := h2
  have ha0 : fv ov0 a z ≠ 0 := h11 (a, (m : ℤ)) (List.mem_singleton.mpr rfl)
  have hb0 : fv ov0 b z ≠ 0 := h21 (b, (n : ℤ)) (List.mem_singleton.mpr rfl)
  have sa : lsum [(a, (m : ℤ))] z = (m : ℂ) * Complex.log (fv ov0 a z) := by simp [lsum]
  have sb : lsum [(b, (n : ℤ))] z = (n : ℂ) * Complex.log (fv ov0 b z) := by simp [lsum]
  rw [sa] at h12 h13
  rw [sb] at h22 h23
  have hz' : fv ov0 a z ^ m = fv ov0 b z ^ n := hzz
  have ea : Complex.exp ((m : ℂ) * Complex.log (fv ov0 a z)) = fv ov0 a z ^ m := by
    rw [Complex.exp_nat_mul, Complex.exp_log ha0]
  have eb : Complex.exp ((n : ℂ) * Complex.log (fv ov0 b z)) = fv ov0 b z ^ n := by
    rw [Complex.exp_nat_mul, Complex.exp_log hb0]
  show (m : ℂ) * Complex.log (fv ov0 a z) = (n : ℂ) * Complex.log (fv ov0 b z)
  calc (m : ℂ) * Complex.log (fv ov0 a z)
      = Complex.log (Complex.exp ((m : ℂ) * Complex.log (fv ov0 a z))) :=
        (Complex.log_exp h12 h13.le).symm
    _ = Complex.log (Complex.exp ((n : ℂ) * Complex.log (fv ov0 b z))) := by rw [ea, eb, hz']
    _ = (n : ℂ) * Complex.log (fv ov0 b z) := Complex.log_exp h22 h23.le

/-- **`LogExpRel` holds in the field of the functions** at a point good for `e` where the `g` of
the nodes `log(exp g)` have real values: `Log(exp(g(z))) = g(z)` near `z₀` (the imaginary part
of `g` is in `(−π, π)` near `z₀`). -/
theorem logExpRel_R (e : UE) (hg : Good z₀ ov0 e) (hr : ExpReal z₀ e) :
    LogExpRel (xR z₀ ov0 e) (ρR z₀ ov0 e) e := by
  intro g hm
  have hgs : Good z₀ ov0 (.log (.exp g)) := good_of_node e hg _ hm
  have hge : Good z₀ ov0 (.exp g) := hgs.1
  have hgg : Good z₀ ov0 g := hge.1
  have han : AnalyticAt ℂ (fv ov0 g) z₀ := hge.2.2 rfl
  apply Subtype.ext
  rw [ρR_coe hm, ρM_eq (mer _ hgs),
    val_R_coe e g (fun s hs ↦ nodes_sub_log hm s (List.mem_append_left _ hs)), val_M g hgg,
    mk_eq_mk]
  have hci : ContinuousAt (fun z ↦ (fv ov0 g z).im) z₀ :=
    Complex.continuous_im.continuousAt.comp han.continuousAt
  have hmem : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((fv ov0 g z₀).im) := by
    rw [hr g hm]; exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hci.preimage_mem_nhds hmem)]
    with z hz
  show Complex.log (Complex.exp (fv ov0 g z)) = fv ov0 g z
  exact Complex.log_exp hz.1 hz.2.le

/-! ### Real points where the arguments of the logarithms are positive -/

lemma posAt_of_node {t : ℝ} : ∀ (e : UE), PosAt t e → ∀ s ∈ e.nodes, PosAt t s
  | .x, _, _, hs => by cases hs
  | .cst _, _, _, hs => by cases hs
  | .add a b, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact posAt_of_node a h.1 s hs
    · exact posAt_of_node b h.2 s hs
  | .mul a b, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact posAt_of_node a h.1 s hs
    · exact posAt_of_node b h.2 s hs
  | .neg a, h, s, hs => posAt_of_node a h s hs
  | .inv a, h, s, hs => posAt_of_node a h s hs
  | .root n a, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact posAt_of_node a h.1 s hs
    · rw [List.mem_singleton.mp hs]; exact h
  | .exp a, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact posAt_of_node a h s hs
    · rw [List.mem_singleton.mp hs]; exact h
  | .log a, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact posAt_of_node a h.1 s hs
    · rw [List.mem_singleton.mp hs]; exact h
  | .atan a, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact posAt_of_node a h s hs
    · rw [List.mem_singleton.mp hs]; exact h

/-- At a real point where the arguments of the logarithms and roots are positive (`PosAt`), the
arguments of the logarithm nodes have positive real values. -/
theorem logPos_of_posAt {t : ℝ} {e : UE} (hp : PosAt t e) : LogPos (t : ℂ) e := fun a ha ↦ by
  have h : PosAt t (.log a) := posAt_of_node e hp _ ha
  exact ⟨rv a t, h.2, fv_ofReal t a h.1⟩

/-- At such a point the `g` of the nodes `log(exp g)` have real values. -/
theorem expReal_of_posAt {t : ℝ} {e : UE} (hp : PosAt t e) : ExpReal (t : ℂ) e := fun g hm ↦ by
  have h : PosAt t (.log (.exp g)) := posAt_of_node e hp _ hm
  have hgp : PosAt t g := h.1
  have := fv_ofReal t g hgp
  show (fv ov0 g (t : ℂ)).im = 0
  rw [this]; exact Complex.ofReal_im _

/-- **`LogHomRel` at a real point** good for `e` where the arguments of the logarithms and roots
are positive. -/
theorem logHomRel_posAt (t : ℝ) (e : UE) (hg : Good (t : ℂ) ov0 e) (hp : PosAt t e) :
    LogHomRel (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) e :=
  logHomRel_R e hg (logPos_of_posAt hp)

/-- **`LogExpRel` at a real point** good for `e` where the arguments of the logarithms and roots
are positive. -/
theorem logExpRel_posAt (t : ℝ) (e : UE) (hg : Good (t : ℂ) ov0 e) (hp : PosAt t e) :
    LogExpRel (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) e :=
  logExpRel_R e hg (expReal_of_posAt hp)

/-! ### The check at a rational point -/

/-- The value at `t` has a real enclosure by `Uni.RM.gk`. -/
def realChk (t : ℚ) (g : UE) : Bool :=
  match gk [] t g with
  | some (some (_, _)) => true
  | _ => false

theorem realChk_spec {t : ℚ} {g : UE} (h : realChk t g = true) :
    (fv ov0 g (t : ℂ)).im = 0 := by
  unfold realChk at h
  split at h
  · next lo hi hgk =>
    obtain ⟨-, -, v, hv, -, -⟩ :=
      gk_good (ov := ov0) (ovs := []) (t := t) (fun _ _ h ↦ by cases h) g _ hgk
    rw [hv]; exact Complex.ofReal_im v
  · cases h

/-- **The check of `LogPos` and `ExpReal` at a rational point**: the argument of every
logarithm node has a positive lower bound (`Uni.GE.rposChk`), and the `g` of every node
`log(exp g)` a real enclosure. -/
def fsPosChk (t : ℚ) (e : UE) : Bool :=
  e.nodes.all fun s ↦
    match s with
    | .log a => rposChk t a &&
        (match a with
        | .exp g => realChk t g
        | _ => true)
    | _ => true

theorem fsPosChk_spec {t : ℚ} {e : UE} (h : fsPosChk t e = true) :
    LogPos (t : ℂ) e ∧ ExpReal (t : ℂ) e := by
  rw [fsPosChk, List.all_eq_true] at h
  constructor
  · intro a ha
    have h1 := h _ ha
    simp only [Bool.and_eq_true] at h1
    exact (rposChk_spec h1.1).2
  · intro g hm
    have h1 := h _ hm
    simp only [Bool.and_eq_true] at h1
    exact realChk_spec h1.2

/-- The depth of nested exponentials (the gate of the point checks: the rational enclosures of
an exponential of an exponential are astronomically large; the tool's cost, no part of a
theorem). -/
def expDepth : UE → ℕ
  | .x | .cst _ => 0
  | .add a b | .mul a b => max (expDepth a) (expDepth b)
  | .neg a | .inv a | .root _ a | .log a | .atan a => expDepth a
  | .exp a => expDepth a + 1

/-- The candidate points. -/
def fsPts : List ℚ :=
  [1 / 2, 1 / 3, 2, 3 / 2, 1 / 5, 3, 1 / 10, 5, 10, 9 / 10, 1 / 100, 4, 5 / 2, 7 / 2, 1, 20, 100,
    -1 / 2, -2, -1 / 3, -3, -5, -1, -10]

/-- **The search for a point** good for `e` where `fsPosChk` passes. -/
def fsPt (e : UE) : Option ℚ :=
  if expDepth e ≤ 1 then fsPts.find? fun t ↦ goodChk [] t e && fsPosChk t e else none

theorem fsPt_spec {t : ℚ} {e : UE} (h : fsPt e = some t) :
    Good (t : ℂ) ov0 e ∧ LogPos (t : ℂ) e ∧ ExpReal (t : ℂ) e := by
  unfold fsPt at h
  split_ifs at h
  have h' := List.find?_some h
  simp only [Bool.and_eq_true] at h'
  exact ⟨goodChk_spec (ov := ov0) (fun _ _ h ↦ by cases h) h'.1, fsPosChk_spec h'.2⟩

/-- **The three relations at the point found.** -/
theorem rels_of_fsPt {t : ℚ} {e : UE} (h : fsPt e = some t) :
    ExpLogRel (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) e ∧
      LogHomRel (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) e ∧
      LogExpRel (xR (t : ℂ) ov0 e) (ρR (t : ℂ) ov0 e) e := by
  obtain ⟨hg, hp, hr⟩ := fsPt_spec h
  exact ⟨expLogRel_R e hg, logHomRel_R e hg hp, logExpRel_R e hg hr⟩

end Uni.FR
