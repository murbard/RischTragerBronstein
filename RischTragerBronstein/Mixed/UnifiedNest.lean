import RischTragerBronstein.Mixed.UnifiedTrigTN
import RischTragerBronstein.Mixed.UnifiedRadExact

/-!
# Sines, cosines and tangents of arbitrary arguments: substitutions `u = g`

`NE`: the expressions of `UE` with the sine, the cosine and the tangent of any subexpression
(nested to any depth: `cos(sin(1/(x + 3)))`, `exp(tan(exp(−x²)))`). In a differential field `E`
with `x′ = 1`, a function `ν` gives each node a value (`NE.Clause`): the nodes of `UE` as in
`UE.Realizes`; `sin a`, `cos a` a pair `S`, `C` with `S′ = a′ C`, `C′ = −a′ S`, `S² + C² = 1`;
`tan a = S/C` with `C ≠ 0`.

**The substitution `u = g`** (`subOK f g H`): `f = q · H(g) · g′` for a rational `q`, checked
in the normal form `EX.nf3` (the trigonometric nodes encoded as atoms, `enc`), `g′` the symbolic
derivative `dNE g`. When `g′ ≠ 0`, the derivation `(g′)⁻¹ d/dx` makes `u = g` a variable
(`u′ = 1`) and realizes the nodes of `H` in `u` (`clause_subst`); integrability of `H` for it is
integrability of `g′ H(g)` for `d/dx` (`hasElementaryIntegral_rescale_iff`). When `g′ = 0`,
`f = 0`. So an elementary integral of `H` gives one of `f` (`sok_sub`), recursively.

At the leaves, a decision function `D` correct in the shape of `uDecideS_spec` (`UOK`), on an
expression without trigonometric nodes (`sok_baseU`) or through `exp(i b)` for the sine, the
cosine and the tangent of one argument `b` (`runTrigG`, `sok_baseT`), in the subfield generated
by the nodes of the leaf (no generation hypothesis on `E`: these are answers *elementary*).

`nestDecide`: the certificate (the substitutions and the leaves) is searched by library code
(`findSC`) and every step is checked as it is found; its answers are *elementary*, correct in
every differential field realizing the nodes (`nestDecide_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- Expressions with the sine, the cosine and the tangent of any subexpression. -/
inductive NE : Type
  | x : NE
  | cst (q : ℚ) : NE
  | add (a b : NE) : NE
  | mul (a b : NE) : NE
  | neg (a : NE) : NE
  | inv (a : NE) : NE
  | root (n : ℕ) (a : NE) : NE
  | exp (a : NE) : NE
  | log (a : NE) : NE
  | atan (a : NE) : NE
  | sin (a : NE) : NE
  | cos (a : NE) : NE
  | tan (a : NE) : NE
  deriving DecidableEq, Repr, Inhabited

namespace NE

/-- The nodes: the subterms `root n a`, `exp a`, `log a`, `atan a`, `sin a`, `cos a`, `tan a`. -/
def nodes : NE → List NE
  | .x => []
  | .cst _ => []
  | .add a b => a.nodes ++ b.nodes
  | .mul a b => a.nodes ++ b.nodes
  | .neg a => a.nodes
  | .inv a => a.nodes
  | .root n a => a.nodes ++ [.root n a]
  | .exp a => a.nodes ++ [.exp a]
  | .log a => a.nodes ++ [.log a]
  | .atan a => a.nodes ++ [.atan a]
  | .sin a => a.nodes ++ [.sin a]
  | .cos a => a.nodes ++ [.cos a]
  | .tan a => a.nodes ++ [.tan a]

/-- The trigonometric partners of a node, whose values its clause also fixes. -/
def partners : NE → List NE
  | .sin a => [.cos a]
  | .cos a => [.sin a]
  | .tan a => [.sin a, .cos a]
  | _ => []

/-- A list of nodes with the partners. -/
def cl (L : List NE) : List NE := L ++ L.flatMap partners

/-- No root of order `0`. -/
def ok : NE → Bool
  | .x => true
  | .cst _ => true
  | .add a b => ok a && ok b
  | .mul a b => ok a && ok b
  | .neg a => ok a
  | .inv a => ok a
  | .root n a => decide (n ≠ 0) && ok a
  | .exp a => ok a
  | .log a => ok a
  | .atan a => ok a
  | .sin a => ok a
  | .cos a => ok a
  | .tan a => ok a

/-- Does `x` occur? -/
def hasX : NE → Bool
  | .x => true
  | .cst _ => false
  | .add a b => hasX a || hasX b
  | .mul a b => hasX a || hasX b
  | .neg a => hasX a
  | .inv a => hasX a
  | .root _ a => hasX a
  | .exp a => hasX a
  | .log a => hasX a
  | .atan a => hasX a
  | .sin a => hasX a
  | .cos a => hasX a
  | .tan a => hasX a

/-- `g` in place of `x`. -/
def subst (g : NE) : NE → NE
  | .x => g
  | .cst q => .cst q
  | .add a b => .add (subst g a) (subst g b)
  | .mul a b => .mul (subst g a) (subst g b)
  | .neg a => .neg (subst g a)
  | .inv a => .inv (subst g a)
  | .root n a => .root n (subst g a)
  | .exp a => .exp (subst g a)
  | .log a => .log (subst g a)
  | .atan a => .atan (subst g a)
  | .sin a => .sin (subst g a)
  | .cos a => .cos (subst g a)
  | .tan a => .tan (subst g a)

/-- **The symbolic derivative.** -/
def dNE : NE → Option NE
  | .x => some (.cst 1)
  | .cst _ => some (.cst 0)
  | .add a b => do pure (.add (← dNE a) (← dNE b))
  | .mul a b => do
    let da ← dNE a
    let db ← dNE b
    pure (.add (.mul da b) (.mul a db))
  | .neg a => (dNE a).map .neg
  | .inv a => (dNE a).map fun da ↦ .neg (.mul da (.mul (.inv a) (.inv a)))
  | .root n a =>
    if n = 0 then none
    else (dNE a).map fun da ↦ .mul (.mul da (.root n a)) (.inv (.mul (.cst n) a))
  | .exp a => (dNE a).map fun da ↦ .mul da (.exp a)
  | .log a => (dNE a).map fun da ↦ .mul da (.inv a)
  | .atan a => (dNE a).map fun da ↦ .mul da (.inv (.add (.cst 1) (.mul a a)))
  | .sin a => (dNE a).map fun da ↦ .mul da (.cos a)
  | .cos a => (dNE a).map fun da ↦ .neg (.mul da (.sin a))
  | .tan a => (dNE a).map fun da ↦ .mul da (.add (.cst 1) (.mul (.tan a) (.tan a)))

/-- The nodes of a node are nodes. -/
lemma nodes_sub : ∀ (w s : NE), s ∈ w.nodes → ∀ r ∈ s.nodes, r ∈ w.nodes
  | .x, s, hs, _, _ => by cases hs
  | .cst _, s, hs, _, _ => by cases hs
  | .add a b, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · exact List.mem_append_right _ (nodes_sub b s h r hr)
  | .mul a b, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · exact List.mem_append_right _ (nodes_sub b s h r hr)
  | .neg a, s, hs, r, hr => nodes_sub a s hs r hr
  | .inv a, s, hs, r, hr => nodes_sub a s hs r hr
  | .root n a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr; exact hr
  | .exp a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr; exact hr
  | .log a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr; exact hr
  | .atan a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr; exact hr
  | .sin a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr; exact hr
  | .cos a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr; exact hr
  | .tan a, s, hs, r, hr => by
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (nodes_sub a s h r hr)
    · rw [List.mem_singleton.mp h] at hr; exact hr

/-- The nodes of `subst g H` contain the images of the nodes of `H`. -/
lemma subst_nodes (g : NE) : ∀ (H n : NE), n ∈ H.nodes → subst g n ∈ (subst g H).nodes
  | .x, n, hn => by cases hn
  | .cst _, n, hn => by cases hn
  | .add a b, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · exact List.mem_append_right _ (subst_nodes g b n h)
  | .mul a b, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · exact List.mem_append_right _ (subst_nodes g b n h)
  | .neg a, n, hn => subst_nodes g a n hn
  | .inv a, n, hn => subst_nodes g a n hn
  | .root k a, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · rw [List.mem_singleton.mp h]; simp [subst, nodes]
  | .exp a, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · rw [List.mem_singleton.mp h]; simp [subst, nodes]
  | .log a, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · rw [List.mem_singleton.mp h]; simp [subst, nodes]
  | .atan a, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · rw [List.mem_singleton.mp h]; simp [subst, nodes]
  | .sin a, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · rw [List.mem_singleton.mp h]; simp [subst, nodes]
  | .cos a, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · rw [List.mem_singleton.mp h]; simp [subst, nodes]
  | .tan a, n, hn => by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (subst_nodes g a n h)
    · rw [List.mem_singleton.mp h]; simp [subst, nodes]

section Sem

variable {E : Type*} [Field E]

/-- **The value**, from `x` and the values of the nodes. -/
noncomputable def val (x : E) (ν : NE → E) : NE → E
  | .x => x
  | .cst q => (q : E)
  | .add a b => val x ν a + val x ν b
  | .mul a b => val x ν a * val x ν b
  | .neg a => -val x ν a
  | .inv a => (val x ν a)⁻¹
  | .root n a => ν (.root n a)
  | .exp a => ν (.exp a)
  | .log a => ν (.log a)
  | .atan a => ν (.atan a)
  | .sin a => ν (.sin a)
  | .cos a => ν (.cos a)
  | .tan a => ν (.tan a)

/-- The value of `subst g H` is the value of `H` at `u = g`, the nodes of `H` taking the values
of their images. -/
lemma val_subst (x : E) (ν : NE → E) (g : NE) : ∀ H : NE,
    val (val x ν g) (fun n ↦ ν (subst g n)) H = val x ν (subst g H)
  | .x => rfl
  | .cst q => rfl
  | .add a b => by simp only [val, subst, val_subst x ν g a, val_subst x ν g b]
  | .mul a b => by simp only [val, subst, val_subst x ν g a, val_subst x ν g b]
  | .neg a => by simp only [val, subst, val_subst x ν g a]
  | .inv a => by simp only [val, subst, val_subst x ν g a]
  | .root n a => rfl
  | .exp a => rfl
  | .log a => rfl
  | .atan a => rfl
  | .sin a => rfl
  | .cos a => rfl
  | .tan a => rfl

lemma val_congr (x : E) (ν₁ ν₂ : NE → E) : ∀ m : NE, (∀ n ∈ m.nodes, ν₁ n = ν₂ n) →
    val x ν₁ m = val x ν₂ m
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [val]
    rw [val_congr x ν₁ ν₂ a fun n hn ↦ h n (List.mem_append_left _ hn),
      val_congr x ν₁ ν₂ b fun n hn ↦ h n (List.mem_append_right _ hn)]
  | .mul a b, h => by
    simp only [val]
    rw [val_congr x ν₁ ν₂ a fun n hn ↦ h n (List.mem_append_left _ hn),
      val_congr x ν₁ ν₂ b fun n hn ↦ h n (List.mem_append_right _ hn)]
  | .neg a, h => by simp only [val]; rw [val_congr x ν₁ ν₂ a h]
  | .inv a, h => by simp only [val]; rw [val_congr x ν₁ ν₂ a h]
  | .root _ _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .exp _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .log _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .atan _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .sin _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .cos _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .tan _, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

variable [CharZero E] [Differential E]

/-- The sine and the cosine of `a`. -/
def Pair (x : E) (ν : NE → E) (a : NE) : Prop :=
  (ν (.sin a))′ = (val x ν a)′ * ν (.cos a) ∧ (ν (.cos a))′ = -((val x ν a)′ * ν (.sin a)) ∧
    ν (.sin a) ^ 2 + ν (.cos a) ^ 2 = 1

/-- **The defining equation of a node.** -/
def Clause (x : E) (ν : NE → E) : NE → Prop
  | .root n a => ν (.root n a) ^ n = val x ν a
  | .exp a => (ν (.exp a))′ = (val x ν a)′ * ν (.exp a) ∧ ν (.exp a) ≠ 0
  | .log a => (ν (.log a))′ = (val x ν a)′ / val x ν a ∧ val x ν a ≠ 0 ∧
      ∀ c : ℚ, a = .cst c → c ≠ 1 → ∀ P : ℚ[X], P ≠ 0 →
        P.eval₂ (algebraMap ℚ E) (ν (.log a)) ≠ 0
  | .atan a => (ν (.atan a))′ = (val x ν a)′ / (1 + val x ν a ^ 2) ∧ 1 + val x ν a ^ 2 ≠ 0
  | .sin a => Pair x ν a
  | .cos a => Pair x ν a
  | .tan a => Pair x ν a ∧ ν (.cos a) ≠ 0 ∧ ν (.tan a) = ν (.sin a) / ν (.cos a)
  | _ => True

/-- **`ν` realizes the nodes of the list.** -/
def Real (x : E) (ν : NE → E) (L : List NE) : Prop := ∀ n ∈ L, Clause x ν n

lemma real_cl {x : E} {ν : NE → E} {L : List NE} (h : Real x ν L) : Real x ν (cl L) := by
  intro n hn
  rcases List.mem_append.mp hn with hn | hn
  · exact h n hn
  · obtain ⟨m, hm, hp⟩ := List.mem_flatMap.mp hn
    have hc := h m hm
    cases m <;> simp only [partners, List.mem_cons, List.not_mem_nil, or_false] at hp
    · subst hp; exact hc
    · subst hp; exact hc
    · rcases hp with rfl | rfl
      · exact hc.1
      · exact hc.1

lemma real_mono {x : E} {ν : NE → E} {L L' : List NE} (h : Real x ν L) (hs : ∀ n ∈ L', n ∈ L) :
    Real x ν L' := fun n hn ↦ h n (hs n hn)

lemma pair_ne {x : E} {ν : NE → E} {a : NE} (h : Pair x ν a) (ha : (val x ν a)′ ≠ 0) :
    ν (.sin a) ≠ 0 ∧ ν (.cos a) ≠ 0 := by
  obtain ⟨hS, hC, hSC⟩ := h
  constructor
  · intro h0
    rw [h0, map_zero] at hS
    have : ν (.cos a) = 0 := (mul_eq_zero.mp hS.symm).resolve_left ha
    rw [h0, this] at hSC
    norm_num at hSC
  · intro h0
    rw [h0, map_zero] at hC
    have : ν (.sin a) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hC.symm)).resolve_left ha
    rw [h0, this] at hSC
    norm_num at hSC

/-- **The symbolic derivative has the value of the derivative.** -/
lemma dNE_val (x : E) (ν : NE → E) (hx : x′ = 1) : ∀ (m d : NE),
    (∀ n ∈ m.nodes, Clause x ν n) → dNE m = some d → val x ν d = (val x ν m)′
  | .x, d, _, h => by
    obtain rfl := Option.some.inj h
    simp [val, hx]
  | .cst q, d, _, h => by
    obtain rfl := Option.some.inj h
    simp [val, Differential.deriv_ratCast_L]
  | .add a b, d, hm, h => by
    simp only [dNE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨da, ha, db, hb, rfl⟩ := h
    simp only [val, map_add,
      dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha,
      dNE_val x ν hx b db (fun n hn ↦ hm n (List.mem_append_right _ hn)) hb]
  | .mul a b, d, hm, h => by
    simp only [dNE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨da, ha, db, hb, rfl⟩ := h
    simp only [val, Derivation.leibniz, smul_eq_mul,
      dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha,
      dNE_val x ν hx b db (fun n hn ↦ hm n (List.mem_append_right _ hn)) hb]
    ring
  | .neg a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [val, map_neg, dNE_val x ν hx a da hm ha]
  | .inv a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [val, Derivation.leibniz_inv, smul_eq_mul, dNE_val x ν hx a da hm ha]
    ring
  | .exp a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc : Clause x ν (.exp a) := hm _ (by simp [nodes])
    simp only [val, hc.1, dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .log a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc : Clause x ν (.log a) := hm _ (by simp [nodes])
    simp only [val, hc.1, div_eq_mul_inv,
      dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .atan a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc : Clause x ν (.atan a) := hm _ (by simp [nodes])
    simp only [val, hc.1, div_eq_mul_inv, Rat.cast_one, pow_two,
      dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .sin a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc : Clause x ν (.sin a) := hm _ (by simp [nodes])
    simp only [val, hc.1, dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .cos a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc : Clause x ν (.cos a) := hm _ (by simp [nodes])
    simp only [val, hc.2.1, dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha]
  | .tan a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc : Clause x ν (.tan a) := hm _ (by simp [nodes])
    obtain ⟨⟨hS, hC, hSC⟩, hC0, hT⟩ := hc
    simp only [val, dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha, hT,
      Rat.cast_one]
    rw [Derivation.leibniz_div, hS, hC]
    simp only [smul_eq_mul]
    field_simp
    ring
  | .root n a, d, hm, h => by
    unfold dNE at h
    split_ifs at h with hn
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 : Clause x ν (.root n a) := hm _ (by simp [nodes])
    have hd := dNE_val x ν hx a da (fun n hn ↦ hm n (List.mem_append_left _ hn)) ha
    simp only [val, Rat.cast_natCast, hd]
    set r := ν (.root n a)
    rw [← show r ^ n = val x ν a from h1]
    by_cases hr : r = 0
    · rw [hr, map_zero]
      simp
    · rw [Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul]
      have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring

/-- **The clauses in the variable `u = g`**: for the derivation `φ d/dx` with `φ g′ = 1`, the
nodes of `H` take the values of their images in `subst g H`. -/
lemma clause_subst (dE : Differential E) (φ : E) (x : E) (ν : NE → E) (g : NE) :
    ∀ n : NE, @Clause E _ _ dE x ν (subst g n) →
      @Clause E _ _ (rescale dE φ) (val x ν g) (fun m ↦ ν (subst g m)) n := by
  intro n hc
  have hv := val_subst x ν g
  have hd : ∀ z : E, (rescale dE φ).deriv z = φ * dE.deriv z := fun _ ↦ rfl
  cases n with
  | root k a =>
    show ν (subst g (.root k a)) ^ k = val (val x ν g) (fun m ↦ ν (subst g m)) a
    rw [hv]; exact hc
  | exp a =>
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, h2⟩
    show (rescale dE φ).deriv (ν (subst g (.exp a))) =
      (rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) * ν (subst g (.exp a))
    rw [hv, hd, hd]
    have : dE.deriv (ν (.exp (subst g a))) = dE.deriv (val x ν (subst g a)) *
      ν (.exp (subst g a)) := h1
    simp only [subst]
    rw [this]; ring
  | log a =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨?_, ?_, ?_⟩
    · show (rescale dE φ).deriv (ν (subst g (.log a))) =
        (rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) /
          val (val x ν g) (fun m ↦ ν (subst g m)) a
      rw [hv, hd, hd]
      have : dE.deriv (ν (.log (subst g a))) = dE.deriv (val x ν (subst g a)) /
        val x ν (subst g a) := h1
      simp only [subst]
      rw [this]; ring
    · rw [hv]; exact h2
    · intro c hc1 hc2 P hP
      subst hc1
      exact h3 c rfl hc2 P hP
  | atan a =>
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩
    · show (rescale dE φ).deriv (ν (subst g (.atan a))) =
        (rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) /
          (1 + val (val x ν g) (fun m ↦ ν (subst g m)) a ^ 2)
      rw [hv, hd, hd]
      have : dE.deriv (ν (.atan (subst g a))) = dE.deriv (val x ν (subst g a)) /
        (1 + val x ν (subst g a) ^ 2) := h1
      simp only [subst]
      rw [this]; ring
    · rw [hv]; exact h2
  | sin a =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨?_, ?_, h3⟩
    · show (rescale dE φ).deriv (ν (subst g (.sin a))) =
        (rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) * ν (subst g (.cos a))
      rw [hv, hd, hd]
      simp only [subst] at h1 ⊢
      rw [h1]; ring
    · show (rescale dE φ).deriv (ν (subst g (.cos a))) =
        -((rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) * ν (subst g (.sin a)))
      rw [hv, hd, hd]
      simp only [subst] at h2 ⊢
      rw [h2]; ring
  | cos a =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨?_, ?_, h3⟩
    · show (rescale dE φ).deriv (ν (subst g (.sin a))) =
        (rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) * ν (subst g (.cos a))
      rw [hv, hd, hd]
      simp only [subst] at h1 ⊢
      rw [h1]; ring
    · show (rescale dE φ).deriv (ν (subst g (.cos a))) =
        -((rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) * ν (subst g (.sin a)))
      rw [hv, hd, hd]
      simp only [subst] at h2 ⊢
      rw [h2]; ring
  | tan a =>
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hc
    refine ⟨⟨?_, ?_, h3⟩, h4, h5⟩
    · show (rescale dE φ).deriv (ν (subst g (.sin a))) =
        (rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) * ν (subst g (.cos a))
      rw [hv, hd, hd]
      simp only [subst] at h1 ⊢
      rw [h1]; ring
    · show (rescale dE φ).deriv (ν (subst g (.cos a))) =
        -((rescale dE φ).deriv (val (val x ν g) (fun m ↦ ν (subst g m)) a) * ν (subst g (.sin a)))
      rw [hv, hd, hd]
      simp only [subst] at h2 ⊢
      rw [h2]; ring
  | x => trivial
  | cst _ => trivial
  | add _ _ => trivial
  | mul _ _ => trivial
  | neg _ => trivial
  | inv _ => trivial

end Sem

/-! ### The normal form: the trigonometric nodes as atoms -/

/-- **The encoding in `UE`**: the trigonometric nodes as roots of order `0` (atoms). -/
def enc : NE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (enc a) (enc b)
  | .mul a b => .mul (enc a) (enc b)
  | .neg a => .neg (enc a)
  | .inv a => .inv (enc a)
  | .root n a => .root n (enc a)
  | .exp a => .exp (enc a)
  | .log a => .log (enc a)
  | .atan a => .atan (enc a)
  | .sin a => .root 0 (.add (.cst 1) (enc a))
  | .cos a => .root 0 (.add (.cst 2) (enc a))
  | .tan a => .root 0 (.add (.cst 3) (enc a))

/-- The trigonometric node of a tag. -/
def decT (q : ℚ) (a : NE) : NE := if q = 1 then .sin a else if q = 2 then .cos a else .tan a

/-- **The decoding.** -/
def dec : UE → NE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (dec a) (dec b)
  | .mul a b => .mul (dec a) (dec b)
  | .neg a => .neg (dec a)
  | .inv a => .inv (dec a)
  | .root 0 (.add (.cst q) a) => decT q (dec a)
  | .root n a => .root n (dec a)
  | .exp a => .exp (dec a)
  | .log a => .log (dec a)
  | .atan a => .atan (dec a)

lemma dec_enc : ∀ e : NE, ok e = true → dec (enc e) = e
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    simp only [enc, dec, dec_enc a h.1, dec_enc b h.2]
  | .mul a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    simp only [enc, dec, dec_enc a h.1, dec_enc b h.2]
  | .neg a, h => by simp only [enc, dec, dec_enc a h]
  | .inv a, h => by simp only [enc, dec, dec_enc a h]
  | .root n a, h => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [enc, dec, dec_enc a h.2]
  | .exp a, h => by simp only [enc, dec, dec_enc a h]
  | .log a, h => by simp only [enc, dec, dec_enc a h]
  | .atan a, h => by simp only [enc, dec, dec_enc a h]
  | .sin a, h => by simp only [enc, dec, decT, dec_enc a h]; norm_num
  | .cos a, h => by simp only [enc, dec, decT, dec_enc a h]; norm_num
  | .tan a, h => by simp only [enc, dec, decT, dec_enc a h]; norm_num

lemma ok_nodes : ∀ (e n : NE), ok e = true → n ∈ e.nodes → ok n = true
  | .x, _, _, hn => by cases hn
  | .cst _, _, _, hn => by cases hn
  | .add a b, n, h, hn => by
    simp only [ok, Bool.and_eq_true] at h
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h.1 hn
    · exact ok_nodes b n h.2 hn
  | .mul a b, n, h, hn => by
    simp only [ok, Bool.and_eq_true] at h
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h.1 hn
    · exact ok_nodes b n h.2 hn
  | .neg a, n, h, hn => ok_nodes a n h hn
  | .inv a, n, h, hn => ok_nodes a n h hn
  | .root k a, n, h, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · simp only [ok, Bool.and_eq_true] at h; exact ok_nodes a n h.2 hn
    · rw [List.mem_singleton.mp hn]; exact h
  | .exp a, n, h, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h hn
    · rw [List.mem_singleton.mp hn]; exact h
  | .log a, n, h, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h hn
    · rw [List.mem_singleton.mp hn]; exact h
  | .atan a, n, h, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h hn
    · rw [List.mem_singleton.mp hn]; exact h
  | .sin a, n, h, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h hn
    · rw [List.mem_singleton.mp hn]; exact h
  | .cos a, n, h, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h hn
    · rw [List.mem_singleton.mp hn]; exact h
  | .tan a, n, h, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact ok_nodes a n h hn
    · rw [List.mem_singleton.mp hn]; exact h

lemma ok_dNE : ∀ (m d : NE), ok m = true → dNE m = some d → ok d = true
  | .x, d, _, h => by obtain rfl := Option.some.inj h; rfl
  | .cst _, d, _, h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, d, hm, h => by
    simp only [dNE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨da, ha, db, hb, rfl⟩ := h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm.1 ha, ok_dNE b db hm.2 hb⟩
  | .mul a b, d, hm, h => by
    simp only [dNE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨da, ha, db, hb, rfl⟩ := h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨⟨ok_dNE a da hm.1 ha, hm.2⟩, hm.1, ok_dNE b db hm.2 hb⟩
  | .neg a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_dNE a da hm ha
  | .inv a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm ha, hm, hm⟩
  | .root n a, d, hm, h => by
    unfold dNE at h
    split_ifs at h with hn
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
    exact ⟨⟨ok_dNE a da hm.2 ha, hm⟩, trivial, hm.2⟩
  | .exp a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm ha, hm⟩
  | .log a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm ha, hm⟩
  | .atan a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm ha, trivial, hm, hm⟩
  | .sin a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm ha, hm⟩
  | .cos a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm ha, hm⟩
  | .tan a, d, hm, h => by
    obtain ⟨da, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ok, Bool.and_eq_true] at hm ⊢
    exact ⟨ok_dNE a da hm ha, trivial, hm, hm⟩

/-- The argument of a node. -/
def arg : NE → NE
  | .root _ a => a
  | .exp a => a
  | .log a => a
  | .atan a => a
  | .sin a => a
  | .cos a => a
  | .tan a => a
  | e => e

lemma arg_nodes : ∀ n : NE, ∀ s ∈ (arg n).nodes, s ∈ n.nodes
  | .root _ a, s, hs => List.mem_append_left _ hs
  | .exp a, s, hs => List.mem_append_left _ hs
  | .log a, s, hs => List.mem_append_left _ hs
  | .atan a, s, hs => List.mem_append_left _ hs
  | .sin a, s, hs => List.mem_append_left _ hs
  | .cos a, s, hs => List.mem_append_left _ hs
  | .tan a, s, hs => List.mem_append_left _ hs
  | .x, _, hs => hs
  | .cst _, _, hs => hs
  | .add _ _, _, hs => hs
  | .mul _ _, _, hs => hs
  | .neg _, _, hs => hs
  | .inv _, _, hs => hs

/-- `L` contains the nodes of its elements. -/
def Closed (L : List NE) : Prop := ∀ n ∈ L, ∀ s ∈ n.nodes, s ∈ L

lemma closed_nodes (e : NE) : Closed e.nodes := fun n hn s hs ↦ nodes_sub e n hn s hs

lemma cl_arg {L : List NE} (hL : Closed L) {n : NE} (hn : n ∈ cl L) :
    ∀ s ∈ (arg n).nodes, s ∈ L := by
  rcases List.mem_append.mp hn with hn | hn
  · exact fun s hs ↦ hL n hn s (arg_nodes n s hs)
  · obtain ⟨m, hm, hp⟩ := List.mem_flatMap.mp hn
    intro s hs
    cases m <;> simp only [partners, List.mem_cons, List.not_mem_nil, or_false] at hp
    · subst hp; exact hL _ hm s (arg_nodes _ s hs)
    · subst hp; exact hL _ hm s (arg_nodes _ s hs)
    · rcases hp with rfl | rfl
      · exact hL _ hm s (arg_nodes (.tan _) s hs)
      · exact hL _ hm s (arg_nodes (.tan _) s hs)

lemma cl_ok {L : List NE} (hok : ∀ n ∈ L, ok n = true) {n : NE} (hn : n ∈ cl L) :
    ok n = true := by
  rcases List.mem_append.mp hn with hn | hn
  · exact hok n hn
  · obtain ⟨m, hm, hp⟩ := List.mem_flatMap.mp hn
    have h := hok m hm
    cases m <;> simp only [partners, List.mem_cons, List.not_mem_nil, or_false] at hp
    · subst hp; exact h
    · subst hp; exact h
    · rcases hp with rfl | rfl <;> exact h

/-- The atoms: `x` and the encoded nodes with their partners. -/
def atoms (L : List NE) : List UE := .x :: (cl L).map enc

lemma atoms_cases (L : List NE) (i : ℕ) : (atoms L).getD i (.cst 0) = .cst 0 ∨
    (atoms L).getD i (.cst 0) = .x ∨ ∃ n ∈ cl L, (atoms L).getD i (.cst 0) = enc n := by
  by_cases hl : i < (atoms L).length
  · rw [List.getD_eq_getElem _ _ hl]
    have hm := List.getElem_mem hl
    simp only [atoms, List.mem_cons, List.mem_map] at hm
    rcases hm with h | ⟨n, hn, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hn, h.symm⟩)
  · left
    exact List.getD_eq_default _ _ (by omega)

lemma atoms_mem {L : List NE} {w : UE} (hw : w ∈ atoms L) : w = .x ∨ ∃ n ∈ cl L, w = enc n := by
  simp only [atoms, List.mem_cons, List.mem_map] at hw
  rcases hw with h | ⟨n, hn, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨n, hn, h.symm⟩

/-- A polynomial with constant monomials and a nonzero sum. -/
def constP (P : LD.Pol) : Bool :=
  P.all (fun t ↦ t.1.all (· = 0)) && decide ((P.map (·.2)).sum ≠ 0)

/-- The normal form without flags. -/
def nf0 (A : List UE) : UE → Option EX.NF := EX.nf3 A (fun _ ↦ false) LD.rl0 (fun _ ↦ false)

/-- The derivative of `a` is a nonzero rational constant. -/
def linNZ (A : List UE) (a : NE) : Bool :=
  match dNE a with
  | some d => match nf0 A (enc d) with
    | some r => ok d && constP r.1
    | none => false
  | none => false

/-- A radicand nonzero: a polynomial in `x` nonzero at a rational point. -/
def radNZ (A : List UE) (a : UE) : Bool :=
  match nf0 A a with
  | some r => EX.pxNZ r.1
  | none => false

/-- The atoms flagged nonzero: `x`, an exponential, a root of a nonzero polynomial in `x`, the
sine, the cosine, the tangent of an argument of nonzero constant derivative. -/
def nzW0 (A : List UE) : UE → Bool
  | .x => true
  | .exp _ => true
  | .log (.cst c) => decide (c ≠ 1)
  | .root 0 (.add (.cst _) a) => linNZ A (dec a)
  | .root (_ + 1) a => radNZ A a
  | _ => false

/-- With the atoms whose logarithm is an atom. -/
def nzW (A : List UE) (w : UE) : Bool := nzW0 A w || decide (UE.log w ∈ A)

/-- A table of the values of `f` below `n`. -/
def memo (f : ℕ → Bool) (n : ℕ) : ℕ → Bool :=
  let t := (List.range n).map f
  fun i ↦ t.getD i false

lemma memo_true {f : ℕ → Bool} {n i : ℕ} (h : memo f n i = true) : f i = true := by
  unfold memo at h
  by_cases hi : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)] at h
    simpa using h
  · rw [List.getD_eq_default _ _ (by simpa using hi)] at h
    cases h

/-- The base flags. -/
def fl0 (L : List NE) : ℕ → Bool :=
  memo (fun i ↦ nzW (atoms L) ((atoms L).getD i (.cst 0))) (atoms L).length

/-- The relations of the roots of monomials. -/
def rlN (L : List NE) : LD.Rel := LD.relA (atoms L) (fl0 L)

/-- The numerators of the arguments of the logarithms (nonzero). -/
def logN (A : List UE) (f : ℕ → Bool) (rl : LD.Rel) : List LD.Pol :=
  A.filterMap fun w ↦
    match w with
    | .log a => (EX.nf3 A f rl EX.pxNZ a).map (·.1)
    | _ => none

/-- Polynomials known nonzero: in `x` alone, proportional to the numerator of the argument of a
logarithm or to `P² + (M Q)²` for an arctangent. -/
def nzPf (A : List UE) (f : ℕ → Bool) (rl : LD.Rel) (P : LD.Pol) : Bool :=
  EX.pxNZ P || (logN A f rl).any (EX.propNZ rl P) || (EX.atanN A f rl A).any (EX.propNZ rl P)

/-- A numerator known nonzero: one term over nonzero atoms, or `nzP`. -/
def nzPol (f : ℕ → Bool) (rl : LD.Rel) (nzP : LD.Pol → Bool) (P : LD.Pol) : Bool :=
  (match LD.clean rl P with
    | [t] => decide (t.2 ≠ 0) && LD.nzM f t.1
    | _ => false) || nzP P

/-- `g′ ≠ 0` certified. -/
def nzgB (L : List NE) (g : NE) : Bool :=
  g.nodes.all (fun s ↦ decide (s ∈ cl L)) && ok g &&
    match dNE g with
    | some dg => ok dg &&
      match EX.nf3 (atoms L) (fl0 L) (rlN L) (nzPf (atoms L) (fl0 L) (rlN L)) (enc dg) with
      | some r => nzPol (fl0 L) (rlN L) (nzPf (atoms L) (fl0 L) (rlN L)) r.1
      | none => false
    | none => false

/-- The trigonometric atoms of the argument `g`. -/
def flG (g : NE) : UE → Bool
  | .root 0 (.add (.cst _) a) => decide (dec a = g)
  | _ => false

/-- The flags, with the trigonometric atoms of `g` when `g′ ≠ 0` is certified. -/
def flags1 (L : List NE) (g : NE) (nz : Bool) : ℕ → Bool :=
  memo (fun i ↦ fl0 L i || (nz && flG g ((atoms L).getD i (.cst 0)))) (atoms L).length

/-- The roots of radicands with a numerator known nonzero. -/
def flR (A : List UE) (fl : ℕ → Bool) (rl : LD.Rel) : UE → Bool
  | .root (_ + 1) a =>
    match EX.nf3 A fl rl (nzPf A fl rl) a with
    | some r => nzPol fl rl (nzPf A fl rl) r.1
    | none => false
  | _ => false

/-- **The flags.** -/
def flags (L : List NE) (g : NE) (nz : Bool) : ℕ → Bool :=
  let f1 := flags1 L g nz
  memo (fun i ↦ f1 i || flR (atoms L) f1 (rlN L) ((atoms L).getD i (.cst 0))) (atoms L).length

/-- The radicals `y` with `yⁿ M = p` (`M` a monomial in nonzero atoms). -/
def radEnt (A : List UE) (fl : ℕ → Bool) (rl : LD.Rel) (i : ℕ) :
    UE → Option (ℕ × ℕ × LD.Pol × List ℕ)
  | .root (k + 1) a =>
    match EX.nf3 A fl rl (nzPf A fl rl) a with
    | some r => if r.2.2 = EX.pone then some (i, k + 1, r.1, r.2.1) else none
    | none => none
  | _ => none

def radL (A : List UE) (fl : ℕ → Bool) (rl : LD.Rel) : List (ℕ × ℕ × LD.Pol × List ℕ) :=
  (List.range A.length).filterMap fun i ↦ radEnt A fl rl i (A.getD i (.cst 0))

/-- The reductions modulo the relations of the radicals, in turn. -/
def radAll (rl : LD.Rel) : List (ℕ × ℕ × LD.Pol × List ℕ) → LD.Pol → LD.Pol
  | [], P => LD.clean rl P
  | (iy, n, pP, M) :: l, P => radAll rl l (RX.radC rl iy n pP M P)

/-- `r = q s` modulo the relations of the radicals (cross multiplication). -/
def propRA (rl : LD.Rel) (l : List (ℕ × ℕ × LD.Pol × List ℕ)) (r s : EX.NF) : Bool :=
  let X := LD.pmul r.1 (LD.pmul [(s.2.1, 1)] s.2.2)
  let Y := LD.pmul s.1 (LD.pmul [(r.2.1, 1)] r.2.2)
  radAll rl l (X ++ LD.pneg (LD.pscale (LD.ratio rl (radAll rl l X) (radAll rl l Y)) Y)) = []

/-- **The identity check**: `f = q F` for a rational `q`, in the normal form over the atoms of
`L`. -/
def idCheck (L : List NE) (g f F : NE) : Bool :=
  let nz := nzgB L g
  let fl := flags L g nz
  ok f && ok F &&
    match EX.nf3 (atoms L) fl (rlN L) (nzPf (atoms L) fl (rlN L)) (enc f),
      EX.nf3 (atoms L) fl (rlN L) (nzPf (atoms L) fl (rlN L)) (enc F) with
    | some r, some s => EX.prop3 (rlN L) r s ||
        (decide (r.1.length * (s.2.2.length + 1) + s.1.length * (r.2.2.length + 1) ≤ 120) &&
          propRA (rlN L) (radL (atoms L) fl (rlN L)) r s)
    | _, _ => false

section SemN

variable {E : Type} [Field E] [CharZero E]

/-- The values of the encoded atoms. -/
noncomputable def ρE (ν : NE → E) : UE → E := fun w ↦ ν (dec w)

lemma enc_val (x : E) (ν : NE → E) : ∀ e : NE, ok e = true →
    UE.val x (ρE ν) (enc e) = val x ν e
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    simp only [enc, UE.val, val, enc_val x ν a h.1, enc_val x ν b h.2]
  | .mul a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    simp only [enc, UE.val, val, enc_val x ν a h.1, enc_val x ν b h.2]
  | .neg a, h => by simp only [enc, UE.val, val, enc_val x ν a h]
  | .inv a, h => by simp only [enc, UE.val, val, enc_val x ν a h]
  | .root n a, h => by
    show ν (dec (enc (.root n a))) = _
    rw [dec_enc _ h]; rfl
  | .exp a, h => by
    show ν (dec (enc (.exp a))) = _
    rw [dec_enc _ h]; rfl
  | .log a, h => by
    show ν (dec (enc (.log a))) = _
    rw [dec_enc _ h]; rfl
  | .atan a, h => by
    show ν (dec (enc (.atan a))) = _
    rw [dec_enc _ h]; rfl
  | .sin a, h => by
    show ν (dec (enc (.sin a))) = _
    rw [dec_enc _ h]; rfl
  | .cos a, h => by
    show ν (dec (enc (.cos a))) = _
    rw [dec_enc _ h]; rfl
  | .tan a, h => by
    show ν (dec (enc (.tan a))) = _
    rw [dec_enc _ h]; rfl

lemma mev_zero (g : ℕ → E) : ∀ m : List ℕ, m.all (· = 0) = true → LD.mev g m = 1
  | [], _ => rfl
  | k :: m, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [LD.mev, h.1, pow_zero, one_mul]
    exact mev_zero _ m (by simpa using h.2)

lemma pev_constP (g : ℕ → E) (P : LD.Pol) (h : constP P = true) : LD.pev g P ≠ 0 := by
  simp only [constP, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have e : LD.pev g P = (((P.map (·.2)).sum : ℚ) : E) := by
    have : ∀ Q : LD.Pol, (∀ t ∈ Q, t.1.all (· = 0) = true) →
        LD.pev g Q = (((Q.map (·.2)).sum : ℚ) : E) := by
      intro Q hQ
      induction Q with
      | nil => simp [LD.pev]
      | cons t Q ih =>
        rw [LD.pev_cons, ih (fun s hs ↦ hQ s (List.mem_cons_of_mem _ hs)),
          mev_zero g t.1 (hQ t (List.mem_cons_self))]
        push_cast
        simp
    exact this P (fun t ht ↦ by simpa using h.1 t ht)
  rw [e]
  exact_mod_cast h.2

lemma nf0_val (x : E) (ρ : UE → E) (A : List UE) (w : UE) (r : EX.NF) (h : nf0 A w = some r) :
    LD.mev (LD.gA x ρ A) r.2.1 ≠ 0 ∧ LD.pev (LD.gA x ρ A) r.2.2 ≠ 0 ∧
      UE.val x ρ w = LD.pev (LD.gA x ρ A) r.1 *
        (LD.mev (LD.gA x ρ A) r.2.1 * LD.pev (LD.gA x ρ A) r.2.2)⁻¹ := by
  have hrl : LD.RelOK (LD.gA x ρ A) LD.rl0 := fun i n c m h ↦ by simp [LD.rl0] at h
  obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x ρ A (fun _ ↦ false) LD.rl0 (fun _ ↦ false)
    (fun i hi ↦ by cases hi) hrl (fun P hP ↦ by cases hP) w r h
  exact ⟨LD.mev_ne_zero _ _ _ (fun i hi ↦ by cases hi) n₁, q₁, v₁⟩

variable [Differential E]

lemma enc_eq_root {n : NE} {k : ℕ} {a : UE} (h : enc n = .root (k + 1) a) :
    ∃ a', n = .root (k + 1) a' ∧ enc a' = a := by
  cases n <;> simp [enc] at h
  next k' a' => exact ⟨a', by rw [h.1], h.2⟩

lemma enc_eq_log {n : NE} {a : UE} (h : enc n = .log a) : ∃ a', n = .log a' ∧ enc a' = a := by
  cases n <;> simp [enc] at h
  next a' => exact ⟨a', rfl, h⟩

lemma enc_eq_atan {n : NE} {a : UE} (h : enc n = .atan a) : ∃ a', n = .atan a' ∧ enc a' = a := by
  cases n <;> simp [enc] at h
  next a' => exact ⟨a', rfl, h⟩

variable (x : E) (ν : NE → E) (L : List NE)

lemma gA_enc {i : ℕ} {n : NE} (h : (atoms L).getD i (.cst 0) = enc n) (hok : ok n = true) :
    LD.gA x (ρE ν) (atoms L) i = val x ν n := by
  unfold LD.gA; rw [h, enc_val x ν n hok]

lemma gA_zero : LD.gA x (ρE ν) (atoms L) 0 = x := rfl

variable {x ν L}
variable (hR : Real x ν L) (hL : Closed L) (hok : ∀ n ∈ L, ok n = true) (hx : x′ = 1)
include hR hL hok hx

lemma linNZ_ok {n : NE} (hn : n ∈ cl L) (h : linNZ (atoms L) (arg n) = true) :
    (val x ν (arg n))′ ≠ 0 := by
  unfold linNZ at h
  split at h
  · next d hd =>
    split at h
    · next r hr =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨n₁, q₁, v₁⟩ := nf0_val x (ρE ν) (atoms L) _ r hr
      rw [enc_val x ν d h.1] at v₁
      rw [← dNE_val x ν hx (arg n) d (fun s hs ↦ hR s (cl_arg hL hn s hs)) hd, v₁]
      exact mul_ne_zero (pev_constP _ _ h.2) (inv_ne_zero (mul_ne_zero n₁ q₁))
    · cases h
  · cases h

lemma radNZ_ok {a : UE} (h : radNZ (atoms L) a = true) : UE.val x (ρE ν) a ≠ 0 := by
  unfold radNZ at h
  split at h
  · next r hr =>
    obtain ⟨n₁, q₁, v₁⟩ := nf0_val x (ρE ν) (atoms L) _ r hr
    rw [v₁]
    exact mul_ne_zero (EX.pxNZ_ne x hx _ (gA_zero x ν L) _ h)
      (inv_ne_zero (mul_ne_zero n₁ q₁))
  · cases h

omit hL hx in
lemma logAt_ne {w : UE} (h : UE.log w ∈ atoms L) : UE.val x (ρE ν) w ≠ 0 := by
  rcases atoms_mem h with h0 | ⟨n', hn', h0⟩
  · cases h0
  · obtain ⟨a', rfl, rfl⟩ := enc_eq_log h0.symm
    have hokn := cl_ok hok hn'
    rw [enc_val x ν a' hokn]
    exact (real_cl hR _ hn').2.1

lemma fl0_ok : ∀ i, fl0 L i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0 := by
  intro i hi
  have h := memo_true hi
  simp only [nzW, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  swap
  · unfold LD.gA; exact logAt_ne hR hok h
  rcases atoms_cases L i with h0 | h0 | ⟨n, hn, h0⟩
  · rw [h0] at h; simp [nzW0] at h
  · unfold LD.gA; rw [h0]; exact x_ne_zero x hx
  · have hokn := cl_ok hok hn
    have hc := real_cl hR n hn
    rw [gA_enc x ν L h0 hokn]
    rw [h0] at h
    cases n with
    | exp a => exact hc.2
    | root k a =>
      cases k with
      | zero => simp [ok] at hokn
      | succ k =>
        simp only [enc, nzW0] at h
        have hoka : ok a = true := by simp only [ok, Bool.and_eq_true] at hokn; exact hokn.2
        have h1 := radNZ_ok hR hL hok hx h
        rw [enc_val x ν a hoka] at h1
        intro h2
        apply h1
        rw [← show ν (.root (k + 1) a) ^ (k + 1) = val x ν a from hc]
        show ν (.root (k + 1) a) ^ (k + 1) = 0
        rw [show val x ν (.root (k + 1) a) = ν (.root (k + 1) a) from rfl] at h2
        rw [h2]; simp
    | sin a =>
      simp only [enc, nzW0, dec_enc a hokn] at h
      exact (pair_ne hc (linNZ_ok hR hL hok hx hn h)).1
    | cos a =>
      simp only [enc, nzW0, dec_enc a hokn] at h
      exact (pair_ne hc (linNZ_ok hR hL hok hx hn h)).2
    | tan a =>
      simp only [enc, nzW0, dec_enc a hokn] at h
      have h2 := pair_ne hc.1 (linNZ_ok hR hL hok hx hn h)
      show ν (.tan a) ≠ 0
      rw [hc.2.2]
      exact div_ne_zero h2.1 h2.2
    | x => exact x_ne_zero x hx
    | cst _ => simp [enc, nzW0] at h
    | add _ _ => simp [enc, nzW0] at h
    | mul _ _ => simp [enc, nzW0] at h
    | neg _ => simp [enc, nzW0] at h
    | inv _ => simp [enc, nzW0] at h
    | log a =>
      cases a with
      | cst c =>
        simp only [enc, nzW0, decide_eq_true_eq] at h
        have := hc.2.2 c rfl h X X_ne_zero
        simpa [val] using this
      | _ => simp [enc, nzW0] at h
    | atan _ => simp [enc, nzW0] at h

lemma rlN_ok : LD.RelOK (LD.gA x (ρE ν) (atoms L)) (rlN L) := by
  intro i n c m h hn
  obtain ⟨a, hu, hv⟩ := LD.rootRel_val x (ρE ν) (atoms L) (fl0 L) (fl0_ok hR hL hok hx) _ n c m h
  rcases atoms_cases L i with h0 | h0 | ⟨n', hn', h0⟩
  · rw [h0] at hu; cases hu
  · rw [h0] at hu; cases hu
  · rw [h0] at hu
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a', rfl, rfl⟩ := enc_eq_root hu
    have hokn := cl_ok hok hn'
    have hoka : ok a' = true := by simp only [ok, Bool.and_eq_true] at hokn; exact hokn.2
    rw [gA_enc x ν L h0 hokn, ← hv, enc_val x ν a' hoka]
    exact real_cl hR _ hn'

lemma logN_ok (f : ℕ → Bool) (hf : ∀ i, f i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0)
    (rl : LD.Rel) (hrl : LD.RelOK (LD.gA x (ρE ν) (atoms L)) rl) :
    ∀ N ∈ logN (atoms L) f rl, LD.pev (LD.gA x (ρE ν) (atoms L)) N ≠ 0 := by
  intro N hN
  obtain ⟨w, hw, hN'⟩ := List.mem_filterMap.mp hN
  cases w
  case log a =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hN'
    obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl
      (fun P hP ↦ EX.pxNZ_ne x hx _ (gA_zero x ν L) P hP) a r hr
    rcases atoms_mem hw with h0 | ⟨n', hn', h0⟩
    · cases h0
    · obtain ⟨a', rfl, rfl⟩ := enc_eq_log h0.symm
      have hokn := cl_ok hok hn'
      have hc := real_cl hR _ hn'
      rw [enc_val x ν a' hokn] at v₁
      intro h0'
      apply hc.2.1
      rw [v₁, h0', zero_mul]
  all_goals simp at hN'

lemma atanN_ok (f : ℕ → Bool) (hf : ∀ i, f i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0)
    (rl : LD.Rel) (hrl : LD.RelOK (LD.gA x (ρE ν) (atoms L)) rl) :
    ∀ N ∈ EX.atanN (atoms L) f rl (atoms L), LD.pev (LD.gA x (ρE ν) (atoms L)) N ≠ 0 := by
  intro N hN
  obtain ⟨w, hw, hN'⟩ := List.mem_filterMap.mp hN
  cases w
  case atan a =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hN'
    obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl
      (fun P hP ↦ EX.pxNZ_ne x hx _ (gA_zero x ν L) P hP) a r hr
    have m₁ := LD.mev_ne_zero _ _ _ hf n₁
    rcases atoms_mem hw with h0 | ⟨n', hn', h0⟩
    · cases h0
    · obtain ⟨a', rfl, rfl⟩ := enc_eq_atan h0.symm
      have hokn := cl_ok hok hn'
      have h1 := (real_cl hR _ hn').2
      rw [enc_val x ν a' hokn] at v₁
      rw [LD.pev_clean _ _ hrl, LD.pev_append, LD.pev_pmul, LD.pev_pmul,
        LD.pev_pmul, LD.pev_single]
      push_cast
      rw [v₁] at h1
      set P := LD.pev (LD.gA x (ρE ν) (atoms L)) r.1
      set M := LD.mev (LD.gA x (ρE ν) (atoms L)) r.2.1
      set Q := LD.pev (LD.gA x (ρE ν) (atoms L)) r.2.2
      have hMQ : M * Q ≠ 0 := mul_ne_zero m₁ q₁
      set y := P * (M * Q)⁻¹ with hy
      have e1 : y * (M * Q) = P := by rw [hy]; field_simp
      intro h0'
      apply h1
      have h2 : (1 + y ^ 2) * (M * Q) ^ 2 = 0 := by
        linear_combination h0' + (y * (M * Q) + P) * e1
      exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hMQ)
  all_goals simp at hN'

lemma nzPf_ok (f : ℕ → Bool) (hf : ∀ i, f i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0)
    (rl : LD.Rel) (hrl : LD.RelOK (LD.gA x (ρE ν) (atoms L)) rl) :
    ∀ P, nzPf (atoms L) f rl P = true → LD.pev (LD.gA x (ρE ν) (atoms L)) P ≠ 0 := by
  intro P hP
  simp only [nzPf, Bool.or_eq_true, List.any_eq_true] at hP
  rcases hP with (h | ⟨N, hN, hp⟩) | ⟨N, hN, hp⟩
  · exact EX.pxNZ_ne x hx _ (gA_zero x ν L) P h
  · exact EX.propNZ_ne x (ρE ν) _ _ hrl P N hp (logN_ok hR hL hok hx f hf rl hrl N hN)
  · exact EX.propNZ_ne x (ρE ν) _ _ hrl P N hp (atanN_ok hR hL hok hx f hf rl hrl N hN)

omit hR hL hok hx in
lemma nzPol_ok (f : ℕ → Bool) (hf : ∀ i, f i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0)
    (rl : LD.Rel) (hrl : LD.RelOK (LD.gA x (ρE ν) (atoms L)) rl) (nzP : LD.Pol → Bool)
    (hX : ∀ P, nzP P = true → LD.pev (LD.gA x (ρE ν) (atoms L)) P ≠ 0) (P : LD.Pol)
    (h : nzPol f rl nzP P = true) : LD.pev (LD.gA x (ρE ν) (atoms L)) P ≠ 0 := by
  unfold nzPol at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · next t ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [← LD.pev_clean _ rl hrl P, ht, LD.pev_single]
      exact mul_ne_zero (by exact_mod_cast h.1) (LD.mev_ne_zero _ _ _ hf h.2)
    · cases h
  · exact hX P h

lemma nzgB_ok {g : NE} (h : nzgB L g = true) : (val x ν g)′ ≠ 0 := by
  unfold nzgB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg, hokg⟩, h⟩ := h
  split at h
  · next dg hdg =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hokd, h⟩ := h
    split at h
    · next r hr =>
      have hf := fl0_ok hR hL hok hx
      have hrl := rlN_ok hR hL hok hx
      have hX := nzPf_ok hR hL hok hx (fl0 L) hf (rlN L) hrl
      obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ r hr
      rw [enc_val x ν dg hokd] at v₁
      rw [← dNE_val x ν hx g dg (fun s hs ↦ real_cl hR s (hg s hs)) hdg, v₁]
      exact mul_ne_zero (nzPol_ok (fl0 L) hf (rlN L) hrl _ hX _ h)
        (inv_ne_zero (mul_ne_zero (LD.mev_ne_zero _ _ _ hf n₁) q₁))
    · cases h
  · cases h

lemma flags1_ok (g : NE) (nz : Bool) (hnz : nz = true → (val x ν g)′ ≠ 0) :
    ∀ i, flags1 L g nz i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0 := by
  intro i hi
  have hi := memo_true hi
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hi
  rcases hi with hi | ⟨hn, hi⟩
  · exact fl0_ok hR hL hok hx i hi
  · have hg := hnz hn
    rcases atoms_cases L i with h0 | h0 | ⟨n, hn', h0⟩
    · rw [h0] at hi; simp [flG] at hi
    · rw [h0] at hi; simp [flG] at hi
    · have hokn := cl_ok hok hn'
      have hc := real_cl hR n hn'
      rw [gA_enc x ν L h0 hokn]
      rw [h0] at hi
      cases n with
      | sin a =>
        simp only [enc, flG, dec_enc a hokn, decide_eq_true_eq] at hi
        subst hi
        exact (pair_ne hc hg).1
      | cos a =>
        simp only [enc, flG, dec_enc a hokn, decide_eq_true_eq] at hi
        subst hi
        exact (pair_ne hc hg).2
      | tan a =>
        simp only [enc, flG, dec_enc a hokn, decide_eq_true_eq] at hi
        subst hi
        have h2 := pair_ne hc.1 hg
        show ν (.tan a) ≠ 0
        rw [hc.2.2]
        exact div_ne_zero h2.1 h2.2
      | root k a =>
        cases k with
        | zero => simp [ok] at hokn
        | succ k => simp [enc, flG] at hi
      | x => simp [enc, flG] at hi
      | cst _ => simp [enc, flG] at hi
      | add _ _ => simp [enc, flG] at hi
      | mul _ _ => simp [enc, flG] at hi
      | neg _ => simp [enc, flG] at hi
      | inv _ => simp [enc, flG] at hi
      | exp _ => simp [enc, flG] at hi
      | log _ => simp [enc, flG] at hi
      | atan _ => simp [enc, flG] at hi

lemma flags_ok (g : NE) (nz : Bool) (hnz : nz = true → (val x ν g)′ ≠ 0) :
    ∀ i, flags L g nz i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0 := by
  intro i hi
  have h := memo_true hi
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact flags1_ok hR hL hok hx g nz hnz i h
  · have hf1 := flags1_ok hR hL hok hx g nz hnz
    have hrl := rlN_ok hR hL hok hx
    have hX := nzPf_ok hR hL hok hx (flags1 L g nz) hf1 (rlN L) hrl
    rcases atoms_cases L i with h0 | h0 | ⟨n, hn, h0⟩
    · rw [h0] at h; simp [flR] at h
    · rw [h0] at h; simp [flR] at h
    · have hokn := cl_ok hok hn
      rw [h0] at h
      cases n with
      | root k a =>
        cases k with
        | zero => simp [ok] at hokn
        | succ k =>
          simp only [enc, flR] at h
          split at h
          · next r hr =>
            have hoka : ok a = true := by simp only [ok, Bool.and_eq_true] at hokn; exact hokn.2
            obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf1 hrl hX _ r hr
            rw [enc_val x ν a hoka] at v₁
            have hP := nzPol_ok _ hf1 _ hrl _ hX _ h
            have hva : val x ν a ≠ 0 := by
              rw [v₁]
              exact mul_ne_zero hP (inv_ne_zero (mul_ne_zero (LD.mev_ne_zero _ _ _ hf1 n₁) q₁))
            rw [gA_enc x ν L h0 hokn]
            show ν (.root (k + 1) a) ≠ 0
            intro h2
            apply hva
            rw [← (real_cl hR _ hn : ν (.root (k + 1) a) ^ (k + 1) = val x ν a), h2]
            simp
          · cases h
      | _ => simp [enc, flR] at h

omit hR hL hok hx in
lemma radAll_val (g : ℕ → E) (rl : LD.Rel) (hrl : LD.RelOK g rl) :
    ∀ (l : List (ℕ × ℕ × LD.Pol × List ℕ)),
    (∀ e ∈ l, g e.1 ^ e.2.1 * LD.mev g e.2.2.2 = LD.pev g e.2.2.1 ∧ LD.mev g e.2.2.2 ≠ 0) →
    ∀ P, ∃ c : E, c ≠ 0 ∧ LD.pev g (radAll rl l P) = LD.pev g P * c
  | [], _, P => ⟨1, one_ne_zero, by simp [radAll, LD.pev_clean g rl hrl]⟩
  | (iy, n, pP, M) :: l, hl, P => by
    obtain ⟨hy, hM⟩ := hl _ List.mem_cons_self
    obtain ⟨K, hK⟩ := RX.pev_radC g rl hrl iy n pP M hy P
    obtain ⟨c, hc, h⟩ := radAll_val g rl hrl l (fun e he ↦ hl e (List.mem_cons_of_mem _ he))
      (RX.radC rl iy n pP M P)
    exact ⟨LD.mev g M ^ K * c, mul_ne_zero (pow_ne_zero _ hM) hc, by
      simp only [radAll]; rw [h, hK]; ring⟩

omit hR hL hok hx in
lemma propRA_val (g : ℕ → E) (rl : LD.Rel) (hrl : LD.RelOK g rl)
    (l : List (ℕ × ℕ × LD.Pol × List ℕ))
    (hl : ∀ e ∈ l, g e.1 ^ e.2.1 * LD.mev g e.2.2.2 = LD.pev g e.2.2.1 ∧ LD.mev g e.2.2.2 ≠ 0)
    (r s : EX.NF) (h : propRA rl l r s = true)
    (hr : LD.mev g r.2.1 ≠ 0) (hrq : LD.pev g r.2.2 ≠ 0)
    (hs : LD.mev g s.2.1 ≠ 0) (hsq : LD.pev g s.2.2 ≠ 0) : ∃ q : ℚ,
      LD.pev g r.1 * (LD.mev g r.2.1 * LD.pev g r.2.2)⁻¹ =
        q * (LD.pev g s.1 * (LD.mev g s.2.1 * LD.pev g s.2.2)⁻¹) := by
  unfold propRA at h
  simp only [decide_eq_true_eq] at h
  set q := LD.ratio rl (radAll rl l (LD.pmul r.1 (LD.pmul [(s.2.1, 1)] s.2.2)))
    (radAll rl l (LD.pmul s.1 (LD.pmul [(r.2.1, 1)] r.2.2)))
  refine ⟨q, ?_⟩
  obtain ⟨c, hc, hK⟩ := radAll_val g rl hrl l hl
    (LD.pmul r.1 (LD.pmul [(s.2.1, 1)] s.2.2) ++
      LD.pneg (LD.pscale q (LD.pmul s.1 (LD.pmul [(r.2.1, 1)] r.2.2))))
  rw [h, LD.pev_nil] at hK
  have h0 := (mul_eq_zero.mp hK.symm).resolve_right hc
  rw [LD.pev_append, LD.pev_pneg, LD.pev_pscale, LD.pev_pmul, LD.pev_pmul, LD.pev_pmul,
    LD.pev_pmul, LD.pev_single, LD.pev_single] at h0
  simp only [Rat.cast_one, one_mul] at h0
  field_simp
  linear_combination h0

lemma radL_ok (f : ℕ → Bool) (hf : ∀ i, f i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0)
    (rl : LD.Rel) (hrl : LD.RelOK (LD.gA x (ρE ν) (atoms L)) rl) :
    ∀ e ∈ radL (atoms L) f rl, LD.gA x (ρE ν) (atoms L) e.1 ^ e.2.1 *
      LD.mev (LD.gA x (ρE ν) (atoms L)) e.2.2.2 = LD.pev (LD.gA x (ρE ν) (atoms L)) e.2.2.1 ∧
      LD.mev (LD.gA x (ρE ν) (atoms L)) e.2.2.2 ≠ 0 := by
  have hX := nzPf_ok hR hL hok hx f hf rl hrl
  intro e he
  obtain ⟨i, -, he'⟩ := List.mem_filterMap.mp he
  generalize hw : (atoms L).getD i (.cst 0) = w at he'
  cases w with
  | root k a =>
    cases k with
    | zero => simp [radEnt] at he'
    | succ k =>
      simp only [radEnt] at he'
      split at he'
      · next r hr =>
        split_ifs at he' with hq
        obtain rfl := Option.some.inj he'
        obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX a r hr
        rw [hq, EX.pev_pone, mul_one] at v₁
        have hm := LD.mev_ne_zero _ _ _ hf n₁
        refine ⟨?_, hm⟩
        rcases atoms_cases L i with h1 | h1 | ⟨n, hn, h1⟩
        · rw [h1] at hw; cases hw
        · rw [h1] at hw; cases hw
        · rw [h1] at hw
          obtain ⟨a', rfl, rfl⟩ := enc_eq_root hw
          have hokn := cl_ok hok hn
          have hoka : ok a' = true := by simp only [ok, Bool.and_eq_true] at hokn; exact hokn.2
          rw [gA_enc x ν L h1 hokn]
          show ν (.root (k + 1) a') ^ (k + 1) * _ = _
          rw [(real_cl hR _ hn : ν (.root (k + 1) a') ^ (k + 1) = val x ν a'),
            ← enc_val x ν a' hoka, v₁]
          field_simp
      · cases he'
  | _ => simp [radEnt] at he'

/-- **The identity check is sound**: `f = q F` in every realization. -/
theorem idCheck_val {g f F : NE} (h : idCheck L g f F = true) :
    ∃ q : ℚ, val x ν f = q * val x ν F := by
  unfold idCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hokf, hokF⟩, h⟩ := h
  split at h
  · next r s hr hs =>
    have hf := flags_ok hR hL hok hx g (nzgB L g) (nzgB_ok hR hL hok hx)
    have hrl := rlN_ok hR hL hok hx
    have hX := nzPf_ok hR hL hok hx _ hf (rlN L) hrl
    obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ r hr
    obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ s hs
    simp only [Bool.or_eq_true] at h
    obtain ⟨q, hq⟩ : ∃ q : ℚ, LD.pev (LD.gA x (ρE ν) (atoms L)) r.1 *
        (LD.mev (LD.gA x (ρE ν) (atoms L)) r.2.1 * LD.pev (LD.gA x (ρE ν) (atoms L)) r.2.2)⁻¹ =
        q * (LD.pev (LD.gA x (ρE ν) (atoms L)) s.1 *
          (LD.mev (LD.gA x (ρE ν) (atoms L)) s.2.1 * LD.pev (LD.gA x (ρE ν) (atoms L)) s.2.2)⁻¹) := by
      rcases h with h | h
      · exact EX.prop3_val x (ρE ν) _ _ hrl r s h (LD.mev_ne_zero _ _ _ hf n₁) q₁
          (LD.mev_ne_zero _ _ _ hf n₂) q₂
      · simp only [Bool.and_eq_true] at h
        exact propRA_val _ _ hrl _ (radL_ok hR hL hok hx _ hf _ hrl) r s h.2
          (LD.mev_ne_zero _ _ _ hf n₁) q₁ (LD.mev_ne_zero _ _ _ hf n₂) q₂
    refine ⟨q, ?_⟩
    rw [← enc_val x ν f hokf, ← enc_val x ν F hokF, v₁, v₂, hq]
  · cases h

end SemN

/-! ### The leaves: expressions of `UE` and of `UT` -/

/-- Without trigonometric nodes: the expression of `UE`. -/
def toUE : NE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add a b => do pure (.add (← toUE a) (← toUE b))
  | .mul a b => do pure (.mul (← toUE a) (← toUE b))
  | .neg a => (toUE a).map .neg
  | .inv a => (toUE a).map .inv
  | .root n a => (toUE a).map (.root n)
  | .exp a => (toUE a).map .exp
  | .log a => (toUE a).map .log
  | .atan a => (toUE a).map .atan
  | .sin _ => none
  | .cos _ => none
  | .tan _ => none

/-- The expression of `UE` as one of `NE`. -/
def ofUE : UE → NE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (ofUE a) (ofUE b)
  | .mul a b => .mul (ofUE a) (ofUE b)
  | .neg a => .neg (ofUE a)
  | .inv a => .inv (ofUE a)
  | .root n a => .root n (ofUE a)
  | .exp a => .exp (ofUE a)
  | .log a => .log (ofUE a)
  | .atan a => .atan (ofUE a)

lemma toUE_of : ∀ (e : NE) (u : UE), toUE e = some u → ofUE u = e
  | .x, u, h => by obtain rfl := Option.some.inj h; rfl
  | .cst q, u, h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, u, h => by
    simp only [toUE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, ub, hb, rfl⟩ := h
    simp only [ofUE, toUE_of a ua ha, toUE_of b ub hb]
  | .mul a b, u, h => by
    simp only [toUE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, ub, hb, rfl⟩ := h
    simp only [ofUE, toUE_of a ua ha, toUE_of b ub hb]
  | .neg a, u, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofUE, toUE_of a ua ha]
  | .inv a, u, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofUE, toUE_of a ua ha]
  | .root n a, u, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofUE, toUE_of a ua ha]
  | .exp a, u, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofUE, toUE_of a ua ha]
  | .log a, u, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofUE, toUE_of a ua ha]
  | .atan a, u, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ofUE, toUE_of a ua ha]
  | .sin _, _, h => by cases h
  | .cos _, _, h => by cases h
  | .tan _, _, h => by cases h

lemma ofUE_nodes : ∀ (u w : UE), w ∈ u.nodes → ofUE w ∈ (ofUE u).nodes
  | .x, _, hw => by cases hw
  | .cst _, _, hw => by cases hw
  | .add a b, w, hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ (ofUE_nodes a w h)
    · exact List.mem_append_right _ (ofUE_nodes b w h)
  | .mul a b, w, hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ (ofUE_nodes a w h)
    · exact List.mem_append_right _ (ofUE_nodes b w h)
  | .neg a, w, hw => ofUE_nodes a w hw
  | .inv a, w, hw => ofUE_nodes a w hw
  | .root k a, w, hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ (ofUE_nodes a w h)
    · rw [List.mem_singleton.mp h]; simp [ofUE, nodes]
  | .exp a, w, hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ (ofUE_nodes a w h)
    · rw [List.mem_singleton.mp h]; simp [ofUE, nodes]
  | .log a, w, hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ (ofUE_nodes a w h)
    · rw [List.mem_singleton.mp h]; simp [ofUE, nodes]
  | .atan a, w, hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ (ofUE_nodes a w h)
    · rw [List.mem_singleton.mp h]; simp [ofUE, nodes]

section SemU

variable {E : Type} [Field E]

lemma val_ofUE (x : E) (ν : NE → E) : ∀ u : UE,
    UE.val x (fun w ↦ ν (ofUE w)) u = val x ν (ofUE u)
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp only [UE.val, ofUE, val, val_ofUE x ν a, val_ofUE x ν b]
  | .mul a b => by simp only [UE.val, ofUE, val, val_ofUE x ν a, val_ofUE x ν b]
  | .neg a => by simp only [UE.val, ofUE, val, val_ofUE x ν a]
  | .inv a => by simp only [UE.val, ofUE, val, val_ofUE x ν a]
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

variable [CharZero E] [Differential E]

lemma realizes_ofUE (x : E) (ν : NE → E) (u : UE) (h : ∀ w ∈ u.nodes, Clause x ν (ofUE w)) :
    Realizes x (fun w ↦ ν (ofUE w)) u := by
  refine ⟨fun n a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun c hn hc P hP ↦ ?_⟩
  · have hc : Clause x ν (.root n (ofUE a)) := h _ hn
    simp only [val_ofUE]; exact hc
  · have hc : Clause x ν (.exp (ofUE a)) := h _ hn
    simp only [val_ofUE]; exact hc
  · have hc : Clause x ν (.log (ofUE a)) := h _ hn
    simp only [val_ofUE]; exact ⟨hc.1, hc.2.1⟩
  · have hc : Clause x ν (.atan (ofUE a)) := h _ hn
    simp only [val_ofUE]; exact hc
  · have hcl : Clause x ν (.log (.cst c)) := h _ hn
    exact hcl.2.2 c rfl hc P hP

end SemU

/-- Without trigonometric nodes except the sine, the cosine and the tangent of `b`: the
expression of `UT`. -/
def toUT (b : NE) : NE → Option UT
  | .x => some (.u .x)
  | .cst q => some (.u (.cst q))
  | .add a c => do pure (.add (← toUT b a) (← toUT b c))
  | .mul a c => do pure (.mul (← toUT b a) (← toUT b c))
  | .neg a => (toUT b a).map .neg
  | .inv a => (toUT b a).map .inv
  | .sin a => if a = b then some (.sinK 1) else none
  | .cos a => if a = b then some (.cosK 1) else none
  | .tan a => if a = b then some (.mul (.sinK 1) (.inv (.cosK 1))) else none
  | .root n a => (toUE (.root n a)).map .u
  | .exp a => (toUE (.exp a)).map .u
  | .log a => (toUE (.log a)).map .u
  | .atan a => (toUE (.atan a)).map .u

lemma toUE_nodes {e : NE} {u : UE} (h : toUE e = some u) : ∀ w ∈ u.nodes, ofUE w ∈ e.nodes := by
  intro w hw
  have := ofUE_nodes u w hw
  rwa [toUE_of e u h] at this

lemma toUT_nodes (b : NE) : ∀ (e : NE) (t : UT), toUT b e = some t →
    ∀ w ∈ t.core.nodes, ofUE w ∈ e.nodes
  | .x, t, h, w, hw => by obtain rfl := Option.some.inj h; cases hw
  | .cst _, t, h, w, hw => by obtain rfl := Option.some.inj h; cases hw
  | .add a c, t, h, w, hw => by
    simp only [toUT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ta, ha, tc, hc, rfl⟩ := h
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_left _ (toUT_nodes b a ta ha w hw)
    · exact List.mem_append_right _ (toUT_nodes b c tc hc w hw)
  | .mul a c, t, h, w, hw => by
    simp only [toUT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ta, ha, tc, hc, rfl⟩ := h
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_left _ (toUT_nodes b a ta ha w hw)
    · exact List.mem_append_right _ (toUT_nodes b c tc hc w hw)
  | .neg a, t, h, w, hw => by
    obtain ⟨ta, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toUT_nodes b a ta ha w hw
  | .inv a, t, h, w, hw => by
    obtain ⟨ta, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toUT_nodes b a ta ha w hw
  | .sin a, t, h, w, hw => by
    unfold toUT at h; split_ifs at h; obtain rfl := Option.some.inj h; cases hw
  | .cos a, t, h, w, hw => by
    unfold toUT at h; split_ifs at h; obtain rfl := Option.some.inj h; cases hw
  | .tan a, t, h, w, hw => by
    unfold toUT at h; split_ifs at h; obtain rfl := Option.some.inj h
    simp [UT.core, UE.nodes] at hw
  | .root n a, t, h, w, hw => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toUE_nodes hu w hw
  | .exp a, t, h, w, hw => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toUE_nodes hu w hw
  | .log a, t, h, w, hw => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toUE_nodes hu w hw
  | .atan a, t, h, w, hw => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toUE_nodes hu w hw

lemma toUT_val {E : Type} [Field E] (x : E) (ν : NE → E) (b : NE) : ∀ (e : NE) (t : UT),
    toUT b e = some t → (NE.tan b ∈ e.nodes → ν (.tan b) = ν (.sin b) / ν (.cos b)) →
    UT.val x (fun w ↦ ν (ofUE w)) (ν (.sin b)) (ν (.cos b)) t = val x ν e
  | .x, t, h, _ => by obtain rfl := Option.some.inj h; rfl
  | .cst _, t, h, _ => by obtain rfl := Option.some.inj h; rfl
  | .add a c, t, h, hT => by
    simp only [toUT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ta, ha, tc, hc, rfl⟩ := h
    simp only [UT.val, val,
      toUT_val x ν b a ta ha fun hm ↦ hT (List.mem_append_left _ hm),
      toUT_val x ν b c tc hc fun hm ↦ hT (List.mem_append_right _ hm)]
  | .mul a c, t, h, hT => by
    simp only [toUT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ta, ha, tc, hc, rfl⟩ := h
    simp only [UT.val, val,
      toUT_val x ν b a ta ha fun hm ↦ hT (List.mem_append_left _ hm),
      toUT_val x ν b c tc hc fun hm ↦ hT (List.mem_append_right _ hm)]
  | .neg a, t, h, hT => by
    obtain ⟨ta, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, val, toUT_val x ν b a ta ha hT]
  | .inv a, t, h, hT => by
    obtain ⟨ta, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, val, toUT_val x ν b a ta ha hT]
  | .sin a, t, h, _ => by
    unfold toUT at h; split_ifs at h with hab; obtain rfl := Option.some.inj h; subst hab
    simp [UT.val, UT.csK, val]
  | .cos a, t, h, _ => by
    unfold toUT at h; split_ifs at h with hab; obtain rfl := Option.some.inj h; subst hab
    simp [UT.val, UT.csK, val]
  | .tan a, t, h, hT => by
    unfold toUT at h; split_ifs at h with hab; obtain rfl := Option.some.inj h; subst hab
    simp only [UT.val, UT.csK, val]
    rw [hT (by simp [nodes])]
    simp [div_eq_mul_inv]
  | .root n a, t, h, _ => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val]
    rw [val_ofUE, toUE_of _ u hu]
  | .exp a, t, h, _ => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val]
    rw [val_ofUE, toUE_of _ u hu]
  | .log a, t, h, _ => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val]
    rw [val_ofUE, toUE_of _ u hu]
  | .atan a, t, h, _ => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val]
    rw [val_ofUE, toUE_of _ u hu]

end NE

/-! ### Elementary answers in a subfield -/

lemma csK_map {E M : Type*} [Field E] [Field M] (φ : E →+* M) (S C : E) :
    ∀ k : ℕ, UT.csK (φ S) (φ C) k = (φ (UT.csK S C k).1, φ (UT.csK S C k).2)
  | 0 => by simp [UT.csK]
  | k + 1 => by
    simp only [UT.csK, csK_map φ S C k, map_add, map_sub, map_mul]

lemma UT.val_map' {E M : Type*} [Field E] [Field M] (φ : E →+* M) (x : E) (ρ : UE → E)
    (ρ' : UE → M) (S C : E) : ∀ t : UT, (∀ s ∈ t.core.nodes, ρ' s = φ (ρ s)) →
    UT.val (φ x) ρ' (φ S) (φ C) t = φ (UT.val x ρ S C t)
  | .u e, h => val_map φ x ρ ρ' e h
  | .add a c, h => by
    simp only [UT.val, map_add,
      UT.val_map' φ x ρ ρ' S C a fun s hs ↦ h s (List.mem_append_left _ hs),
      UT.val_map' φ x ρ ρ' S C c fun s hs ↦ h s (List.mem_append_right _ hs)]
  | .mul a c, h => by
    simp only [UT.val, map_mul,
      UT.val_map' φ x ρ ρ' S C a fun s hs ↦ h s (List.mem_append_left _ hs),
      UT.val_map' φ x ρ ρ' S C c fun s hs ↦ h s (List.mem_append_right _ hs)]
  | .neg a, h => by simp only [UT.val, map_neg, UT.val_map' φ x ρ ρ' S C a h]
  | .inv a, h => by simp only [UT.val, map_inv₀, UT.val_map' φ x ρ ρ' S C a h]
  | .sinK k, _ => by simp only [UT.val, csK_map φ S C k]
  | .cosK k, _ => by simp only [UT.val, csK_map φ S C k]

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **An answer *elementary* of a correct `D` holds in every field realizing the nodes** (no
generation hypothesis): the decision in the subfield generated by `x` and the nodes, then the
extension. -/
theorem uokE (D : UE → Option Bool) (hD : UOK D) (e₀ : UE) (h : D e₀ = some true)
    (hk : rootsPos e₀ = true) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e₀) :
    HasElementaryIntegral (UE.val x ρ e₀) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = insert x (ρ '' {s | s ∈ e₀.nodes}) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hxN : x ∈ N := by rw [hN, hS]; exact subset_adjoin Kc _ (Or.inl rfl)
  have hnN : ∀ n ∈ e₀.nodes, ρ n ∈ N := fun n hn ↦ by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr ⟨n, hn, rfl⟩)
  have hx'N : x′ ∈ N := by rw [hx]; exact one_mem _
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with rfl | ⟨n, hn, rfl⟩
      · exact hx'N
      · exact node_deriv_mem N x ρ hxN hx'N e₀ hR hk hnN e₀ (fun _ hs ↦ hs) n hn)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨x', hx'def⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨ρN, hρN⟩ : ∃ ρN : UE → N, ∀ n ∈ e₀.nodes, ((ρN n : N) : E) = ρ n :=
    ⟨fun n ↦ if hn : ρ n ∈ N then ⟨ρ n, hn⟩ else 0, fun n hn ↦ by
      simp only [dif_pos (hnN n hn)]⟩
  have hvalN : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e₀.nodes) →
      ((UE.val x' ρN m : N) : E) = UE.val x ρ m := fun m hm ↦ by
    have := val_map (algebraMap N E) x' ρN ρ m fun s hs ↦ (hρN s (hm s hs)).symm
    rw [← hx'def]
    exact this.symm
  have hsubn : ∀ (n : UE), n ∈ e₀.nodes → ∀ s ∈ n.nodes, s ∈ e₀.nodes := fun n hn s hs ↦
    nodes_sub e₀ n hn s hs
  have harg : ∀ (c : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (c a).nodes) → c a ∈ e₀.nodes →
      ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun c a hc hn s hs ↦ hsubn _ hn s (hc s hs)
  have hx1 : x'′ = 1 := Subtype.ext (by
    show ((x' : N) : E)′ = 1
    rw [hx'def, hx])
  have hRN : Realizes x' ρN e₀ := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · apply Subtype.ext
      show ((ρN (.root k a) : N) : E) ^ k = ((UE.val x' ρN a : N) : E)
      rw [hρN _ hn, hvalN a (harg (UE.root k) a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)]
      exact hR.1 k a hn
    · have hva := hvalN a (harg UE.exp a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.1 a hn).2 ?_⟩
      · show ((ρN (.exp a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ * ((ρN (.exp a) : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.1 a hn).1
      · rw [← hρN _ hn, h0]
        rfl
    · have hva := hvalN a (harg UE.log a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.log a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ / ((UE.val x' ρN a : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.2.1 a hn).1
      · rw [← hva, h0]
        rfl
    · have hva := hvalN a (harg UE.atan a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.atan a) : N) : E)′ =
          ((UE.val x' ρN a : N) : E)′ / (1 + ((UE.val x' ρN a : N) : E) ^ 2)
        rw [hρN _ hn, hva]
        exact (hR.2.2.2.1 a hn).1
      · rw [← hva]
        exact congrArg (algebraMap N E) h0
    · intro h0
      apply hR.2.2.2.2 c hn hc P hP
      have h1 := congrArg (algebraMap N E) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      rw [← hρN _ hn]
      have hcomp : (algebraMap N E).comp (algebraMap ℚ N) = algebraMap ℚ E :=
        Subsingleton.elim _ _
      rw [hcomp] at h1
      exact h1
  have hGN : Gen Kc x' ρN e₀ := by
    intro z
    have himg : N.val '' (insert x' (ρN '' {s | s ∈ e₀.nodes})) = S := by
      have h1 : N.val x' = x := hx'def
      have h2 : (fun n ↦ N.val (ρN n)) '' {s | s ∈ e₀.nodes} = ρ '' {s | s ∈ e₀.nodes} :=
        Set.image_congr fun n hn ↦ hρN n hn
      rw [hS, Set.image_insert_eq, Set.image_image, h1, h2]
    have hz : (z : E) ∈ (adjoin Kc (insert x' (ρN '' {s | s ∈ e₀.nodes}))).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]
    exact hw
  have hconstN : ∀ z : N, z′ = 0 → z ∈ Set.range (algebraMap Kc N) := fun z hz ↦ by
    have hzE : (z : E)′ = 0 := congrArg Subtype.val hz
    obtain ⟨k, hk'⟩ := hconst (z : E) hzE
    exact ⟨k, Subtype.ext hk'⟩
  have key := (hD e₀ true h Kc N hC hconstN x' ρN hx1 hRN hGN).mp rfl
  have := key.over_ext E
  rwa [show algebraMap N E (UE.val x' ρN e₀) = UE.val x ρ e₀ from hvalN e₀ fun _ hs ↦ hs]
    at this

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **The same through `exp(i b)`**: an answer *elementary* of `runTrigG D` holds in every field
realizing the nodes and the sine and the cosine of `b`. -/
theorem utE (D : UE → Option Bool) (hD : UOK D) (b : UE) (t : UT)
    (h : runTrigG D b t = some true) (hk : rootsPos (t.shadow b) = true) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (t.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) :
    HasElementaryIntegral (t.val x ρ S C) := by
  classical
  set e₀ := t.shadow b with he₀
  obtain ⟨T, hT⟩ : ∃ T : Set E, T = insert x (insert S (insert C (ρ '' {s | s ∈ e₀.nodes}))) :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc T := ⟨_, rfl⟩
  have hxN : x ∈ N := by rw [hN, hT]; exact subset_adjoin Kc _ (Or.inl rfl)
  have hSN : S ∈ N := by rw [hN, hT]; exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
  have hCN : C ∈ N := by rw [hN, hT]; exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
  have hnN : ∀ n ∈ e₀.nodes, ρ n ∈ N := fun n hn ↦ by
    rw [hN, hT]; exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  have hx'N : x′ ∈ N := by rw [hx]; exact one_mem _
  have hbsub : ∀ s ∈ b.nodes, s ∈ e₀.nodes := fun s hs ↦ List.mem_append_left _ hs
  have hnd : ∀ n ∈ e₀.nodes, (ρ n)′ ∈ N := fun n hn ↦
    node_deriv_mem N x ρ hxN hx'N e₀ hR hk hnN e₀ (fun _ hs ↦ hs) n hn
  have hb'N : (UE.val x ρ b)′ ∈ N := deriv_val_mem N x ρ hxN hx'N b fun n hn ↦
    ⟨hnN n (hbsub n hn), hnd n (hbsub n hn)⟩
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set T (by
      intro w hw
      refine (le_sup_right : adjoin Kc T ≤ ⊥ ⊔ adjoin Kc T) ?_
      rw [← hN]
      rw [hT] at hw
      rcases hw with rfl | rfl | rfl | ⟨n, hn, rfl⟩
      · exact hx'N
      · rw [hS]; exact mul_mem hb'N hCN
      · rw [hCd]; exact neg_mem (mul_mem hb'N hSN)
      · exact hnd n hn)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨x', hx'def⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨S', hS'def⟩ : ∃ S' : N, (S' : E) = S := ⟨⟨S, hSN⟩, rfl⟩
  obtain ⟨C', hC'def⟩ : ∃ C' : N, (C' : E) = C := ⟨⟨C, hCN⟩, rfl⟩
  obtain ⟨ρN, hρN⟩ : ∃ ρN : UE → N, ∀ n ∈ e₀.nodes, ((ρN n : N) : E) = ρ n :=
    ⟨fun n ↦ if hn : ρ n ∈ N then ⟨ρ n, hn⟩ else 0, fun n hn ↦ by
      simp only [dif_pos (hnN n hn)]⟩
  have hvalN : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e₀.nodes) →
      ((UE.val x' ρN m : N) : E) = UE.val x ρ m := fun m hm ↦ by
    have := val_map (algebraMap N E) x' ρN ρ m fun s hs ↦ (hρN s (hm s hs)).symm
    rw [← hx'def]
    exact this.symm
  have hsubn : ∀ (n : UE), n ∈ e₀.nodes → ∀ s ∈ n.nodes, s ∈ e₀.nodes := fun n hn s hs ↦
    nodes_sub e₀ n hn s hs
  have harg : ∀ (c : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (c a).nodes) → c a ∈ e₀.nodes →
      ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun c a hc hn s hs ↦ hsubn _ hn s (hc s hs)
  have hx1 : x'′ = 1 := Subtype.ext (by
    show ((x' : N) : E)′ = 1
    rw [hx'def, hx])
  have hRN : Realizes x' ρN e₀ := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · apply Subtype.ext
      show ((ρN (.root k a) : N) : E) ^ k = ((UE.val x' ρN a : N) : E)
      rw [hρN _ hn, hvalN a (harg (UE.root k) a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)]
      exact hR.1 k a hn
    · have hva := hvalN a (harg UE.exp a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.1 a hn).2 ?_⟩
      · show ((ρN (.exp a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ * ((ρN (.exp a) : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.1 a hn).1
      · rw [← hρN _ hn, h0]
        rfl
    · have hva := hvalN a (harg UE.log a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.log a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ / ((UE.val x' ρN a : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.2.1 a hn).1
      · rw [← hva, h0]
        rfl
    · have hva := hvalN a (harg UE.atan a
        (fun s hs ↦ by simp only [UE.nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.atan a) : N) : E)′ =
          ((UE.val x' ρN a : N) : E)′ / (1 + ((UE.val x' ρN a : N) : E) ^ 2)
        rw [hρN _ hn, hva]
        exact (hR.2.2.2.1 a hn).1
      · rw [← hva]
        exact congrArg (algebraMap N E) h0
    · intro h0
      apply hR.2.2.2.2 c hn hc P hP
      have h1 := congrArg (algebraMap N E) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      rw [← hρN _ hn]
      have hcomp : (algebraMap N E).comp (algebraMap ℚ N) = algebraMap ℚ E :=
        Subsingleton.elim _ _
      rw [hcomp] at h1
      exact h1
  have hvb := hvalN b hbsub
  have hS₁ : S'′ = (UE.val x' ρN b)′ * C' := Subtype.ext (by
    show ((S' : N) : E)′ = ((UE.val x' ρN b : N) : E)′ * ((C' : N) : E)
    rw [hS'def, hC'def, hvb, hS])
  have hC₁ : C'′ = -((UE.val x' ρN b)′ * S') := Subtype.ext (by
    show ((C' : N) : E)′ = -(((UE.val x' ρN b : N) : E)′ * ((S' : N) : E))
    rw [hS'def, hC'def, hvb, hCd])
  have hSC₁ : S' ^ 2 + C' ^ 2 = 1 := Subtype.ext (by
    show ((S' : N) : E) ^ 2 + ((C' : N) : E) ^ 2 = 1
    rw [hS'def, hC'def, hSC])
  have hGN : ∀ z : N, z ∈ adjoin Kc (({x', S', C'} : Set N) ∪ ρN '' {s | s ∈ e₀.nodes}) := by
    intro z
    have himg : N.val '' (({x', S', C'} : Set N) ∪ ρN '' {s | s ∈ e₀.nodes}) = T := by
      have h2 : (fun n ↦ N.val (ρN n)) '' {s | s ∈ e₀.nodes} = ρ '' {s | s ∈ e₀.nodes} :=
        Set.image_congr fun n hn ↦ hρN n hn
      rw [hT, Set.image_union, Set.image_image, h2]
      simp only [Set.image_insert_eq, Set.image_singleton, IntermediateField.coe_val, hx'def,
        hS'def, hC'def]
      ext w
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hz : (z : E) ∈ (adjoin Kc (({x', S', C'} : Set N) ∪ ρN '' {s | s ∈ e₀.nodes})).map
        N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]
    exact hw
  have key := (runTrigG_spec D hD b t true h hC x' ρN S' C' hx1 hRN hS₁ hC₁ hSC₁ hGN).mp rfl
  have := key.over_ext E
  have hv : algebraMap N E (t.val x' ρN S' C') = t.val x ρ S C := by
    have := UT.val_map' (algebraMap N E) x' ρN ρ S' C' t fun s hs ↦
      (hρN s (List.mem_append_right _ hs)).symm
    rw [← this]
    show t.val (x' : E) ρ (S' : E) (C' : E) = _
    rw [hx'def, hS'def, hC'def]
  rwa [hv] at this

/-! ### The substitutions -/

namespace NE

/-- **An elementary integral in every differential field realizing the nodes.** -/
def SOK (f : NE) : Prop :=
  ∀ (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
    (∀ c : Kc, c′ = 0) → (∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) →
    ∀ (x : E) (ν : NE → E), x′ = 1 → Real x ν f.nodes → HasElementaryIntegral (val x ν f)

/-- The leaf without trigonometric nodes. -/
def baseUOK (D : UE → Option Bool) (f : NE) : Bool :=
  match toUE f with
  | some e => rootsPos e && decide (D e = some true)
  | none => false

/-- The leaf with the sine, the cosine and the tangent of `b`. -/
def baseTOK (D : UE → Option Bool) (b f : NE) : Bool :=
  match toUE b, toUT b f with
  | some bU, some t =>
    (b.nodes.all fun s ↦ decide (s ∈ f.nodes)) &&
      (decide (NE.sin b ∈ f.nodes) || decide (NE.cos b ∈ f.nodes) ||
        decide (NE.tan b ∈ f.nodes)) &&
      rootsPos (t.shadow bU) && decide (runTrigG D bU t = some true)
  | _, _ => false

/-- **The substitution `u = g`**: `f = q H(g) g′` (`idCheck`), the nodes of `H(g)` and of `g`
among those of `f` and their partners. -/
def subOK (f g H : NE) : Bool :=
  match dNE g with
  | some dg =>
    ((subst g H).nodes.all fun s ↦ decide (s ∈ cl f.nodes)) &&
      (g.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
      idCheck f.nodes g f (.mul (subst g H) dg)
  | none => false

/-- **A rewriting** `f = q f'` (`idCheck`), the nodes of `f'` among those of `f` and their
partners. -/
def eqOK (f f' : NE) : Bool :=
  (f'.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) && idCheck f.nodes .x f f'

variable (D DT : UE → Option Bool) (hD : UOK D) (hDT : UOK DT)
include hD hDT

omit hDT in
lemma sok_baseU {f : NE} (h : baseUOK D f = true) : SOK f := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  unfold baseUOK at h
  split at h
  · next e he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hof := toUE_of f e he
    have hRe : Realizes x (fun w ↦ ν (ofUE w)) e := realizes_ofUE x ν e fun w hw ↦
      hR _ (by rw [← hof]; exact ofUE_nodes e w hw)
    have := uokE D hD e h.2 h.1 hC hconst x _ hx hRe
    rwa [val_ofUE, hof] at this
  · cases h

omit hD in
lemma sok_baseT {b f : NE} (h : baseTOK DT b f = true) : SOK f := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  unfold baseTOK at h
  split at h
  · next bU t hb ht =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hbn, htr⟩, hk⟩, hrun⟩ := h
    have hofb := toUE_of b bU hb
    have hpair : Pair x ν b := by
      rcases htr with (h1 | h1) | h1
      · exact hR _ h1
      · exact hR _ h1
      · exact (hR _ h1).1
    have hRs : Realizes x (fun w ↦ ν (ofUE w)) (t.shadow bU) := realizes_ofUE x ν _ fun w hw ↦ by
      rcases List.mem_append.mp hw with hw | hw
      · exact hR _ (hbn _ (toUE_nodes hb w hw))
      · exact hR _ (toUT_nodes b f t ht w hw)
    have hvb : UE.val x (fun w ↦ ν (ofUE w)) bU = val x ν b := by rw [val_ofUE, hofb]
    have := utE DT hDT bU t hrun hk hC x _ (ν (.sin b)) (ν (.cos b)) hx hRs
      (by rw [hvb]; exact hpair.1) (by rw [hvb]; exact hpair.2.1) hpair.2.2
    rwa [toUT_val x ν b f t ht fun hm ↦ (hR _ hm).2.2] at this
  · cases h

omit hD hDT in
lemma sok_add {f₁ f₂ : NE} (h₁ : SOK f₁) (h₂ : SOK f₂) : SOK (.add f₁ f₂) := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  exact (h₁ Kc E hC hconst x ν hx (real_mono hR fun n hn ↦ List.mem_append_left _ hn)).add
    (h₂ Kc E hC hconst x ν hx (real_mono hR fun n hn ↦ List.mem_append_right _ hn))

omit hD hDT in
lemma sok_neg {f : NE} (h : SOK f) : SOK (.neg f) := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  have := (h Kc E hC hconst x ν hx hR).const_mul (-1) (by simp)
  simpa [val] using this

omit hD hDT in
lemma sok_eq {f f' : NE} (h : eqOK f f' = true) (h' : SOK f') : SOK f := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  simp only [eqOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hok⟩, hid⟩ := h
  obtain ⟨q, hq⟩ := idCheck_val hR (closed_nodes f) hok hx hid
  rw [hq]
  exact (h' Kc E hC hconst x ν hx fun n hn ↦ real_cl hR n (hs n hn)).const_mul (q : E)
    (Differential.deriv_ratCast_L q)

omit hD hDT in
set_option maxHeartbeats 1600000 in
-- the rescaled derivation
/-- **The substitution `u = g`.** -/
lemma sok_sub {f g H : NE} (h : subOK f g H = true) (hH : SOK H) : SOK f := by
  intro Kc E _ _ _ _ dE _ _ _ hC hconst x ν hx hR
  unfold subOK at h
  split at h
  · next dg hd =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, hg⟩, hok⟩, hid⟩ := h
    have hcl := real_cl hR
    have hdg : val x ν dg = (val x ν g)′ :=
      dNE_val x ν hx g dg (fun s hs' ↦ hcl s (hg s hs')) hd
    obtain ⟨q, hq⟩ := idCheck_val hR (closed_nodes f) hok hx hid
    simp only [val] at hq
    rw [hdg] at hq
    by_cases h0 : (val x ν g)′ = 0
    · have e0 : val x ν f = 0 := by rw [hq, h0]; ring
      rw [e0]
      simpa using hasElementaryIntegral_of_deriv (0 : E)
    · set φ := ((val x ν g)′)⁻¹ with hφ
      have hφ0 : φ ≠ 0 := inv_ne_zero h0
      have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
        @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
          change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
          rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
            hC k, map_zero, mul_zero])
      have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
        fun z hz ↦ hconst z ((mul_eq_zero.mp (show φ * dE.deriv z = 0 from hz)).resolve_left hφ0)
      have hu : (rescale dE φ).deriv (val x ν g) = 1 := by
        show φ * dE.deriv (val x ν g) = 1
        exact inv_mul_cancel₀ h0
      have hR' : @Real E _ _ (rescale dE φ) (val x ν g) (fun m ↦ ν (subst g m)) H.nodes :=
        fun n hn ↦ clause_subst dE φ x ν g n (hcl _ (hs _ (subst_nodes g H n hn)))
      unfold SOK at hH
      have key := @hH Kc E _ _ _ _ (rescale dE φ) hDA _ _ hC hconst' (val x ν g)
        (fun m ↦ ν (subst g m)) hu hR'
      rw [val_subst] at key
      have key2 : HasElementaryIntegral ((val x ν g)′ * val x ν (subst g H)) :=
        (hasElementaryIntegral_rescale_iff dE φ _ hφ0).mp (by
          rw [← mul_assoc, hφ, inv_mul_cancel₀ h0, one_mul]; exact key)
      have := key2.const_mul (q : E) (Differential.deriv_ratCast_L q)
      rw [hq]
      convert this using 1
      ring
  · cases h

/-! ### The search (library code; every step is checked as it is found) -/

/-- The certificates: the leaves, sums, signs, substitutions. -/
inductive SC : Type
  | baseU
  | baseT (b : NE)
  | add (c₁ c₂ : SC)
  | neg (c : SC)
  | sub (g H : NE) (c : SC)
  | eq (f' : NE) (c : SC)
  deriving Repr, Inhabited

/-- The factors of a product. -/
def factors : NE → List NE
  | .mul a b => factors a ++ factors b
  | .neg a => factors a
  | e => [e]

/-- `t` with `g` replaced by `x`, when `x` occurs only inside `g`. -/
def abst (g : NE) (t : NE) : Option NE :=
  if t = g then some .x else
  match t with
  | .x => none
  | .cst q => some (.cst q)
  | .add a b => do pure (.add (← abst g a) (← abst g b))
  | .mul a b => do pure (.mul (← abst g a) (← abst g b))
  | .neg a => (abst g a).map .neg
  | .inv a => (abst g a).map .inv
  | .root n a => (abst g a).map (.root n)
  | .exp a => (abst g a).map .exp
  | .log a => (abst g a).map .log
  | .atan a => (abst g a).map .atan
  | .sin a => (abst g a).map .sin
  | .cos a => (abst g a).map .cos
  | .tan a => (abst g a).map .tan

/-- A product. -/
def prodL : List NE → NE
  | [] => .cst 1
  | [a] => a
  | a :: l => .mul a (prodL l)

/-- The candidates for `g`: the nodes and their arguments, outer ones first. -/
def cands (f : NE) : List NE :=
  ((f.nodes.reverse.flatMap fun n ↦ [arg n, n]).eraseDups).filter fun g ↦
    hasX g && decide (g ≠ .x)

/-- The candidates for `H`: products of the factors of `f` that are functions of `g`. -/
def hCands (f g : NE) : List NE :=
  let hs := ((factors f).filterMap fun t ↦
    (abst g t).bind fun h ↦ if hasX h then some h else none).take 6
  ((hs.sublists.filter fun l ↦ !l.isEmpty).mergeSort fun a b ↦ decide (b.length ≤ a.length)).map
    prodL

/-- The terms of a sum. -/
def sumTerms : NE → List NE
  | .add a b => sumTerms a ++ sumTerms b
  | e => [e]

/-- A sum. -/
def sumL : List NE → NE
  | [] => .cst 0
  | [a] => a
  | a :: l => .add a (sumL l)

/-- A trigonometric node of an argument that is not a polynomial in `x`. -/
def hardTrig (f : NE) : Bool :=
  f.nodes.any fun n ↦
    match n with
    | .sin a | .cos a | .tan a => ((toUE a).bind UE.polyOf).isNone
    | _ => false

/-- A factor that is a sum distributed: `(s₁ + s₂) r = s₁ r + s₂ r`, when at most one of the terms
has a trigonometric node of a non-polynomial argument (the others are decided by the leaves). -/
def distrib (f : NE) : List NE :=
  let fs := factors f
  (List.range fs.length).filterMap fun i ↦
    let ts := (sumTerms (fs.getD i (.cst 0))).map fun t ↦ prodL (t :: fs.eraseIdx i)
    if ts.length < 2 ∨ 4 < ts.length ∨ 1 < (ts.filter hardTrig).length then none
    else some (sumL ts)

/-- A numerical value (for the search only: it prunes candidates, it proves nothing). The
logarithm of `|a|`, odd roots of negative numbers negative. -/
def evalF (x : Float) : NE → Float
  | .x => x
  | .cst q => Float.ofInt q.num / Float.ofNat q.den
  | .add a b => evalF x a + evalF x b
  | .mul a b => evalF x a * evalF x b
  | .neg a => -evalF x a
  | .inv a => 1 / evalF x a
  | .root n a =>
    let v := evalF x a
    if v < 0 ∧ n % 2 = 1 then -((-v) ^ (1 / n.toFloat)) else v ^ (1 / n.toFloat)
  | .exp a => Float.exp (evalF x a)
  | .log a => Float.log (Float.abs (evalF x a))
  | .atan a => Float.atan (evalF x a)
  | .sin a => Float.sin (evalF x a)
  | .cos a => Float.cos (evalF x a)
  | .tan a => Float.tan (evalF x a)

/-- Numerically, `f/F` is not constant (at the points where both are finite and nonzero). -/
def numBad (f F : NE) : Bool :=
  let rs := [0.3712, 0.6183, 1.2347, 1.7129, 2.4311, -0.4421, -1.3317].filterMap fun x ↦
    let a := evalF x f
    let b := evalF x F
    let r := a / b
    if a.isFinite ∧ b.isFinite ∧ b.abs > 1e-12 ∧ r.isFinite then some r else none
  match rs with
  | r₀ :: rs' => rs'.any fun r ↦ (r - r₀).abs > 1e-6 * (1 + r₀.abs)
  | [] => false

/-- The number of constructors. -/
def size : NE → ℕ
  | .add a b => size a + size b + 1
  | .mul a b => size a + size b + 1
  | .neg a => size a + 1
  | .inv a => size a + 1
  | .root _ a => size a + 1
  | .exp a => size a + 1
  | .log a => size a + 1
  | .atan a => size a + 1
  | .sin a => size a + 1
  | .cos a => size a + 1
  | .tan a => size a + 1
  | _ => 1

/-- The numerical filter for `u = g`, `H` (and a bound on the size of `H(g) g′`: the normal forms
of large expressions with nested inverses take long). -/
def numSub (f g H : NE) : Bool :=
  match dNE g with
  | some dg => decide (size (.mul (subst g H) dg) ≤ 200) && !numBad f (.mul (subst g H) dg)
  | none => false

/-- The common argument of the trigonometric nodes, a polynomial in `x` (the leaves read through
`exp(i b)`; other arguments are substituted). -/
def trigArg (f : NE) : Option NE :=
  match (f.nodes.filterMap fun n ↦
      match n with
      | .sin a => some a
      | .cos a => some a
      | .tan a => some a
      | _ => none).eraseDups with
  | [b] => if ((toUE b).bind UE.polyOf).isSome then some b else none
  | _ => none

/-- Sums and signs. -/
def splitSC (r : NE → Option SC) : NE → Option SC
  | .add a b => (r a).bind fun c₁ ↦ (r b).map (SC.add c₁)
  | .neg a => (r a).map SC.neg
  | _ => none

omit hD hDT in
lemma splitSC_spec (r : NE → Option SC) (hr : ∀ e c, r e = some c → SOK e) :
    ∀ f c, splitSC r f = some c → SOK f := by
  intro f c h
  cases f with
  | add a b =>
    obtain ⟨c₁, h₁, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c₂, h₂, -⟩ := Option.map_eq_some_iff.mp h2
    exact sok_add (hr a c₁ h₁) (hr b c₂ h₂)
  | neg a =>
    obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp h
    exact sok_neg (hr a c₁ h₁)
  | _ => simp [splitSC] at h

/-- **The search**, with a depth; `top`: the leaves are not tried (other routes did). -/
def findSC : ℕ → Bool → NE → Option SC
  | 0, _, _ => none
  | n + 1, top, f =>
    match (if !top && baseUOK D f then some SC.baseU else none) with
    | some c => some c
    | none =>
    match (if top then none else
        (trigArg f).bind fun b ↦ if baseTOK DT b f then some (SC.baseT b) else none) with
    | some c => some c
    | none =>
    match splitSC (findSC n false) f with
    | some c => some c
    | none =>
    match (cands f).findSome? fun g ↦ (hCands f g).findSome? fun H ↦
        if numSub f g H && subOK f g H then (findSC n false H).map (SC.sub g H) else none with
    | some c => some c
    | none => (if top then distrib f else []).findSome? fun f' ↦
        if !numBad f f' && eqOK f f' then (findSC n false f').map (SC.eq f') else none

omit hD hDT in
lemma findSome_some {α β : Type} {F : α → Option β} :
    ∀ {l : List α} {b : β}, l.findSome? F = some b → ∃ a, F a = some b
  | [], _, h => by simp at h
  | a :: l, b, h => by
    rw [List.findSome?_cons] at h
    split at h
    · next c hc => exact ⟨a, by rw [hc, h]⟩
    · exact findSome_some h

/-- **Every certificate found is correct.** -/
theorem findSC_spec : ∀ (n : ℕ) (top : Bool) (f : NE) (c : SC), findSC D DT n top f = some c →
    SOK f
  | 0, _, _, _, h => by simp [findSC] at h
  | n + 1, top, f, c, h => by
    unfold findSC at h
    split at h
    · next c' h1 =>
      split_ifs at h1 with h2
      simp only [Bool.and_eq_true] at h2
      exact sok_baseU D hD h2.2
    · split at h
      · next c' h1 =>
        split_ifs at h1
        obtain ⟨b, -, h3⟩ := Option.bind_eq_some_iff.mp h1
        split_ifs at h3 with h4
        exact sok_baseT DT hDT h4
      · split at h
        · next c' h1 =>
          exact splitSC_spec _ (fun e c₁ h₁ ↦ findSC_spec n false e c₁ h₁) f c' h1
        · split at h
          · next c' h1 =>
            obtain ⟨g, hg⟩ := findSome_some h1
            obtain ⟨H, hH⟩ := findSome_some hg
            split_ifs at hH with hs
            simp only [Bool.and_eq_true] at hs
            obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp hH
            exact sok_sub hs.2 (findSC_spec n false H c₁ h₁)
          · obtain ⟨f', hf'⟩ := findSome_some h
            split_ifs at hf' with hs
            simp only [Bool.and_eq_true] at hs
            obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp hf'
            exact sok_eq hs.2 (findSC_spec n false f' c₁ h₁)

end NE

/-- The deciders without certificate search: `uDecide0`, `hexpDecide`, `epDecide`, `ldDecide`,
`exDecide`. -/
def chain0 (e : UE) : Option Bool :=
  ((((uDecide0 e).orElse fun _ ↦ hexpDecide e).orElse fun _ ↦ epDecide e).orElse
    fun _ ↦ ldDecide e).orElse fun _ ↦ exDecide e

lemma chain0_ok : UOK chain0 := by
  have h2 : UOK uDecide0 := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecide0_spec e ans h hC hc x ρ hx hR hG
  have h3 : UOK hexpDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpDecide_spec e ans h hC x ρ hx hR hG
  have h4 : UOK epDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
    epDecide_spec e ans h x ρ hx hR
  have h5 : UOK ldDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
    ldDecide_spec e ans h x ρ hx hR
  have h6 : UOK exDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
    exDecide_spec e ans h x ρ hx hR
  exact (((h2.orElse h3).orElse h4).orElse h5).orElse h6

/-- The decision function at the leaves read through `exp(i b)`: `stripG`, then `chain0` (no
certificate search: the leaves are tried often during the search). -/
def nestDT : UE → Option Bool := fun w ↦ (stripG chain0 w).orElse fun _ ↦ chain0 w

lemma nestDT_ok : UOK nestDT := (stripG_spec _ chain0_ok).orElse chain0_ok

/-- The decision function at the leaves without trigonometric nodes: `stripG`, then `chainC`. -/
def nestD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  fun w ↦ (stripG (chainC search cert) w).orElse fun _ ↦ chainC search cert w

lemma nestD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (nestD search cert) :=
  (stripG_spec _ (chainC_ok search cert)).orElse (chainC_ok search cert)

/-- **The certificate of substitutions**, searched by `findSC` (depth 5) with the leaves decided
by `nestD`. -/
def nestCert (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option NE.SC :=
  NE.findSC (nestD search cert) nestDT 5 true f

/-- **The decision**: *elementary* when a certificate is found. -/
def nestDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option Bool :=
  (nestCert search cert f).map fun _ ↦ true

/-- **`nestDecide` is correct**: its answer is the decision for the value of `f` in every
differential field (constants `Kc`) with `x′ = 1` and values of the nodes realizing them
(`NE.Real`: the nodes of `UE` as in `Realizes`; sines and cosines `S′ = a′ C`, `C′ = −a′ S`,
`S² + C² = 1`; `tan a = sin a/cos a`, `cos a ≠ 0`). -/
theorem nestDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) (ans : Bool)
    (h : nestDecide search cert f = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : NE.Real x ν f.nodes) :
    ans = true ↔ HasElementaryIntegral (NE.val x ν f) := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fun _ ↦ NE.findSC_spec _ _ (nestD_ok search cert) nestDT_ok 5 true f c hc Kc E hC hconst x ν hx hR,
    fun _ ↦ rfl⟩

end Uni
