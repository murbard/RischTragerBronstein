import RischTragerBronstein.Mixed.UnifiedRadNorm
import RischTragerBronstein.Mixed.UnifiedHexp
import RischTragerBronstein.Mixed.UnifiedExact

/-!
# Sines and cosines of a non-polynomial argument: the change of variable `u = b(x)`

`sin(log(x + 2))`, `cos(log(1/x))`, `exp(cos(log(3x))) sin(log(3x))/x`, `sin(√(x + 2))/√(x + 2)`,
`2ˣ cos(2ˣ)`, `sin(1/x)`, `exp(cos(x² − 2))`: an expression `e` of `TE` in `x`, `S`, `C` whose
`sin`, `cos` stand for the sine and the cosine of an argument `b` (`S′ = b′ C`, `C′ = −b′ S`,
`S² + C² = 1`), `b` one of the arguments of `SubK` for which `x` is an explicit expression `X`
in `u = b(x)`:

* `b = (αx + β)/(γx + δ)`: `x = (δu − β)/(α − γu)` (shifts, scalings, `1/x`);
* `b = ⁿ√((αx + β)/(γx + δ))`: `x = (δuⁿ − β)/(α − γuⁿ)`;
* `b = log((αx + β)/(γx + δ))`: `x = (δ eᵘ − β)/(α − γ eᵘ)`, the node `eᵘ` of value `(αx+β)/(γx+δ)`;
* `b = exp(αx + β)`: `x = (log u − β)/α`, the node `log u` of value `αx + β`;
* `b = exp(x log c)` (`cˣ`): `x = log u / log c`;
* `b = α(x + γ)ᵏ + β`: `x = ᵏ√((u − β)/α) − γ`, the node of value `x + γ`.

For the derivation `D = (b′)⁻¹ d/dx`: `D u = 1`, `D S = C`, `D C = −S`, and `D`-integrability of
`e/b′` is `d/dx`-integrability of `e` (`hasElementaryIntegral_rescale_iff`). `TE.rdS b X` reads an
expression in `u`: `b ↦ u`, `x ↦ X`, the nodes carried along with the values of the original
nodes (an injectivity check makes this well defined; `b′` is `SubK.db`), then simplified
(`smpT`: constants folded; the product normal form, the exponents of the factors known to be
nonzero added: `u`, the exponentials, the logarithms of rationals `≠ 1`, the new nodes; the
constant factors `log c` removed, `HasElementaryIntegral.const_mul`).
The equations of the nodes are homogeneous in the derivation, so they still hold for `D`; the new
nodes of `X` are realized by the choice of `b` (`SubK.facts`). The field is the same: `x` is the
value of `X` (put in with a coefficient `0` when the reading does not contain its nodes), the
original nodes are values of their readings or `b = u`. Then any decision function `DT` of
trigonometric expressions in `u`, `sin u`, `cos u` (correct in the shape of `hDecideG_spec`,
`TDOK`) decides `e` (`subT_spec`). `subDT`: `u = tan(w/2)` (`hDecideG`), the term `0 · X`
removed and its nodes put back one at a time by `subG_spec` (`stripG_spec`), then `uDecideX`,
`uDecide0`, `hexpDecide`, `epDecide`, `ldDecide`, `exDecide`: `subTX_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace TE

/-- **The reading in `u = b`**: `b ↦ u`, `x ↦ X`, the rest structurally. -/
def rdS (b X : TE) : TE → TE
  | .x => if TE.x = b then .x else X
  | .cst q => if TE.cst q = b then .x else .cst q
  | .add a c => if TE.add a c = b then .x else .add (rdS b X a) (rdS b X c)
  | .mul a c => if TE.mul a c = b then .x else .mul (rdS b X a) (rdS b X c)
  | .neg a => if TE.neg a = b then .x else .neg (rdS b X a)
  | .inv a => if TE.inv a = b then .x else .inv (rdS b X a)
  | .sin => if TE.sin = b then .x else .sin
  | .cos => if TE.cos = b then .x else .cos
  | .root n a => if TE.root n a = b then .x else .root n (rdS b X a)
  | .exp a => if TE.exp a = b then .x else .exp (rdS b X a)
  | .log a => if TE.log a = b then .x else .log (rdS b X a)
  | .atan a => if TE.atan a = b then .x else .atan (rdS b X a)

lemma rdS_of_eq {b X m : TE} (h : m = b) : rdS b X m = .x := by
  subst h
  cases m <;> simp [rdS]

/-- `m + 0 · X` when the nodes of `X` are not all nodes of `m`. -/
def addZT (m X : TE) : TE :=
  if X.nodes.all (fun n ↦ decide (n ∈ m.nodes)) then m else .add m (.mul (.cst 0) X)

lemma addZT_nodes {m X n : TE} (h : n ∈ (addZT m X).nodes) : n ∈ m.nodes ∨ n ∈ X.nodes := by
  unfold addZT at h
  split_ifs at h
  · exact Or.inl h
  · simp only [nodes, List.mem_append, List.nil_append] at h
    exact h

lemma mem_addZT_X {m X n : TE} (h : n ∈ X.nodes) : n ∈ (addZT m X).nodes := by
  unfold addZT
  split_ifs with h1
  · simp only [List.all_eq_true, decide_eq_true_eq] at h1
    exact h1 n h
  · simp only [nodes, List.mem_append, List.nil_append]
    exact Or.inr h

/-- The elements of a list of nodes are nodes: not `x`. -/
lemma ne_x_of_mem_nodes : ∀ (m n : TE), n ∈ m.nodes → n ≠ .x
  | .x, n, h => by simp [nodes] at h
  | .cst _, n, h => by simp [nodes] at h
  | .sin, n, h => by simp [nodes] at h
  | .cos, n, h => by simp [nodes] at h
  | .add a c, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact ne_x_of_mem_nodes a n h
    · exact ne_x_of_mem_nodes c n h
  | .mul a c, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact ne_x_of_mem_nodes a n h
    · exact ne_x_of_mem_nodes c n h
  | .neg a, n, h => ne_x_of_mem_nodes a n h
  | .inv a, n, h => ne_x_of_mem_nodes a n h
  | .root k a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact ne_x_of_mem_nodes a n h
    · rw [List.mem_singleton.mp h]; simp
  | .exp a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact ne_x_of_mem_nodes a n h
    · rw [List.mem_singleton.mp h]; simp
  | .log a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact ne_x_of_mem_nodes a n h
    · rw [List.mem_singleton.mp h]; simp
  | .atan a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact ne_x_of_mem_nodes a n h
    · rw [List.mem_singleton.mp h]; simp

/-- A node has the value of its node. -/
lemma val_of_mem_nodes {E : Type*} [Field E] (x S C : E) (ρ : TE → E) :
    ∀ (m n : TE), n ∈ m.nodes → val x S C ρ n = ρ n
  | .x, n, h => by simp [nodes] at h
  | .cst _, n, h => by simp [nodes] at h
  | .sin, n, h => by simp [nodes] at h
  | .cos, n, h => by simp [nodes] at h
  | .add a c, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact val_of_mem_nodes x S C ρ a n h
    · exact val_of_mem_nodes x S C ρ c n h
  | .mul a c, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact val_of_mem_nodes x S C ρ a n h
    · exact val_of_mem_nodes x S C ρ c n h
  | .neg a, n, h => val_of_mem_nodes x S C ρ a n h
  | .inv a, n, h => val_of_mem_nodes x S C ρ a n h
  | .root k a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact val_of_mem_nodes x S C ρ a n h
    · rw [List.mem_singleton.mp h]; rfl
  | .exp a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact val_of_mem_nodes x S C ρ a n h
    · rw [List.mem_singleton.mp h]; rfl
  | .log a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact val_of_mem_nodes x S C ρ a n h
    · rw [List.mem_singleton.mp h]; rfl
  | .atan a, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact val_of_mem_nodes x S C ρ a n h
    · rw [List.mem_singleton.mp h]; rfl

/-- The nodes of the reading: nodes of `X`, or readings of nodes other than `b`. -/
lemma rdS_nodes (b X : TE) : ∀ (m : TE), ∀ n' ∈ (rdS b X m).nodes,
    n' ∈ X.nodes ∨ ∃ n ∈ m.nodes, n ≠ b ∧ rdS b X n = n'
  | .x, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn
    · simp [nodes] at hn
    · exact Or.inl hn
  | .cst q, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn <;> simp [nodes] at hn
  | .sin, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn <;> simp [nodes] at hn
  | .cos, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn <;> simp [nodes] at hn
  | .add a c, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn
    · simp [nodes] at hn
    · rcases List.mem_append.mp hn with h | h
      · rcases rdS_nodes b X a n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_left _ h2, h3, h4⟩
      · rcases rdS_nodes b X c n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_right _ h2, h3, h4⟩
  | .mul a c, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn
    · simp [nodes] at hn
    · rcases List.mem_append.mp hn with h | h
      · rcases rdS_nodes b X a n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_left _ h2, h3, h4⟩
      · rcases rdS_nodes b X c n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_right _ h2, h3, h4⟩
  | .neg a, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn
    · simp [nodes] at hn
    · exact rdS_nodes b X a n' hn
  | .inv a, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn
    · simp [nodes] at hn
    · exact rdS_nodes b X a n' hn
  | .root k a, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn with hb
    · simp [nodes] at hn
    · rcases List.mem_append.mp hn with h | h
      · rcases rdS_nodes b X a n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_left _ h2, h3, h4⟩
      · rw [List.mem_singleton.mp h]
        exact Or.inr ⟨.root k a, List.mem_append_right _ (List.mem_singleton.mpr rfl), hb,
          by simp only [rdS, hb, ↓reduceIte]⟩
  | .exp a, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn with hb
    · simp [nodes] at hn
    · rcases List.mem_append.mp hn with h | h
      · rcases rdS_nodes b X a n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_left _ h2, h3, h4⟩
      · rw [List.mem_singleton.mp h]
        exact Or.inr ⟨.exp a, List.mem_append_right _ (List.mem_singleton.mpr rfl), hb,
          by simp only [rdS, hb, ↓reduceIte]⟩
  | .log a, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn with hb
    · simp [nodes] at hn
    · rcases List.mem_append.mp hn with h | h
      · rcases rdS_nodes b X a n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_left _ h2, h3, h4⟩
      · rw [List.mem_singleton.mp h]
        exact Or.inr ⟨.log a, List.mem_append_right _ (List.mem_singleton.mpr rfl), hb,
          by simp only [rdS, hb, ↓reduceIte]⟩
  | .atan a, n', hn => by
    simp only [rdS] at hn
    split_ifs at hn with hb
    · simp [nodes] at hn
    · rcases List.mem_append.mp hn with h | h
      · rcases rdS_nodes b X a n' h with h1 | ⟨n, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_append_left _ h2, h3, h4⟩
      · rw [List.mem_singleton.mp h]
        exact Or.inr ⟨.atan a, List.mem_append_right _ (List.mem_singleton.mpr rfl), hb,
          by simp only [rdS, hb, ↓reduceIte]⟩

/-! The shape of a preimage (of a node other than `b`, which is not `x`). -/

lemma rdS_root_inv {b X n a : TE} {j : ℕ} (hb : n ≠ b) (hx : n ≠ .x)
    (h : rdS b X n = .root j a) : ∃ a₀, n = .root j a₀ ∧ rdS b X a₀ = a := by
  cases n with
  | root k a₀ =>
    simp only [rdS, hb, ↓reduceIte, root.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a₀, rfl, rfl⟩
  | x => exact absurd rfl hx
  | _ => simp [rdS, hb] at h

lemma rdS_exp_inv {b X n a : TE} (hb : n ≠ b) (hx : n ≠ .x)
    (h : rdS b X n = .exp a) : ∃ a₀, n = .exp a₀ ∧ rdS b X a₀ = a := by
  cases n with
  | exp a₀ =>
    simp only [rdS, hb, ↓reduceIte, exp.injEq] at h
    exact ⟨a₀, rfl, h⟩
  | x => exact absurd rfl hx
  | _ => simp [rdS, hb] at h

lemma rdS_log_inv {b X n a : TE} (hb : n ≠ b) (hx : n ≠ .x)
    (h : rdS b X n = .log a) : ∃ a₀, n = .log a₀ ∧ rdS b X a₀ = a := by
  cases n with
  | log a₀ =>
    simp only [rdS, hb, ↓reduceIte, log.injEq] at h
    exact ⟨a₀, rfl, h⟩
  | x => exact absurd rfl hx
  | _ => simp [rdS, hb] at h

lemma rdS_atan_inv {b X n a : TE} (hb : n ≠ b) (hx : n ≠ .x)
    (h : rdS b X n = .atan a) : ∃ a₀, n = .atan a₀ ∧ rdS b X a₀ = a := by
  cases n with
  | atan a₀ =>
    simp only [rdS, hb, ↓reduceIte, atan.injEq] at h
    exact ⟨a₀, rfl, h⟩
  | x => exact absurd rfl hx
  | _ => simp [rdS, hb] at h

/-- `X` is not a constant. -/
def notCst : TE → Bool
  | .cst _ => false
  | _ => true

lemma rdS_cst_inv {b X a : TE} {q : ℚ} (hX : notCst X = true) (h : rdS b X a = .cst q) :
    a = .cst q := by
  cases a <;> simp only [rdS] at h <;> split_ifs at h <;> simp_all [notCst]


/-! ### Powers, simplification, products -/

/-- `tᵏ`. -/
def tpowT (t : TE) : ℕ → TE
  | 0 => .cst 1
  | k + 1 => .mul (tpowT t k) t

lemma tpowT_nodes_sub (t : TE) : ∀ k, ∀ n ∈ (tpowT t k).nodes, n ∈ t.nodes
  | 0, n, h => by simp [tpowT, nodes] at h
  | k + 1, n, h => by
    rcases List.mem_append.mp h with h | h
    · exact tpowT_nodes_sub t k n h
    · exact h

lemma tpowT_val {E : Type*} [Field E] (x S C : E) (ρ : TE → E) (t : TE) :
    ∀ k, val x S C ρ (tpowT t k) = val x S C ρ t ^ k
  | 0 => by simp [tpowT, val]
  | k + 1 => by rw [tpowT, val, tpowT_val x S C ρ t k, pow_succ]

/-- The constant, if the expression is one. -/
def cstOf? : TE → Option ℚ
  | .cst q => some q
  | _ => none

lemma cstOf?_eq {a : TE} {q : ℚ} (h : cstOf? a = some q) : a = .cst q := by
  cases a with
  | cst r => simp only [cstOf?, Option.some.injEq] at h; rw [h]
  | _ => simp [cstOf?] at h

/-- `a + b`, constants folded. -/
def sAdd (a b : TE) : TE :=
  match cstOf? a, cstOf? b with
  | some p, some q => .cst (p + q)
  | some p, none => if p = 0 then b else .add a b
  | none, some q => if q = 0 then a else .add a b
  | none, none => .add a b

/-- `a b`, constants folded (`0 · b = 0`). -/
def sMul (a b : TE) : TE :=
  match cstOf? a, cstOf? b with
  | some p, some q => .cst (p * q)
  | some p, none => if p = 0 then .cst 0 else if p = 1 then b else .mul a b
  | none, some q => if q = 0 then .cst 0 else if q = 1 then a else .mul a b
  | none, none => .mul a b

/-- `−a`. -/
def sNeg : TE → TE
  | .cst p => .cst (-p)
  | .neg a => a
  | a => .neg a

/-- `a⁻¹`. -/
def sInv : TE → TE
  | .cst p => .cst p⁻¹
  | .inv a => a
  | a => .inv a

/-- **Simplification** outside the nodes: constants folded, `0 · a = 0`, `1 · a = a`. -/
def smpT : TE → TE
  | .add a b => sAdd (smpT a) (smpT b)
  | .mul a b => sMul (smpT a) (smpT b)
  | .neg a => sNeg (smpT a)
  | .inv a => sInv (smpT a)
  | m => m

/-- The product form `q · ∏ aᵢ^kᵢ`. -/
def pf : TE → ℚ × List (TE × ℤ)
  | .cst q => (q, [])
  | .mul a b => ((pf a).1 * (pf b).1, (pf a).2 ++ (pf b).2)
  | .inv a => ((pf a).1⁻¹, (pf a).2.map fun p ↦ (p.1, -p.2))
  | .neg a => (-(pf a).1, (pf a).2)
  | m => (1, [(m, 1)])

/-- A factor into a product form: the exponents of a factor flagged by `nz` are added. -/
def mergeIn (nz : TE → Bool) (p : TE × ℤ) : List (TE × ℤ) → List (TE × ℤ)
  | [] => [p]
  | q :: l => if nz p.1 && decide (q.1 = p.1) then (q.1, q.2 + p.2) :: l else q :: mergeIn nz p l

def mergeAll (nz : TE → Bool) : List (TE × ℤ) → List (TE × ℤ)
  | [] => []
  | p :: l => mergeIn nz p (mergeAll nz l)

/-- `aᵏ`, `k ∈ ℤ`. -/
def powZ (a : TE) (k : ℤ) : TE :=
  if k = 0 then .cst 1 else if 0 < k then tpowT a k.toNat else .inv (tpowT a (-k).toNat)

/-- The expression of a product form. -/
def ofPF (q : ℚ) (l : List (TE × ℤ)) : TE :=
  sMul (.cst q) (l.foldr (fun p acc ↦ sMul (powZ p.1 p.2) acc) (.cst 1))

/-- **The product normal form**, the exponents of the factors flagged by `nz` added. -/
def nrm (nz : TE → Bool) (m : TE) : TE := ofPF (pf m).1 (mergeAll nz (pf m).2)

section Simp

variable {E : Type*} [Field E] [CharZero E] (x S C : E) (ρ : TE → E)

lemma sAdd_val (a b : TE) : val x S C ρ (sAdd a b) = val x S C ρ a + val x S C ρ b := by
  unfold sAdd
  rcases ha : cstOf? a with _ | p <;> rcases hb : cstOf? b with _ | q <;> dsimp only
  · rfl
  · rw [cstOf?_eq hb]
    split_ifs with h
    · simp [val, h]
    · rfl
  · rw [cstOf?_eq ha]
    split_ifs with h
    · simp [val, h]
    · rfl
  · rw [cstOf?_eq ha, cstOf?_eq hb]
    simp [val]

lemma sMul_val (a b : TE) : val x S C ρ (sMul a b) = val x S C ρ a * val x S C ρ b := by
  unfold sMul
  rcases ha : cstOf? a with _ | p <;> rcases hb : cstOf? b with _ | q <;> dsimp only
  · rfl
  · rw [cstOf?_eq hb]
    split_ifs with h h'
    · simp [val, h]
    · simp [val, h']
    · rfl
  · rw [cstOf?_eq ha]
    split_ifs with h h'
    · simp [val, h]
    · simp [val, h']
    · rfl
  · rw [cstOf?_eq ha, cstOf?_eq hb]
    simp [val]

lemma sNeg_val (a : TE) : val x S C ρ (sNeg a) = -val x S C ρ a := by
  cases a <;> simp [sNeg, val]

lemma sInv_val (a : TE) : val x S C ρ (sInv a) = (val x S C ρ a)⁻¹ := by
  cases a <;> simp [sInv, val]

lemma smpT_val : ∀ m : TE, val x S C ρ (smpT m) = val x S C ρ m
  | .add a b => by rw [smpT, sAdd_val, smpT_val a, smpT_val b]; rfl
  | .mul a b => by rw [smpT, sMul_val, smpT_val a, smpT_val b]; rfl
  | .neg a => by rw [smpT, sNeg_val, smpT_val a]; rfl
  | .inv a => by rw [smpT, sInv_val, smpT_val a]; rfl
  | .x => rfl
  | .cst _ => rfl
  | .sin => rfl
  | .cos => rfl
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

/-- The value of a product form. -/
noncomputable def pval (l : List (TE × ℤ)) : E := (l.map fun p ↦ val x S C ρ p.1 ^ p.2).prod

lemma prod_negT (l : List (TE × ℤ)) :
    ((l.map fun p ↦ (p.1, -p.2)).map fun p ↦ val x S C ρ p.1 ^ p.2).prod =
      ((l.map fun p ↦ val x S C ρ p.1 ^ p.2).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.prod_cons, ih, zpow_neg, mul_inv]

lemma pf_val : ∀ m : TE, val x S C ρ m = (pf m).1 * pval x S C ρ (pf m).2
  | .cst q => by simp [pf, pval, val]
  | .mul a b => by
    rw [val, pf_val a, pf_val b]
    simp only [pf, pval, List.map_append, List.prod_append]
    push_cast
    ring
  | .inv a => by
    rw [val, pf_val a]
    simp only [pf, pval]
    rw [prod_negT, mul_inv]
    push_cast
    ring
  | .neg a => by
    rw [val, pf_val a]
    simp only [pf]
    push_cast
    ring
  | .x => by simp [pf, pval, val]
  | .add a b => by simp [pf, pval]
  | .sin => by simp [pf, pval, val]
  | .cos => by simp [pf, pval, val]
  | .root _ _ => by simp [pf, pval]
  | .exp _ => by simp [pf, pval]
  | .log _ => by simp [pf, pval]
  | .atan _ => by simp [pf, pval]

lemma pval_mergeIn (nz : TE → Bool) (p : TE × ℤ) (hp : nz p.1 = true → val x S C ρ p.1 ≠ 0) :
    ∀ l, pval x S C ρ (mergeIn nz p l) = val x S C ρ p.1 ^ p.2 * pval x S C ρ l
  | [] => by simp [mergeIn, pval]
  | q :: l => by
    unfold mergeIn
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hnz, hq⟩ := h
      simp only [pval, List.map_cons, List.prod_cons]
      rw [hq, zpow_add₀ (hp hnz)]
      ring
    · have := pval_mergeIn nz p hp l
      simp only [pval, List.map_cons, List.prod_cons] at this ⊢
      rw [this]
      ring

lemma pval_mergeAll (nz : TE → Bool) :
    ∀ l : List (TE × ℤ), (∀ p ∈ l, nz p.1 = true → val x S C ρ p.1 ≠ 0) →
      pval x S C ρ (mergeAll nz l) = pval x S C ρ l
  | [], _ => rfl
  | p :: l, h => by
    rw [mergeAll, pval_mergeIn x S C ρ nz p (h p (List.mem_cons_self ..)),
      pval_mergeAll nz l (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))]
    simp [pval]

lemma powZ_val (a : TE) (k : ℤ) : val x S C ρ (powZ a k) = val x S C ρ a ^ k := by
  unfold powZ
  split_ifs with h0 h1
  · simp [val, h0]
  · rw [tpowT_val, ← zpow_natCast, Int.toNat_of_nonneg h1.le]
  · rw [val, tpowT_val, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]

lemma foldPF_val : ∀ l : List (TE × ℤ),
    val x S C ρ (l.foldr (fun p acc ↦ sMul (powZ p.1 p.2) acc) (.cst 1)) = pval x S C ρ l
  | [] => by simp [pval, val]
  | p :: l => by
    rw [List.foldr_cons, sMul_val, powZ_val, foldPF_val l]
    simp [pval]

lemma nrm_val (nz : TE → Bool) (m : TE)
    (hnz : ∀ p ∈ (pf m).2, nz p.1 = true → val x S C ρ p.1 ≠ 0) :
    val x S C ρ (nrm nz m) = val x S C ρ m := by
  unfold nrm ofPF
  rw [sMul_val, foldPF_val, pval_mergeAll x S C ρ nz _ hnz, pf_val x S C ρ m]
  rfl

lemma pval_filter (P : TE × ℤ → Bool) : ∀ l : List (TE × ℤ),
    pval x S C ρ l = pval x S C ρ (l.filter fun a ↦ !P a) * pval x S C ρ (l.filter P)
  | [] => by simp [pval]
  | a :: l => by
    have ih := pval_filter P l
    simp only [pval] at ih ⊢
    cases h : P a <;> simp [h, ih] <;> ring

lemma ofPF_filter_val (P : TE × ℤ → Bool) (q : ℚ) (l : List (TE × ℤ)) :
    val x S C ρ (ofPF q (l.filter fun a ↦ !P a)) * pval x S C ρ (l.filter P) =
      q * pval x S C ρ l := by
  unfold ofPF
  rw [sMul_val, foldPF_val, pval_filter x S C ρ P l]
  simp only [val]
  ring

lemma pval_ne : ∀ l : List (TE × ℤ), (∀ p ∈ l, val x S C ρ p.1 ≠ 0) → pval x S C ρ l ≠ 0
  | [], _ => by simp [pval]
  | p :: l, h => by
    have := pval_ne l fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    simp only [pval, List.map_cons, List.prod_cons] at this ⊢
    exact mul_ne_zero (zpow_ne_zero _ (h p (List.mem_cons_self ..))) this

lemma deriv_zpow_const [Differential E] (a : E) (ha : a′ = 0) : ∀ k : ℤ, (a ^ k)′ = 0
  | .ofNat n => by
    rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, ha, smul_zero, smul_zero]
  | .negSucc n => by
    rw [zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow, ha, smul_zero, smul_zero,
      smul_zero]

lemma pval_deriv [Differential E] :
    ∀ l : List (TE × ℤ), (∀ p ∈ l, (val x S C ρ p.1)′ = 0) → (pval x S C ρ l)′ = 0
  | [], _ => by simp [pval]
  | p :: l, h => by
    have := pval_deriv l fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    simp only [pval, List.map_cons, List.prod_cons] at this ⊢
    rw [Derivation.leibniz, this, deriv_zpow_const _ (h p (List.mem_cons_self ..)), smul_zero,
      smul_zero, add_zero]

end Simp

/-- The logarithms of rational numbers `≠ 1`: constant factors. -/
def isLC : TE → Bool
  | .log (.cst c) => decide (c ≠ 1)
  | _ => false

lemma isLC_eq {a : TE} (h : isLC a = true) : ∃ c, a = .log (.cst c) ∧ c ≠ 1 := by
  cases a with
  | log a' =>
    cases a' with
    | cst c => exact ⟨c, rfl, by simpa [isLC] using h⟩
    | _ => simp [isLC] at h
  | _ => simp [isLC] at h

lemma sAdd_nodes (a b : TE) : ∀ n ∈ (sAdd a b).nodes, n ∈ a.nodes ∨ n ∈ b.nodes := by
  unfold sAdd
  rcases ha : cstOf? a with _ | p <;> rcases hb : cstOf? b with _ | q <;> dsimp only <;>
    intro n hn
  · exact List.mem_append.mp hn
  · split_ifs at hn
    · exact Or.inl hn
    · exact List.mem_append.mp hn
  · split_ifs at hn
    · exact Or.inr hn
    · exact List.mem_append.mp hn
  · simp [nodes] at hn

lemma sMul_nodes (a b : TE) : ∀ n ∈ (sMul a b).nodes, n ∈ a.nodes ∨ n ∈ b.nodes := by
  unfold sMul
  rcases ha : cstOf? a with _ | p <;> rcases hb : cstOf? b with _ | q <;> dsimp only <;>
    intro n hn
  · exact List.mem_append.mp hn
  · split_ifs at hn <;>
      first | exact Or.inl hn | exact List.mem_append.mp hn | simp [nodes] at hn
  · split_ifs at hn <;>
      first | exact Or.inr hn | exact List.mem_append.mp hn | simp [nodes] at hn
  · simp [nodes] at hn

lemma sNeg_nodes (a : TE) : ∀ n ∈ (sNeg a).nodes, n ∈ a.nodes := by
  intro n hn
  cases a <;> simpa [sNeg, nodes] using hn

lemma sInv_nodes (a : TE) : ∀ n ∈ (sInv a).nodes, n ∈ a.nodes := by
  intro n hn
  cases a <;> simpa [sInv, nodes] using hn

lemma smpT_nodes : ∀ m : TE, ∀ n ∈ (smpT m).nodes, n ∈ m.nodes
  | .add a b, n, hn => by
    rw [smpT] at hn
    rcases sAdd_nodes _ _ n hn with h | h
    · exact List.mem_append_left _ (smpT_nodes a n h)
    · exact List.mem_append_right _ (smpT_nodes b n h)
  | .mul a b, n, hn => by
    rw [smpT] at hn
    rcases sMul_nodes _ _ n hn with h | h
    · exact List.mem_append_left _ (smpT_nodes a n h)
    · exact List.mem_append_right _ (smpT_nodes b n h)
  | .neg a, n, hn => by
    rw [smpT] at hn
    exact smpT_nodes a n (sNeg_nodes _ n hn)
  | .inv a, n, hn => by
    rw [smpT] at hn
    exact smpT_nodes a n (sInv_nodes _ n hn)
  | .x, n, hn => hn
  | .cst _, n, hn => hn
  | .sin, n, hn => hn
  | .cos, n, hn => hn
  | .root _ _, n, hn => hn
  | .exp _, n, hn => hn
  | .log _, n, hn => hn
  | .atan _, n, hn => hn

lemma pf_nodes : ∀ m : TE, ∀ p ∈ (pf m).2, ∀ n ∈ p.1.nodes, n ∈ m.nodes
  | .cst q, p, hp, _, _ => by simp [pf] at hp
  | .mul a b, p, hp, n, hn => by
    simp only [pf, List.mem_append] at hp
    rcases hp with hp | hp
    · exact List.mem_append_left _ (pf_nodes a p hp n hn)
    · exact List.mem_append_right _ (pf_nodes b p hp n hn)
  | .inv a, p, hp, n, hn => by
    simp only [pf, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    exact pf_nodes a p' hp' n hn
  | .neg a, p, hp, n, hn => pf_nodes a p hp n hn
  | .x, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn
  | .add a b, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn
  | .sin, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn
  | .cos, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn
  | .root _ _, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn
  | .exp _, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn
  | .log _, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn
  | .atan _, p, hp, n, hn => by simp only [pf, List.mem_singleton] at hp; subst hp; exact hn

lemma mergeIn_fst (nz : TE → Bool) (p : TE × ℤ) :
    ∀ l, ∀ p' ∈ mergeIn nz p l, p'.1 = p.1 ∨ ∃ q ∈ l, p'.1 = q.1
  | [], p', h => by simp only [mergeIn, List.mem_singleton] at h; subst h; exact Or.inl rfl
  | q :: l, p', h => by
    unfold mergeIn at h
    split_ifs at h
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact Or.inr ⟨q, List.mem_cons_self .., rfl⟩
      · exact Or.inr ⟨p', List.mem_cons_of_mem _ h, rfl⟩
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact Or.inr ⟨p', List.mem_cons_self .., rfl⟩
      · rcases mergeIn_fst nz p l p' h with h1 | ⟨q', hq', h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', h2⟩

lemma mergeAll_fst (nz : TE → Bool) :
    ∀ l : List (TE × ℤ), ∀ p' ∈ mergeAll nz l, ∃ q ∈ l, p'.1 = q.1
  | [], p', h => by simp [mergeAll] at h
  | p :: l, p', h => by
    rw [mergeAll] at h
    rcases mergeIn_fst nz p _ p' h with h1 | ⟨q, hq, h2⟩
    · exact ⟨p, List.mem_cons_self .., h1⟩
    · obtain ⟨q', hq', h3⟩ := mergeAll_fst nz l q hq
      exact ⟨q', List.mem_cons_of_mem _ hq', h2.trans h3⟩

lemma powZ_nodes (a : TE) (k : ℤ) : ∀ n ∈ (powZ a k).nodes, n ∈ a.nodes := by
  intro n hn
  unfold powZ at hn
  split_ifs at hn
  · simp [nodes] at hn
  · exact tpowT_nodes_sub a _ n hn
  · exact tpowT_nodes_sub a _ n hn

lemma foldPF_nodes : ∀ l : List (TE × ℤ),
    ∀ n ∈ (l.foldr (fun p acc ↦ sMul (powZ p.1 p.2) acc) (.cst 1)).nodes, ∃ p ∈ l, n ∈ p.1.nodes
  | [], n, h => by simp [nodes] at h
  | p :: l, n, h => by
    rw [List.foldr_cons] at h
    rcases sMul_nodes _ _ n h with h | h
    · exact ⟨p, List.mem_cons_self .., powZ_nodes _ _ n h⟩
    · obtain ⟨q, hq, h⟩ := foldPF_nodes l n h
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

lemma nrm_nodes (nz : TE → Bool) (m : TE) : ∀ n ∈ (nrm nz m).nodes, n ∈ m.nodes := by
  intro n hn
  unfold nrm ofPF at hn
  rcases sMul_nodes _ _ n hn with h | h
  · simp [nodes] at h
  · obtain ⟨p, hp, h⟩ := foldPF_nodes _ n h
    obtain ⟨q, hq, hpq⟩ := mergeAll_fst nz _ p hp
    rw [hpq] at h
    exact pf_nodes m q hq n h

section Val

variable {E : Type*} [Field E]

/-- **The values of the reading**: `b ↦ u`, `x ↦ X` (of value `x`), the nodes other than `b`
read with the values of the original nodes. -/
lemma rdS_val (b X : TE) (x u S C : E) (ρ ρ' : TE → E) (N : List TE)
    (hu : val x S C ρ b = u) (hX : val u S C ρ' X = x)
    (hρ : ∀ n ∈ N, n ≠ b → ρ' (rdS b X n) = ρ n) :
    ∀ m : TE, (∀ n ∈ m.nodes, n ∈ N) → val u S C ρ' (rdS b X m) = val x S C ρ m := by
  have hbc : ∀ m, m = b → val u S C ρ' (rdS b X m) = val x S C ρ m := fun m hm ↦ by
    subst hm
    rw [rdS_of_eq rfl]
    exact hu.symm
  intro m
  induction m with
  | x =>
    intro _
    by_cases hb : TE.x = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte]; exact hX
  | cst q =>
    intro _
    by_cases hb : TE.cst q = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte, val]
  | sin =>
    intro _
    by_cases hb : TE.sin = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte, val]
  | cos =>
    intro _
    by_cases hb : TE.cos = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte, val]
  | add a c iha ihc =>
    intro hm
    by_cases hb : TE.add a c = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte, val]
      rw [iha (fun n hn ↦ hm n (List.mem_append_left _ hn)),
        ihc (fun n hn ↦ hm n (List.mem_append_right _ hn))]
  | mul a c iha ihc =>
    intro hm
    by_cases hb : TE.mul a c = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte, val]
      rw [iha (fun n hn ↦ hm n (List.mem_append_left _ hn)),
        ihc (fun n hn ↦ hm n (List.mem_append_right _ hn))]
  | neg a iha =>
    intro hm
    by_cases hb : TE.neg a = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte, val]
      rw [iha hm]
  | inv a iha =>
    intro hm
    by_cases hb : TE.inv a = b
    · exact hbc _ hb
    · simp only [rdS, hb, ↓reduceIte, val]
      rw [iha hm]
  | root k a _ =>
    intro hm
    by_cases hb : TE.root k a = b
    · exact hbc _ hb
    · have h1 := hρ _ (hm _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) hb
      simp only [rdS, hb, ↓reduceIte] at h1 ⊢
      exact h1
  | exp a _ =>
    intro hm
    by_cases hb : TE.exp a = b
    · exact hbc _ hb
    · have h1 := hρ _ (hm _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) hb
      simp only [rdS, hb, ↓reduceIte] at h1 ⊢
      exact h1
  | log a _ =>
    intro hm
    by_cases hb : TE.log a = b
    · exact hbc _ hb
    · have h1 := hρ _ (hm _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) hb
      simp only [rdS, hb, ↓reduceIte] at h1 ⊢
      exact h1
  | atan a _ =>
    intro hm
    by_cases hb : TE.atan a = b
    · exact hbc _ hb
    · have h1 := hρ _ (hm _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) hb
      simp only [rdS, hb, ↓reduceIte] at h1 ⊢
      exact h1

/-- The value lies in a field that contains `x`, `S`, `C` and the values of the nodes. -/
lemma val_mem_of_nodesT {Kc : Type*} [Field Kc] [Algebra Kc E] (M : IntermediateField Kc E)
    (x S C : E) (ρ : TE → E) (hx : x ∈ M) (hS : S ∈ M) (hC : C ∈ M) :
    ∀ m : TE, (∀ n ∈ m.nodes, ρ n ∈ M) → val x S C ρ m ∈ M
  | .x, _ => hx
  | .cst q, _ => by
    show ((q : ℚ) : E) ∈ M
    rw [← map_ratCast (algebraMap Kc E) q]
    exact M.algebraMap_mem _
  | .sin, _ => hS
  | .cos, _ => hC
  | .add a b, h => add_mem
      (val_mem_of_nodesT M x S C ρ hx hS hC a fun n hn ↦ h n (List.mem_append_left _ hn))
      (val_mem_of_nodesT M x S C ρ hx hS hC b fun n hn ↦ h n (List.mem_append_right _ hn))
  | .mul a b, h => mul_mem
      (val_mem_of_nodesT M x S C ρ hx hS hC a fun n hn ↦ h n (List.mem_append_left _ hn))
      (val_mem_of_nodesT M x S C ρ hx hS hC b fun n hn ↦ h n (List.mem_append_right _ hn))
  | .neg a, h => neg_mem (val_mem_of_nodesT M x S C ρ hx hS hC a h)
  | .inv a, h => inv_mem (val_mem_of_nodesT M x S C ρ hx hS hC a h)
  | .root k a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .exp a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .log a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .atan a, h => h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

end Val

/-- The values of the nodes in `u`: the special nodes `sp` ↦ `v`, the reading of a node other
than `b` ↦ its value. -/
noncomputable def subRho {E : Type*} [Field E] (b X : TE) (sp : List TE) (v : E) (N : List TE)
    (ρ : TE → E) (n' : TE) : E :=
  if n' ∈ sp then v
  else match N.find? (fun n ↦ decide (n ≠ b ∧ rdS b X n = n')) with
    | some n => ρ n
    | none => 0

lemma subRho_rd {E : Type*} [Field E] (b X : TE) (sp : List TE) (v : E) (N : List TE)
    (ρ : TE → E)
    (hinj : ∀ n ∈ N, ∀ m ∈ N, n ≠ b → m ≠ b → rdS b X n = rdS b X m → n = m)
    (hdisj : ∀ n ∈ N, n ≠ b → rdS b X n ∉ sp) :
    ∀ n ∈ N, n ≠ b → subRho b X sp v N ρ (rdS b X n) = ρ n := by
  intro n hn hb
  unfold subRho
  simp only [hdisj n hn hb, ↓reduceIte]
  have hfind : (N.find? fun m ↦ decide (m ≠ b ∧ rdS b X m = rdS b X n)).isSome := by
    rw [List.find?_isSome]
    exact ⟨n, hn, by simp [hb]⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
  rw [hm]
  have hmm := List.mem_of_find?_eq_some hm
  have hsm : m ≠ b ∧ rdS b X m = rdS b X n := by simpa using List.find?_some hm
  rw [hinj m hmm n hn hsm.1 hb hsm.2]

end TE

open TE

/-! ### The arguments -/

/-- `(α t + β)/(γ t + δ)`. -/
def mobT (α β γ δ : ℚ) (t : TE) : TE :=
  .mul (.add (.mul (.cst α) t) (.cst β)) (.inv (.add (.mul (.cst γ) t) (.cst δ)))

/-- `γ t + δ`. -/
def linT (γ δ : ℚ) : TE := .add (.mul (.cst γ) .x) (.cst δ)

/-- `(u − β)/α`. -/
def pwY (α β : ℚ) : TE := .mul (.add .x (.cst (-β))) (.cst (1 / α))

/-- **The arguments for which `x` is an expression in `u = b(x)`.** -/
inductive SubK
  /-- `b = (αx + β)/(γx + δ)`. -/
  | mob (α β γ δ : ℚ)
  /-- `b = ⁿ√((αx + β)/(γx + δ))`. -/
  | rt (n : ℕ) (α β γ δ : ℚ)
  /-- `b = log((αx + β)/(γx + δ))`. -/
  | lg (α β γ δ : ℚ)
  /-- `b = exp(αx + β)`. -/
  | ex (α β : ℚ)
  /-- `b = exp(x log c) = cˣ`. -/
  | exL (c : ℚ)
  /-- `b = α (x + γ)ᵏ + β`. -/
  | pw (k : ℕ) (α β γ : ℚ)
  deriving DecidableEq, Repr, Inhabited

namespace SubK

/-- The argument. -/
def b : SubK → TE
  | mob α β γ δ => mobT α β γ δ .x
  | rt n α β γ δ => .root n (mobT α β γ δ .x)
  | lg α β γ δ => .log (mobT α β γ δ .x)
  | ex α β => .exp (.add (.mul (.cst α) .x) (.cst β))
  | exL c => .exp (.mul .x (.log (.cst c)))
  | pw k α β γ => .add (.mul (.cst α) (tpowT (.add .x (.cst γ)) k)) (.cst β)

/-- `x` in `u`. -/
def X : SubK → TE
  | mob α β γ δ => mobT δ (-β) (-γ) α .x
  | rt n α β γ δ => mobT δ (-β) (-γ) α (tpowT .x n)
  | lg α β γ δ => mobT δ (-β) (-γ) α (.exp .x)
  | ex α β => .mul (.add (.log .x) (.cst (-β))) (.cst (1 / α))
  | exL c => .mul (.log .x) (.inv (.log (.cst c)))
  | pw k α β γ => .add (.root k (pwY α β)) (.cst (-γ))

/-- The derivative `b′`. -/
def db : SubK → TE
  | mob α β γ δ => .mul (.cst (α * δ - β * γ)) (.inv (.mul (linT γ δ) (linT γ δ)))
  | rt n α β γ δ => .mul (.cst (α * δ - β * γ))
      (.inv (.mul (.mul (linT γ δ) (linT γ δ))
        (.mul (.cst n) (tpowT (.root n (mobT α β γ δ .x)) (n - 1)))))
  | lg α β γ δ => .mul (.cst (α * δ - β * γ)) (.inv (.mul (linT α β) (linT γ δ)))
  | ex α β => .mul (.cst α) (.exp (.add (.mul (.cst α) .x) (.cst β)))
  | exL c => .mul (.log (.cst c)) (.exp (.mul .x (.log (.cst c))))
  | pw k α _ γ => .mul (.cst (k * α)) (tpowT (.add .x (.cst γ)) (k - 1))

/-- The new nodes. -/
def sp : SubK → List TE
  | mob .. => []
  | rt .. => []
  | lg .. => [.exp .x]
  | ex .. => [.log .x]
  | exL _ => [.log .x]
  | pw k α β _ => [.root k (pwY α β)]

/-- The conditions on the parameters. -/
def ok : SubK → Bool
  | mob α β γ δ => decide (α * δ - β * γ ≠ 0)
  | rt n α β γ δ => decide (2 ≤ n) && decide (α * δ - β * γ ≠ 0)
  | lg α β γ δ => decide (α * δ - β * γ ≠ 0)
  | ex α _ => decide (α ≠ 0)
  | exL c => decide (c ≠ 1)
  | pw k α _ _ => decide (2 ≤ k) && decide (α ≠ 0)

/-- The values of the new nodes. -/
noncomputable def spv {E : Type*} [Field E] (x : E) (ρ : TE → E) : SubK → E
  | mob .. => 0
  | rt .. => 0
  | lg α β γ δ => ((α : E) * x + β) * ((γ : E) * x + δ)⁻¹
  | ex α β => (α : E) * x + β
  | exL c => x * ρ (.log (.cst c))
  | pw _ _ _ γ => x + γ

/-- The realizations of the new nodes for the derivation `c d/dx`, the variable `u`. -/
def SpOK {E : Type*} [Field E] [Differential E] (c u S C : E) (ρ' : TE → E) (sp : List TE) :
    Prop :=
  (∀ j a, TE.root j a ∈ sp → ρ' (.root j a) ^ j = TE.val u S C ρ' a) ∧
  (∀ a, TE.exp a ∈ sp → c * (ρ' (.exp a))′ = c * (TE.val u S C ρ' a)′ * ρ' (.exp a) ∧
    ρ' (.exp a) ≠ 0) ∧
  (∀ a, TE.log a ∈ sp → c * (ρ' (.log a))′ = c * (TE.val u S C ρ' a)′ / TE.val u S C ρ' a ∧
    TE.val u S C ρ' a ≠ 0) ∧
  (∀ a, TE.atan a ∈ sp → False)

section Facts

variable {E : Type*} [Field E] [CharZero E] [Differential E]

lemma lin_ne (x : E) (hx : x′ = 1) (γ δ : ℚ) (h : γ ≠ 0 ∨ δ ≠ 0) : (γ : E) * x + δ ≠ 0 := by
  intro h0
  have h1 : ((γ : E) * x + δ)′ = 0 := by rw [h0, map_zero]
  simp only [map_add, Derivation.leibniz, hx, Differential.deriv_ratCast_L, smul_eq_mul,
    mul_one, mul_zero, add_zero] at h1
  have hγ : γ = 0 := by exact_mod_cast h1
  rcases h with h | h
  · exact h hγ
  · rw [hγ] at h0
    simp only [Rat.cast_zero, zero_mul, zero_add] at h0
    exact h (by exact_mod_cast h0)

lemma det_lin {α β γ δ : ℚ} (h : α * δ - β * γ ≠ 0) : γ ≠ 0 ∨ δ ≠ 0 := by
  by_contra h0
  simp only [not_or, not_not] at h0
  apply h
  rw [h0.1, h0.2]
  ring

lemma det_lin' {α β γ δ : ℚ} (h : α * δ - β * γ ≠ 0) : α ≠ 0 ∨ β ≠ 0 := by
  by_contra h0
  simp only [not_or, not_not] at h0
  apply h
  rw [h0.1, h0.2]
  ring

/-- The derivative of a Möbius transformation. -/
lemma mob_deriv (x T : E) (hx : x′ = 1) (α β γ δ : ℚ) (hl : (γ : E) * x + δ ≠ 0)
    (hT : T * ((γ : E) * x + δ) = (α : E) * x + β) :
    T′ = ((α * δ - β * γ : ℚ) : E) * (((γ : E) * x + δ) * ((γ : E) * x + δ))⁻¹ := by
  have h1 : T′ * ((γ : E) * x + δ) + T * γ - α = 0 := by
    have := congrArg (fun z : E ↦ z′) hT
    simp only [Derivation.leibniz, map_add, hx, Differential.deriv_ratCast_L,
      smul_eq_mul, mul_one, mul_zero, add_zero] at this
    linear_combination this
  rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hl hl)]
  push_cast
  linear_combination ((γ : E) * x + δ) * h1 - (γ : E) * hT

/-- The inverse of a Möbius transformation. -/
lemma mob_inv (x T : E) (α β γ δ : ℚ) (hdet : α * δ - β * γ ≠ 0)
    (hl : (γ : E) * x + δ ≠ 0) (hT : T * ((γ : E) * x + δ) = (α : E) * x + β) :
    ((δ : E) * T + ((-β : ℚ) : E)) * (((-γ : ℚ) : E) * T + (α : E))⁻¹ = x := by
  have hd : ((α * δ - β * γ : ℚ) : E) ≠ 0 := by exact_mod_cast hdet
  have hden : ((-γ : ℚ) : E) * T + (α : E) ≠ 0 := by
    intro h0
    apply hd
    push_cast at h0 ⊢
    linear_combination ((γ : E) * x + δ) * h0 + (γ : E) * hT
  rw [mul_inv_eq_iff_eq_mul₀ hden]
  apply mul_right_cancel₀ hl
  push_cast
  linear_combination ((δ : E) + (γ : E) * x) * hT

/-- A Möbius transformation of determinant `≠ 0` is not constant. -/
lemma mob_const (x T : E) (hx : x′ = 1) (α β γ δ : ℚ) (hdet : α * δ - β * γ ≠ 0)
    (hT : T * ((γ : E) * x + δ) = (α : E) * x + β) (h0 : T′ = 0) : False := by
  have hd : ((α * δ - β * γ : ℚ) : E) ≠ 0 := by exact_mod_cast hdet
  have h1 : T * (γ : E) - α = 0 := by
    have := congrArg (fun z : E ↦ z′) hT
    simp only [Derivation.leibniz, map_add, hx, h0, Differential.deriv_ratCast_L,
      smul_eq_mul, mul_one, mul_zero, add_zero] at this
    linear_combination this
  apply hd
  push_cast
  linear_combination (-((γ : E) * x + δ)) * h1 + (γ : E) * hT

lemma mobT_val (x S C : E) (ρ : TE → E) (α β γ δ : ℚ) (t : TE) :
    TE.val x S C ρ (mobT α β γ δ t) =
      ((α : E) * TE.val x S C ρ t + β) * ((γ : E) * TE.val x S C ρ t + δ)⁻¹ := by
  simp only [mobT, TE.val]

lemma mob_hT (x : E) (α β γ δ : ℚ) (hl : (γ : E) * x + δ ≠ 0) :
    ((α : E) * x + β) * ((γ : E) * x + δ)⁻¹ * ((γ : E) * x + δ) = (α : E) * x + β :=
  inv_mul_cancel_right₀ hl _

set_option maxHeartbeats 1600000 in
-- six arguments
/-- **The facts of an argument**: `b′ ≠ 0`, `X` has the value `x`, the new nodes are realized for
the derivation `(b′)⁻¹ d/dx`. -/
lemma facts (k : SubK) (hok : k.ok = true) (x S C : E) (ρ : TE → E) (e₀ : TE) (hx : x′ = 1)
    (hR : TE.Realizes x S C ρ e₀) (hbN : ∀ n ∈ k.b.nodes, n ∈ e₀.nodes) (ρ' : TE → E)
    (hsp : ∀ n' ∈ k.sp, ρ' n' = k.spv x ρ)
    (hρ : ∀ n ∈ e₀.nodes, n ≠ k.b → ρ' (rdS k.b k.X n) = ρ n) :
    (TE.val x S C ρ k.b)′ ≠ 0 ∧ TE.val x S C ρ k.db = (TE.val x S C ρ k.b)′ ∧
      TE.val (TE.val x S C ρ k.b) S C ρ' k.X = x ∧
      SpOK ((TE.val x S C ρ k.b)′)⁻¹ (TE.val x S C ρ k.b) S C ρ' k.sp ∧
      ∀ n' ∈ k.sp, TE.val (TE.val x S C ρ k.b) S C ρ' n' ≠ 0 := by
  cases k with
  | mob α β γ δ =>
    simp only [SubK.ok, decide_eq_true_eq] at hok
    have hl := lin_ne x hx γ δ (det_lin hok)
    have hu : TE.val x S C ρ (mob α β γ δ).b = ((α : E) * x + β) * ((γ : E) * x + δ)⁻¹ := by
      simp only [SubK.b, mobT_val, TE.val]
    have hT := mob_hT x α β γ δ hl
    rw [← hu] at hT
    refine ⟨fun h0 ↦ mob_const x _ hx α β γ δ hok hT h0, ?_, ?_, ?_, fun _ h ↦ by simp [SubK.sp] at h⟩
    · rw [mob_deriv x _ hx α β γ δ hl hT]
      simp only [SubK.db, linT, TE.val]
    · simp only [SubK.X, mobT_val, TE.val]
      exact mob_inv x _ α β γ δ hok hl hT
    · exact ⟨fun _ _ h ↦ by simp [SubK.sp] at h, fun _ h ↦ by simp [SubK.sp] at h,
        fun _ h ↦ by simp [SubK.sp] at h, fun _ h ↦ by simp [SubK.sp] at h⟩
  | rt n α β γ δ =>
    simp only [SubK.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hl := lin_ne x hx γ δ (det_lin hok.2)
    have hmem : TE.root n (mobT α β γ δ .x) ∈ e₀.nodes := hbN _ (by simp [SubK.b, TE.nodes])
    have hpow := hR.1 n _ hmem
    rw [mobT_val] at hpow
    simp only [TE.val] at hpow
    have hu : TE.val x S C ρ (rt n α β γ δ).b = ρ (.root n (mobT α β γ δ .x)) := rfl
    have hT : ρ (.root n (mobT α β γ δ .x)) ^ n * ((γ : E) * x + δ) = (α : E) * x + β := by
      rw [hpow]; exact mob_hT x α β γ δ hl
    have hA0 := lin_ne x hx α β (det_lin' hok.2)
    have hTn0 : ρ (.root n (mobT α β γ δ .x)) ^ n ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hT
      exact hA0 hT.symm
    have hT0 : ρ (.root n (mobT α β γ δ .x)) ≠ 0 := fun h0 ↦ hTn0 (by rw [h0]; exact zero_pow (by omega))
    have hn0 : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨fun h0 ↦ ?_, ?_, ?_, ?_, fun _ h ↦ by simp [SubK.sp] at h⟩
    · rw [hu] at h0
      apply mob_const x _ hx α β γ δ hok.2 hT
      rw [Derivation.leibniz_pow, h0]
      simp
    · have hd := mob_deriv x _ hx α β γ δ hl hT
      rw [Derivation.leibniz_pow] at hd
      simp only [nsmul_eq_mul, smul_eq_mul] at hd
      simp only [SubK.db, linT, TE.val, tpowT_val, Rat.cast_natCast]
      rw [hu]
      set T := ρ (.root n (mobT α β γ δ .x))
      have hne : ((γ : E) * x + δ) * ((γ : E) * x + δ) * ((n : E) * T ^ (n - 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hl hl) (mul_ne_zero hn0 (pow_ne_zero _ hT0))
      rw [eq_comm, eq_mul_inv_iff_mul_eq₀ hne]
      calc T′ * (((γ : E) * x + δ) * ((γ : E) * x + δ) * ((n : E) * T ^ (n - 1)))
          = ((n : E) * (T ^ (n - 1) * T′)) * (((γ : E) * x + δ) * ((γ : E) * x + δ)) := by ring
        _ = _ := by rw [hd]; exact inv_mul_cancel_right₀ (mul_ne_zero hl hl) _
    · simp only [SubK.X, mobT_val, tpowT_val, TE.val]
      rw [hu]
      exact mob_inv x _ α β γ δ hok.2 hl hT
    · exact ⟨fun _ _ h ↦ by simp [SubK.sp] at h, fun _ h ↦ by simp [SubK.sp] at h,
        fun _ h ↦ by simp [SubK.sp] at h, fun _ h ↦ by simp [SubK.sp] at h⟩
  | lg α β γ δ =>
    simp only [SubK.ok, decide_eq_true_eq] at hok
    have hl := lin_ne x hx γ δ (det_lin hok)
    have hmem : TE.log (mobT α β γ δ .x) ∈ e₀.nodes := hbN _ (by simp [SubK.b, TE.nodes])
    obtain ⟨hd, hM0⟩ := hR.2.2.1 _ hmem
    rw [mobT_val] at hd hM0
    simp only [TE.val] at hd hM0
    set M := ((α : E) * x + β) * ((γ : E) * x + δ)⁻¹ with hMdef
    have hu : TE.val x S C ρ (lg α β γ δ).b = ρ (.log (mobT α β γ δ .x)) := rfl
    have hT := mob_hT x α β γ δ hl
    rw [← hMdef] at hT
    have hM' : M′ ≠ 0 := fun h0 ↦ mob_const x _ hx α β γ δ hok hT h0
    have hb' : (TE.val x S C ρ (lg α β γ δ).b)′ = M′ / M := by rw [hu, hd]
    have hb0 : M′ / M ≠ 0 := div_ne_zero hM' hM0
    have hsp1 : ρ' (.exp .x) = M := hsp _ (by simp [SubK.sp])
    have hA0 := lin_ne x hx α β (det_lin' hok)
    refine ⟨by rw [hb']; exact hb0, ?_, ?_, ?_, ?_⟩
    · rw [hb', mob_deriv x M hx α β γ δ hl hT]
      simp only [SubK.db, linT, TE.val]
      rw [hMdef]
      field_simp
    · simp only [SubK.X, mobT_val, TE.val]
      rw [hsp1]
      exact mob_inv x _ α β γ δ hok hl hT
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro j a h; simp [SubK.sp] at h
      · intro a h
        simp only [SubK.sp, List.mem_singleton, TE.exp.injEq] at h
        subst h
        rw [hsp1]
        simp only [TE.val]
        refine ⟨?_, hM0⟩
        rw [hb']
        field_simp
      · intro a h; simp [SubK.sp] at h
      · intro a h; simp [SubK.sp] at h
    · intro n' h
      simp only [SubK.sp, List.mem_singleton] at h
      subst h
      show ρ' _ ≠ 0
      rw [hsp1]
      exact hM0
  | ex α β =>
    simp only [SubK.ok, decide_eq_true_eq] at hok
    have hα : (α : E) ≠ 0 := by exact_mod_cast hok
    have hmem : TE.exp (.add (.mul (.cst α) .x) (.cst β)) ∈ e₀.nodes :=
      hbN _ (by simp [SubK.b, TE.nodes])
    obtain ⟨hd, hu0⟩ := hR.2.1 _ hmem
    have hA : (TE.val x S C ρ (.add (.mul (.cst α) .x) (.cst β)))′ = α := by
      simp [TE.val, Derivation.leibniz, hx, Differential.deriv_ratCast_L]
    rw [hA] at hd
    set u := ρ (.exp (.add (.mul (.cst α) .x) (.cst β))) with hudef
    have hu : TE.val x S C ρ (ex α β).b = u := rfl
    have hsp1 : ρ' (.log .x) = (α : E) * x + β := hsp _ (by simp [SubK.sp])
    refine ⟨by rw [hu, hd]; exact mul_ne_zero hα hu0, ?_, ?_, ?_, ?_⟩
    · simp only [SubK.db, TE.val]
      rw [hu, hd]
    · simp only [SubK.X, TE.val]
      rw [hsp1]
      push_cast
      field_simp
      ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro j a h; simp [SubK.sp] at h
      · intro a h; simp [SubK.sp] at h
      · intro a h
        simp only [SubK.sp, List.mem_singleton, TE.log.injEq] at h
        subst h
        rw [hsp1]
        simp only [TE.val]
        rw [hu]
        refine ⟨?_, hu0⟩
        rw [hd]
        simp only [map_add, Derivation.leibniz, hx, Differential.deriv_ratCast_L, smul_eq_mul,
          mul_one, mul_zero, add_zero]
        field_simp
      · intro a h; simp [SubK.sp] at h
    · intro n' h
      simp only [SubK.sp, List.mem_singleton] at h
      subst h
      show ρ' _ ≠ 0
      rw [hsp1]
      exact lin_ne x hx α β (Or.inl hok)
  | exL c =>
    simp only [SubK.ok, decide_eq_true_eq] at hok
    have hmemL : TE.log (.cst c) ∈ e₀.nodes := hbN _ (by simp [SubK.b, TE.nodes])
    have hmem : TE.exp (.mul .x (.log (.cst c))) ∈ e₀.nodes := hbN _ (by simp [SubK.b, TE.nodes])
    obtain ⟨hdL, hc0⟩ := hR.2.2.1 _ hmemL
    simp only [TE.val, Differential.deriv_ratCast_L, zero_div] at hdL
    have hL0 : ρ (.log (.cst c)) ≠ 0 := by
      have := hR.2.2.2.2 c hmemL hok Polynomial.X Polynomial.X_ne_zero
      simpa using this
    obtain ⟨hd, hu0⟩ := hR.2.1 _ hmem
    simp only [TE.val, Derivation.leibniz, hx, hdL, smul_eq_mul, mul_zero, mul_one,
      zero_add] at hd
    set L := ρ (.log (.cst c)) with hLdef
    set u := ρ (.exp (.mul .x (.log (.cst c)))) with hudef
    have hu : TE.val x S C ρ (exL c).b = u := rfl
    have hsp1 : ρ' (.log .x) = x * L := hsp _ (by simp [SubK.sp])
    have hρL : ρ' (.log (.cst c)) = L := by
      have h1 := hρ _ hmemL (by simp [SubK.b])
      simpa [rdS, SubK.b] using h1
    have hx0 : x ≠ 0 := by simpa using lin_ne x hx 1 0 (Or.inl one_ne_zero)
    refine ⟨by rw [hu, hd]; exact mul_ne_zero hL0 hu0, ?_, ?_, ?_, ?_⟩
    · simp only [SubK.db, TE.val]
      rw [hu, hd]
    · simp only [SubK.X, TE.val]
      rw [hsp1, hρL]
      field_simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro j a h; simp [SubK.sp] at h
      · intro a h; simp [SubK.sp] at h
      · intro a h
        simp only [SubK.sp, List.mem_singleton, TE.log.injEq] at h
        subst h
        rw [hsp1]
        simp only [TE.val]
        rw [hu]
        refine ⟨?_, hu0⟩
        rw [hd, Derivation.leibniz, hx, hdL]
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
        field_simp
      · intro a h; simp [SubK.sp] at h
    · intro n' h
      simp only [SubK.sp, List.mem_singleton] at h
      subst h
      show ρ' _ ≠ 0
      rw [hsp1]
      exact mul_ne_zero hx0 hL0
  | pw k α β γ =>
    simp only [SubK.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hα : (α : E) ≠ 0 := by exact_mod_cast hok.2
    have hw : (x + γ : E) ≠ 0 := by
      have := lin_ne x hx 1 γ (Or.inl one_ne_zero)
      simpa using this
    have hw' : (x + (γ : E))′ = 1 := by
      simp [map_add, hx, Differential.deriv_ratCast_L]
    have hu : TE.val x S C ρ (pw k α β γ).b = (α : E) * (x + γ) ^ k + β := by
      simp only [SubK.b, TE.val, tpowT_val]
    have hb' : (TE.val x S C ρ (pw k α β γ).b)′ = (α : E) * ((k : E) * (x + γ) ^ (k - 1)) := by
      rw [hu]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hw',
        Differential.deriv_ratCast_L, smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    have hsp1 : ρ' (.root k (pwY α β)) = x + γ := hsp _ (by simp [SubK.sp])
    have hk0 : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨by rw [hb']; exact mul_ne_zero hα (mul_ne_zero hk0 (pow_ne_zero _ hw)), ?_, ?_, ?_,
      ?_⟩
    · simp only [SubK.db, TE.val, tpowT_val]
      rw [hb']
      push_cast
      ring
    · simp only [SubK.X, TE.val]
      rw [hsp1]
      push_cast
      ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro j a h
        simp only [SubK.sp, List.mem_singleton, TE.root.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hsp1]
        simp only [pwY, TE.val]
        rw [hu]
        push_cast
        field_simp
        ring
      · intro a h; simp [SubK.sp] at h
      · intro a h; simp [SubK.sp] at h
      · intro a h; simp [SubK.sp] at h
    · intro n' h
      simp only [SubK.sp, List.mem_singleton] at h
      subst h
      show ρ' _ ≠ 0
      rw [hsp1]
      exact hw

end Facts

end SubK

/-! ### The decision -/

/-- `e + 0 · b`: the nodes of the argument are nodes of the field. -/
def shadowT (e b : TE) : TE := .add e (.mul (.cst 0) b)

/-- The special nodes are not logarithms of constants. -/
def notLogCst : TE → Bool
  | .log (.cst _) => false
  | _ => true

/-- The checks of the reading. -/
def subOK (b X : TE) (sp N : List TE) (db g : TE) : Bool :=
  db.nodes.all (fun n ↦ decide (n ∈ N)) &&
  N.all (fun n ↦ N.all fun m ↦ decide (n ≠ b → m ≠ b → rdS b X n = rdS b X m → n = m)) &&
  N.all (fun n ↦ decide (n ≠ b → rdS b X n ∉ sp)) &&
  N.all (fun n ↦ decide (n = b ∨ rdS b X n ∈ g.nodes)) &&
  X.nodes.all (fun n' ↦ decide (n' ∈ sp ∨ ∃ n ∈ N, n ≠ b ∧ rdS b X n = n')) &&
  notCst X && sp.all notLogCst

/-- The factors known to be nonzero in `u`: `u`, the exponentials, the logarithms of rational
numbers `≠ 1`, the new nodes. -/
def nzU (sp : List TE) (a : TE) : Bool :=
  decide (a = .x) || decide (a ∈ sp) ||
    (match a with
      | .exp _ => true
      | .log (.cst c) => decide (c ≠ 1)
      | _ => false)

lemma nzU_cases {sp : List TE} {a : TE} (h : nzU sp a = true) :
    a = .x ∨ a ∈ sp ∨ (∃ a₀, a = .exp a₀) ∨ ∃ c, a = .log (.cst c) ∧ c ≠ 1 := by
  simp only [nzU, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · cases a with
    | exp a₀ => exact Or.inr (Or.inr (Or.inl ⟨a₀, rfl⟩))
    | log a' =>
      cases a' with
      | cst c => exact Or.inr (Or.inr (Or.inr ⟨c, rfl, by simpa using h⟩))
      | _ => simp at h
    | _ => simp at h

/-- `e/b′` read in `u`: simplified, the reading, simplified, the product normal form. -/
def subM₂ (k : SubK) (e : TE) : TE := smpT (rdS k.b k.X (smpT (.mul e (.inv k.db))))

/-- `subM₂` in the product normal form, without the constant factors `log c`. -/
def subM (k : SubK) (e : TE) : TE :=
  smpT (ofPF (pf (subM₂ k e)).1
    ((mergeAll (nzU k.sp) (pf (subM₂ k e)).2).filter fun a ↦ !isLC a.1))

/-- The expression in `u`, with `0 · X` when needed. -/
def subG (k : SubK) (e : TE) : TE := addZT (subM k e) k.X

/-- **The decision of `e`, with the sine and the cosine of `k.b`**, by a decision function `DT`
of trigonometric expressions in `u`, `sin u`, `cos u`. -/
def subT (DT : TE → Option Bool) (k : SubK) (e : TE) : Option Bool :=
  if k.ok && subOK k.b k.X k.sp (shadowT e k.b).nodes k.db (subG k e) then DT (subG k e)
  else none

lemma orElse_some_T {α : Type*} {a : Option α} {f : Unit → Option α} {v : α}
    (h : a.orElse f = some v) : a = some v ∨ f () = some v := by
  cases a with
  | none => exact Or.inr h
  | some u => exact Or.inl h

/-- A decision function of trigonometric expressions in `x`, `sin x`, `cos x` is correct (the
shape of `hDecideG_spec`). -/
def TDOK (DT : TE → Option Bool) : Prop :=
  ∀ (e : TE) (ans : Bool), DT e = some ans →
    ∀ (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
      [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
      (∀ c : Kc, c′ = 0) → (∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) →
      ∀ (x S C : E) (ρ : TE → E), x′ = 1 → S′ = C → C′ = -S → S ^ 2 + C ^ 2 = 1 →
      TE.Realizes x S C ρ e → TE.Gen Kc x S C ρ e →
      (ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e))

lemma TDOK.orElse {D₁ D₂ : TE → Option Bool} (h₁ : TDOK D₁) (h₂ : TDOK D₂) :
    TDOK (fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e) := by
  intro e ans h
  rcases orElse_some_T h with h | h
  · exact h₁ e ans h
  · exact h₂ e ans h

lemma hDecideX_TDOK (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    TDOK (hDecideX search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x S C ρ hx hS hCd hSC hR hG ↦
    hDecideX_spec search cert e ans h hC hc x S C ρ hx hS hCd hSC hR hG

lemma hDecide0_TDOK : TDOK hDecide0 :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x S C ρ hx hS hCd hSC hR hG ↦
    hDecide0_spec e ans h hC hc x S C ρ hx hS hCd hSC hR hG

set_option maxHeartbeats 3200000 in
-- the reading, the rescaled derivation
/-- **`subT` is correct** for a correct `DT`: in every differential field generated over its
constants by `x` (`x′ = 1`), `S`, `C` with `S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1` (the sine and
the cosine of `b = k.b`) and the values of the nodes of `e` and of `b`. -/
theorem subT_spec (DT : TE → Option Bool) (hDT : TDOK DT) (k : SubK) (e : TE) (ans : Bool)
    (h : subT DT k e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1)
    (hS : S′ = (TE.val x S C ρ k.b)′ * C) (hCd : C′ = -((TE.val x S C ρ k.b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ (shadowT e k.b))
    (hG : TE.Gen Kc x S C ρ (shadowT e k.b)) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  unfold subT at h
  split_ifs at h with hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hkok, hsub⟩ := hok
  simp only [subOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsub
  obtain ⟨⟨⟨⟨⟨⟨hdbN, hinj⟩, hdisj⟩, hgen⟩, hXn⟩, hXc⟩, hspl⟩ := hsub
  set N := (shadowT e k.b).nodes with hNdef
  set g := subG k e with hgdef
  have hbN : ∀ n ∈ k.b.nodes, n ∈ N := fun n hn ↦ by
    simp only [hNdef, shadowT, TE.nodes, List.mem_append, List.nil_append]
    exact Or.inr hn
  have heN : ∀ n ∈ e.nodes, n ∈ N := fun n hn ↦ by
    simp only [hNdef, shadowT, TE.nodes, List.mem_append, List.nil_append]
    exact Or.inl hn
  set u := TE.val x S C ρ k.b with hudef
  -- the values of the nodes in `u`
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : TE → E, ρ' = subRho k.b k.X k.sp (k.spv x ρ) N ρ := ⟨_, rfl⟩
  have hρ : ∀ n ∈ N, n ≠ k.b → ρ' (rdS k.b k.X n) = ρ n := by
    rw [hρ']
    exact subRho_rd k.b k.X k.sp (k.spv x ρ) N ρ hinj hdisj
  have hsp : ∀ n' ∈ k.sp, ρ' n' = k.spv x ρ := fun n' hn ↦ by
    simp only [hρ', subRho, hn, ↓reduceIte]
  obtain ⟨hb0, hdbv, hXv, hspok, hspnz⟩ := SubK.facts k hkok x S C ρ _ hx hR hbN ρ' hsp hρ
  change TE.val x S C ρ k.db = u′ at hdbv
  -- the derivation `c d/dx`, `c = 1/b′`
  obtain ⟨c, hc⟩ : ∃ c : E, c = (u′)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact inv_ne_zero hb0
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hu1 : (rescale dE c).deriv u = 1 := by rw [hd, hc]; exact inv_mul_cancel₀ hb0
  have hS' : (rescale dE c).deriv S = C := by
    rw [hd, hS, hc, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  have hC' : (rescale dE c).deriv C = -S := by
    rw [hd, hCd, hc, mul_neg, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  -- the values of the readings
  have hval : ∀ m : TE, (∀ n ∈ m.nodes, n ∈ N) →
      TE.val u S C ρ' (rdS k.b k.X m) = TE.val x S C ρ m :=
    TE.rdS_val k.b k.X x u S C ρ ρ' N rfl hXv hρ
  have hsubN : ∀ n ∈ N, ∀ s ∈ n.nodes, s ∈ N := fun n hn s hs ↦ TE.nodes_sub _ n hn s hs
  have hneX : ∀ n ∈ N, n ≠ TE.x := fun n hn ↦ ne_x_of_mem_nodes _ n hn
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  set m1 := smpT (.mul e (.inv k.db)) with hm1
  set m2 := subM₂ k e with hm2
  have hm1N : ∀ n ∈ m1.nodes, n ∈ N := fun n hn ↦ by
    have := smpT_nodes _ n hn
    simp only [TE.nodes, List.mem_append] at this
    rcases this with h1 | h1
    · exact heN n h1
    · exact hdbN n h1
  have hm2n : ∀ n' ∈ m2.nodes, n' ∈ k.sp ∨ ∃ n ∈ N, n ≠ k.b ∧ rdS k.b k.X n = n' := by
    intro n' hn
    rcases rdS_nodes k.b k.X _ n' (smpT_nodes _ n' (by rw [hm2, subM₂] at hn; exact hn)) with
      h2 | ⟨n, hn2, hb, hrd⟩
    · exact hXn n' h2
    · exact Or.inr ⟨n, hm1N n hn2, hb, hrd⟩
  have hu0 : u ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hu1
    exact zero_ne_one hu1
  have hnz : ∀ p ∈ (pf m2).2, nzU k.sp p.1 = true → TE.val u S C ρ' p.1 ≠ 0 := by
    intro p hp hz
    rcases nzU_cases hz with h1 | h1 | ⟨a₀, h1⟩ | ⟨c0, h1, hc1⟩
    · rw [h1]; exact hu0
    · exact hspnz _ h1
    · have hmem : TE.exp a₀ ∈ m2.nodes :=
        pf_nodes m2 p hp _ (by rw [h1]; simp [TE.nodes])
      rcases hm2n _ hmem with hs | ⟨n, hnN, hnb, hrd⟩
      · rw [h1]; exact hspnz _ hs
      · obtain ⟨a₁, rfl, -⟩ := rdS_exp_inv hnb (hneX _ hnN) hrd
        rw [h1]
        show ρ' (.exp a₀) ≠ 0
        rw [← hrd, hρ _ hnN hnb]
        exact (hRe a₁ hnN).2
    · have hmem : TE.log (.cst c0) ∈ m2.nodes :=
        pf_nodes m2 p hp _ (by rw [h1]; simp [TE.nodes])
      rcases hm2n _ hmem with hs | ⟨n, hnN, hnb, hrd⟩
      · have := hspl _ hs
        simp [notLogCst] at this
      · obtain ⟨a₁, rfl, ha₁⟩ := rdS_log_inv hnb (hneX _ hnN) hrd
        obtain rfl := rdS_cst_inv hXc ha₁
        rw [h1]
        show ρ' (.log (.cst c0)) ≠ 0
        rw [← hrd, hρ _ hnN hnb]
        have := hRt c0 hnN hc1 Polynomial.X Polynomial.X_ne_zero
        simpa using this
  set L := mergeAll (nzU k.sp) (pf m2).2 with hL
  set κ := pval u S C ρ' (L.filter fun a ↦ isLC a.1) with hκ
  have hLC : ∀ p ∈ L.filter (fun a ↦ isLC a.1),
      (TE.val u S C ρ' p.1)′ = 0 ∧ TE.val u S C ρ' p.1 ≠ 0 := by
    intro p hp
    rw [List.mem_filter] at hp
    obtain ⟨hpL, hpc⟩ := hp
    obtain ⟨c0, h1, hc1⟩ := isLC_eq hpc
    obtain ⟨q, hq, hpq⟩ := mergeAll_fst _ _ p hpL
    have hmem : TE.log (.cst c0) ∈ m2.nodes :=
      pf_nodes m2 q hq _ (by rw [← hpq, h1]; simp [TE.nodes])
    rcases hm2n _ hmem with hs | ⟨n, hnN, hnb, hrd⟩
    · have := hspl _ hs
      simp [notLogCst] at this
    · obtain ⟨a₁, rfl, ha₁⟩ := rdS_log_inv hnb (hneX _ hnN) hrd
      obtain rfl := rdS_cst_inv hXc ha₁
      rw [h1]
      show (ρ' (.log (.cst c0)))′ = 0 ∧ ρ' (.log (.cst c0)) ≠ 0
      rw [← hrd, hρ _ hnN hnb]
      refine ⟨?_, ?_⟩
      · rw [(hRl (.cst c0) hnN).1]
        simp [TE.val, Differential.deriv_ratCast_L]
      · have := hRt c0 hnN hc1 Polynomial.X Polynomial.X_ne_zero
        simpa using this
  have hκ0 : κ ≠ 0 := pval_ne u S C ρ' _ fun p hp ↦ (hLC p hp).2
  have hκ' : κ′ = 0 := pval_deriv u S C ρ' _ fun p hp ↦ (hLC p hp).1
  have hvalg : TE.val u S C ρ' g * κ = c * TE.val x S C ρ e := by
    have h1 : TE.val u S C ρ' g * κ = TE.val u S C ρ' m2 := by
      have h2 : TE.val u S C ρ' g = TE.val u S C ρ' (subM k e) := by
        rw [hgdef, subG, addZT]
        split_ifs
        · rfl
        · simp only [TE.val, Rat.cast_zero, zero_mul, add_zero]
      rw [h2, subM, smpT_val, ← hm2]
      have h3 := ofPF_filter_val u S C ρ' (fun a ↦ isLC a.1) (pf m2).1 L
      rw [h3, hL, pval_mergeAll u S C ρ' _ _ hnz, ← pf_val]
    rw [h1, hm2, subM₂, smpT_val, hval _ hm1N, hm1, smpT_val]
    simp only [TE.val]
    rw [hdbv, hc, mul_comm]
  have hgnodes : ∀ n' ∈ g.nodes, n' ∈ k.sp ∨ ∃ n ∈ N, n ≠ k.b ∧ rdS k.b k.X n = n' := by
    intro n' hn
    rcases addZT_nodes hn with h1 | h1
    · rw [subM] at h1
      rcases sMul_nodes _ _ n' (smpT_nodes _ n' h1) with h2 | h2
      · simp [TE.nodes] at h2
      · obtain ⟨p, hp, h3⟩ := foldPF_nodes _ n' h2
        obtain ⟨q, hq, hpq⟩ := mergeAll_fst _ _ p (List.mem_filter.mp hp).1
        rw [hpq] at h3
        exact hm2n n' (pf_nodes m2 q hq n' h3)
    · exact hXn n' h1
  obtain ⟨hsr, hse, hsl, hsa⟩ := hspok
  -- the realization for `D = c d/dx`
  have hR' : @TE.Realizes E _ _ (rescale dE c) u S C ρ' g := by
    refine ⟨fun j a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · rcases hgnodes _ hn with hs | ⟨n, hnN, hnb, hrd⟩
      · exact hsr j a hs
      · obtain ⟨a₀, rfl, ha₀⟩ := rdS_root_inv hnb (hneX _ hnN) hrd
        rw [← hrd, hρ _ hnN hnb, ← ha₀, hval a₀ (fun s hs ↦ hsubN _ hnN s
          (List.mem_append_left _ hs))]
        exact hRr j a₀ hnN
    · rcases hgnodes _ hn with hs | ⟨n, hnN, hnb, hrd⟩
      · rw [hd, hd, hc]
        exact hse a hs
      · obtain ⟨a₀, rfl, ha₀⟩ := rdS_exp_inv hnb (hneX _ hnN) hrd
        rw [← hrd, hρ _ hnN hnb, ← ha₀, hval a₀ (fun s hs ↦ hsubN _ hnN s
          (List.mem_append_left _ hs)), hd, hd]
        obtain ⟨h1, h2⟩ := hRe a₀ hnN
        exact ⟨by rw [h1]; ring, h2⟩
    · rcases hgnodes _ hn with hs | ⟨n, hnN, hnb, hrd⟩
      · rw [hd, hd, hc]
        exact hsl a hs
      · obtain ⟨a₀, rfl, ha₀⟩ := rdS_log_inv hnb (hneX _ hnN) hrd
        rw [← hrd, hρ _ hnN hnb, ← ha₀, hval a₀ (fun s hs ↦ hsubN _ hnN s
          (List.mem_append_left _ hs)), hd, hd]
        obtain ⟨h1, h2⟩ := hRl a₀ hnN
        exact ⟨by rw [h1]; ring, h2⟩
    · rcases hgnodes _ hn with hs | ⟨n, hnN, hnb, hrd⟩
      · exact (hsa a hs).elim
      · obtain ⟨a₀, rfl, ha₀⟩ := rdS_atan_inv hnb (hneX _ hnN) hrd
        rw [← hrd, hρ _ hnN hnb, ← ha₀, hval a₀ (fun s hs ↦ hsubN _ hnN s
          (List.mem_append_left _ hs)), hd, hd]
        obtain ⟨h1, h2⟩ := hRa a₀ hnN
        exact ⟨by rw [h1]; ring, h2⟩
    · rcases hgnodes _ hn with hs | ⟨n, hnN, hnb, hrd⟩
      · have := hspl _ hs
        simp [notLogCst] at this
      · obtain ⟨a₀, rfl, ha₀⟩ := rdS_log_inv hnb (hneX _ hnN) hrd
        obtain rfl := rdS_cst_inv hXc ha₀
        rw [← hrd, hρ _ hnN hnb]
        exact hRt q hnN hq P hP
  -- generation: `x` is the value of `X`, the nodes are values of their readings or `b = u`
  have hG' : TE.Gen Kc u S C ρ' g := by
    intro z
    obtain ⟨M, hM⟩ : ∃ M : IntermediateField Kc E,
        M = adjoin Kc (insert u (insert S (insert C (ρ' '' {t | t ∈ g.nodes})))) := ⟨_, rfl⟩
    have huM : u ∈ M := by rw [hM]; exact subset_adjoin Kc _ (Or.inl rfl)
    have hSM : S ∈ M := by rw [hM]; exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
    have hCM : C ∈ M := by rw [hM]; exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
    have hnM : ∀ n' ∈ g.nodes, ρ' n' ∈ M := fun n' hn ↦ by
      rw [hM]; exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr ⟨n', hn, rfl⟩)))
    rw [← hM]
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro v (hv | hv | hv | ⟨n, hn, rfl⟩)
    · rw [hv, ← hXv]
      exact val_mem_of_nodesT M u S C ρ' huM hSM hCM k.X fun n hn ↦ hnM n (mem_addZT_X hn)
    · rw [hv]; exact hSM
    · rw [hv]; exact hCM
    · by_cases hb : n = k.b
      · rw [← val_of_mem_nodes x S C ρ (shadowT e k.b) n hn, hb]
        exact huM
      · rcases hgen n hn with hb' | hg
        · exact absurd hb' hb
        · rw [← hρ n hn hb]
          exact hnM _ hg
  have key := @hDT g ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC hconst' u S C ρ' hu1 hS' hC'
    hSC hR' hG'
  have hκi : (rescale dE c).deriv κ = 0 := by rw [hd, hκ', mul_zero]
  have hκinv : (rescale dE c).deriv κ⁻¹ = 0 := by
    rw [hd, Derivation.leibniz_inv, hκ', smul_zero, mul_zero]
  have hiff : @HasElementaryIntegral E _ (rescale dE c) (TE.val u S C ρ' g) ↔
      @HasElementaryIntegral E _ (rescale dE c) (c * TE.val x S C ρ e) := by
    constructor
    · intro hg
      have := @HasElementaryIntegral.const_mul E _ (rescale dE c) _ hg κ hκi
      rwa [mul_comm κ, hvalg] at this
    · intro he
      have := @HasElementaryIntegral.const_mul E _ (rescale dE c) _ he κ⁻¹ hκinv
      rwa [← hvalg, mul_comm (TE.val u S C ρ' g) κ, ← mul_assoc, inv_mul_cancel₀ hκ0,
        one_mul] at this
  exact key.trans (hiff.trans (hasElementaryIntegral_rescale_iff dE c _ hc0))

/-! ### The decision in `u`: a term `0 · r` removed, the nodes of `r` put back one by one

In the reading of `g + 0 · X` in `t = tan(u/2)` the nodes of `X` (`exp(2 atan t)`,
`log(2 atan t)`, …) need not occur in the rest. They are removed, and `subG_spec` puts them
back one at a time, in the order of `r.nodes` (the arguments first): each is an exponential, a
logarithm, an arctangent or a root of an element of the field of what precedes (`zsum_spec`,
`stripG_spec`). -/

/-- `0 · n₁ + … + 0 · nₖ`. -/
def zsum : List UE → UE
  | [] => .cst 0
  | n :: ns => .add (zsum ns) (.mul (.cst 0) n)

lemma zsum_val {E : Type*} [Field E] (x : E) (ρ : UE → E) : ∀ ns, UE.val x ρ (zsum ns) = 0
  | [] => by simp [zsum, UE.val]
  | n :: ns => by simp [zsum, UE.val, zsum_val x ρ ns]

lemma zsum_nodes : ∀ ns : List UE, ∀ s ∈ (zsum ns).nodes, ∃ n ∈ ns, s ∈ n.nodes
  | [], s, h => by simp [zsum, UE.nodes] at h
  | n :: ns, s, h => by
    simp only [zsum, UE.nodes, List.mem_append, List.nil_append] at h
    rcases h with h | h
    · obtain ⟨m, hm, h⟩ := zsum_nodes ns s h
      exact ⟨m, List.mem_cons_of_mem _ hm, h⟩
    · exact ⟨n, List.mem_cons_self .., h⟩

lemma nodes_zsum : ∀ ns : List UE, ∀ n ∈ ns, ∀ s ∈ n.nodes, s ∈ (zsum ns).nodes
  | [], n, h, _, _ => by simp at h
  | m :: ns, n, h, s, hs => by
    simp only [zsum, UE.nodes, List.mem_append, List.nil_append]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Or.inr hs
    · exact Or.inl (nodes_zsum ns n h s hs)

/-- A node of a list of nodes is one of its own nodes. -/
lemma self_mem_nodesU : ∀ (w s : UE), s ∈ w.nodes → s ∈ s.nodes
  | .x, s, h => by simp [UE.nodes] at h
  | .cst _, s, h => by simp [UE.nodes] at h
  | .add a b, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem_nodesU a s h
    · exact self_mem_nodesU b s h
  | .mul a b, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem_nodesU a s h
    · exact self_mem_nodesU b s h
  | .neg a, s, h => self_mem_nodesU a s h
  | .inv a, s, h => self_mem_nodesU a s h
  | .root k a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem_nodesU a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]
  | .exp a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem_nodesU a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]
  | .log a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem_nodesU a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]
  | .atan a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact self_mem_nodesU a s h
    · rw [List.mem_singleton.mp h]; simp [UE.nodes]

lemma gen_sub {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'] {x : F'}
    {ρ : UE → F'} {e₁ e₂ : UE} (hG : UE.Gen K' x ρ e₁) (h : ∀ s ∈ e₁.nodes, s ∈ e₂.nodes) :
    UE.Gen K' x ρ e₂ := fun z ↦
  gen_mono hG _ h (insert x (ρ '' {t | t ∈ e₂.nodes})) (Set.mem_insert _ _)
    (fun s hs ↦ Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩) z

/-- The argument of a node. -/
def nArg? : UE → Option UE
  | .root _ a => some a
  | .exp a => some a
  | .log a => some a
  | .atan a => some a
  | _ => none

/-- The checks: each node is over the field of the nodes before it; the roots have a positive
order. -/
def zOK (base : UE) : List UE → Bool
  | [] => true
  | n :: ns =>
    (match nArg? n with
      | some a => a.nodes.all fun s ↦ decide (s ∈ (UE.add base (zsum ns)).nodes)
      | none => false) &&
    rootsPos (.add base (zsum ns)) && rootsPos (.add base (zsum (n :: ns))) && zOK base ns

/-- A decision function of unified expressions is correct (the shape of `uDecideS_spec`). -/
def UOK (D : UE → Option Bool) : Prop :=
  ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
    (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀))

set_option maxHeartbeats 1600000 in
-- one node at a time
/-- **The nodes put back**: a decision for `base` in its field is a decision in every field
generated by the nodes of `base + 0 · n₁ + … + 0 · nₖ`. -/
theorem zsum_spec (base : UE) (ans : Bool)
    (hD : ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ base → UE.Gen K' x ρ base →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ base))) :
    ∀ R : List UE, zOK base R = true →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ (.add base (zsum R)) →
      UE.Gen K' x ρ (.add base (zsum R)) →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ base)) := by
  intro R
  induction R with
  | nil =>
    intro _ K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
    have hn : ∀ s ∈ base.nodes, s ∈ (UE.add base (zsum [])).nodes :=
      fun s hs ↦ List.mem_append_left _ hs
    have hn' : ∀ s ∈ (UE.add base (zsum [])).nodes, s ∈ base.nodes := fun s hs ↦ by
      simpa [zsum, UE.nodes] using hs
    exact hD K' F' hC hconst x ρ hx (realizes_mono hn hR) (gen_sub hG hn')
  | cons n ns ih =>
    intro hz K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
    simp only [zOK, Bool.and_eq_true] at hz
    obtain ⟨⟨⟨harg, hk0⟩, hk1⟩, hz⟩ := hz
    have hv0 : ∀ (F'' : Type) [Field F''] (x' : F'') (ρ' : UE → F''),
        UE.val x' ρ' (.add base (zsum ns)) = UE.val x' ρ' base := by
      intro F'' _ x' ρ'
      simp [UE.val, zsum_val]
    have hDe : ∀ (K'' F'' : Type) [Field K''] [Field F''] [Algebra K'' F''] [Differential K'']
        [Differential F''] [DifferentialAlgebra K'' F''] [CharZero K''] [CharZero F''],
        (∀ c : K'', c′ = 0) → (∀ z : F'', z′ = 0 → z ∈ Set.range (algebraMap K'' F'')) →
        ∀ (x' : F'') (ρ' : UE → F''), x'′ = 1 → UE.Realizes x' ρ' (.add base (zsum ns)) →
        UE.Gen K'' x' ρ' (.add base (zsum ns)) →
        (ans = true ↔ HasElementaryIntegral (UE.val x' ρ' (.add base (zsum ns)))) := by
      intro K'' F'' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG'
      rw [hv0]
      exact ih hz K'' F'' hC' hc' x' ρ' hx' hR' hG'
    have hsub : ∀ s ∈ (UE.add base (zsum ns)).nodes,
        s ∈ (UE.add base (zsum (n :: ns))).nodes := fun s hs ↦ by
      simp only [zsum, UE.nodes, List.mem_append, List.nil_append] at hs ⊢
      tauto
    have hR₀ := realizes_mono hsub hR
    have hnmem : n ∈ (UE.add base (zsum (n :: ns))).nodes := by
      simp only [zsum, UE.nodes, List.mem_append, List.nil_append]
      exact Or.inr (Or.inr (self_mem_nodesU (zsum (n :: ns)) n (by
        cases n <;> simp_all [nArg?, zsum, UE.nodes])))
    obtain ⟨a, ha, hθ⟩ : ∃ a : UE, nArg? n = some a ∧
        ((ρ n)′ = (UE.val x ρ a)′ * ρ n ∧ ρ n ≠ 0 ∨
        (ρ n)′ = (UE.val x ρ a)′ / UE.val x ρ a ∧ UE.val x ρ a ≠ 0 ∨
        ((ρ n)′ = (UE.val x ρ a)′ / (1 + UE.val x ρ a ^ 2) ∧ 1 + UE.val x ρ a ^ 2 ≠ 0) ∨
        (ρ n)′ = (UE.val x ρ a)′ * (1 + ρ n ^ 2) ∨
        (∃ k : ℕ, 0 < k ∧ ρ n ^ k = UE.val x ρ a)) := by
      cases n with
      | root k a =>
        refine ⟨a, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Nat.pos_of_ne_zero
          (rootsPos_spec hk1 k a hnmem), hR.1 k a hnmem⟩)))⟩
      | exp a => exact ⟨a, rfl, Or.inl (hR.2.1 a hnmem)⟩
      | log a => exact ⟨a, rfl, Or.inr (Or.inl (hR.2.2.1 a hnmem))⟩
      | atan a => exact ⟨a, rfl, Or.inr (Or.inr (Or.inl (hR.2.2.2.1 a hnmem)))⟩
      | _ => simp [nArg?] at harg
    rw [ha] at harg
    simp only [List.all_eq_true, decide_eq_true_eq] at harg
    have hnn : ∀ s ∈ n.nodes, s ∈ a.nodes ∨ s = n := by
      intro s hs
      cases n <;> simp only [nArg?, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;>
        simp only [UE.nodes, List.mem_append, List.mem_singleton] at hs <;> exact hs
    have hav : UE.val x ρ a ∈ adjoin K' (insert x (ρ '' {s | s ∈ (UE.add base (zsum ns)).nodes})) :=
      UE.val_mem_of_nodes x ρ _ (subset_adjoin _ _ (Set.mem_insert _ _)) a
        (fun s hs ↦ subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨s, harg s hs, rfl⟩))
    have hgen : ∀ z : F', z ∈ adjoin K'
        (insert (ρ n) (insert x (ρ '' {s | s ∈ (UE.add base (zsum ns)).nodes}))) := by
      intro z
      refine gen_mono hG _ (fun s hs ↦ hs) _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (fun s hs ↦ ?_) z
      have hs' : s ∈ (UE.add base (zsum ns)).nodes ∨ s ∈ n.nodes := by
        simp only [zsum, UE.nodes, List.mem_append, List.nil_append] at hs ⊢
        tauto
      rcases hs' with hs' | hs'
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨s, hs', rfl⟩)
      · rcases hnn s hs' with hs'' | rfl
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨s, harg s hs'', rfl⟩)
        · exact Set.mem_insert _ _
    have key := subG_spec (.add base (zsum ns)) ans hDe hk0 hC hconst x ρ hx hR₀ (ρ n)
      (UE.val x ρ a) hav hθ hgen
    rw [hv0] at key
    exact key

/-- **A term `0 · r` removed**: `d (a + 0 · r)` decided as `d a`, the nodes of `r` put back. -/
def stripG (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e with
  | .mul d (.add a (.mul (.cst q) r)) =>
    if q = 0 ∧ zOK (.mul d a) r.nodes.reverse = true then D (.mul d a) else none
  | _ => none

/-- **`stripG` is correct** for a correct `D`. -/
theorem stripG_spec (D : UE → Option Bool) (hD : UOK D) : UOK (stripG D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold stripG at h
  split at h
  next d a q r =>
    split_ifs at h with hc
    obtain ⟨rfl, hz⟩ := hc
    have hn : ∀ s ∈ (UE.add (.mul d a) (zsum r.nodes.reverse)).nodes,
        s ∈ (UE.mul d (.add a (.mul (.cst 0) r))).nodes := by
      intro s hs
      simp only [UE.nodes, List.mem_append, List.nil_append] at hs ⊢
      rcases hs with (hs | hs) | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inl hs)
      · obtain ⟨m, hm, hs⟩ := zsum_nodes _ s hs
        exact Or.inr (Or.inr (nodes_sub r m (List.mem_reverse.mp hm) s hs))
    have hn' : ∀ s ∈ (UE.mul d (.add a (.mul (.cst 0) r))).nodes,
        s ∈ (UE.add (.mul d a) (zsum r.nodes.reverse)).nodes := by
      intro s hs
      simp only [UE.nodes, List.mem_append, List.nil_append] at hs
      simp only [UE.nodes, List.mem_append]
      rcases hs with hs | hs | hs
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr (nodes_zsum _ s (List.mem_reverse.mpr hs) s (self_mem_nodesU r s hs))
    have key := zsum_spec (.mul d a) ans (hD _ ans h) r.nodes.reverse hz K' F' hC hconst x ρ hx
      (realizes_mono hn hR) (gen_sub hG hn')
    have hv : UE.val x ρ (.mul d (.add a (.mul (.cst 0) r))) = UE.val x ρ (.mul d a) := by
      simp [UE.val]
    rw [hv]
    exact key
  next => cases h

lemma UOK.orElse {D₁ D₂ : UE → Option Bool} (h₁ : UOK D₁) (h₂ : UOK D₂) :
    UOK (fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e) := by
  intro e ans h
  rcases orElse_some_T h with h | h
  · exact h₁ e ans h
  · exact h₂ e ans h

/-- **The decision functions of unified expressions, in turn**: `uDecideX` (certificate search,
normalization of a radical), `uDecide0`, `hexpDecide`, `epDecide`, `ldDecide`, `exDecide`. -/
def chainU (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (((((uDecideX search cert e).orElse fun _ ↦ uDecide0 e).orElse fun _ ↦ hexpDecide e).orElse
    fun _ ↦ epDecide e).orElse fun _ ↦ ldDecide e).orElse fun _ ↦ exDecide e

lemma chainU_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (chainU search cert) := by
  have h1 : UOK (uDecideX search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideX_spec search cert e ans h hC hc x ρ hx hR hG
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
  exact ((((h1.orElse h2).orElse h3).orElse h4).orElse h5).orElse h6

/-- The decision in `u`: `u = tan(w/2)`, then `stripG` and the chain. -/
def subDT (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : TE → Option Bool :=
  hDecideG (fun e ↦ (stripG (chainU search cert) e).orElse fun _ ↦ chainU search cert e)

lemma subDT_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : TDOK (subDT search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x S C ρ hx hS hCd hSC hR hG ↦
    hDecideG_spec _ ((stripG_spec _ (chainU_ok search cert)).orElse (chainU_ok search cert))
      e ans h hC hc x S C ρ hx hS hCd hSC hR hG

/-- **`subT` with `subDT`**: `u = tan(w/2)`, then `uDecideX`, `uDecide0`, `hexpDecide`,
`epDecide`, `ldDecide`, `exDecide`, a term `0 · X` removed first when present. -/
def subTX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (k : SubK) (e : TE) :
    Option Bool :=
  subT (subDT search cert) k e

/-- **`subTX` is correct.** -/
theorem subTX_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (k : SubK) (e : TE)
    (ans : Bool) (h : subTX search cert k e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1)
    (hS : S′ = (TE.val x S C ρ k.b)′ * C) (hCd : C′ = -((TE.val x S C ρ k.b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ (shadowT e k.b))
    (hG : TE.Gen Kc x S C ρ (shadowT e k.b)) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  subT_spec _ (subDT_ok search cert) k e ans h hC hconst x S C ρ hx hS hCd hSC hR hG

end Uni
