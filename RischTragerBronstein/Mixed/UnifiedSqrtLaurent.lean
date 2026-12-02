import RischTragerBronstein.Mixed.UnifiedSqrtPoleFast
import RischTragerBronstein.Mixed.UnifiedRepl
import RischTragerBronstein.Mixed.UnifiedTrig
import RischTragerBronstein.Mixed.CompleteDep

/-!
# A square root whose radicand is a Laurent polynomial in an exponential

`√a` with `a = ∑ᵢ cᵢ Tᵏⁱ`, `T = exp b`, `kᵢ ∈ ℤ` (`√(e²ˣ + e⁻²ˣ + x)`, or `√(e⁴ˣ − e²ˣ + x²)` read
in `e⁻ˣ`). The radicand is read structurally as a list of terms (`lauT`, `lauT_val`: sums,
products, negations, inverses of monomials); with `m = min kᵢ` even, `a = Tᵐ a′` for the
polynomial `a′ = ∑ᵢ cᵢ T^(kᵢ − m)` (`lauSum`, `lauSum_val`), and `w = √a · T^(−m/2)` is a square
root of `a′` that generates the same field. The expression with `√a ↦ √a′ · T^(m/2)` (`rsub`)
has the same value in the realization that sends the new node to `w`
(**`lau_core`**), so a decision for it is a decision for the expression (**`lauRun_spec`**, for
every decision function with a correctness theorem in the shape of `uDecideS_spec`).

`uDecideLauF`: the route `uDecideSPA` after this normalization (**`uDecideLauF_spec`**). Nothing
is searched: the reading and its checks are structural, and an expression whose radicand is
unchanged or has `m` odd is refused at once. The new radicand can be given a first term `0 · z`
(`lauPre`), which only fixes the order of its nodes (`UnifiedSqrtLevels.lean`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `a b` without a factor `1`. -/
def lauMul (a b : UE) : UE :=
  if a = .cst 1 then b else if b = .cst 1 then a else .mul a b

/-- `a⁻¹`, `1` for `1`. -/
def lauInv (a : UE) : UE :=
  if a = .cst 1 then .cst 1 else .inv a

/-- `Tʰ` for an integer `h`. -/
def zpowU (T : UE) (h : ℤ) : UE :=
  if 0 ≤ h then UT.upow T h.toNat else .inv (UT.upow T (-h).toNat)

/-- **The Laurent terms** `(cᵢ, kᵢ)` of an expression in the node `T`: `a = ∑ᵢ cᵢ Tᵏⁱ`.
Only a monomial is inverted. -/
def lauT (T : UE) : UE → Option (List (UE × ℤ))
  | .add a b => (lauT T a).bind fun u ↦ (lauT T b).map fun v ↦ u ++ v
  | .neg a => (lauT T a).map fun u ↦ u.map fun ck ↦ (UE.neg ck.1, ck.2)
  | .mul a b => (lauT T a).bind fun u ↦ (lauT T b).map fun v ↦
      u.flatMap fun ck ↦ v.map fun dl ↦ (lauMul ck.1 dl.1, ck.2 + dl.2)
  | .inv a => (lauT T a).bind fun u ↦
      match u with
      | [ck] => some [(lauInv ck.1, -ck.2)]
      | _ => none
  | .x => some [(.x, 0)]
  | .cst q => some [(.cst q, 0)]
  | .root n a => if UE.root n a = T then some [(.cst 1, 1)] else some [(.root n a, 0)]
  | .exp a => if UE.exp a = T then some [(.cst 1, 1)] else some [(.exp a, 0)]
  | .log a => if UE.log a = T then some [(.cst 1, 1)] else some [(.log a, 0)]
  | .atan a => if UE.atan a = T then some [(.cst 1, 1)] else some [(.atan a, 0)]

/-- The least exponent. -/
def lauMin : List (UE × ℤ) → ℤ
  | [] => 0
  | [ck] => ck.2
  | ck :: l => min ck.2 (lauMin l)

/-- `∑ᵢ cᵢ T^(kᵢ − m)`. -/
def lauSum (T : UE) (m : ℤ) : List (UE × ℤ) → UE
  | [] => .cst 0
  | [ck] => lauMul ck.1 (UT.upow T (ck.2 - m).toNat)
  | ck :: l => .add (lauMul ck.1 (UT.upow T (ck.2 - m).toNat)) (lauSum T m l)

/-- `0 · z + s`, or `s` for `z = 0`: the nodes of `z` come first. -/
def lauPre (z s : UE) : UE :=
  if z = .cst 0 then s else .add (.mul (.cst 0) z) s

/-- `y ↦ t` outside the other nodes. -/
def rsub (y t : UE) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (rsub y t a) (rsub y t b)
  | .mul a b => .mul (rsub y t a) (rsub y t b)
  | .neg a => .neg (rsub y t a)
  | .inv a => .inv (rsub y t a)
  | .root k a => if UE.root k a = y then t else .root k a
  | .exp a => if UE.exp a = y then t else .exp a
  | .log a => if UE.log a = y then t else .log a
  | .atan a => if UE.atan a = y then t else .atan a

/-- The data of the normalization of `√a` in `T = exp b`: the new radicand `a′`, the
replacement of `√a` and the new expression; `none` unless the least exponent is even and
the checks on the nodes pass. The radicand `a′` is written `0 · z + ∑ᵢ cᵢ T^(kᵢ − m)` for an
expression `z` (`0`: no such term), whose nodes are then the first nodes of the radicand. -/
def lauData (b z a e : UE) : Option (UE × UE) :=
  (lauT (.exp b) a).bind fun ts ↦
    let m := lauMin ts
    let h := m / 2
    let a' := lauPre z (lauSum (.exp b) m ts)
    let t := UE.mul (.root 2 a') (zpowU (.exp b) h)
    let e' := rsub (.root 2 a) t e
    if decide (a' ≠ a) && decide (m = 2 * h) && ts.all (fun ck ↦ decide (m ≤ ck.2)) &&
        decide (UE.exp b ∈ e.nodes) && decide (UE.root 2 a ∈ e.nodes) &&
        !decide (UE.root 2 a' ∈ e.nodes) &&
        a'.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        e'.nodes.all (fun s ↦ decide (s = .root 2 a' ∨ s ∈ e.nodes)) &&
        e.nodes.all (fun s ↦ decide (s = .root 2 a ∨ s ∈ e'.nodes)) &&
        decide (UE.root 2 a' ∈ e'.nodes) && decide (UE.exp b ∈ e'.nodes) then some (a', e')
    else none

section Val

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma lauMul_val (a b : UE) : UE.val x ρ (lauMul a b) = UE.val x ρ a * UE.val x ρ b := by
  unfold lauMul
  split_ifs with h1 h2
  · rw [h1]; simp [UE.val]
  · rw [h2]; simp [UE.val]
  · rfl

lemma lauInv_val (a : UE) : UE.val x ρ (lauInv a) = (UE.val x ρ a)⁻¹ := by
  unfold lauInv
  split_ifs with h1
  · rw [h1]; simp [UE.val]
  · rfl

lemma lauPre_val (z s : UE) : UE.val x ρ (lauPre z s) = UE.val x ρ s := by
  unfold lauPre
  split_ifs with h1
  · rfl
  · simp [UE.val]

lemma zpowU_val (T : UE) (h : ℤ) : UE.val x ρ (zpowU T h) = UE.val x ρ T ^ h := by
  unfold zpowU
  split_ifs with h0
  · rw [UT.upow_val]
    conv_rhs => rw [← Int.toNat_of_nonneg h0]
    rw [zpow_natCast]
  · have h1 : 0 ≤ -h := by omega
    show (UE.val x ρ (UT.upow T (-h).toNat))⁻¹ = _
    rw [UT.upow_val]
    conv_rhs => rw [← neg_neg h, ← Int.toNat_of_nonneg h1]
    rw [zpow_neg, zpow_natCast]

/-- The sum of the terms. -/
noncomputable def lauV (τ : E) (ts : List (UE × ℤ)) : E :=
  (ts.map fun ck ↦ UE.val x ρ ck.1 * τ ^ ck.2).sum

lemma lauV_append (τ : E) (u v : List (UE × ℤ)) :
    lauV x ρ τ (u ++ v) = lauV x ρ τ u + lauV x ρ τ v := by
  simp [lauV]

lemma lauV_neg (τ : E) : ∀ u : List (UE × ℤ),
    lauV x ρ τ (u.map fun ck ↦ (UE.neg ck.1, ck.2)) = -lauV x ρ τ u
  | [] => by simp [lauV]
  | ck :: u => by
    have ih := lauV_neg τ u
    simp only [lauV, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [UE.val]
    ring

lemma lauV_mul1 (τ : E) (hτ : τ ≠ 0) (ck : UE × ℤ) : ∀ v : List (UE × ℤ),
    lauV x ρ τ (v.map fun dl ↦ (lauMul ck.1 dl.1, ck.2 + dl.2)) =
      UE.val x ρ ck.1 * τ ^ ck.2 * lauV x ρ τ v
  | [] => by simp [lauV]
  | dl :: v => by
    have ih := lauV_mul1 τ hτ ck v
    simp only [lauV, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, lauMul_val, zpow_add₀ hτ]
    ring

lemma lauV_mul (τ : E) (hτ : τ ≠ 0) (v : List (UE × ℤ)) : ∀ u : List (UE × ℤ),
    lauV x ρ τ (u.flatMap fun ck ↦ v.map fun dl ↦ (lauMul ck.1 dl.1, ck.2 + dl.2)) =
      lauV x ρ τ u * lauV x ρ τ v
  | [] => by simp [lauV]
  | ck :: u => by
    rw [List.flatMap_cons, lauV_append, lauV_mul1 x ρ τ hτ ck v, lauV_mul τ hτ v u]
    simp only [lauV, List.map_cons, List.sum_cons]
    ring

/-- **The reading is the expression**: `a = ∑ᵢ cᵢ τᵏⁱ`, `τ ≠ 0` the value of `T`. -/
lemma lauT_val (T : UE) (hτ : UE.val x ρ T ≠ 0) : ∀ (a : UE) (ts : List (UE × ℤ)),
    lauT T a = some ts → UE.val x ρ a = lauV x ρ (UE.val x ρ T) ts
  | .add a b, ts, h => by
    simp only [lauT] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [lauV_append, ← lauT_val T hτ a u hu, ← lauT_val T hτ b v hv]
    rfl
  | .neg a, ts, h => by
    simp only [lauT] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [lauV_neg, ← lauT_val T hτ a u hu]
    rfl
  | .mul a b, ts, h => by
    simp only [lauT] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [lauV_mul x ρ _ hτ, ← lauT_val T hτ a u hu, ← lauT_val T hτ b v hv]
    rfl
  | .inv a, ts, h => by
    simp only [lauT] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    have ha := lauT_val T hτ a u hu
    match u, h with
    | [ck], h =>
      obtain rfl := Option.some.inj h
      show (UE.val x ρ a)⁻¹ = _
      rw [ha]
      simp only [lauV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        zpow_neg, mul_inv]
      rw [lauInv_val]
  | .x, ts, h => by
    obtain rfl := Option.some.inj h
    simp [lauV]
  | .cst q, ts, h => by
    obtain rfl := Option.some.inj h
    simp [lauV]
  | .root n a, ts, h => by
    simp only [lauT] at h
    split_ifs at h with hT
    · obtain rfl := Option.some.inj h
      rw [hT]
      simp [lauV, UE.val]
    · obtain rfl := Option.some.inj h
      simp [lauV]
  | .exp a, ts, h => by
    simp only [lauT] at h
    split_ifs at h with hT
    · obtain rfl := Option.some.inj h
      rw [hT]
      simp [lauV, UE.val]
    · obtain rfl := Option.some.inj h
      simp [lauV]
  | .log a, ts, h => by
    simp only [lauT] at h
    split_ifs at h with hT
    · obtain rfl := Option.some.inj h
      rw [hT]
      simp [lauV, UE.val]
    · obtain rfl := Option.some.inj h
      simp [lauV]
  | .atan a, ts, h => by
    simp only [lauT] at h
    split_ifs at h with hT
    · obtain rfl := Option.some.inj h
      rw [hT]
      simp [lauV, UE.val]
    · obtain rfl := Option.some.inj h
      simp [lauV]

lemma lauTerm_val (T : UE) (hτ : UE.val x ρ T ≠ 0) (m : ℤ) (ck : UE × ℤ) (hk : m ≤ ck.2) :
    UE.val x ρ T ^ m * UE.val x ρ (lauMul ck.1 (UT.upow T (ck.2 - m).toNat)) =
      UE.val x ρ ck.1 * UE.val x ρ T ^ ck.2 := by
  rw [lauMul_val, UT.upow_val, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ hτ]
  field_simp

/-- **`Tᵐ a′ = a`** on the terms. -/
lemma lauSum_val (T : UE) (hτ : UE.val x ρ T ≠ 0) (m : ℤ) : ∀ ts : List (UE × ℤ),
    (∀ ck ∈ ts, m ≤ ck.2) →
    UE.val x ρ T ^ m * UE.val x ρ (lauSum T m ts) = lauV x ρ (UE.val x ρ T) ts
  | [], _ => by simp [lauSum, lauV, UE.val]
  | [ck], h => by
    rw [lauSum, lauTerm_val x ρ T hτ m ck (h ck (by simp))]
    simp [lauV]
  | ck :: dl :: l, h => by
    have ih := lauSum_val T hτ m (dl :: l) fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    show UE.val x ρ T ^ m * (UE.val x ρ (lauMul ck.1 (UT.upow T (ck.2 - m).toNat)) +
      UE.val x ρ (lauSum T m (dl :: l))) = _
    rw [mul_add, lauTerm_val x ρ T hτ m ck (h ck (by simp)), ih]
    simp only [lauV, List.map_cons, List.sum_cons]

/-- The value after the substitution, when the replacement has the value of the node and the
other nodes keep theirs. -/
lemma rsub_val (ρ' : UE → E) (y t : UE) (ht : UE.val x ρ' t = ρ y) : ∀ m : UE,
    (∀ s ∈ m.nodes, s ≠ y → ρ' s = ρ s) → UE.val x ρ' (rsub y t m) = UE.val x ρ m
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [rsub, UE.val]
    rw [rsub_val ρ' y t ht a fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inl hs),
      rsub_val ρ' y t ht b fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inr hs)]
  | .mul a b, h => by
    simp only [rsub, UE.val]
    rw [rsub_val ρ' y t ht a fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inl hs),
      rsub_val ρ' y t ht b fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inr hs)]
  | .neg a, h => by
    simp only [rsub, UE.val]
    rw [rsub_val ρ' y t ht a fun s hs ↦ h s (by simpa only [nodes] using hs)]
  | .inv a, h => by
    simp only [rsub, UE.val]
    rw [rsub_val ρ' y t ht a fun s hs ↦ h s (by simpa only [nodes] using hs)]
  | .root k a, h => by
    simp only [rsub]
    split_ifs with hy
    · rw [ht, ← hy]; rfl
    · exact h _ (by simp [nodes]) hy
  | .exp a, h => by
    simp only [rsub]
    split_ifs with hy
    · rw [ht, ← hy]; rfl
    · exact h _ (by simp [nodes]) hy
  | .log a, h => by
    simp only [rsub]
    split_ifs with hy
    · rw [ht, ← hy]; rfl
    · exact h _ (by simp [nodes]) hy
  | .atan a, h => by
    simp only [rsub]
    split_ifs with hy
    · rw [ht, ← hy]; rfl
    · exact h _ (by simp [nodes]) hy

end Val

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the new radical
/-- The realization of the new nodes, from the checks of `lauData`. -/
lemma lau_real (b z a e A' : UE) (ts : List (UE × ℤ)) (m hh : ℤ)
    (hts : lauT (.exp b) a = some ts) (hm2 : m = 2 * hh) (hmin : ∀ ck ∈ ts, m ≤ ck.2)
    (hA' : A' = lauPre z (lauSum (.exp b) m ts))
    (hT : UE.exp b ∈ e.nodes) (hy : UE.root 2 a ∈ e.nodes) (hy' : UE.root 2 A' ∉ e.nodes)
    (ha'n : ∀ s ∈ A'.nodes, s ∈ e.nodes)
    (he'n : ∀ s ∈ (rsub (.root 2 a) (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e).nodes,
      s = .root 2 A' ∨ s ∈ e.nodes)
    (hen : ∀ s ∈ e.nodes, s = .root 2 a ∨
      s ∈ (rsub (.root 2 a) (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e).nodes)
    (hy'e' : UE.root 2 A' ∈ (rsub (.root 2 a) (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e).nodes)
    (hTe' : UE.exp b ∈ (rsub (.root 2 a) (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e).nodes)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E,
      Realizes x ρ' (rsub (.root 2 a) (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e) ∧
      Gen Kc x ρ' (rsub (.root 2 a) (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e) ∧
      UE.val x ρ' (rsub (.root 2 a) (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e) =
        UE.val x ρ e := by
  obtain ⟨τ, hτd⟩ : ∃ τ : E, τ = ρ (.exp b) := ⟨_, rfl⟩
  have hτ : τ ≠ 0 := by rw [hτd]; exact (hR.2.1 b hT).2
  have hτv : UE.val x ρ (.exp b) = τ := hτd.symm
  have hτv' : UE.val x ρ (.exp b) ≠ 0 := by rw [hτv]; exact hτ
  have hA : UE.val x ρ a = τ ^ m * UE.val x ρ A' := by
    have h1 := lauT_val x ρ (.exp b) hτv' a ts hts
    have h2 := lauSum_val x ρ (.exp b) hτv' m ts hmin
    rw [hτv] at h1 h2
    rw [h1, hA', lauPre_val, h2]
  obtain ⟨w, hw⟩ : ∃ w : E, w = ρ (.root 2 a) * τ ^ (-hh) := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun s ↦ if s = .root 2 A' then w else ρ s := ⟨_, rfl⟩
  have hag : ∀ s ∈ e.nodes, ρ' s = ρ s := by
    intro s hs
    rw [hρ']
    refine if_neg fun h' ↦ ?_
    rw [h'] at hs
    exact hy' hs
  have hρy' : ρ' (.root 2 A') = w := by rw [hρ']; exact if_pos rfl
  -- values of the arguments of the old nodes
  have hsub : ∀ s ∈ e.nodes, ∀ c : UE, (∀ n ∈ c.nodes, n ∈ s.nodes) →
      UE.val x ρ' c = UE.val x ρ c := fun s hs c hc ↦
    UE.val_congr x ρ' ρ c fun n hn ↦ hag n (nodes_trans (hc n hn) e hs)
  have hvA' : UE.val x ρ' A' = UE.val x ρ A' :=
    UE.val_congr x ρ' ρ A' fun n hn ↦ hag n (ha'n n hn)
  have hw2 : w ^ 2 = UE.val x ρ' A' := by
    have hr : ρ (.root 2 a) ^ 2 = UE.val x ρ a := hR.1 2 a hy
    rw [hvA', hw, mul_pow, hr, hA, hm2]
    have h3 : (τ ^ (-hh)) ^ 2 = (τ ^ (2 * hh))⁻¹ := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_neg]
      congr 1
      push_cast
      ring
    rw [h3]
    have : τ ^ (2 * hh) ≠ 0 := zpow_ne_zero _ hτ
    field_simp
  have ht : UE.val x ρ' (UE.mul (.root 2 A') (zpowU (.exp b) hh)) = ρ (.root 2 a) := by
    show ρ' (.root 2 A') * UE.val x ρ' (zpowU (.exp b) hh) = _
    rw [zpowU_val, hρy']
    show w * ρ' (.exp b) ^ hh = _
    rw [hag _ hT, ← hτd, hw, mul_assoc, ← zpow_add₀ hτ]
    simp
  refine ⟨ρ', ?_, ?_, ?_⟩
  · refine ⟨fun k c hn' ↦ ?_, fun c hn' ↦ ?_, fun c hn' ↦ ?_, fun c hn' ↦ ?_, fun q hn' ↦ ?_⟩
    · rcases he'n _ hn' with h1 | h1
      · injection h1 with h1 h2
        subst h1 h2
        rw [hρy']
        exact hw2
      · rw [hag _ h1, hsub _ h1 c fun n hn ↦ by simp [nodes, hn]]
        exact hR.1 k c h1
    · rcases he'n _ hn' with h1 | h1
      · cases h1
      · rw [hag _ h1, hsub _ h1 c fun n hn ↦ by simp [nodes, hn]]
        exact hR.2.1 c h1
    · rcases he'n _ hn' with h1 | h1
      · cases h1
      · rw [hag _ h1, hsub _ h1 c fun n hn ↦ by simp [nodes, hn]]
        exact hR.2.2.1 c h1
    · rcases he'n _ hn' with h1 | h1
      · cases h1
      · rw [hag _ h1, hsub _ h1 c fun n hn ↦ by simp [nodes, hn]]
        exact hR.2.2.2.1 c h1
    · rcases he'n _ hn' with h1 | h1
      · cases h1
      · intro hq
        rw [hag _ h1]
        exact hR.2.2.2.2 q h1 hq
  · intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hwM : w ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ (rsub (.root 2 a)
        (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e).nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨_, hy'e', hρy'⟩)
    have hτM : τ ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ (rsub (.root 2 a)
        (UE.mul (.root 2 A') (zpowU (.exp b) hh)) e).nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨_, hTe', by rw [hag _ hT, hτd]⟩)
    rintro v (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl rfl)
    · rcases hen s hs with h1 | h1
      · have : ρ s = w * τ ^ hh := by
          rw [h1, hw, mul_assoc, ← zpow_add₀ hτ]
          simp
        rw [this]
        exact mul_mem hwM (zpow_mem hτM hh)
      · exact subset_adjoin Kc _ (Or.inr ⟨s, h1, hag s hs⟩)
  · exact rsub_val x ρ ρ' _ _ ht e fun s hs _ ↦ hag s hs

/-- **The normalized expression in the same field**: a realization of the nodes of the new
expression, which they generate, with the value of the expression. -/
theorem lau_core (b z a e a' e' : UE) (h : lauData b z a e = some (a', e'))
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, Realizes x ρ' e' ∧ Gen Kc x ρ' e' ∧ UE.val x ρ' e' = UE.val x ρ e := by
  unfold lauData at h
  obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hm2⟩, hmin⟩, hT⟩, hy⟩, hy'⟩, ha'n⟩, he'n⟩, hen⟩, hy'e'⟩, hTe'⟩ := hchk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact lau_real (Kc := Kc) b z a e _ ts _ _ hts hm2 hmin rfl hT hy hy' ha'n he'n hen hy'e' hTe'
    x ρ hR hG

/-- **The route `uDecideSPA` after the normalization** of the one square root of the
expression, its radicand a Laurent polynomial in `exp b`. -/
def uDecideLauF (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b (.cst 0) a e).bind fun p ↦ uDecideSPA p.2
  | _ => none

/-- **`uDecideLauF` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauF_spec (b e : UE) (ans : Bool) (h : uDecideLauF b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauF at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_core (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideSPA_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

end Uni
