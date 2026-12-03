import RischTragerBronstein.Mixed.ConstPointRoute

/-!
# Quartics one pole at a time (a105): the check

A quartic `y² = q(v)` is read on a cubic model `W² = P(X)` (a83's `sqModel`, origin at a point at
infinity). That model does not commute with `y ↦ −y`: the residues `±ρ` of a pole `(α, ±β)` sit at
two different abscissas of the model, `X₁ = X(α, β)` and `X₂ = X(α, −β)`, and the residue at `X₁`
is never outside the span of the others (a104's certificate never exists). Here the target is the
**pair**: the functional `ℓ` is `1` on the residue `ρ` at `(X₁, W₁)` and at `(X₂, −W₂)` and `0` on
every other residue of the model; its divisor is `2 (X₁, W₁) + 2 (X₂, −W₂)` (the class of
`2 (P − P̄)` on the quartic), tested by the oracle over `ℚ(α, β)`.

`ℓ` exists when `ρ` is outside the span of the other residues of the model. That is certified on
the quartic (a104's prime certificate, for the poles `S_q` of the quartic): `β` is outside the
field `L′ = ℚ(α₁, …, α_m′)(βⱼ : j ≠ j₀)`. The bridge to the model is a set of identities checked
over `ℚ` (`revOK`), with the maps given as data (`QD`), nothing assumed of them:

* the model's point `(X, W)` goes back to the quartic by `v = V(X, W)`, `y = Y(X, W)` (rational,
  linear in `W`), which lands on `y² = q(v)`, and is sent forward to itself by
  `X = X(v, y)`, `W = W(v, y)` (rational in `v`, linear in `y`);
* every pole of the model with a nonzero residue goes back (for one of its two ordinates) to a
  root of `S_q` (`S ∣ L · N`, `N` the norm of `S_q(V)`);

so every residue of the model other than the pair lies in `L′`, while `ρ = U(α) + V(α) β`
(checked in `ℚ(α, β)`, `V(α) ≠ 0`) does not.

* `LY`, `lyAdd`, `lyMul`, `cpow`, `lyHom` (homogeneous Horner), `lyEq`, `gcdOne`; `QD`, `revOK`;
* `qEv`, `qX`, `qW`, `pairNonTors`, `QT`, `tgtOK`, `supPtsQC` (the check with all data given);
* the evaluation lemmas `evLY_add`, `evLY_mul`, `evLY_hom`, `evLY_eq`, `gcdOne_root`, and
  **`rev_point`**: what `revOK` says at a pole of the model.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC

namespace Sup

namespace QP

/-- `u₀ + u₁ W` in `ℚ[X][W]/(W² − P)`. -/
abbrev LY := CPoly ℚ × CPoly ℚ

/-- The sum. -/
def lyAdd (u v : LY) : LY := (CPoly.add u.1 v.1, CPoly.add u.2 v.2)

/-- The product, with `W² = P`. -/
def lyMul (P : CPoly ℚ) (u v : LY) : LY :=
  (CPoly.add (CPoly.mul u.1 v.1) (CPoly.mul (CPoly.mul u.2 v.2) P),
    CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul u.2 v.1))

/-- `dᵏ`. -/
def cpow (d : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => CPoly.mul d (cpow d k)

/-- `p(num/den) denᵏ` by a homogeneous Horner scheme (`deg p ≤ k`). -/
def lyHom (P : CPoly ℚ) (num : LY) (den : CPoly ℚ) : ℕ → CPoly ℚ → LY
  | _, [] => ([], [])
  | k, c :: cs =>
    lyAdd (CPoly.smul c (cpow den k), []) (lyMul P num (lyHom P num den (k - 1) cs))

/-- Equality of the two components. -/
def lyEq (u v : LY) : Bool := CPoly.beq u.1 v.1 && CPoly.beq u.2 v.2

/-- `gcd(a, b) = 1`. -/
def gcdOne (a b : CPoly ℚ) : Bool := decide ((trim (egcd a b).1).length = 1)

/-- The largest length. -/
def maxLenL (l : List (CPoly ℚ)) : ℕ := l.foldr (fun p m ↦ max p.length m) 0

end QP

open QP

/-- **The data of the bridge** (proposed, checked by `revOK`): the quartic `q`, its poles `S_q`,
the forward map `X = (X₀ + X₁ y)/X_d`, `W = (W₀ + W₁ y)/W_d` (in `v`), the backward map
`v = V_n/V_d`, `y = Y_n/Y_d` (`V_n`, `Y_n` in `ℚ[X][W]/(W² − P)`). -/
structure QD where
  q : CPoly ℚ
  Sq : CPoly ℚ
  X0 : CPoly ℚ
  X1 : CPoly ℚ
  Xd : CPoly ℚ
  W0 : CPoly ℚ
  W1 : CPoly ℚ
  Wd : CPoly ℚ
  Vn : LY
  Vd : CPoly ℚ
  Yn : LY
  Yd : CPoly ℚ

/-- **The identities of the bridge** on the model `W² = P` with poles `S` and residue numerator
`L`: the backward map lands on `y² = q(v)`, the forward map sends it back to `(X, W)`, the poles
of nonzero residue go back to roots of `S_q`, the denominators do not vanish there. -/
def revOK (P S L : CPoly ℚ) (d : QD) : Bool :=
  let kq := d.q.length - 1
  let kx := maxLenL [d.X0, d.X1, d.Xd] - 1
  let kw := maxLenL [d.W0, d.W1, d.Wd] - 1
  let UV := lyHom P d.Vn d.Vd (d.Sq.length - 1) d.Sq
  lyEq (lyMul P (lyHom P d.Vn d.Vd kq d.q) (CPoly.mul d.Yd d.Yd, []))
      (lyMul P (lyMul P d.Yn d.Yn) (cpow d.Vd kq, [])) &&
    lyEq (lyAdd (lyMul P (lyHom P d.Vn d.Vd kx d.X0) (d.Yd, []))
        (lyMul P (lyHom P d.Vn d.Vd kx d.X1) d.Yn))
      (lyMul P ([0, 1], []) (lyMul P (lyHom P d.Vn d.Vd kx d.Xd) (d.Yd, []))) &&
    lyEq (lyAdd (lyMul P (lyHom P d.Vn d.Vd kw d.W0) (d.Yd, []))
        (lyMul P (lyHom P d.Vn d.Vd kw d.W1) d.Yn))
      (lyMul P ([], [1]) (lyMul P (lyHom P d.Vn d.Vd kw d.Wd) (d.Yd, []))) &&
    isZero (divMod (CPoly.mul L (CPoly.sub (CPoly.mul UV.1 UV.1)
      (CPoly.mul (CPoly.mul UV.2 UV.2) P))) S).2 &&
    gcdOne S d.Vd && gcdOne S d.Yd && gcdOne d.Sq d.Xd && gcdOne d.Sq d.Wd

section Target

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The value of a rational polynomial. -/
def qEv (c : CPoly ℚ) (z : K) : K := evalC (liftK (K := K) c) z

/-- The abscissa on the model of the point `(z, w)` of the quartic. -/
def qX (d : QD) (z w : K) : K := (qEv d.X0 z + qEv d.X1 z * w) / qEv d.Xd z

/-- The ordinate on the model of the point `(z, w)` of the quartic. -/
def qW (d : QD) (z w : K) : K := (qEv d.W0 z + qEv d.W1 z * w) / qEv d.Wd z

end Target

/-- The oracle's verdict on `2 (X₁, W₁) + 2 (X₂, W₂)` over `ℚ[θ]/(M₁)`: infinite order. -/
def pairNonTors (M1 : CPoly ℚ) [Fact (Irreducible (toPoly M1))] (f : CPoly ℚ)
    (X₁ W₁ X₂ W₂ : NF M1) (B np maxOrd : ℕ) : Bool :=
  let f1 := liftK (K := NF M1) f
  squarefreeCheck f1 && decide (Nat.Coprime 2 (f1.length - 1)) &&
    match torsOracleF (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 2)
        (ptHint M1 f B np maxOrd) f1 2 [(X₁, W₁, 2), (X₂, W₂, 2)] with
    | some none => true
    | _ => false

/-- **The data of the target** (proposed): the residue numerator `L` of the model, the factor
`S_T` of `S_q`, the field `ℚ[θ]/(M₁)` with the point `(α, β)` of the quartic, the decomposition
`ρ = U(α) + V(α) β`, and a104's prime certificate for `S_q`, `S_T`, `q`. -/
structure QT where
  L : CPoly ℚ
  ST : CPoly ℚ
  M1 : CPoly ℚ
  αr : CPoly ℚ
  βr : CPoly ℚ
  Ut : CPoly ℚ
  Vt : CPoly ℚ
  SZ : List ℤ
  STZ : List ℤ
  fZ : List ℤ
  κS : ℚ
  κT : ℚ
  dd : ℚ
  p : ℕ
  rs : List ℕ
  r0 : ℕ

/-- The checks over `ℚ[θ]/(M₁)`: the point `(α, β)` of the quartic over `S_T`, its two images
`(X₁, W₁)`, `(X₂, W₂)` (of `(α, ±β)`) poles of the model, the residues `c₁ W₁ + c₂ W₂ = 0`
(`cᵢ = L(Xᵢ)/S′(Xᵢ)`), `c₁ W₁ = U(α) + V(α) β` with `V(α) ≠ 0`, and the oracle on
`2 (X₁, W₁) + 2 (X₂, −W₂)`. -/
def tgtOK (M1 : CPoly ℚ) [Fact (Irreducible (toPoly M1))] (f S : CPoly ℚ) (d : QD) (t : QT)
    (B np maxOrd : ℕ) : Bool :=
  let α : NF M1 := NFC.mk M1 t.αr
  let β : NF M1 := NFC.mk M1 t.βr
  let X₁ := qX d α β
  let X₂ := qX d α (-β)
  let W₁ := qW d α β
  let W₂ := qW d α (-β)
  decide (qEv t.ST α = 0) && decide (β * β = qEv d.q α) && decide (β ≠ 0) &&
    decide (qEv d.Xd α ≠ 0) && decide (qEv d.Wd α ≠ 0) &&
    decide (qEv S X₁ = 0) && decide (qEv S X₂ = 0) && decide (X₁ ≠ X₂) &&
    decide (W₁ * W₁ = qEv f X₁) && decide (W₂ * W₂ = qEv f X₂) &&
    decide (qEv t.L X₁ * W₁ * qEv (CPoly.deriv S) X₂ +
      qEv t.L X₂ * W₂ * qEv (CPoly.deriv S) X₁ = 0) &&
    decide (qEv t.L X₁ * W₁ = qEv (CPoly.deriv S) X₁ * (qEv t.Ut α + qEv t.Vt α * β)) &&
    decide (qEv t.Vt α ≠ 0) &&
    pairNonTors M1 f X₁ W₁ X₂ (-W₂) B np maxOrd

/-- **The check with all the data given** (on the model `y² = f`, `deg f` odd). `true`: not
elementary. -/
def supPtsQC (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (d : QD) (t : QT)
    (B np maxOrd : ℕ) : Bool :=
  let S := nbPartK f D
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime 2 (f.length - 1)) && !isZero D && squarefreeCheck S &&
      decide (t.L.length < (trim S).length) && gcdOne S f &&
      squarefreeCheck d.Sq && Kron.irredQ t.ST && isZero (divMod d.Sq t.ST).2 &&
      decide (t.κS ≠ 0) && decide (t.κT ≠ 0) && decide (t.dd ≠ 0) &&
      decide (trim (t.SZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul t.κS d.Sq)) &&
      decide (trim (t.STZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul t.κT t.ST)) &&
      decide (trim (t.fZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul (t.dd * t.dd) d.q)) &&
      PC.pCert t.p t.SZ t.STZ t.fZ t.rs t.r0 && revOK f S t.L d then
    match hermQ f (A.getD 1 []) D with
    | some (_, T) =>
      if isZero (divMod (sub T (mul f t.L)) S).2 then
        if hM : Kron.irredQ t.M1 = true then
          haveI : Fact (Irreducible (toPoly t.M1)) := ⟨Kron.irredQ_sound t.M1 hM⟩
          tgtOK t.M1 f S d t B np maxOrd
        else false
      else false
    | none => false
  else false

/-! ### Evaluation -/

namespace QP

section Eval

variable {F : Type*} [Field F] [CharZero F]

/-- `u₀(z) + u₁(z) w`. -/
noncomputable def evLY (z w : F) (u : LY) : F := aeval z (toPoly u.1) + aeval z (toPoly u.2) * w

lemma evLY_add (z w : F) (u v : LY) : evLY z w (lyAdd u v) = evLY z w u + evLY z w v := by
  simp only [evLY, lyAdd, toPoly_add, map_add]
  ring

lemma evLY_mul {P : CPoly ℚ} {z w : F} (hw : w * w = aeval z (toPoly P)) (u v : LY) :
    evLY z w (lyMul P u v) = evLY z w u * evLY z w v := by
  simp only [evLY, lyMul, toPoly_add, toPoly_mul, map_add, map_mul]
  rw [← hw]
  ring

lemma evLY_C (z w : F) (c : CPoly ℚ) : evLY z w (c, []) = aeval z (toPoly c) := by
  simp [evLY]

lemma aeval_cpow (z : F) (d : CPoly ℚ) (k : ℕ) :
    aeval z (toPoly (cpow d k)) = aeval z (toPoly d) ^ k := by
  induction k with
  | zero => simp [cpow]
  | succ k ih => rw [cpow, toPoly_mul, map_mul, ih, pow_succ, mul_comm]

/-- **The homogeneous Horner scheme**: `p(u/δ) δᵏ`. -/
lemma evLY_hom {P : CPoly ℚ} {z w : F} (hw : w * w = aeval z (toPoly P)) (num : LY)
    (den : CPoly ℚ) (hd : aeval z (toPoly den) ≠ 0) :
    ∀ (p : CPoly ℚ) (k : ℕ), p.length ≤ k + 1 →
      evLY z w (lyHom P num den k p) =
        aeval z (toPoly den) ^ k * aeval (evLY z w num / aeval z (toPoly den)) (toPoly p)
  | [], k, _ => by simp [lyHom, evLY]
  | c :: cs, k, hk => by
    have hk' : cs.length ≤ k - 1 + 1 := by simp at hk; omega
    have ih := evLY_hom hw num den hd cs (k - 1) hk'
    rw [lyHom, evLY_add, evLY_mul hw, ih, evLY_C, toPoly_smul, map_mul, aeval_cpow, aeval_C,
      toPoly_cons, map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hcs0 : cs.length = 0 := by simp only [List.length_cons] at hk; omega
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero hcs0
      subst hcs
      simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring

lemma evLY_eq {u v : LY} (h : lyEq u v = true) (z w : F) : evLY z w u = evLY z w v := by
  simp only [lyEq, Bool.and_eq_true, CPoly.beq_iff] at h
  simp only [evLY, h.1, h.2]

/-- A common root contradicts `gcd(a, b) = 1`. -/
lemma gcdOne_root {a b : CPoly ℚ} (h : gcdOne a b = true) (z : F)
    (ha : aeval z (toPoly a) = 0) : aeval z (toPoly b) ≠ 0 := by
  intro hb
  simp only [gcdOne, decide_eq_true_eq] at h
  have hg := egcd_spec a b
  have htr : trim (egcd a b).1 ≠ [] := fun h0 ↦ by rw [h0] at h; simp at h
  obtain ⟨hgd, hgc, hgc0⟩ := natDegree_toPoly_of_trim_ne_nil htr
  rw [h] at hgd hgc
  have hgC := eq_C_of_natDegree_eq_zero hgd
  have h4 := congrArg (aeval z) hg
  rw [map_add, map_mul, map_mul, ha, hb, mul_zero, mul_zero, add_zero, hgC, aeval_C, hgc] at h4
  exact hgc0 ((algebraMap ℚ F).injective (by rw [← h4, map_zero]))

lemma length_le_maxLenL (l : List (CPoly ℚ)) (p : CPoly ℚ) (hp : p ∈ l) :
    p.length ≤ maxLenL l := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    simp only [maxLenL, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

end Eval

end QP

open QP

section Rev

variable {F : Type*} [Field F] [CharZero F]

/-- **What `revOK` says at a pole of the model** `(z, w)` (`w² = P(z)`, `S(z) = 0`) with a
nonzero residue (`L(z) ≠ 0`): for one of the two ordinates `s = ±w`, the backward map gives a
point `(α, β)` of the quartic over a root of `S_q`, and the forward map sends it to `(z, s)`. -/
theorem rev_point {P S L : CPoly ℚ} {d : QD} (h : revOK P S L d = true) (z w : F)
    (hw : w * w = aeval z (toPoly P)) (hS : aeval z (toPoly S) = 0)
    (hL : aeval z (toPoly L) ≠ 0) :
    ∃ s α β : F, (s = w ∨ s = -w) ∧ aeval α (toPoly d.Sq) = 0 ∧
      β * β = aeval α (toPoly d.q) ∧
      z * aeval α (toPoly d.Xd) = aeval α (toPoly d.X0) + aeval α (toPoly d.X1) * β ∧
      s * aeval α (toPoly d.Wd) = aeval α (toPoly d.W0) + aeval α (toPoly d.W1) * β := by
  unfold revOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, gV⟩, gY⟩, -⟩, -⟩ := h
  have hvd : aeval z (toPoly d.Vd) ≠ 0 := gcdOne_root gV z hS
  have hyd : aeval z (toPoly d.Yd) ≠ 0 := gcdOne_root gY z hS
  set UV := lyHom P d.Vn d.Vd (d.Sq.length - 1) d.Sq with hUV
  -- the norm vanishes at `z`
  have hN : aeval z (toPoly UV.1) ^ 2 = (aeval z (toPoly UV.2) * w) ^ 2 := by
    have h1 := divMod_spec (CPoly.mul L (CPoly.sub (CPoly.mul UV.1 UV.1)
      (CPoly.mul (CPoly.mul UV.2 UV.2) P))) S
    rw [(isZero_iff _).mp r4, add_zero] at h1
    have h2 := congrArg (aeval z) h1
    simp only [toPoly_mul, toPoly_sub, map_mul, map_sub, hS, zero_mul, mul_zero] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left hL
    rw [mul_pow, sq w, hw]
    linear_combination h3
  -- the ordinate `s`
  obtain ⟨s, hs, hs0⟩ : ∃ s : F, (s = w ∨ s = -w) ∧ evLY z s UV = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN with h0 | h0
    · refine ⟨-w, Or.inr rfl, ?_⟩
      simp only [evLY]
      rw [h0]; ring
    · refine ⟨w, Or.inl rfl, ?_⟩
      simp only [evLY]
      rw [h0]; ring
  have hss : s * s = aeval z (toPoly P) := by
    rcases hs with rfl | rfl
    · exact hw
    · rw [neg_mul_neg]; exact hw
  refine ⟨s, evLY z s d.Vn / aeval z (toPoly d.Vd), evLY z s d.Yn / aeval z (toPoly d.Yd), hs,
    ?_, ?_, ?_, ?_⟩
  · -- `S_q(α) = 0`
    have := evLY_hom hss d.Vn d.Vd hvd d.Sq (d.Sq.length - 1) (by omega)
    rw [← hUV, hs0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hvd)
  · -- on the quartic
    have e1 := evLY_eq r1 z s
    rw [evLY_mul hss, evLY_mul hss, evLY_mul hss, evLY_C, evLY_C, aeval_cpow,
      evLY_hom hss d.Vn d.Vd hvd d.q _ (by omega), toPoly_mul, map_mul] at e1
    have hvk : aeval z (toPoly d.Vd) ^ (d.q.length - 1) ≠ 0 := pow_ne_zero _ hvd
    rw [div_mul_div_comm, eq_comm, eq_div_iff (mul_ne_zero hyd hyd)]
    apply mul_left_cancel₀ hvk
    linear_combination e1
  · -- the abscissa
    have e2 := evLY_eq r2 z s
    have hl : ∀ c ∈ [d.X0, d.X1, d.Xd], c.length ≤ maxLenL [d.X0, d.X1, d.Xd] - 1 + 1 :=
      fun c hc ↦ by have := length_le_maxLenL _ c hc; omega
    rw [evLY_add, evLY_mul hss, evLY_mul hss, evLY_mul hss, evLY_mul hss,
      evLY_hom hss d.Vn d.Vd hvd d.X0 _ (hl _ (by simp)),
      evLY_hom hss d.Vn d.Vd hvd d.X1 _ (hl _ (by simp)),
      evLY_hom hss d.Vn d.Vd hvd d.Xd _ (hl _ (by simp))] at e2
    simp only [evLY_C] at e2
    have hz : aeval z (toPoly ([0, 1] : CPoly ℚ)) = z := by simp
    rw [hz] at e2
    have hvk : aeval z (toPoly d.Vd) ^ (maxLenL [d.X0, d.X1, d.Xd] - 1) ≠ 0 := pow_ne_zero _ hvd
    set α := evLY z s d.Vn / aeval z (toPoly d.Vd)
    have h5 : aeval α (toPoly d.X0) + aeval α (toPoly d.X1) *
        (evLY z s d.Yn / aeval z (toPoly d.Yd)) =
        (aeval α (toPoly d.X0) * aeval z (toPoly d.Yd) + aeval α (toPoly d.X1) * evLY z s d.Yn) /
          aeval z (toPoly d.Yd) := by
      field_simp
    rw [h5, eq_div_iff hyd]
    apply mul_left_cancel₀ hvk
    linear_combination -e2
  · -- the ordinate
    have e3 := evLY_eq r3 z s
    have hl : ∀ c ∈ [d.W0, d.W1, d.Wd], c.length ≤ maxLenL [d.W0, d.W1, d.Wd] - 1 + 1 :=
      fun c hc ↦ by have := length_le_maxLenL _ c hc; omega
    rw [evLY_add, evLY_mul hss, evLY_mul hss, evLY_mul hss, evLY_mul hss,
      evLY_hom hss d.Vn d.Vd hvd d.W0 _ (hl _ (by simp)),
      evLY_hom hss d.Vn d.Vd hvd d.W1 _ (hl _ (by simp)),
      evLY_hom hss d.Vn d.Vd hvd d.Wd _ (hl _ (by simp))] at e3
    simp only [evLY_C] at e3
    have hz : evLY z s ([], [1]) = s := by simp [evLY]
    rw [hz] at e3
    have hvk : aeval z (toPoly d.Vd) ^ (maxLenL [d.W0, d.W1, d.Wd] - 1) ≠ 0 := pow_ne_zero _ hvd
    set α := evLY z s d.Vn / aeval z (toPoly d.Vd)
    have h5 : aeval α (toPoly d.W0) + aeval α (toPoly d.W1) *
        (evLY z s d.Yn / aeval z (toPoly d.Yd)) =
        (aeval α (toPoly d.W0) * aeval z (toPoly d.Yd) + aeval α (toPoly d.W1) * evLY z s d.Yn) /
          aeval z (toPoly d.Yd) := by
      field_simp
    rw [h5, eq_div_iff hyd]
    apply mul_left_cancel₀ hvk
    linear_combination -e3

end Rev

end Sup
