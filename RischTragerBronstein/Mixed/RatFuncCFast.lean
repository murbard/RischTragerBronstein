import RischTragerBronstein.Computable.RatFuncC
import Mathlib.Data.List.TakeWhile
import Mathlib.Algebra.Ring.Ext

/-!
# Faster normal forms in `RatFuncC K` for monomial denominators (a159)

`RFC.normPair` reduces every fraction by a Euclidean `gcd`. In the nested fields
`ℚ(i)(μ₁)(μ₂) = RatFuncC (RatFuncC (NF (k² + 1)))` of a144's two-constant readings (`TrigMu2`),
each coefficient operation of the outer `gcd` is itself a normalization by a `gcd` over the inner
field, and the decisions spend 90% of their time there (a159's profile of
`exp(sin(x + 1)) cos(x + √2)`: 26 s). Almost every denominator met there is a monomial `c tᵏ`.

* `normPairF`: when the trimmed denominator is a monomial `c tᵏ`, the reduced pair is
  `(c⁻¹ p / t^m, t^{k-m})` with `m = min k (ord p)` (no `gcd`: `gcd(p, tᵏ) = t^m`); otherwise
  `normPair`. `normPairF_spec` is `normPair_spec`.
* `fastField`: the field structure of `RatFuncC K` with `+`, `*`, `-`, `⁻¹`, `/` normalized by
  `normPairF`; **`instField_eq_fastField`** (`@[csimp]`): it *is* `instField` (the quotient is by
  the value, so the two normalizations give the same element). Code compiled after this file is
  imported uses the fast operations, with the same results.
-/

open Polynomial CPoly

set_option linter.unusedSectionVars false

namespace RFC

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- The number of leading zero coefficients. -/
def nlz (p : CPoly K) : ℕ := (p.takeWhile (· = 0)).length

lemma takeWhile_eq_replicate (p : CPoly K) :
    p.takeWhile (· = 0) = List.replicate (nlz p) 0 := by
  rw [nlz, List.eq_replicate_iff]
  refine ⟨rfl, fun b hb ↦ ?_⟩
  simpa using List.mem_takeWhile_imp hb

lemma toPoly_replicate_append (m : ℕ) (r : CPoly K) :
    toPoly (List.replicate m 0 ++ r) = X ^ m * toPoly r := by
  rw [toPoly_append]
  have : toPoly (List.replicate m (0 : K)) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  rw [this, zero_add, List.length_replicate]

/-- `p = 0^m ++ drop m p` when `m ≤ nlz p`. -/
lemma eq_replicate_drop (p : CPoly K) {m : ℕ} (hm : m ≤ nlz p) :
    p = List.replicate m 0 ++ p.drop m := by
  conv_lhs => rw [← List.take_append_drop m p]
  congr 1
  have h1 : p.take m = (p.takeWhile (· = 0)).take m := by
    conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· = (0 : K))) (l := p)]
    rw [List.take_append_of_le_length (by rw [← nlz]; exact hm)]
  rw [h1, takeWhile_eq_replicate, List.take_replicate, min_eq_left hm]

lemma toPoly_drop (p : CPoly K) {m : ℕ} (hm : m ≤ nlz p) :
    toPoly p = X ^ m * toPoly (p.drop m) := by
  conv_lhs => rw [eq_replicate_drop p hm]
  exact toPoly_replicate_append m _

/-- A list `0^k ++ [c]` with `c ≠ 0` when its length is `nlz + 1`. -/
lemma monomial_of_len (q : CPoly K) (h : nlz q + 1 = q.length) :
    q = List.replicate (nlz q) 0 ++ [lead q] ∧ lead q ≠ 0 := by
  have hsplit := List.takeWhile_append_dropWhile (p := (· = (0 : K))) (l := q)
  rw [takeWhile_eq_replicate] at hsplit
  have hlen : (q.dropWhile (· = 0)).length = 1 := by
    have := congrArg List.length hsplit
    rw [List.length_append, List.length_replicate] at this
    omega
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
  have hc0 : c ≠ 0 := by
    have := List.head_dropWhile_not (p := (· = (0 : K))) (l := q) (by rw [hc]; simp)
    simp only [hc, List.head_cons] at this
    simpa using this
  have hq : q = List.replicate (nlz q) 0 ++ [c] := by rw [← hc]; exact hsplit.symm
  have hl : lead q = c := by rw [hq, lead, List.getLastD_eq_getLast?]; simp
  rw [hl]
  exact ⟨hq, hc0⟩

lemma toPoly_of_len (q : CPoly K) (h : nlz q + 1 = q.length) :
    toPoly q = C (lead q) * X ^ nlz q ∧ lead q ≠ 0 := by
  obtain ⟨hqe, hc0⟩ := monomial_of_len q h
  refine ⟨?_, hc0⟩
  conv_lhs => rw [hqe]
  rw [toPoly_replicate_append]; simp

/-- **Normalization with a fast path for monomial denominators.** -/
def normPairF (p q : CPoly K) : CPoly K × CPoly K :=
  if isZero p then ([], [1]) else
  let qt := trim q
  if nlz qt + 1 = qt.length then
    let m := min (nlz qt) (nlz p)
    let c := lead qt
    let q' := List.replicate (nlz qt - m) 0 ++ [1]
    if c = 1 then (p.drop m, q') else (smul c⁻¹ (p.drop m), q')
  else normPair p q

lemma normPairF_spec (p q : CPoly K) (hq : toPoly q ≠ 0) :
    toPoly (normPairF p q).2 ≠ 0 ∧
      toPoly (normPairF p q).1 * toPoly q = toPoly p * toPoly (normPairF p q).2 := by
  unfold normPairF
  by_cases hp : isZero p = true
  · rw [if_pos hp]
    refine ⟨by simp, ?_⟩
    rw [(isZero_iff _).mp hp]; simp
  rw [if_neg hp]
  simp only
  split_ifs with hk hc
  · obtain ⟨hQ', hc0⟩ := toPoly_of_len (trim q) hk
    have hQ : toPoly q = C (lead (trim q)) * X ^ nlz (trim q) := by rw [← toPoly_trim, hQ']
    refine ⟨by rw [toPoly_replicate_append]; simp, ?_⟩
    rw [toPoly_replicate_append, hQ, hc, toPoly_drop p (min_le_right (nlz (trim q)) (nlz p))]
    have : X ^ nlz (trim q) = (X : K[X]) ^ min (nlz (trim q)) (nlz p) *
        X ^ (nlz (trim q) - min (nlz (trim q)) (nlz p)) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; simp; ring
  · obtain ⟨hQ', hc0⟩ := toPoly_of_len (trim q) hk
    have hQ : toPoly q = C (lead (trim q)) * X ^ nlz (trim q) := by rw [← toPoly_trim, hQ']
    refine ⟨by rw [toPoly_replicate_append]; simp, ?_⟩
    rw [toPoly_replicate_append, hQ, toPoly_smul,
      toPoly_drop p (min_le_right (nlz (trim q)) (nlz p))]
    have : X ^ nlz (trim q) = (X : K[X]) ^ min (nlz (trim q)) (nlz p) *
        X ^ (nlz (trim q) - min (nlz (trim q)) (nlz p)) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    have hcc : C (lead (trim q))⁻¹ * C (lead (trim q)) = (1 : K[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, C_1, mul_one]
    linear_combination (X ^ min (nlz (trim q)) (nlz p) * toPoly (p.drop (min (nlz (trim q)) (nlz p))) *
      X ^ (nlz (trim q) - min (nlz (trim q)) (nlz p))) * hcc
  · exact normPair_spec p q hq

/-- `mkPr` with `normPairF`. -/
def mkPrF (p q : CPoly K) : Pr K :=
  if h : isZero q = false then
    ⟨normPairF p q, by
      have hq : toPoly q ≠ 0 := fun h0 ↦ by rw [(isZero_iff _).mpr h0] at h; exact Bool.noConfusion h
      have := (normPairF_spec p q hq).1
      cases h' : isZero (normPairF p q).2
      · rfl
      · exact absurd ((isZero_iff _).mp h') this⟩
  else ⟨([], [1]), by simp [isZero]⟩

/-- `mk` with `normPairF`. -/
def mkF (p q : CPoly K) : RatFuncC K := Quotient.mk _ (mkPrF p q)

lemma mkF_eq (p q : CPoly K) : mkF p q = mk p q := by
  apply Quotient.sound
  show val (mkPrF p q) = val (mkPr p q)
  by_cases h : isZero q = false
  · have hq : toPoly q ≠ 0 := fun h0 ↦ by rw [(isZero_iff _).mpr h0] at h; exact Bool.noConfusion h
    rw [val_mkPr p q hq, mkPrF, dif_pos h, val]
    obtain ⟨h2, h3⟩ := normPairF_spec p q hq
    rw [div_eq_div_iff (algebraMap_ne_zero h2) (algebraMap_ne_zero hq), ← map_mul, ← map_mul, h3]
  · rw [mkPrF, dif_neg h, mkPr, dif_neg h]

/-! ### The fast operations -/

/-- Addition. -/
def addF : RatFuncC K → RatFuncC K → RatFuncC K :=
  lift₂ (fun a b ↦ mkF (add (mul a.1.1 b.1.2) (mul b.1.1 a.1.2)) (mul a.1.2 b.1.2))
    fun a b a' b' h h' ↦ by
      simp only [mkF_eq]
      exact toRF_injective (by rw [← addP, ← addP, toRF_addP, toRF_addP, h, h'])

/-- Multiplication. -/
def mulF : RatFuncC K → RatFuncC K → RatFuncC K :=
  lift₂ (fun a b ↦ mkF (mul a.1.1 b.1.1) (mul a.1.2 b.1.2))
    fun a b a' b' h h' ↦ by
      simp only [mkF_eq]
      exact toRF_injective (by rw [← mulP, ← mulP, toRF_mulP, toRF_mulP, h, h'])

/-- Negation (no normalization needed: the pair stays reduced). -/
def negF : RatFuncC K → RatFuncC K :=
  lift₁ (fun a ↦ mkF (smul (-1) a.1.1) a.1.2) fun a a' h ↦ by
    simp only [mkF_eq]
    exact toRF_injective (by rw [← negP, ← negP, toRF_negP, toRF_negP, h])

/-- Inversion. -/
def invF : RatFuncC K → RatFuncC K :=
  lift₁ (fun a ↦ if isZero a.1.1 then mkF [] [1] else mkF a.1.2 a.1.1) fun a a' h ↦ by
    have e : ∀ b : Pr K, (if isZero b.1.1 then mkF [] [1] else mkF b.1.2 b.1.1) = invP b := by
      intro b; simp only [mkF_eq, invP]
    rw [e, e]
    exact toRF_injective (by rw [toRF_invP, toRF_invP, h])

lemma addF_eq (a b : RatFuncC K) : addF a b = a + b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact mkF_eq _ _

lemma mulF_eq (a b : RatFuncC K) : mulF a b = a * b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact mkF_eq _ _

lemma negF_eq (a : RatFuncC K) : negF a = -a := by
  induction a using Quotient.inductionOn
  exact mkF_eq _ _

lemma invF_eq (a : RatFuncC K) : invF a = a⁻¹ := by
  induction a using Quotient.inductionOn with
  | h x =>
    show (if isZero x.1.1 then mkF [] [1] else mkF x.1.2 x.1.1) = invP x
    simp only [mkF_eq, invP]

/-- Powers by repeated fast multiplication. -/
def npowF : ℕ → RatFuncC K → RatFuncC K
  | 0, _ => mk [1] [1]
  | n + 1, x => mulF (npowF n x) x

lemma npowF_eq (n : ℕ) (x : RatFuncC K) : npowF n x = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show mulF (npowF n x) x = npowRec (n + 1) x
    rw [mulF_eq, ih]; rfl

set_option warn.classDefReducibility false in
/-- **The field structure with the fast operations.** -/
def fastField : Field (RatFuncC K) where
  zero := 0
  add := addF
  add_assoc a b c := by
    show addF (addF a b) c = addF a (addF b c); simp only [addF_eq]; exact add_assoc a b c
  zero_add a := by show addF 0 a = a; rw [addF_eq]; exact zero_add a
  add_zero a := by show addF a 0 = a; rw [addF_eq]; exact add_zero a
  nsmul := fun n x ↦ n • x
  nsmul_zero x := zero_nsmul x
  nsmul_succ n x := by show (n + 1) • x = addF (n • x) x; rw [addF_eq]; exact succ_nsmul x n
  add_comm a b := by show addF a b = addF b a; simp only [addF_eq]; exact add_comm a b
  one := 1
  mul := mulF
  mul_assoc a b c := by
    show mulF (mulF a b) c = mulF a (mulF b c); simp only [mulF_eq]; exact mul_assoc a b c
  one_mul a := by show mulF 1 a = a; rw [mulF_eq]; exact one_mul a
  mul_one a := by show mulF a 1 = a; rw [mulF_eq]; exact mul_one a
  npow := npowF
  npow_zero x := rfl
  npow_succ n x := rfl
  zero_mul a := by show mulF 0 a = 0; rw [mulF_eq]; exact zero_mul a
  mul_zero a := by show mulF a 0 = 0; rw [mulF_eq]; exact mul_zero a
  left_distrib a b c := by
    show mulF a (addF b c) = addF (mulF a b) (mulF a c); simp only [addF_eq, mulF_eq]
    exact mul_add a b c
  right_distrib a b c := by
    show mulF (addF a b) c = addF (mulF a c) (mulF b c); simp only [addF_eq, mulF_eq]
    exact add_mul a b c
  natCast := fun n ↦ (n : RatFuncC K)
  natCast_zero := Nat.cast_zero
  natCast_succ n := by
    show ((n + 1 : ℕ) : RatFuncC K) = addF (n : RatFuncC K) 1; rw [addF_eq]; exact Nat.cast_succ n
  neg := negF
  sub := fun a b ↦ addF a (negF b)
  zsmul := fun n x ↦ n • x
  sub_eq_add_neg a b := rfl
  zsmul_zero' x := zero_zsmul x
  zsmul_succ' n x := by
    show (Int.ofNat n.succ) • x = addF ((Int.ofNat n) • x) x
    rw [addF_eq]; exact SubNegMonoid.zsmul_succ' n x
  zsmul_neg' n x := by
    show (Int.negSucc n) • x = negF ((n.succ : ℤ) • x)
    rw [negF_eq]; exact SubNegMonoid.zsmul_neg' n x
  neg_add_cancel a := by show addF (negF a) a = 0; rw [negF_eq, addF_eq]; exact neg_add_cancel a
  intCast := fun n ↦ (n : RatFuncC K)
  intCast_ofNat n := Int.cast_natCast n
  intCast_negSucc n := by
    show ((Int.negSucc n : ℤ) : RatFuncC K) = negF ((n + 1 : ℕ) : RatFuncC K)
    rw [negF_eq]; exact Int.cast_negSucc n
  mul_comm a b := by show mulF a b = mulF b a; simp only [mulF_eq]; exact mul_comm a b
  inv := invF
  div := fun a b ↦ mulF a (invF b)
  zpow := fun n x ↦ x ^ n
  div_eq_mul_inv a b := rfl
  zpow_zero' x := zpow_zero x
  zpow_succ' n x := by
    show x ^ ((n.succ : ℕ) : ℤ) = mulF (x ^ (n : ℤ)) x
    rw [mulF_eq]; exact DivInvMonoid.zpow_succ' n x
  zpow_neg' n x := by
    show x ^ (Int.negSucc n) = invF (x ^ ((n.succ : ℕ) : ℤ))
    rw [invF_eq]; exact DivInvMonoid.zpow_neg' n x
  exists_pair_ne := exists_pair_ne (RatFuncC K)
  nnratCast := fun q ↦ (q : RatFuncC K)
  ratCast := fun q ↦ (q : RatFuncC K)
  mul_inv_cancel a ha := by
    show mulF a (invF a) = 1; rw [invF_eq, mulF_eq]; exact mul_inv_cancel₀ ha
  inv_zero := by show invF 0 = 0; rw [invF_eq]; exact inv_zero
  nnratCast_def q := by
    show ((q : ℚ≥0) : RatFuncC K) = mulF (q.num : RatFuncC K) (invF (q.den : RatFuncC K))
    rw [invF_eq, mulF_eq]; exact DivisionRing.nnratCast_def q
  nnqsmul := fun q x ↦ q • x
  nnqsmul_def q x := by
    show q • x = mulF (q : RatFuncC K) x; rw [mulF_eq]; exact DivisionRing.nnqsmul_def q x
  ratCast_def q := by
    show ((q : ℚ) : RatFuncC K) = mulF (q.num : RatFuncC K) (invF (q.den : RatFuncC K))
    rw [invF_eq, mulF_eq]; exact DivisionRing.ratCast_def q
  qsmul := fun q x ↦ q • x
  qsmul_def q x := by
    show q • x = mulF (q : RatFuncC K) x; rw [mulF_eq]; exact DivisionRing.qsmul_def q x

lemma field_ext' {R : Type*} {f g : Field R} (h₁ : f.toCommRing = g.toCommRing)
    (hinv : f.toInv = g.toInv) (hdiv : f.toDiv = g.toDiv) (hz : f.toZPow = g.toZPow)
    (hnr : f.toNNRatCast = g.toNNRatCast) (hr : f.toRatCast = g.toRatCast)
    (hnq : f.nnqsmul = g.nnqsmul) (hq : f.qsmul = g.qsmul) : f = g := by
  cases f; cases g
  simp only at h₁ hinv hdiv hz hnr hr hnq hq
  subst h₁ hinv hdiv hz hnr hr hnq hq
  rfl

lemma inv_ext' {R : Type*} {i j : Inv R} (h : ∀ a, i.inv a = j.inv a) : i = j := by
  cases i; cases j; congr; funext a; exact h a

lemma div_ext' {R : Type*} {i j : Div R} (h : ∀ a b, i.div a b = j.div a b) : i = j := by
  cases i; cases j; congr; funext a b; exact h a b

/-- **The fast structure is the field structure of `RatFuncC K`**: the compiled code of every
definition elaborated after this file is imported uses the fast operations. -/
@[csimp] theorem instField_eq_fastField : @instField = @fastField := by
  funext K _ _ _
  refine field_ext' (CommRing.ext ?_ ?_) (inv_ext' fun a ↦ ?_) (div_ext' fun a b ↦ ?_) rfl rfl rfl
    rfl rfl
  · funext a b; exact (addF_eq a b).symm
  · funext a b; exact (mulF_eq a b).symm
  · exact (invF_eq a).symm
  · show a * b⁻¹ = mulF a (invF b)
    rw [invF_eq, mulF_eq]

end RFC
