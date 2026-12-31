import RischTragerBronstein.Mixed.CompleteXY
import RischTragerBronstein.Mixed.SqrtSquare

/-!
# (a249) The root of a perfect power in a homogeneous integrand: one branch decides

`Mixed/SqrtSquare.lean` decides an integrand with `root(2, a)`, `a = b²` (`√(x²) e^{x²}`), by
replacing the root by `b` and by `−b` and comparing the two answers (`sqRun`): a reading that
does not answer wherever its decider does (the answers must agree), so it has no class in the
total decision (`notes/totality-census.md`: "not monotone").

Most inputs of that kind are **homogeneous** in the root `r = root(n, a)`, `a = bⁿ`: every term
has the same degree `k` in `r`, and `r` occurs in no argument of an exponential, a logarithm, an
arctangent or another root (`CH.hdeg`). In a realization `r = ζ b` with `ζⁿ = 1`, so `ζ` is a
constant (`CH.rou_deriv`) and the integrand is `ζᵏ` times the integrand with `r = b`
(`CH.val_hom`): *one* decision is the decision in every realization, whatever the branch of the
root in it. No comparison of branches, and `n` is any positive order (`(x⁶)^(1/3)`).

* **`CH.rtRunH`**: `a = bⁿ` checked as polynomials in one subterm, the homogeneity, the
  expression with `b` has the nodes of the integrand but the root; then the decider on it.
  `CH.rtRunH_ok`: correct for every correct decider; `CH.rtRunH_dom`: it answers wherever its
  decider does.
* `CH.sqRdH` (the plan `sqFind` of `Mixed/SqrtSquare.lean`), `CH.rtRdH` (the plan `CH.rtFind`,
  any order): `mono_sqRdH`, `mono_rtRdH`, `sqRdH_ok`, `rtRdH_ok`; so `clsOf sqRdH C`,
  `clsOf rtRdH C` are classes on which they are total (`CX.clsOf_total`).
* **`decH`**, **`clsH`**: `decW`, then the two readings over `decW`; `decH_total`, `decH_ok`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup CPoly Biquad

open CX

namespace CH

/-- **The degree of `e` in the subterm `r`**, when `e` is homogeneous in it: `r` has degree `1`;
a sum has the degree of its two terms; a root, an exponential, a logarithm, an arctangent that
the replacements of `r` by `tp` and by `tm` leave unchanged has degree `0`. -/
def hdeg (r tp tm : UE) : UE → Option ℤ
  | .x => if UE.x = r then some 1 else some 0
  | .cst q => if UE.cst q = r then some 1 else some 0
  | .add a b => if UE.add a b = r then some 1 else
      (hdeg r tp tm a).bind fun i ↦ (hdeg r tp tm b).bind fun j ↦ if i = j then some i else none
  | .mul a b => if UE.mul a b = r then some 1 else
      (hdeg r tp tm a).bind fun i ↦ (hdeg r tp tm b).map fun j ↦ i + j
  | .neg a => if UE.neg a = r then some 1 else hdeg r tp tm a
  | .inv a => if UE.inv a = r then some 1 else (hdeg r tp tm a).map fun i ↦ -i
  | .root n a => if UE.root n a = r then some 1 else
      if repl r tp (.root n a) = .root n a ∧ repl r tm (.root n a) = .root n a then some 0
      else none
  | .exp a => if UE.exp a = r then some 1 else
      if repl r tp (.exp a) = .exp a ∧ repl r tm (.exp a) = .exp a then some 0 else none
  | .log a => if UE.log a = r then some 1 else
      if repl r tp (.log a) = .log a ∧ repl r tm (.log a) = .log a then some 0 else none
  | .atan a => if UE.atan a = r then some 1 else
      if repl r tp (.atan a) = .atan a ∧ repl r tm (.atan a) = .atan a then some 0 else none

/-- **A homogeneous expression of degree `k`**: replacing `r` by a term of value `s` times the
value of another multiplies the value by `sᵏ`. -/
lemma val_hom {E : Type*} [Field E] (x : E) (ρ : UE → E) (r tp tm : UE) (s : E) (hs0 : s ≠ 0)
    (hs : UE.val x ρ tm = s * UE.val x ρ tp) :
    ∀ (e : UE) (k : ℤ), hdeg r tp tm e = some k →
      UE.val x ρ (repl r tm e) = s ^ k * UE.val x ρ (repl r tp e)
  | .x, k, h => by
    by_cases hr : UE.x = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_neg hr, zpow_zero, one_mul]
  | .cst q, k, h => by
    by_cases hr : UE.cst q = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_neg hr, zpow_zero, one_mul]
  | .add a b, k, h => by
    by_cases hr : UE.add a b = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with hij
      obtain rfl := Option.some.inj h
      have ha := val_hom x ρ r tp tm s hs0 hs a i hi
      have hb := val_hom x ρ r tp tm s hs0 hs b j hj
      rw [← hij] at hb
      simp only [repl, if_neg hr, UE.val, ha, hb]
      ring
  | .mul a b, k, h => by
    by_cases hr : UE.mul a b = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have ha := val_hom x ρ r tp tm s hs0 hs a i hi
      have hb := val_hom x ρ r tp tm s hs0 hs b j hj
      simp only [repl, if_neg hr, UE.val, ha, hb]
      rw [zpow_add₀ hs0]
      ring
  | .neg a, k, h => by
    by_cases hr : UE.neg a = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      have ha := val_hom x ρ r tp tm s hs0 hs a k h
      simp only [repl, if_neg hr, UE.val, ha]
      ring
  | .inv a, k, h => by
    by_cases hr : UE.inv a = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have ha := val_hom x ρ r tp tm s hs0 hs a i hi
      simp only [repl, if_neg hr, UE.val, ha]
      rw [mul_inv, zpow_neg]
  | .root n a, k, h => by
    by_cases hr : UE.root n a = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      split_ifs at h with hfix
      obtain rfl := Option.some.inj h
      rw [hfix.1, hfix.2, zpow_zero, one_mul]
  | .exp a, k, h => by
    by_cases hr : UE.exp a = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      split_ifs at h with hfix
      obtain rfl := Option.some.inj h
      rw [hfix.1, hfix.2, zpow_zero, one_mul]
  | .log a, k, h => by
    by_cases hr : UE.log a = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      split_ifs at h with hfix
      obtain rfl := Option.some.inj h
      rw [hfix.1, hfix.2, zpow_zero, one_mul]
  | .atan a, k, h => by
    by_cases hr : UE.atan a = r
    · simp only [hdeg, if_pos hr] at h
      obtain rfl := Option.some.inj h
      simp only [repl, if_pos hr, zpow_one, hs]
    · simp only [hdeg, if_neg hr] at h
      split_ifs at h with hfix
      obtain rfl := Option.some.inj h
      rw [hfix.1, hfix.2, zpow_zero, one_mul]

/-- `pⁿ`. -/
def powP (p : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | n + 1 => CPoly.mul (powP p n) p

lemma P_powP {E : Type*} [Field E] [CharZero E] (y : E) (p : CPoly ℚ) :
    ∀ n : ℕ, P y (powP p n) = P y p ^ n
  | 0 => by simp only [powP, P_one, pow_zero]
  | n + 1 => by rw [powP, P_mul, P_powP y p n, pow_succ]

/-- Replacing a subterm by itself changes nothing. -/
lemma repl_self (r : UE) : ∀ e : UE, repl r r e = e
  | .x => by
    by_cases h : UE.x = r
    · simp [repl, h]
    · simp [repl, h]
  | .cst q => by
    by_cases h : UE.cst q = r
    · simp [repl, h]
    · simp [repl, h]
  | .add a b => by
    by_cases h : UE.add a b = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a, repl_self r b]
  | .mul a b => by
    by_cases h : UE.mul a b = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a, repl_self r b]
  | .neg a => by
    by_cases h : UE.neg a = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a]
  | .inv a => by
    by_cases h : UE.inv a = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a]
  | .root n a => by
    by_cases h : UE.root n a = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a]
  | .exp a => by
    by_cases h : UE.exp a = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a]
  | .log a => by
    by_cases h : UE.log a = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a]
  | .atan a => by
    by_cases h : UE.atan a = r
    · simp [repl, h]
    · simp [repl, h, repl_self r a]

/-- A root of unity is a constant. -/
lemma rou_deriv {K : Type*} [Field K] [CharZero K] [Differential K] {ζ : K} {n : ℕ}
    (hn : 0 < n) (hζ : ζ ^ n = 1) : ζ′ = 0 := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, zero_pow hn.ne'] at hζ; exact zero_ne_one hζ
  have h := congrArg (fun w ↦ w′) hζ
  simp only [Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul] at h
  have h1 : (n : K) * ζ ^ (n - 1) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hζ0)
  rw [← mul_assoc] at h
  exact (mul_eq_zero.mp h).resolve_left h1

lemma zpow_rou {K : Type*} [Field K] {ζ : K} {n : ℕ} (hζ : ζ ^ n = 1) (k : ℤ) :
    (ζ ^ k) ^ n = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]

/-- **The root `root(n, a)` of `a = bⁿ` in a homogeneous integrand, replaced by `b`**: `a` is the
`n`-th power of the polynomial `pb` in the subterm `t` (checked), the integrand is homogeneous in
the root (`hdeg`), the expression with `b` has the nodes of `e` but the root, and those of `b`;
then the decision of `D` on the expression with `b`. -/
def rtRunH (D : UE → Option Bool) (n : ℕ) (a t : UE) (pb : CPoly ℚ) (e : UE) : Option Bool :=
  (polyIn t a).bind fun pa ↦
    if (decide (0 < n) && decide (UE.root n a ∈ e.nodes) &&
        decide (CPoly.trim (powP pb n) = CPoly.trim pa) &&
        (hdeg (.root n a) (hornerT t pb) (.root n a) e).isSome &&
        (repl (.root n a) (hornerT t pb) e).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        e.nodes.all (fun s ↦ decide (s = .root n a) ||
          decide (s ∈ (repl (.root n a) (hornerT t pb) e).nodes)) &&
        (hornerT t pb).nodes.all
          (fun s ↦ decide (s ∈ (repl (.root n a) (hornerT t pb) e).nodes))) = true then
      D (repl (.root n a) (hornerT t pb) e)
    else none

set_option maxHeartbeats 800000 in
-- the root is a root of unity times `b`; the realization restricted to the expression with `b`
/-- **`rtRunH` is correct** for every correct `D`, in every realization (whatever the branch of
the root in it): the root is `ζ b` with `ζⁿ = 1`, a constant, and the integrand is `ζᵏ` times
the integrand with `b`. -/
theorem rtRunH_ok (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (a t : UE) (pb : CPoly ℚ) :
    UOK (rtRunH D n a t pb) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold rtRunH at h
  obtain ⟨pa, hpa, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hn, hr⟩, hpw⟩, hdg⟩, hsub⟩, hback⟩, hBn⟩ := hok
  have hrn : ρ (.root n a) ^ n = UE.val x ρ a := hR.1 n a hr
  have hva := polyIn_val x ρ t a pa hpa
  have hP : P (UE.val x ρ t) pa = P (UE.val x ρ t) pb ^ n := by
    rw [← P_trimQ (UE.val x ρ t) pa, ← hpw, P_trimQ, P_powP]
  have hBv : UE.val x ρ (hornerT t pb) = P (UE.val x ρ t) pb := hornerT_val x ρ t pb
  have hrn' : ρ (.root n a) ^ n = UE.val x ρ (hornerT t pb) ^ n := by rw [hrn, hva, hP, hBv]
  obtain ⟨ζ, hζ, hrζ⟩ : ∃ ζ : F', ζ ^ n = 1 ∧
      ρ (.root n a) = ζ * UE.val x ρ (hornerT t pb) := by
    by_cases hB0 : UE.val x ρ (hornerT t pb) = 0
    · refine ⟨1, one_pow n, ?_⟩
      rw [hB0, zero_pow hn.ne'] at hrn'
      rw [hB0, mul_zero]
      exact (pow_eq_zero_iff hn.ne').mp hrn'
    · refine ⟨ρ (.root n a) / UE.val x ρ (hornerT t pb), ?_, ?_⟩
      · rw [div_pow, hrn', div_self (pow_ne_zero n hB0)]
      · rw [div_mul_cancel₀ _ hB0]
  have hζ' : ζ′ = 0 := rou_deriv hn hζ
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hn.ne'] at hζ; exact zero_ne_one hζ
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hdg
  have hh := val_hom x ρ (.root n a) (hornerT t pb) (.root n a) ζ hζ0 hrζ e k hk
  rw [repl_self] at hh
  have hR' : Realizes x ρ (repl (.root n a) (hornerT t pb) e) :=
    ⟨fun k a hm ↦ hR.1 k a (hsub _ hm), fun a hm ↦ hR.2.1 a (hsub _ hm),
      fun a hm ↦ hR.2.2.1 a (hsub _ hm), fun a hm ↦ hR.2.2.2.1 a (hsub _ hm),
      fun c hm ↦ hR.2.2.2.2 c (hsub _ hm)⟩
  have hG' : Gen K' x ρ (repl (.root n a) (hornerT t pb) e) := by
    intro z
    have hxF : x ∈ adjoin K' (insert x (ρ '' {s | s ∈ (repl (.root n a) (hornerT t pb) e).nodes})) :=
      subset_adjoin K' _ (Set.mem_insert _ _)
    have hnF : ∀ s ∈ (repl (.root n a) (hornerT t pb) e).nodes,
        ρ s ∈ adjoin K' (insert x (ρ '' {s | s ∈ (repl (.root n a) (hornerT t pb) e).nodes})) :=
      fun s hs ↦ subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    refine (adjoin_le_iff.mpr ?_) (hG z)
    intro v hv
    rcases hv with hv | ⟨s, hs, hv⟩
    · rw [hv]
      exact hxF
    · rw [← hv]
      rcases hback s hs with h1 | h1
      · rw [h1, hrζ]
        obtain ⟨c, hc⟩ := hconst ζ hζ'
        rw [← hc]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (val_mem_of_nodes x ρ _ hxF (hornerT t pb) (fun m hm ↦ hnF m (hBn m hm)))
      · exact hnF s h1
  have key := hD _ ans h K' F' hC hconst x ρ hx hR' hG'
  rw [key, hh]
  have hc' : (ζ ^ k)′ = 0 := rou_deriv hn (zpow_rou hζ k)
  have hci : ((ζ ^ k)⁻¹)′ = 0 := rou_deriv hn (by rw [inv_pow, zpow_rou hζ k, inv_one])
  constructor
  · intro hv
    exact hv.const_mul _ hc'
  · intro hv
    have h3 := hv.const_mul _ hci
    rwa [inv_mul_cancel_left₀ (zpow_ne_zero k hζ0)] at h3

/-- `rtRunH` answers wherever its decider does. -/
lemma rtRunH_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (n : ℕ) (a t : UE) (pb : CPoly ℚ)
    (e : UE) (he : (rtRunH D₁ n a t pb e).isSome = true) :
    (rtRunH D₂ n a t pb e).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
  unfold rtRunH at hv
  obtain ⟨pa, hpa, hv⟩ := Option.bind_eq_some_iff.mp hv
  split_ifs at hv with hok
  have h2 := hd _ (Option.isSome_iff_exists.mpr ⟨v, hv⟩)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h2
  refine Option.isSome_iff_exists.mpr ⟨w, ?_⟩
  unfold rtRunH
  refine Option.bind_eq_some_iff.mpr ⟨pa, hpa, ?_⟩
  rw [if_pos hok]
  exact hw

/-- **The reading for a square root**: `rtRunH` with the plan of `sqFind` (a square root of `e`
whose radicand is the square of a polynomial in one of its nodes, or in `x`). -/
def sqRdH (D : UE → Option Bool) (e : UE) : Option Bool :=
  (sqFind e).bind fun p ↦ rtRunH D 2 p.1 p.2.1 p.2.2 e

/-- **`sqRdH` answers wherever its decider does.** -/
lemma mono_sqRdH : Mono sqRdH := by
  intro D₁ D₂ hd e he
  unfold sqRdH at he ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨p, hp, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    (rtRunH_dom hd 2 p.1 p.2.1 p.2.2 e (Option.isSome_iff_exists.mpr ⟨v, hv⟩))
  exact Option.isSome_iff_exists.mpr ⟨w, Option.bind_eq_some_iff.mpr ⟨p, hp, hw⟩⟩

/-- **Every answer of `sqRdH D` is the decision**, for a correct decider `D`. -/
lemma sqRdH_ok {D : UE → Option Bool} (hD : UOK D) : UOK (sqRdH D) := by
  intro e ans h
  unfold sqRdH at h
  obtain ⟨p, -, hp⟩ := Option.bind_eq_some_iff.mp h
  exact rtRunH_ok D hD 2 p.1 p.2.1 p.2.2 e ans hp

/-! ### Roots of any order: the plan (not trusted; `rtRunH` checks `bⁿ = a`) -/

/-- An `n`-th root of a small natural number. -/
def natRoot (n a : ℕ) : Option ℕ := (List.range (min a 1000 + 2)).find? fun r ↦ r ^ n = a

/-- A rational `n`-th root. -/
def ratRootN (n : ℕ) (q : ℚ) : Option ℚ :=
  if q < 0 then
    (if n % 2 = 1 then
      (natRoot n q.num.natAbs).bind fun u ↦ (natRoot n q.den).map fun d ↦ -((u : ℚ) / d)
    else none)
  else (natRoot n q.num.natAbs).bind fun u ↦ (natRoot n q.den).map fun d ↦ (u : ℚ) / d

/-- An `n`-th root of a polynomial, coefficient by coefficient from the top. -/
def polyRootN (n : ℕ) (p : CPoly ℚ) : Option (CPoly ℚ) :=
  let p := CPoly.trim p
  if n = 0 ∨ p.length = 0 ∨ (p.length - 1) % n ≠ 0 then none else
  let d := (p.length - 1) / n
  (ratRootN n (p.getD (n * d) 0)).bind fun bm ↦
    if bm = 0 then none else
    let b0 : CPoly ℚ := List.replicate d 0 ++ [bm]
    let b := (List.range d).foldl (fun (b : CPoly ℚ) i ↦
      b.set (d - (i + 1)) ((p.getD (n * d - (i + 1)) 0 - (powP b n).getD (n * d - (i + 1)) 0) /
        (n * bm ^ (n - 1)))) b0
    if CPoly.trim (powP b n) = p then some b else none

/-- **The plan**: a root of `e` whose radicand is the `n`-th power of a polynomial of positive
degree in one of its nodes, or in `x`. -/
def rtFind (e : UE) : Option (ℕ × UE × UE × CPoly ℚ) :=
  e.nodes.findSome? fun s ↦
    match s with
    | .root n a => (UE.x :: a.nodes).findSome? fun t ↦
        (polyIn t a).bind fun pa ↦ (polyRootN n pa).bind fun pb ↦
          if 2 ≤ (CPoly.trim pb).length then some (n, a, t, pb) else none
    | _ => none

/-- **The reading for a root of any order**: `rtRunH` with the plan of `rtFind`. -/
def rtRdH (D : UE → Option Bool) (e : UE) : Option Bool :=
  (rtFind e).bind fun p ↦ rtRunH D p.1 p.2.1 p.2.2.1 p.2.2.2 e

/-- **`rtRdH` answers wherever its decider does.** -/
lemma mono_rtRdH : Mono rtRdH := by
  intro D₁ D₂ hd e he
  unfold rtRdH at he ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨p, hp, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    (rtRunH_dom hd p.1 p.2.1 p.2.2.1 p.2.2.2 e (Option.isSome_iff_exists.mpr ⟨v, hv⟩))
  exact Option.isSome_iff_exists.mpr ⟨w, Option.bind_eq_some_iff.mpr ⟨p, hp, hw⟩⟩

/-- **Every answer of `rtRdH D` is the decision**, for a correct decider `D`. -/
lemma rtRdH_ok {D : UE → Option Bool} (hD : UOK D) : UOK (rtRdH D) := by
  intro e ans h
  unfold rtRdH at h
  obtain ⟨p, -, hp⟩ := Option.bind_eq_some_iff.mp h
  exact rtRunH_ok D hD p.1 p.2.1 p.2.2.1 p.2.2.2 e ans hp

end CH

/-- `decW`, then the root of a perfect power in a homogeneous integrand (a square root with the
plan of `sqFind`, a root of any order with the plan of `CH.rtFind`) followed by `decW`. -/
def decH : UE → Option Bool := orC decW (orC (CH.sqRdH decW) (CH.rtRdH decW))

/-- **The class of `decH`**: `clsW`, or the checks of `CH.sqRdH` or `CH.rtRdH` with the
expression read (the root replaced by `b`) in `clsW`. -/
def clsH (e : UE) : Bool := clsW e || (clsOf CH.sqRdH clsW e || clsOf CH.rtRdH clsW e)

theorem decH_total (e : UE) (h : clsH e = true) : (decH e).isSome = true :=
  orC_total decW_total
    (orC_total (clsOf_total CH.mono_sqRdH decW_total) (clsOf_total CH.mono_rtRdH decW_total)) e h

/-- **Every answer of `decH` is the decision.** -/
theorem decH_ok : UOK decH :=
  orC_ok decW_ok (orC_ok (CH.sqRdH_ok decW_ok) (CH.rtRdH_ok decW_ok))

end Uni
