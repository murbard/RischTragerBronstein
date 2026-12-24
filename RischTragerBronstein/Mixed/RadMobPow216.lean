import RischTragerBronstein.Mixed.UnifiedRadMobQ

/-!
# A radical of `c ∏ qᵢ^{eᵢ}` read as a power of a radical of a Möbius transformation (a216)

`y = root(a, n)`, `a = N/D`. `RQ.mobNorm` (a97) reads `y` as `root(r₀/r₁, n) · sn/sd` when the
exponents reduced modulo `n` are `±1`: `∛(x (x − 1)²) = (x − 1) ∛(x/(x − 1))`. Survey194 w191,
`⁵√(x³ (x − 1)²)/(x + 1)`, has the exponents `3, 2 ≡ ∓2 (mod 5)`: the curve `y⁵ = x³(x − 1)²` has
genus 0, but `y` is `x · w²` for `w = ⁵√((x − 1)/x)`, the **square** of a radical of a Möbius
transformation, and no route read it.

For polynomials `r₀`, `r₁`, `sn`, `sd` and exponents `j`, `u`, `v` with
`N r₁ʲ sdⁿ = D r₀ʲ snⁿ` and `j u = 1 + v n`, the element
`w = (y sd/sn)ᵘ / (r₀/r₁)ᵛ` of the field satisfies `wⁿ = r₀/r₁` and `wʲ sn/sd = y`, so it
generates the same field: the expression with `y ↦ root(r₀/r₁, n)ʲ sn/sd` has the one radical
`root(r₀/r₁, n)` (**`uDecideRQJ_spec`**, any decider `D` in the shape of `uDecideS_spec`).
When `r₀/r₁` is a Möbius transformation, `uDecideMob` decides the new expression with `w` as
the variable: a rational integrand (**`uDecideRQJM_spec`**). The data are computed from the
rational roots of `N` and `D` (`RQ.mobNormJ`, untrusted: the identities are checked).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `aᵏ` as a product (`1` for `k = 0`). -/
def rqPow (a : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => if k = 0 then a else .mul (rqPow a k) a

lemma rqPow_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (a : UE) :
    ∀ k : ℕ, UE.val x ρ (rqPow a k) = UE.val x ρ a ^ k
  | 0 => by simp [rqPow, UE.val]
  | k + 1 => by
    unfold rqPow
    split_ifs with hk
    · subst hk; simp
    · rw [pow_succ, ← rqPow_val x ρ a k]; rfl

/-- The new radical, its power and the factor: `y = root(r₀/r₁, n)ʲ · sn/sd`. -/
def rqTJ (n j : ℕ) (r₀ r₁ sn sd : CPoly ℚ) : UE :=
  .mul (rqPow (.root n (rqRad r₀ r₁)) j) (.mul (ofPolyU sn) (.inv (ofPolyU sd)))

/-- **The decision after the normalization of the radical `root(a, n)`** to a power of
`root(r₀/r₁, n)`: `a = N/D`, `N r₁ʲ sdⁿ = D r₀ʲ snⁿ`, `j u = 1 + v n`. -/
def uDecideRQJ (D : UE → Option Bool) (n j u v : ℕ) (r₀ r₁ sn sd : CPoly ℚ) (a e : UE) :
    Option Bool :=
  (ratOf a).bind fun ND ↦
    (rnSig (.root n a) (rqTJ n j r₀ r₁ sn sd) e).bind fun e' ↦
      if decide (0 < n) && decide (j * u = 1 + v * n) &&
          !CPoly.isZero ND.2 && !CPoly.isZero r₀ && !CPoly.isZero r₁ && !CPoly.isZero sn &&
          !CPoly.isZero sd &&
          CPoly.isZero (CPoly.sub (CPoly.mul (CPoly.mul ND.1 (cpowN r₁ j)) (cpowN sd n))
            (CPoly.mul ND.2 (CPoly.mul (cpowN r₀ j) (cpowN sn n)))) &&
          e.nodes.all (fun m ↦ decide (m = .root n a)) && decide (UE.root n a ∈ e.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = .root n (rqRad r₀ r₁))) &&
          decide (UE.root n (rqRad r₀ r₁) ∈ e'.nodes) then
        D e'
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The algebra of the new radical: `Tⁿ = Mʲ`, `j u = 1 + v n`, `w = Tᵘ/Mᵛ`; then `wⁿ = M` and
`wʲ = T`. -/
lemma rqj_alg {F : Type*} [Field F] {T M : F} (hM : M ≠ 0) {n j u v : ℕ}
    (hT : T ^ n = M ^ j) (huv : j * u = 1 + v * n) :
    (T ^ u / M ^ v) ^ n = M ∧ (T ^ u / M ^ v) ^ j = T := by
  have hMv : M ^ v ≠ 0 := pow_ne_zero _ hM
  have e1 : (T ^ u) ^ n = M * (M ^ v) ^ n := by
    calc (T ^ u) ^ n = (T ^ n) ^ u := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = M ^ (j * u) := by rw [hT, ← pow_mul]
      _ = M * (M ^ v) ^ n := by rw [huv, pow_add, pow_one, pow_mul]
  have e2 : (T ^ u) ^ j = T * (M ^ v) ^ j := by
    calc (T ^ u) ^ j = T ^ (j * u) := by rw [← pow_mul, mul_comm]
      _ = T * (T ^ n) ^ v := by rw [huv, pow_add, pow_one, mul_comm v n, pow_mul]
      _ = T * (M ^ v) ^ j := by rw [hT, ← pow_mul, ← pow_mul, mul_comm j v]
  constructor
  · rw [div_pow, e1, mul_div_assoc, div_self (pow_ne_zero _ hMv), mul_one]
  · rw [div_pow, e2, mul_div_assoc, div_self (pow_ne_zero _ hMv), mul_one]

set_option maxHeartbeats 1600000 in
-- the new radical
/-- **`uDecideRQJ` is correct**, for every decider correct in the shape of `uDecideS_spec`. -/
theorem uDecideRQJ_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (n j u v : ℕ) (r₀ r₁ sn sd : CPoly ℚ) (a e : UE) (ans : Bool)
    (h : uDecideRQJ D n j u v r₀ r₁ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRQJ at h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, huv⟩, hD0⟩, hr00⟩, hr10⟩, hsn0⟩, hsd0⟩, hid⟩, hen⟩, hmem⟩, he'n⟩, hmem'⟩ :=
    hchk
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 := fun q hq ↦
    P_ne_zero hC x hx q hq
  have hA : UE.val x ρ a = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a ND hND
  obtain ⟨r, hr⟩ : ∃ r : E, r = ρ (.root n a) := ⟨_, rfl⟩
  have hrn : r ^ n = P x ND.1 / P x ND.2 := by rw [hr, ← hA]; exact hR.1 n a hmem
  have hPD := hP _ hD0
  have hPr0 := hP _ hr00
  have hPr1 := hP _ hr10
  have hPsn := hP _ hsn0
  have hPsd := hP _ hsd0
  have hidP : P x ND.1 * P x r₁ ^ j * P x sd ^ n = P x ND.2 * (P x r₀ ^ j * P x sn ^ n) := by
    have h0 := (CPoly.isZero_iff _).mp hid
    have : P x (CPoly.sub (CPoly.mul (CPoly.mul ND.1 (cpowN r₁ j)) (cpowN sd n))
        (CPoly.mul ND.2 (CPoly.mul (cpowN r₀ j) (cpowN sn n)))) = 0 := by
      unfold P; rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_mul, P_mul, P_cpowN, P_cpowN, P_cpowN, P_cpowN] at this
    exact sub_eq_zero.mp this
  -- `M = r₀/r₁`, `T = y sd/sn`, `Tⁿ = Mʲ`
  obtain ⟨M, hMdef⟩ : ∃ M : E, M = P x r₀ * (P x r₁)⁻¹ := ⟨_, rfl⟩
  have hM0 : M ≠ 0 := by rw [hMdef]; exact mul_ne_zero hPr0 (inv_ne_zero hPr1)
  obtain ⟨T, hTdef⟩ : ∃ T : E, T = r * P x sd / P x sn := ⟨_, rfl⟩
  have hTn : T ^ n = M ^ j := by
    rw [hTdef, hMdef, div_pow, mul_pow, hrn, mul_pow, inv_pow]
    have hsnn : P x sn ^ n ≠ 0 := pow_ne_zero _ hPsn
    have hr1j : P x r₁ ^ j ≠ 0 := pow_ne_zero _ hPr1
    rw [div_mul_eq_mul_div, div_div, div_eq_iff (mul_ne_zero hPD hsnn), ← div_eq_mul_inv,
      div_mul_eq_mul_div, eq_div_iff hr1j]
    linear_combination hidP
  obtain ⟨w, hw⟩ : ∃ w : E, w = T ^ u / M ^ v := ⟨_, rfl⟩
  obtain ⟨hwn', hwj'⟩ := rqj_alg hM0 hTn huv
  have hwn : w ^ n = P x r₀ * (P x r₁)⁻¹ := by rw [hw, hwn', hMdef]
  have hwj : w ^ j = r * P x sd / P x sn := by rw [hw, hwj', hTdef]
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ w := ⟨_, rfl⟩
  have hvP : ∀ q : CPoly ℚ, UE.val x ρ' (ofPolyU q) = P x q := fun q ↦ ofPolyU_val x ρ' q
  have hrw : r = w ^ j * P x sn / P x sd := by rw [hwj]; field_simp
  have ht : UE.val x ρ' (rqTJ n j r₀ r₁ sn sd) = ρ (.root n a) := by
    change UE.val x ρ' (rqPow (.root n (rqRad r₀ r₁)) j) *
      (UE.val x ρ' (ofPolyU sn) * (UE.val x ρ' (ofPolyU sd))⁻¹) = _
    rw [rqPow_val, hvP, hvP, ← hr, hrw]
    change ρ' _ ^ j * (P x sn * (P x sd)⁻¹) = _
    rw [hρ']
    field_simp
  have hval : UE.val x ρ' e' = UE.val x ρ e := rnSig_val x ρ ρ' _ _ ht e e' he'
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun q hn' ↦ ?_⟩
    · have := he'n _ hn'
      injection this with h1 h2
      subst h1 h2
      change ρ' _ ^ k = UE.val x ρ' (ofPolyU r₀) * (UE.val x ρ' (ofPolyU r₁))⁻¹
      rw [hvP, hvP, hρ']
      exact hwn
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
    · cases he'n _ hn'
  have hG' : Gen Kc x ρ' e' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hxM : x ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    have hwM : w ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨_, hmem', by rw [hρ']⟩)
    have hqM : ∀ q : CPoly ℚ, P x q ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) := by
      intro q
      rw [← hvP q]
      exact val_mem_of_nodes x ρ' _ hxM (ofPolyU q) (by rw [ofPolyU_nodes]; intro n hn; cases hn)
    rintro v' (rfl | ⟨m, hm, rfl⟩)
    · exact hxM
    · rw [hen m hm, ← hr, hrw]
      exact div_mem (mul_mem (pow_mem hwM j) (hqM sn)) (hqM sd)
  have key := hD e' ans h Kc E hC hconst x ρ' hx hR' hG'
  rw [hval] at key
  exact key

/-! ### The data, from the rational roots (untrusted) -/

namespace RQ

/-- The least `u ≥ 1` with `j u ≡ 1 (mod n)` and `v = (j u − 1)/n` (`none` when `j` is not
invertible modulo `n`). -/
def invMod (n j : ℕ) : Option (ℕ × ℕ) :=
  ((List.range n).map (· + 1)).findSome? fun u ↦
    if (j * u) % n = 1 % n ∧ 1 ≤ j * u then some (u, (j * u - 1) / n) else none

/-- **The normalization data** `(j, u, v, r₀, r₁, sn, sd)` for `root(N/D, n)`: the exponent `e`
of each rational root written `e = e' + n q` with `0 ≤ e' < n`; the nonzero residues must be
`j` at one root `α` and `n − j` at one root `β` (or `j` at one root only), `2 ≤ j`, `j` prime
to `n`. Then `r₀ = cᵘ (x − α)`, `r₁ = x − β` (`c` the constant of `N/D`), and
`sn/sd = c^{−v} (x − β) ∏ (x − γ)^{q_γ}`. -/
def mobNormJ (n : ℕ) (N D : CPoly ℚ) :
    Option (ℕ × ℕ × ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ) := do
  if n < 3 then none
  let (cN, rN) ← splitQ N
  let (cD, rD) ← splitQ D
  if cD = 0 ∨ cN = 0 then none
  let c : ℚ := cN / cD
  let roots := (rN.map (·.1) ++ rD.map (·.1)).dedup
  let mOf (l : List (ℚ × ℕ)) (α : ℚ) : ℤ := (((l.find? (·.1 = α)).map (·.2)).getD 0 : ℕ)
  let nz : ℤ := n
  -- (root, residue in [0, n), quotient)
  let red : List (ℚ × ℤ × ℤ) := roots.map fun α ↦
    let e := mOf rN α - mOf rD α
    let m := e % nz
    (α, m, (e - m) / nz)
  let nzr := red.filter (·.2.1 ≠ 0)
  let (α, jz, _) ← nzr.head?
  let j := jz.toNat
  if j < 2 then none
  let (u, v) ← invMod n j
  -- the other nonzero residue, if any: `n − j`, at one root
  let rest := nzr.drop 1
  let β? : Option ℚ ← match rest with
    | [] => some none
    | [(β, m, _)] => if m = nz - jz then some (some β) else none
    | _ => none
  let prodP (l : List (ℚ × ℕ)) : CPoly ℚ :=
    l.foldl (fun acc ak ↦ CPoly.mul acc (linPow ak.1 ak.2)) [1]
  -- the quotients: for `β` the exponent is `−j + n (q + 1)`
  let quo : List (ℚ × ℤ) := red.map fun t ↦
    (t.1, if some t.1 = β? then t.2.2 + 1 else t.2.2)
  let cu : ℚ := c ^ u
  let cv : ℚ := c ^ v
  let r₀ := trim (CPoly.smul cu [-α, 1])
  let r₁ := match β? with
    | some β => [-β, 1]
    | none => [1]
  let sn := trim (prodP ((quo.filter (·.2 > 0)).map fun t ↦ (t.1, t.2.toNat)))
  let sd := trim (CPoly.smul cv (prodP ((quo.filter (·.2 < 0)).map fun t ↦ (t.1, (-t.2).toNat))))
  pure (j, u, v, r₀, r₁, sn, sd)

end RQ

/-- **The run with the library's data**: the one radical `root(a, n)` of `e`. -/
def uDecideRQJA (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    (ratOf a).bind fun ND ↦ (RQ.mobNormJ n ND.1 ND.2).bind fun c ↦
      uDecideRQJ D n c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 a e
  | _ => none

theorem uDecideRQJA_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : uDecideRQJA D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRQJA at h
  split at h
  · obtain ⟨ND, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact uDecideRQJ_spec D hD _ _ _ _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **A radical of `c ∏ qᵢ^{eᵢ}` that is a power of a radical of a Möbius transformation times
a rational function, decided by `uDecideMob`.** -/
def uDecideRQJM (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  uDecideRQJA (uDecideMob search cert) e

/-- **`uDecideRQJM` is correct** (the shape of `uDecideS_spec`), for every search and every
certificate function. -/
theorem uDecideRQJM_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideRQJM search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRQJA_spec (uDecideMob search cert)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideMob_spec search cert e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
