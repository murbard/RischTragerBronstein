import RischTragerBronstein.Mixed.UnifiedMobRad

/-!
# A radical of `c ∏ qᵢ^{eᵢ}` read as a radical of a Möbius transformation

`y = root(a, n)`, `a = N/D`. For polynomials `r₀`, `r₁`, `sn`, `sd` with
`N r₁ sdⁿ = D r₀ snⁿ`, the element `w = y sd/sn` satisfies `wⁿ = r₀/r₁` and generates the same
field: the expression with `y ↦ root(r₀/r₁, n) sn/sd` has the radical `root(r₀/r₁, n)`
(**`uDecideRQ_spec`**, any decider `D` in the shape of `uDecideS_spec`; the proof of
`uDecideRN_spec` with a rational radicand). When `r₀/r₁` is a Möbius transformation
(`∛(x (x − 1)²) = (x − 1) ∛(x/(x − 1))`), `uDecideMob` decides the new expression with
`w = ∛(x/(x − 1))` as the variable, `x = w³/(w³ − 1)`: a rational integrand
(**`uDecideRQM_spec`**). The data `r₀`, `r₁`, `sn`, `sd` are computed by the library from the
rational roots of `N` and `D` (`RQ.mobNorm`, untrusted: the identity is checked).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The radicand `r₀/r₁`. -/
def rqRad (r₀ r₁ : CPoly ℚ) : UE := .mul (ofPolyU r₀) (.inv (ofPolyU r₁))

/-- The new radical and the factor: `y = root(r₀/r₁, n) · sn/sd`. -/
def rqT (n : ℕ) (r₀ r₁ sn sd : CPoly ℚ) : UE :=
  .mul (.root n (rqRad r₀ r₁)) (.mul (ofPolyU sn) (.inv (ofPolyU sd)))

lemma rqRad_nodes (r₀ r₁ : CPoly ℚ) : (rqRad r₀ r₁).nodes = [] := by
  simp [rqRad, UE.nodes, ofPolyU_nodes]

/-- **The decision after the normalization of the radical `root(a, n)`** to `root(r₀/r₁, n)`,
`a = N/D`, `N r₁ sdⁿ = D r₀ snⁿ`. -/
def uDecideRQ (D : UE → Option Bool) (n : ℕ) (r₀ r₁ sn sd : CPoly ℚ) (a e : UE) :
    Option Bool :=
  (ratOf a).bind fun ND ↦
    (rnSig (.root n a) (rqT n r₀ r₁ sn sd) e).bind fun e' ↦
      if decide (0 < n) && !CPoly.isZero ND.2 && !CPoly.isZero r₁ && !CPoly.isZero sn &&
          !CPoly.isZero sd &&
          CPoly.isZero (CPoly.sub (CPoly.mul (CPoly.mul ND.1 r₁) (cpowN sd n))
            (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) &&
          e.nodes.all (fun m ↦ decide (m = .root n a)) && decide (UE.root n a ∈ e.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = .root n (rqRad r₀ r₁))) &&
          decide (UE.root n (rqRad r₀ r₁) ∈ e'.nodes) then
        D e'
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the new radical
/-- **`uDecideRQ` is correct**, for every decider correct in the shape of `uDecideS_spec`. -/
theorem uDecideRQ_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (n : ℕ) (r₀ r₁ sn sd : CPoly ℚ) (a e : UE) (ans : Bool)
    (h : uDecideRQ D n r₀ r₁ sn sd a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRQ at h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hD0⟩, hr10⟩, hsn0⟩, hsd0⟩, hid⟩, hen⟩, hmem⟩, he'n⟩, hmem'⟩ := hchk
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 := fun q hq ↦
    P_ne_zero hC x hx q hq
  have hA : UE.val x ρ a = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a ND hND
  obtain ⟨r, hr⟩ : ∃ r : E, r = ρ (.root n a) := ⟨_, rfl⟩
  have hrn : r ^ n = P x ND.1 / P x ND.2 := by rw [hr, ← hA]; exact hR.1 n a hmem
  have hPD := hP _ hD0
  have hPr1 := hP _ hr10
  have hPsn := hP _ hsn0
  have hPsd := hP _ hsd0
  have hidP : P x ND.1 * P x r₁ * P x sd ^ n = P x ND.2 * (P x r₀ * P x sn ^ n) := by
    have h0 := (CPoly.isZero_iff _).mp hid
    have : P x (CPoly.sub (CPoly.mul (CPoly.mul ND.1 r₁) (cpowN sd n))
        (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) = 0 := by unfold P; rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_mul, P_mul, P_cpowN, P_cpowN] at this
    exact sub_eq_zero.mp this
  obtain ⟨w, hw⟩ : ∃ w : E, w = r * P x sd / P x sn := ⟨_, rfl⟩
  have hwn : w ^ n = P x r₀ * (P x r₁)⁻¹ := by
    rw [hw, div_pow, mul_pow, hrn]
    have hsnn : P x sn ^ n ≠ 0 := pow_ne_zero _ hPsn
    rw [div_mul_eq_mul_div, div_div, div_eq_iff (mul_ne_zero hPD hsnn), ← div_eq_mul_inv,
      div_mul_eq_mul_div, eq_div_iff hPr1]
    linear_combination hidP
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ w := ⟨_, rfl⟩
  have hvP : ∀ q : CPoly ℚ, UE.val x ρ' (ofPolyU q) = P x q := fun q ↦ ofPolyU_val x ρ' q
  have ht : UE.val x ρ' (rqT n r₀ r₁ sn sd) = ρ (.root n a) := by
    show ρ' _ * (UE.val x ρ' (ofPolyU sn) * (UE.val x ρ' (ofPolyU sd))⁻¹) = _
    rw [hvP, hvP, hρ', ← hr, hw]
    field_simp
  have hval : UE.val x ρ' e' = UE.val x ρ e := rnSig_val x ρ ρ' _ _ ht e e' he'
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun q hn' ↦ ?_⟩
    · have := he'n _ hn'
      injection this with h1 h2
      subst h1 h2
      show ρ' _ ^ k = UE.val x ρ' (ofPolyU r₀) * (UE.val x ρ' (ofPolyU r₁))⁻¹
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
    rintro v (rfl | ⟨m, hm, rfl⟩)
    · exact hxM
    · rw [hen m hm, ← hr]
      have : r = w * P x sn / P x sd := by rw [hw]; field_simp
      rw [this]
      exact div_mem (mul_mem hwM (hqM sn)) (hqM sd)
  have key := hD e' ans h Kc E hC hconst x ρ' hx hR' hG'
  rw [hval] at key
  exact key

/-! ### The data, from the rational roots (untrusted) -/

namespace RQ

/-- `(x − α)ᵏ`. -/
def linPow (α : ℚ) (k : ℕ) : CPoly ℚ := cpowN [-α, 1] k

/-- The multiplicity of the root `α` of `p ≠ 0` (at most `bound`). -/
def mult (p : CPoly ℚ) (α : ℚ) : ℕ → ℕ
  | 0 => 0
  | b + 1 =>
    let qr := CPoly.divMod p [-α, 1]
    if CPoly.isZero qr.2 && !CPoly.isZero p then mult (trim qr.1) α b + 1 else 0

/-- `p = c ∏ (x − α)^{m_α}` over `ℚ`: the constant and the roots with their multiplicities. -/
def splitQ (p : CPoly ℚ) : Option (ℚ × List (ℚ × ℕ)) :=
  let p := trim p
  if p.isEmpty then none else
  let rs := (CPoly.ratRootsF p).map fun α ↦ (α, mult p α p.length)
  let deg : ℕ := (rs.map fun r ↦ r.2).sum
  if deg + 1 = p.length then some (CPoly.lead p, rs) else none

/-- **The normalization data** `(r₀, r₁, sn, sd)` for `root(N/D, n)`: the exponent `e` of each
rational root replaced by `e' ≡ e (mod n)` with `|e'| ≤ n/2`; only when `r₀/r₁` is a Möbius
transformation and something changes. -/
def mobNorm (n : ℕ) (N D : CPoly ℚ) : Option (CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ) := do
  if n < 2 then none
  let (cN, rN) ← splitQ N
  let (cD, rD) ← splitQ D
  let roots := (rN.map (·.1) ++ rD.map (·.1)).dedup
  let mOf (l : List (ℚ × ℕ)) (α : ℚ) : ℤ := (((l.find? (·.1 = α)).map (·.2)).getD 0 : ℕ)
  let ex : List (ℚ × ℤ) := roots.map fun α ↦ (α, mOf rN α - mOf rD α)
  let nz : ℤ := n
  let red : List (ℚ × ℤ × ℤ) := ex.map fun ae ↦
    let m := ae.2 % nz
    let e' := if 2 * m > nz then m - nz else m
    (ae.1, e', (ae.2 - e') / nz)
  if red.any (fun t ↦ t.2.1.natAbs > 1) then none
  if red.all (fun t ↦ t.2.2 = 0) then none
  let prodP (l : List (ℚ × ℕ)) : CPoly ℚ :=
    l.foldl (fun acc ak ↦ CPoly.mul acc (linPow ak.1 ak.2)) [1]
  let r₀ := trim (CPoly.smul (cN / cD) (prodP ((red.filter (·.2.1 > 0)).map fun t ↦ (t.1, 1))))
  let r₁ := trim (prodP ((red.filter (·.2.1 < 0)).map fun t ↦ (t.1, 1)))
  if r₀.length > 2 ∨ r₁.length > 2 ∨ (r₀.length ≤ 1 ∧ r₁.length ≤ 1) then none
  let sn := trim (prodP ((red.filter (·.2.2 > 0)).map fun t ↦ (t.1, t.2.2.toNat)))
  let sd := trim (prodP ((red.filter (·.2.2 < 0)).map fun t ↦ (t.1, (-t.2.2).toNat)))
  pure (r₀, r₁, sn, sd)

end RQ

/-- **The run with the library's data**: the one radical `root(a, n)` of `e`. -/
def uDecideRQA (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    (ratOf a).bind fun ND ↦ (RQ.mobNorm n ND.1 ND.2).bind fun c ↦
      uDecideRQ D n c.1 c.2.1 c.2.2.1 c.2.2.2 a e
  | _ => none

theorem uDecideRQA_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : uDecideRQA D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRQA at h
  split at h
  · obtain ⟨ND, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact uDecideRQ_spec D hD _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **A radical of `c ∏ qᵢ^{eᵢ}` with a Möbius normal form, decided by `uDecideMob`.** -/
def uDecideRQM (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  uDecideRQA (uDecideMob search cert) e

/-- **`uDecideRQM` is correct** (the shape of `uDecideS_spec`), for every search and every
certificate function. -/
theorem uDecideRQM_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideRQM search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRQA_spec (uDecideMob search cert)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideMob_spec search cert e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
