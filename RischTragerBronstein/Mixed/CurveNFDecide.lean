import RischTragerBronstein.Mixed.UnifiedKK
import RischTragerBronstein.Mixed.ConstPieceE
import RischTragerBronstein.Mixed.KumFastG
import RischTragerBronstein.Mixed.UnifiedConstPow

/-!
# Genus ≥ 1 Hyperelliptic and Superelliptic Curves over Algebraic Number Fields `ℚ(κ)`

This module constructs a computable, unconditionally sound (`Uni.UOK`) decider `Uni.uDecideCurveNF`
for integrands on non-binomial algebraic curves `yⁿ = p(x)` (`n ≥ 2`, `p ∈ ℚ(κ)[x]` squarefree of
positive degree, where `κ = ᵐ√c` is an algebraic constant) in `ℚ(κ)(x, y)`:

1. **Normalizer over `F = NFC.NF M₀`** (`normCurveNF`, `normCurveNF_val`): normalizes any rational
   unified expression in `x`, `rκ`, and `y = ⁿ√a₀` into `(A, D)` representing
   `∑_{j < n} (Aⱼ(x) / D(x)) yʲ` modulo `yⁿ = p(x)`, with general inversion in
   `F(x)[Y] / (Yⁿ − p(x))` proposed by extended Euclidean division over `GFrac F` and verified by a
   polynomial multiplication check (`invModYOK`), followed by verified common-factor reduction
   (`reduceADNF`).
2. **Finite constant-extension transfer** (`exists_nf_ext`): given any differential field `(K', F')`
   with constant field `K'`, an embedding `ι₀ : NF M₀ →+* K'`, and a finite number-field extension
   `j₀ : NF M₀ →+* NF M` (`θ₀ ∈ NF M` a root of `M₀`), constructs a finite algebraic differential
   extension `E' = AdjoinRoot g` of `F'` together with `ι_M : NF M →+* constants E'` extending `ι₀`,
   preserving `HasElementaryIntegral` (`hasElementaryIntegral_elementary_iff`) and field generation
   `(constants E')⟮x', y'⟯ = E'`.
3. **Three certified decision routes** for each irreducible factor `M₀` of `Xᵐ − c`:
   - `curveNFFast`: fast residue-free route directly over `NF M₀` via
     `Differential.super_decides_pow_gen` when `D ∣ pᵏ` and `n ∤ j · deg p` (`< 1 ms`, no field
     extension or prime search: e.g. `1/√(x³ + √2 x + 1)`, `(x + √2)/√(x³ + √2 x + 1)`).
   - `curveNFPts`: full `gcd(n, deg p) = 1` Jacobian torsion + pseudo-elliptic logarithmic route via
     `Sup.superFrontPtsG` (`Sup.superFrontPts_spec`) and `torsOracleF` (`PF.hintT`) over a
     pole-splitting extension `NF M ⊇ NF M₀` built via `NFC.extStep` (e.g.
     `(√2 x + 3)/(x √(x³ + 2 x² + 2√2 x + 1))` elementary via order-3 torsion,
     `(√2 x + 1)/(x √(x³ + 2 x² + 2√2 x + 1))` non-elementary).
   - `curveNFMob`: full `n ∣ deg p` Möbius branch-point route via `Sup.superFrontMobF`
     (`Sup.superFrontMob_spec`) over `NF M ⊇ NF M₀` adjoining a branch root `e₀` of `p` (e.g.
     `1/√(x⁴ + √2 x + 1)`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Uni.CurveNF

open CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Sup GenAnti Biquad Uni UE

/-! ### Helper lemmas on `NFC.NF M` -/

section NFHelpers

lemma nf_gen_root (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] :
    aeval (NFC.mk M [0, 1]) (toPoly M) = 0 := by
  apply NFC.toAR_injective M
  rw [NFC.toAR_zero]
  change (NFC.toARHom M) (aeval (NFC.mk M [0, 1]) (toPoly M)) = 0
  rw [NFC.aeval_ringHom_rat (NFC.toARHom M)]
  have hgen : (NFC.toARHom M) (NFC.mk M [0, 1]) = AdjoinRoot.root (toPoly M) := by
    change NFC.toAR M (NFC.mk M [0, 1]) = _
    rw [NFC.toAR_mk]
    have hX : toPoly ([0, 1] : CPoly ℚ) = X := by simp [CPoly.toPoly]
    rw [hX]; rfl
  rw [hgen, aeval_def]
  exact AdjoinRoot.eval₂_root (toPoly M)

lemma nf_aeval_gen (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (c : NF M) :
    aeval (NFC.mk M [0, 1]) (toPoly c.1) = c := by
  apply NFC.toAR_injective M
  change (NFC.toARHom M) (aeval (NFC.mk M [0, 1]) (toPoly c.1)) = NFC.toAR M c
  rw [NFC.aeval_ringHom_rat (NFC.toARHom M)]
  have hgen : (NFC.toARHom M) (NFC.mk M [0, 1]) = AdjoinRoot.root (toPoly M) := by
    change NFC.toAR M (NFC.mk M [0, 1]) = _
    rw [NFC.toAR_mk]
    have hX : toPoly ([0, 1] : CPoly ℚ) = X := by simp [CPoly.toPoly]
    rw [hX]; rfl
  rw [hgen]
  exact AdjoinRoot.aeval_eq (toPoly c.1)

end NFHelpers

/-! ### Finite constant-extension transfer from `NF M₀` to `NF M` -/

section Transfer

universe u

set_option maxHeartbeats 3200000 in
/-- Given `(K', F')` with constant field `K'`, `F' = K'(x, y)`, `ι₀ : NF M₀ →+* K'`, and a finite
extension `NF M` containing a root `θ₀` of `M₀`, there is a finite differential extension `E'` of
`F'` and `ι_M : NF M →+* constants E'` extending `ι₀` along `j₀ := nfHom M₀ θ₀ hθ₀`, preserving
`HasElementaryIntegral` and `E' = (constants E')(x', y')`. -/
theorem exists_nf_ext {K' F' : Type u} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0)
    (x y : F') (hx : x′ = 1) (hgen : ∀ z : F', z ∈ K'⟮x⟯⟮y⟯)
    (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M₀))] [Fact (Irreducible (toPoly M))]
    (θ₀ : NF M) (hθ₀ : aeval θ₀ (toPoly M₀) = 0)
    (ι₀ : NF M₀ →+* K') :
    let j₀ : NF M₀ →+* NF M := nfHom M₀ θ₀ hθ₀
    ∃ (E' : Type u) (iF : Field E') (iD : Differential E') (iC : CharZero E'),
      letI := iF; letI := iD; letI := iC
      ∃ (φ : F' →+* E') (ι_M : NF M →+* constants E'),
        (∀ z : E', z′ = 0 → z ∈ Set.range (algebraMap (constants E') E')) ∧
        (φ x)′ = 1 ∧
        (∀ z : E', z ∈ (constants E')⟮φ x⟯⟮φ y⟯) ∧
        (∀ r : NF M₀, algebraMap (constants E') E' (ι_M (j₀ r)) = φ (algebraMap K' F' (ι₀ r))) ∧
        (∀ w : F', HasElementaryIntegral w ↔ HasElementaryIntegral (φ w)) := by
  classical
  intro j₀
  have hirrM : Irreducible (toPoly M) := Fact.out
  letI alg₀M : Algebra (NF M₀) (NF M) := j₀.toAlgebra
  haveI hst : IsScalarTower ℚ (NF M₀) (NF M) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let ι₀F : NF M₀ →+* F' := (algebraMap K' F').comp ι₀
  set γ_M : NF M := NFC.mk M [0, 1]
  have hγ_rootM : aeval γ_M (toPoly M) = 0 := nf_gen_root M
  have hlc0 : (toPoly M).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hirrM.ne_zero
  have hint_Q : IsIntegral ℚ γ_M :=
    ⟨C ((toPoly M).leadingCoeff)⁻¹ * toPoly M,
     monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc0),
     by rw [← aeval_def, map_mul, aeval_C, hγ_rootM, mul_zero]⟩
  have hint : IsIntegral (NF M₀) γ_M := IsIntegral.tower_top hint_Q
  let P₀ : (NF M₀)[X] := minpoly (NF M₀) γ_M
  have hirrP₀ : Irreducible P₀ := minpoly.irreducible hint
  set P : F'[X] := P₀.map ι₀F with hPdef
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff ι₀F.injective).mpr hirrP₀.ne_zero
  have hPu : ¬ IsUnit P := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, hPdef, degree_map]
    exact (degree_pos_of_irreducible hirrP₀).ne'
  obtain ⟨g, hg, hgP⟩ := WfDvdMonoid.exists_irreducible_factor hPu hP0
  have hfg : Fact (Irreducible g) := ⟨hg⟩
  have hfd : FiniteDimensional F' (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let dEg : Differential (AdjoinRoot g) := differentialFiniteDimensional F' (AdjoinRoot g)
  have hDAg : DifferentialAlgebra F' (AdjoinRoot g) := differentialAlgebraFiniteDimensional
  have hCZ : CharZero (AdjoinRoot g) :=
    charZero_of_injective_algebraMap (algebraMap F' (AdjoinRoot g)).injective
  let φ : F' →+* AdjoinRoot g := algebraMap F' (AdjoinRoot g)
  let γ : AdjoinRoot g := AdjoinRoot.root g
  have hγP : eval₂ (φ.comp ι₀F) γ P₀ = 0 := by
    have h1 : aeval γ P = 0 := by
      obtain ⟨r, hr⟩ := hgP
      rw [hr, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rwa [hPdef, aeval_def, eval₂_map] at h1
  have hvanish : ∀ Q : (NF M₀)[X], eval₂ j₀ γ_M Q = 0 → eval₂ (φ.comp ι₀F) γ Q = 0 := by
    intro Q hQ
    have hdvd : P₀ ∣ Q := minpoly.dvd (NF M₀) γ_M (by rw [aeval_def]; exact hQ)
    obtain ⟨R, hR⟩ := hdvd
    rw [hR, eval₂_mul, hγP, zero_mul]
  have hγM : aeval γ (toPoly M) = 0 := by
    have hQM : eval₂ j₀ γ_M ((toPoly M).map (algebraMap ℚ (NF M₀))) = 0 := by
      rw [eval₂_map, show j₀.comp (algebraMap ℚ (NF M₀)) = algebraMap ℚ (NF M) from
        RingHom.ext_rat _ _, ← aeval_def]
      exact hγ_rootM
    have h0 := hvanish _ hQM
    rw [eval₂_map, show (φ.comp ι₀F).comp (algebraMap ℚ (NF M₀)) = algebraMap ℚ (AdjoinRoot g) from
      RingHom.ext_rat _ _, ← aeval_def] at h0
    exact h0
  have hγ' : γ′ = 0 :=
    Differential.deriv_eq_zero_of_isAlgebraic γ ⟨toPoly M, hirrM.ne_zero, hγM⟩
  let γc : constants (AdjoinRoot g) := ⟨γ, hγ'⟩
  have hγc : aeval γc (toPoly M) = 0 := by
    apply (algebraMap (constants (AdjoinRoot g)) (AdjoinRoot g)).injective
    rw [map_zero, NFC.aeval_ringHom_rat]
    exact hγM
  let ι_M : NF M →+* constants (AdjoinRoot g) := nfHom M γc hγc
  have hθ_eq : algebraMap (constants (AdjoinRoot g)) (AdjoinRoot g) (ι_M θ₀) =
      φ (ι₀F (NFC.mk M₀ [0, 1])) := by
    have hQθ : eval₂ j₀ γ_M
        ((toPoly θ₀.1).map (algebraMap ℚ (NF M₀)) - C (NFC.mk M₀ [0, 1])) = 0 := by
      rw [eval₂_sub, eval₂_map, eval₂_C,
        show j₀.comp (algebraMap ℚ (NF M₀)) = algebraMap ℚ (NF M) from RingHom.ext_rat _ _,
        ← aeval_def, nf_aeval_gen M θ₀, nfHom_gen M₀ θ₀ hθ₀, sub_self]
    have h0 := hvanish _ hQθ
    rw [eval₂_sub, eval₂_map, eval₂_C,
      show (φ.comp ι₀F).comp (algebraMap ℚ (NF M₀)) = algebraMap ℚ (AdjoinRoot g) from
        RingHom.ext_rat _ _, ← aeval_def, sub_eq_zero] at h0
    dsimp only [RingHom.comp_apply] at h0
    rw [← h0]
    change algebraMap (constants (AdjoinRoot g)) (AdjoinRoot g) (nfHom M γc hγc θ₀) = _
    rw [nfHom_apply, NFC.aeval_ringHom_rat]
    rfl
  have hext : ∀ r : NF M₀,
      algebraMap (constants (AdjoinRoot g)) (AdjoinRoot g) (ι_M (j₀ r)) =
        φ (algebraMap K' F' (ι₀ r)) := by
    intro r
    have h1 : ((algebraMap (constants (AdjoinRoot g)) (AdjoinRoot g)).comp ι_M)
        (nfHom M₀ θ₀ hθ₀ r) =
        aeval (φ (ι₀F (NFC.mk M₀ [0, 1]))) (toPoly r.1) := by
      rw [nfHom_apply, NFC.aeval_ringHom_rat, RingHom.comp_apply, hθ_eq]
    have h2 : (φ.comp ι₀F) (aeval (NFC.mk M₀ [0, 1]) (toPoly r.1)) =
        aeval (φ (ι₀F (NFC.mk M₀ [0, 1]))) (toPoly r.1) :=
      NFC.aeval_ringHom_rat (φ.comp ι₀F) (NFC.mk M₀ [0, 1]) (toPoly r.1)
    rw [nf_aeval_gen M₀ r] at h2
    exact h1.trans h2.symm
  refine ⟨AdjoinRoot g, inferInstance, dEg, hCZ, φ, ι_M,
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩,
    by change (algebraMap F' (AdjoinRoot g) x)′ = 1; rw [deriv_algebraMap, hx, map_one],
    ?_, hext, fun w ↦
      (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional w).symm⟩
  -- Field generation `(constants E')⟮φ x⟯⟮φ y⟯`
  set Lxy : IntermediateField (constants (AdjoinRoot g)) (AdjoinRoot g) :=
    ((constants (AdjoinRoot g))⟮φ x⟯⟮φ y⟯).restrictScalars (constants (AdjoinRoot g))
  have hLxy : ∀ w : AdjoinRoot g, w ∈ Lxy ↔ w ∈ (constants (AdjoinRoot g))⟮φ x⟯⟮φ y⟯ :=
    fun _ ↦ Iff.rfl
  set M_sub : Subfield F' := Lxy.toSubfield.comap φ
  have hK'_mem : ∀ k : K', algebraMap K' F' k ∈ M_sub := by
    intro k
    have hk' : (φ (algebraMap K' F' k))′ = 0 := by
      change (algebraMap F' (AdjoinRoot g) (algebraMap K' F' k))′ = 0
      rw [deriv_algebraMap, deriv_algebraMap, hC k, map_zero, map_zero]
    exact Lxy.algebraMap_mem ⟨φ (algebraMap K' F' k), hk'⟩
  let M₁ : IntermediateField K' F' := { M_sub with algebraMap_mem' := hK'_mem }
  have hxM₁ : x ∈ M₁ := by
    change φ x ∈ Lxy; rw [hLxy]
    exact ((constants (AdjoinRoot g))⟮φ x⟯⟮φ y⟯).algebraMap_mem
      ⟨φ x, mem_adjoin_simple_self (constants (AdjoinRoot g)) (φ x)⟩
  have hle₁ : K'⟮x⟯ ≤ M₁ := (adjoin_simple_le_iff).mpr hxM₁
  let M₂ : IntermediateField (K'⟮x⟯) F' :=
    { M_sub with algebraMap_mem' := fun u ↦ hle₁ u.2 }
  have hyM₂ : y ∈ M₂ := by
    change φ y ∈ Lxy; rw [hLxy]
    exact mem_adjoin_simple_self _ (φ y)
  have hle₂ : K'⟮x⟯⟮y⟯ ≤ M₂ := (adjoin_simple_le_iff).mpr hyM₂
  have hF'_mem : ∀ a : F', φ a ∈ (constants (AdjoinRoot g))⟮φ x⟯⟮φ y⟯ :=
    fun a ↦ (hLxy (φ a)).mp (hle₂ (hgen a))
  have hγ_mem : γ ∈ Lxy := Lxy.algebraMap_mem γc
  intro z
  rw [← hLxy]
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (hLxy (φ a)).mpr (hF'_mem a)
  | add q r hq hr => rw [map_add]; exact Lxy.add_mem hq hr
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact Lxy.mul_mem ih hγ_mem

end Transfer

/-! ### Normalizing unified expressions on `yⁿ = p(x)` over any field `F` -/

section Normalizer

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

/-- Zero vector of length `n` in `(CPoly F)ⁿ`. -/
def zeroW (n : ℕ) : List (CPoly F) := List.replicate n []

/-- Basis vector `c · yʲ` (`j < n`). -/
def monoW (n j : ℕ) (c : CPoly F) : List (CPoly F) :=
  (List.range n).map fun i ↦ if i = j then trim c else []

/-- Componentwise sum in `(CPoly F)ⁿ`. -/
def addW (n : ℕ) (W₁ W₂ : List (CPoly F)) : List (CPoly F) :=
  (List.range n).map fun j ↦ trim (CPoly.add (W₁.getD j []) (W₂.getD j []))

/-- Componentwise negation in `(CPoly F)ⁿ`. -/
def negW (n : ℕ) (W : List (CPoly F)) : List (CPoly F) :=
  (List.range n).map fun j ↦ trim (CPoly.neg (W.getD j []))

/-- Scale `W` by `q ∈ F[x]`. -/
def scaleW (n : ℕ) (q : CPoly F) (W : List (CPoly F)) : List (CPoly F) :=
  (List.range n).map fun j ↦ trim (CPoly.mul q (W.getD j []))

/-- Multiply `∑_{j < n} Wⱼ yʲ` by `y` modulo `yⁿ = p(x)`:
`y · (∑_{j < n} Wⱼ yʲ) = p · W_{n−1} + ∑_{0 ≤ j < n − 1} Wⱼ y^{j + 1}`. -/
def mulY (n : ℕ) (p : CPoly F) (W : List (CPoly F)) : List (CPoly F) :=
  match n with
  | 0 => []
  | m + 1 =>
    trim (CPoly.mul p (W.getD m [])) :: (List.range m).map fun j ↦ trim (W.getD j [])

/-- Multiply `W₁(y)` (Horner list `[w₀, w₁, …]`) by `W₂(y)` modulo `yⁿ = p(x)`. -/
def mulModY (n : ℕ) (p : CPoly F) : List (CPoly F) → List (CPoly F) → List (CPoly F)
  | [], _ => zeroW n
  | c :: cs, W₂ => addW n (scaleW n c W₂) (mulY n p (mulModY n p cs W₂))

/-- Verification check for `W⁻¹ ≡ Q / R (mod yⁿ − p)`:
`R ≠ 0` and `(mulModY n p W Q) = [R, 0, …, 0]`. -/
def invModYOK (n : ℕ) (p : CPoly F) (W Q : List (CPoly F)) (R : CPoly F) : Bool :=
  let P := mulModY n p W Q
  !isZero R && isZero (CPoly.sub (P.getD 0 []) R) &&
    (List.range (n - 1)).all fun k ↦ isZero (P.getD (k + 1) [])

/-- Untrusted extended Euclidean inversion in `(GFrac F)[Y]` modulo `Yⁿ − p(x)`. -/
def egcdGFracY (ops : COps (GFrac F)) :
    ℕ → GPoly (GFrac F) → GPoly (GFrac F) → GPoly (GFrac F) → GPoly (GFrac F) →
      GPoly (GFrac F) × GPoly (GFrac F)
  | 0, r₀, _, s₀, _ => (r₀, s₀)
  | fuel + 1, r₀, r₁, s₀, s₁ =>
    if GPoly.isZero ops r₁ then (r₀, s₀)
    else
      let qr := GPoly.divMod ops r₀ r₁
      egcdGFracY ops fuel r₁ qr.2 s₁ (GPoly.sub ops s₀ (GPoly.mul ops qr.1 s₁))

/-- Propose `(Q, R)` with `W(y) · Q(y) ≡ R(x) (mod yⁿ − p(x))`, `R ≠ 0` (untrusted: checked by
`invModYOK`). -/
def proposeInvModY (n : ℕ) (p : CPoly F) (W : List (CPoly F)) :
    Option (List (CPoly F) × CPoly F) :=
  let nz := (List.range n).filter fun j ↦ !isZero (W.getD j [])
  match nz with
  | [] => none
  | [0] => some (monoW n 0 [1], trim (W.getD 0 []))
  | [j] =>
    if j < n then
      some (monoW n (n - j) [1], trim (CPoly.mul (W.getD j []) p))
    else none
  | _ =>
    if n = 2 then
      let w₀ := W.getD 0 []
      let w₁ := W.getD 1 []
      some ([trim w₀, trim (CPoly.neg w₁)],
        trim (CPoly.sub (CPoly.mul w₀ w₀) (CPoly.mul p (CPoly.mul w₁ w₁))))
    else
      let ops := Tower.ops₁g F
      let wY : GPoly (GFrac F) := (List.range n).map fun j ↦ (trim (W.getD j []), ([1] : CPoly F))
      let modY : GPoly (GFrac F) :=
        (CPoly.neg p, ([1] : CPoly F)) ::
          List.replicate (n - 1) ops.zero ++ [(([1] : CPoly F), ([1] : CPoly F))]
      let gs := egcdGFracY ops (2 * n + 4) modY wY [] [(([1] : CPoly F), ([1] : CPoly F))]
      match gs.1 with
      | [g₀] =>
        if isZero g₀.1 || isZero g₀.2 then none
        else
          -- `s(Y) · wY ≡ g₀ = g₀.1 / g₀.2`, so `(g₀.2 / g₀.1) · s(Y)` is the inverse in `F(x)[Y]`
          let sY : List (GFrac F) := (List.range n).map fun j ↦
            let sj := gs.2.getD j ops.zero
            (trim (CPoly.mul g₀.2 sj.1), trim (CPoly.mul g₀.1 sj.2))
          let commonD : CPoly F := sY.foldl (fun acc f ↦
            let g := CPoly.gcd acc f.2
            trim (CPoly.mul acc (CPoly.divMod f.2 g).1)) [1]
          let Q : List (CPoly F) := sY.map fun f ↦
            trim (CPoly.mul f.1 (CPoly.divMod commonD f.2).1)
          some (Q, trim commonD)
      | _ => none

/-- Lowest-terms reduction of `(A, D)` over `F` (quotients verified by multiplication). -/
def reduceADNF (n : ℕ) (AD : List (CPoly F) × CPoly F) : List (CPoly F) × CPoly F :=
  let g := (List.range n).foldl (fun acc j ↦ CPoly.gcd acc (AD.1.getD j ([] : CPoly F))) AD.2
  if isZero g || (trim g).length ≤ 1 then
    ((List.range n).map (fun j ↦ trim (AD.1.getD j ([] : CPoly F))), trim AD.2)
  else
    let D' := trim (CPoly.divMod AD.2 g).1
    let A' := (List.range n).map fun j ↦ trim (CPoly.divMod (AD.1.getD j ([] : CPoly F)) g).1
    if !isZero D' && isZero (CPoly.sub (CPoly.mul D' g) AD.2) &&
        ((List.range n).all fun j ↦
          isZero (CPoly.sub (CPoly.mul (A'.getD j ([] : CPoly F)) g) (AD.1.getD j ([] : CPoly F))))
    then (A', D')
    else ((List.range n).map (fun j ↦ trim (AD.1.getD j ([] : CPoly F))), trim AD.2)

/-- Compile a `UE` expression in `x`, `rκ` (mapped to `k₀ : F`), and `rY = .root n a₀` into
`(A, D)` representing `(∑_{j < n} Aⱼ(x) yʲ) / D(x)` on `yⁿ = p(x)`. -/
def normCurveNF (n : ℕ) (p : CPoly F) (rκ rY : UE) (k₀ : F) :
    UE → Option (List (CPoly F) × CPoly F)
  | .x => some (monoW n 0 [0, 1], [1])
  | .cst q => some (monoW n 0 [((q : ℚ) : F)], [1])
  | .add u v =>
    (normCurveNF n p rκ rY k₀ u).bind fun a ↦
      (normCurveNF n p rκ rY k₀ v).map fun b ↦
        reduceADNF n (addW n (scaleW n b.2 a.1) (scaleW n a.2 b.1), CPoly.mul a.2 b.2)
  | .mul u v =>
    (normCurveNF n p rκ rY k₀ u).bind fun a ↦
      (normCurveNF n p rκ rY k₀ v).map fun b ↦
        reduceADNF n (mulModY n p a.1 b.1, CPoly.mul a.2 b.2)
  | .neg u =>
    (normCurveNF n p rκ rY k₀ u).map fun a ↦ (negW n a.1, a.2)
  | .inv u =>
    (normCurveNF n p rκ rY k₀ u).bind fun a ↦
      (proposeInvModY n p a.1).bind fun qr ↦
        if invModYOK n p a.1 qr.1 qr.2 then
          some (reduceADNF n (scaleW n a.2 qr.1, qr.2))
        else none
  | .root m u =>
    if UE.root m u = rY then
      if 1 < n then some (monoW n 1 [1], [1]) else none
    else if UE.root m u = rκ then
      some (monoW n 0 [k₀], [1])
    else none
  | .exp _ | .log _ | .atan _ => none

/-! ### Semantic evaluation and soundness of `normCurveNF` -/

section NormSpec

variable {E : Type*} [Field E] [CharZero E]

/-- Semantic evaluation `∑_{j < n} aeval_ι x (Wⱼ) · yʲ`. -/
noncomputable def evWN (ι : F →+* E) (x y : E) (n : ℕ) (W : List (CPoly F)) : E :=
  ∑ j ∈ Finset.range n, eval₂ ι x (toPoly (W.getD j ([] : CPoly F))) * y ^ j

/-- Horner evaluation `w₀(x) + y w₁(x) + ⋯` for an arbitrary-length list. -/
noncomputable def evWH (ι : F →+* E) (x y : E) : List (CPoly F) → E
  | [] => 0
  | c :: cs => eval₂ ι x (toPoly c) + y * evWH ι x y cs

lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (j : ℕ) (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

lemma evWN_zeroW (ι : F →+* E) (x y : E) (n : ℕ) :
    evWN ι x y n (zeroW (F := F) n) = 0 := by
  unfold evWN zeroW
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hj]), List.getElem_replicate]
  simp [CPoly.toPoly]

lemma evWN_monoW (ι : F →+* E) (x y : E) (n j₀ : ℕ) (hj₀ : j₀ < n) (c : CPoly F) :
    evWN ι x y n (monoW n j₀ c) = eval₂ ι x (toPoly c) * y ^ j₀ := by
  unfold evWN monoW
  rw [Finset.sum_eq_single j₀]
  · rw [getD_map_range n _ [] j₀ hj₀]; simp [toPoly_trim]
  · intro j hj hne
    rw [getD_map_range n _ [] j (Finset.mem_range.mp hj)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    change eval₂ ι x (toPoly ([] : CPoly F)) * y ^ j = 0
    simp
  · intro h; exact absurd (Finset.mem_range.mpr hj₀) h

lemma evWN_addW (ι : F →+* E) (x y : E) (n : ℕ) (W₁ W₂ : List (CPoly F)) :
    evWN ι x y n (addW n W₁ W₂) = evWN ι x y n W₁ + evWN ι x y n W₂ := by
  unfold evWN addW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_map_range n _ [] j (Finset.mem_range.mp hj), toPoly_trim, toPoly_add, eval₂_add,
    add_mul]

lemma evWN_negW (ι : F →+* E) (x y : E) (n : ℕ) (W : List (CPoly F)) :
    evWN ι x y n (negW n W) = - evWN ι x y n W := by
  unfold evWN negW
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_map_range n _ [] j (Finset.mem_range.mp hj), toPoly_trim, toPoly_neg, eval₂_neg,
    neg_mul]

lemma evWN_scaleW (ι : F →+* E) (x y : E) (n : ℕ) (q : CPoly F) (W : List (CPoly F)) :
    evWN ι x y n (scaleW n q W) = eval₂ ι x (toPoly q) * evWN ι x y n W := by
  unfold evWN scaleW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_map_range n _ [] j (Finset.mem_range.mp hj), toPoly_trim, toPoly_mul, eval₂_mul,
    mul_assoc]

lemma evWN_mulY (ι : F →+* E) (x y : E) (n : ℕ) (hn : 0 < n) (p : CPoly F)
    (hy : y ^ n = eval₂ ι x (toPoly p)) (W : List (CPoly F)) :
    evWN ι x y n (mulY n p W) = y * evWN ι x y n W := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold evWN
  dsimp only [mulY]
  rw [Finset.sum_range_succ', Finset.sum_range_succ, mul_add, Finset.mul_sum]
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, toPoly_trim, toPoly_mul,
    eval₂_mul]
  have hsum : (∑ k ∈ Finset.range m,
      eval₂ ι x (toPoly (((List.range m).map fun j ↦ trim (W.getD j [])).getD k [])) *
        y ^ (k + 1)) =
      ∑ k ∈ Finset.range m, y * (eval₂ ι x (toPoly (W.getD k [])) * y ^ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [getD_map_range m _ [] k (Finset.mem_range.mp hk), toPoly_trim, pow_succ]
    ring
  rw [hsum, ← hy]
  ring

lemma evWH_eq_evWN (ι : F →+* E) (x y : E) :
    ∀ (W : List (CPoly F)) (n : ℕ), W.length ≤ n → evWH ι x y W = evWN ι x y n W
  | [], n, _ => by
    unfold evWH evWN
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change eval₂ ι x (toPoly ([] : CPoly F)) * y ^ j = 0
    simp
  | c :: cs, n, hlen => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hlen; omega⟩
    have ih := evWH_eq_evWN ι x y cs m (by simp at hlen; omega)
    unfold evWH
    rw [ih]
    unfold evWN
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have hz0 : (c :: cs).getD 0 ([] : CPoly F) = c := rfl
    rw [hz0, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzs : (c :: cs).getD (j + 1) ([] : CPoly F) = cs.getD j ([] : CPoly F) := rfl
    rw [hzs, pow_succ]
    ring

lemma evWN_mulModY_horner (ι : F →+* E) (x y : E) (n : ℕ) (hn : 0 < n) (p : CPoly F)
    (hy : y ^ n = eval₂ ι x (toPoly p)) :
    ∀ (W₁ W₂ : List (CPoly F)),
      evWN ι x y n (mulModY n p W₁ W₂) = evWH ι x y W₁ * evWN ι x y n W₂
  | [], _ => by simp [mulModY, evWH, evWN_zeroW]
  | c :: cs, W₂ => by
    rw [mulModY, evWN_addW, evWN_scaleW, evWN_mulY ι x y n hn p hy,
      evWN_mulModY_horner ι x y n hn p hy cs W₂, evWH]
    ring

lemma mulModY_length (n : ℕ) (p : CPoly F) :
    ∀ W₁ W₂ : List (CPoly F), (mulModY n p W₁ W₂).length = n
  | [], _ => by simp [mulModY, zeroW]
  | _ :: _, _ => by simp [mulModY, addW]

lemma reduceADNF_spec (ι : F →+* E) (x y : E)
    (hinj : ∀ P : F[X], eval₂ ι x P = 0 → P = 0)
    (n : ℕ) (AD : List (CPoly F) × CPoly F) (hD0 : toPoly AD.2 ≠ 0) :
    let r := reduceADNF n AD
    r.1.length = n ∧ toPoly r.2 ≠ 0 ∧
      evWN ι x y n r.1 / eval₂ ι x (toPoly r.2) =
        evWN ι x y n AD.1 / eval₂ ι x (toPoly AD.2) := by
  have htrim : ((List.range n).map (fun j ↦ trim (AD.1.getD j []))).length = n ∧
      toPoly (trim AD.2) ≠ 0 ∧
      evWN ι x y n ((List.range n).map (fun j ↦ trim (AD.1.getD j []))) /
        eval₂ ι x (toPoly (trim AD.2)) =
      evWN ι x y n AD.1 / eval₂ ι x (toPoly AD.2) := by
    refine ⟨by simp, by rwa [toPoly_trim], ?_⟩
    rw [toPoly_trim]
    congr 1
    unfold evWN
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [getD_map_range n _ [] j (Finset.mem_range.mp hj), toPoly_trim]
  unfold reduceADNF
  dsimp only
  split_ifs with hg hc
  · exact htrim
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨hD'z, hDg⟩, hAg⟩ := hc
    have hD'0 : toPoly (trim (CPoly.divMod AD.2 _).1) ≠ 0 :=
      fun h0 ↦ by rw [(CPoly.isZero_iff _).mpr h0] at hD'z; cases hD'z
    have hDgeq : toPoly (CPoly.mul (trim (CPoly.divMod AD.2 _).1) _) = toPoly AD.2 :=
      sub_eq_zero.mp (by rw [← toPoly_sub]; exact (CPoly.isZero_iff _).mp hDg)
    have hDv : eval₂ ι x (toPoly AD.2) ≠ 0 := fun h0 ↦ hD0 (hinj _ h0)
    have hgv : eval₂ ι x (toPoly ((List.range n).foldl
        (fun acc j ↦ CPoly.gcd acc (AD.1.getD j [])) AD.2)) ≠ 0 := by
      intro h0; apply hDv
      rw [← hDgeq, toPoly_mul, eval₂_mul, h0, mul_zero]
    refine ⟨by simp, hD'0, ?_⟩
    have hnum : evWN ι x y n AD.1 =
        evWN ι x y n ((List.range n).map fun j ↦
          trim (CPoly.divMod (AD.1.getD j [])
            ((List.range n).foldl (fun acc j ↦ CPoly.gcd acc (AD.1.getD j [])) AD.2)).1) *
        eval₂ ι x (toPoly ((List.range n).foldl
          (fun acc j ↦ CPoly.gcd acc (AD.1.getD j [])) AD.2)) := by
      unfold evWN
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hAj := sub_eq_zero.mp
        (by rw [← toPoly_sub (R := F)]; exact (CPoly.isZero_iff _).mp (hAg j hj'))
      have hget := getD_map_range n
        (fun k ↦ trim (CPoly.divMod (AD.1.getD k ([] : CPoly F))
          ((List.range n).foldl (fun acc i ↦ CPoly.gcd acc (AD.1.getD i ([] : CPoly F))) AD.2)).1)
        ([] : CPoly F) j hj'
      rw [hget] at hAj ⊢
      rw [← hAj, toPoly_mul, eval₂_mul]
      ring
    have hden : eval₂ ι x (toPoly AD.2) =
        eval₂ ι x (toPoly (trim (CPoly.divMod AD.2
          ((List.range n).foldl (fun acc j ↦ CPoly.gcd acc (AD.1.getD j [])) AD.2)).1)) *
        eval₂ ι x (toPoly ((List.range n).foldl
          (fun acc j ↦ CPoly.gcd acc (AD.1.getD j [])) AD.2)) := by
      rw [← hDgeq, toPoly_mul, eval₂_mul]
    rw [hnum, hden, mul_div_mul_right _ _ hgv]
  · exact htrim

set_option maxHeartbeats 3200000 in
/-- **Soundness of `normCurveNF`**: every normalized expression has `A.length = n`, `toPoly D ≠ 0`,
and evaluates to `(∑_{j < n} Aⱼ(x) yʲ) / D(x) = ∑_{j < n} (Aⱼ(x) / D(x)) yʲ`. -/
theorem normCurveNF_val (ι : F →+* E) (x y : E) (ρ : UE → E)
    (hinj : ∀ P : F[X], eval₂ ι x P = 0 → P = 0)
    (n : ℕ) (hn : 1 < n) (p : CPoly F) (rκ rY : UE) (k₀ : F)
    (hy_eq : ρ rY = y) (hκ_eq : ι k₀ = ρ rκ) (hy : y ^ n = eval₂ ι x (toPoly p)) :
    ∀ (m : UE) (AD : List (CPoly F) × CPoly F),
      normCurveNF n p rκ rY k₀ m = some AD →
      AD.1.length = n ∧ toPoly AD.2 ≠ 0 ∧
        UE.val x ρ m =
          ∑ j ∈ Finset.range n,
            eval₂ ι x (toPoly (AD.1.getD j [])) / eval₂ ι x (toPoly AD.2) * y ^ j := by
  have hn0 : 0 < n := by omega
  have hsum_div : ∀ (W : List (CPoly F)) (D : CPoly F),
      evWN ι x y n W / eval₂ ι x (toPoly D) =
        ∑ j ∈ Finset.range n,
          eval₂ ι x (toPoly (W.getD j [])) / eval₂ ι x (toPoly D) * y ^ j := by
    intro W D
    unfold evWN
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  suffices hmain : ∀ (m : UE) (AD : List (CPoly F) × CPoly F),
      normCurveNF n p rκ rY k₀ m = some AD →
      AD.1.length = n ∧ toPoly AD.2 ≠ 0 ∧
        UE.val x ρ m = evWN ι x y n AD.1 / eval₂ ι x (toPoly AD.2) by
    intro m AD h
    obtain ⟨h1, h2, h3⟩ := hmain m AD h
    exact ⟨h1, h2, by rw [h3, hsum_div]⟩
  intro m
  induction m with
  | x =>
    intro AD h
    obtain rfl := Option.some.inj h
    refine ⟨by simp [monoW], by simp [CPoly.toPoly], ?_⟩
    rw [evWN_monoW ι x y n 0 hn0]
    simp [UE.val, CPoly.toPoly]
  | cst q =>
    intro AD h
    obtain rfl := Option.some.inj h
    refine ⟨by simp [monoW], by simp [CPoly.toPoly], ?_⟩
    rw [evWN_monoW ι x y n 0 hn0]
    simp [UE.val, CPoly.toPoly]
  | neg u ih =>
    intro AD h
    simp only [normCurveNF] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, hD, hv⟩ := ih a ha
    refine ⟨by simp [negW], hD, ?_⟩
    rw [UE.val, hv, evWN_negW, neg_div]
  | add u v ihu ihv =>
    intro AD h
    simp only [normCurveNF] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, haD, hav⟩ := ihu a ha
    obtain ⟨_, hbD, hbv⟩ := ihv b hb
    have hmul0 : toPoly (CPoly.mul a.2 b.2) ≠ 0 := by rw [toPoly_mul]; exact mul_ne_zero haD hbD
    obtain ⟨rlen, rD0, rval⟩ := reduceADNF_spec ι x y hinj n
      (addW n (scaleW n b.2 a.1) (scaleW n a.2 b.1), CPoly.mul a.2 b.2) hmul0
    have haDv : eval₂ ι x (toPoly a.2) ≠ 0 := fun h0 ↦ haD (hinj _ h0)
    have hbDv : eval₂ ι x (toPoly b.2) ≠ 0 := fun h0 ↦ hbD (hinj _ h0)
    refine ⟨rlen, rD0, ?_⟩
    rw [rval, UE.val, hav, hbv, evWN_addW, evWN_scaleW, evWN_scaleW, toPoly_mul, eval₂_mul]
    field_simp
  | mul u v ihu ihv =>
    intro AD h
    simp only [normCurveNF] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨halen, haD, hav⟩ := ihu a ha
    obtain ⟨_, hbD, hbv⟩ := ihv b hb
    have hmul0 : toPoly (CPoly.mul a.2 b.2) ≠ 0 := by rw [toPoly_mul]; exact mul_ne_zero haD hbD
    obtain ⟨rlen, rD0, rval⟩ := reduceADNF_spec ι x y hinj n
      (mulModY n p a.1 b.1, CPoly.mul a.2 b.2) hmul0
    have haDv : eval₂ ι x (toPoly a.2) ≠ 0 := fun h0 ↦ haD (hinj _ h0)
    have hbDv : eval₂ ι x (toPoly b.2) ≠ 0 := fun h0 ↦ hbD (hinj _ h0)
    refine ⟨rlen, rD0, ?_⟩
    rw [rval, UE.val, hav, hbv, evWN_mulModY_horner ι x y n hn0 p hy,
      evWH_eq_evWN ι x y a.1 n halen.le, toPoly_mul, eval₂_mul]
    field_simp
  | inv u ih =>
    intro AD h
    simp only [normCurveNF] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨Q, R⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hok
    obtain rfl := Option.some.inj h
    obtain ⟨halen, haD, hav⟩ := ih a ha
    simp only [invModYOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_range] at hok
    obtain ⟨⟨hRz, hP0⟩, hPk⟩ := hok
    have hR0 : toPoly R ≠ 0 := fun h0 ↦ by rw [(CPoly.isZero_iff _).mpr h0] at hRz; cases hRz
    have hRv : eval₂ ι x (toPoly R) ≠ 0 := fun h0 ↦ hR0 (hinj _ h0)
    have haDv : eval₂ ι x (toPoly a.2) ≠ 0 := fun h0 ↦ haD (hinj _ h0)
    -- `evWN a.1 * evWN Q = eval₂ ι x (toPoly R)`
    have hprod : evWN ι x y n a.1 * evWN ι x y n Q = eval₂ ι x (toPoly R) := by
      rw [← evWH_eq_evWN ι x y a.1 n halen.le, ← evWN_mulModY_horner ι x y n hn0 p hy]
      unfold evWN
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ']
      have h0eq : toPoly ((mulModY (m + 1) p a.1 Q).getD 0 []) = toPoly R :=
        sub_eq_zero.mp (by rw [← toPoly_sub]; exact (CPoly.isZero_iff _).mp hP0)
      have hrest : (∑ k ∈ Finset.range m,
          eval₂ ι x (toPoly ((mulModY (m + 1) p a.1 Q).getD (k + 1) [])) * y ^ (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [(CPoly.isZero_iff _).mp (hPk k (Finset.mem_range.mp hk))]
        simp
      rw [hrest, zero_add, h0eq, pow_zero, mul_one]
    have ha10 : evWN ι x y n a.1 ≠ 0 := fun h0 ↦ hRv (by rw [← hprod, h0, zero_mul])
    obtain ⟨rlen, rD0, rval⟩ := reduceADNF_spec ι x y hinj n (scaleW n a.2 Q, R) hR0
    refine ⟨rlen, rD0, ?_⟩
    rw [rval, UE.val, hav, evWN_scaleW, inv_div, div_eq_div_iff ha10 hRv, ← hprod]
    ring
  | root m u _ =>
    intro AD h
    simp only [normCurveNF] at h
    by_cases hY : UE.root m u = rY
    · simp only [hY, ↓reduceIte, hn] at h
      obtain rfl := Option.some.inj h
      refine ⟨by simp [monoW], by simp [CPoly.toPoly], ?_⟩
      rw [evWN_monoW ι x y n 1 hn, UE.val, hY, hy_eq]
      simp [CPoly.toPoly]
    · simp only [hY, ↓reduceIte] at h
      by_cases hK : UE.root m u = rκ
      · simp only [hK, ↓reduceIte] at h
        obtain rfl := Option.some.inj h
        refine ⟨by simp [monoW], by simp [CPoly.toPoly], ?_⟩
        rw [evWN_monoW ι x y n 0 hn0, UE.val, hK, ← hκ_eq]
        simp [CPoly.toPoly]
      · simp only [hK, ↓reduceIte] at h; cases h
  | exp _ _ | log _ _ | atan _ _ =>
    intro AD h; simp [normCurveNF] at h

lemma normCurveNF_nodes (n : ℕ) (p : CPoly F) (rκ rY : UE) (k₀ : F) :
    ∀ (m : UE) (AD : List (CPoly F) × CPoly F),
      normCurveNF n p rκ rY k₀ m = some AD →
      ∀ s ∈ m.nodes, s ∈ rY.nodes ∨ s ∈ rκ.nodes
  | .x, _, _, _, hs | .cst _, _, _, _, hs => by simp [UE.nodes] at hs
  | .neg u, AD, h, s, hs => by
    simp only [normCurveNF] at h
    obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp h
    exact normCurveNF_nodes n p rκ rY k₀ u a ha s hs
  | .add u v, AD, h, s, hs => by
    simp only [normCurveNF] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hs with hs | hs
    exacts [normCurveNF_nodes n p rκ rY k₀ u a ha s hs,
      normCurveNF_nodes n p rκ rY k₀ v b hb s hs]
  | .mul u v, AD, h, s, hs => by
    simp only [normCurveNF] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hs with hs | hs
    exacts [normCurveNF_nodes n p rκ rY k₀ u a ha s hs,
      normCurveNF_nodes n p rκ rY k₀ v b hb s hs]
  | .inv u, AD, h, s, hs => by
    simp only [normCurveNF] at h
    obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp h
    exact normCurveNF_nodes n p rκ rY k₀ u a ha s hs
  | .root m u, _, h, s, hs => by
    simp only [normCurveNF] at h
    by_cases hY : UE.root m u = rY
    · rw [hY] at hs; exact Or.inl hs
    · simp only [hY, ↓reduceIte] at h
      by_cases hK : UE.root m u = rκ
      · rw [hK] at hs; exact Or.inr hs
      · simp only [hK, ↓reduceIte] at h; cases h
  | .exp _, _, h, _, _ | .log _, _, h, _, _ | .atan _, _, h, _, _ => by
    simp [normCurveNF] at h

end NormSpec

end Normalizer

/-! ### Branch A: Fast residue-free superelliptic / hyperelliptic decider over `F` -/

section FastBranch

/-- Power `p ^ k` of a `CPoly F`. -/
def cpolyPow {F : Type*} [Field F] [DecidableEq F] (p : CPoly F) : ℕ → CPoly F
  | 0 => [1]
  | k + 1 => trim (CPoly.mul p (cpolyPow p k))

/-- Propose `(k, Q)` with `1 ≤ k` and `p ^ k = Q * D` (verified by multiplication). -/
def dvdPowP {F : Type*} [Field F] [DecidableEq F] (p D : CPoly F) : Option (ℕ × CPoly F) :=
  (List.range ((trim D).length + 1)).findSome? fun i ↦
    let k := i + 1
    let pk := cpolyPow p k
    let qr := CPoly.divMod pk D
    if isZero qr.2 then some (k, trim qr.1) else none

abbrev STermF (F : Type*) := ℕ × ℕ × CPoly F

def superTestGF {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    (n : ℕ) (p : CPoly F) (c : STermF F) : Bool :=
  isZero (supRed ((c.1 : F) / n) p (supHerm c.1 n p c.2.2 c.2.1)).2

/-- Fast residue-free decision on `yⁿ = p(x)` over `F`:
1) if every `1 ≤ j < n` has `isZero Aⱼ`, the integrand is purely rational (`A₀/D`), hence `some true`;
2) otherwise if `pᵏ = Q · D` (`1 ≤ k`) and every nonzero `1 ≤ j < n` satisfies `n ∤ j · deg p`,
   decides each `((Aⱼ · Q) / pᵏ) yʲ` via `super_decides_pow_gen`. -/
def curveNFFast {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    (n : ℕ) (p : CPoly F) (A : List (CPoly F)) (D : CPoly F) : Option Bool :=
  if !(squarefreeCheck p && decide (2 ≤ (trim p).length) && !isZero D && decide (1 < n)) then none
  else
    let js := (List.range (n - 1)).map (· + 1) |>.filter fun j ↦ !isZero (A.getD j [])
    if js.isEmpty then some true
    else
      (dvdPowP p D).bind fun ⟨k, Q⟩ ↦
        if decide (1 ≤ k) && isZero (CPoly.sub (cpolyPow p k) (CPoly.mul Q D)) then
          let cs : List (STermF F) := js.map fun j ↦ (j, k, trim (CPoly.mul (A.getD j []) Q))
          if cs.all (fun c ↦ decide (0 < c.1) && decide (c.1 < n) && decide (1 ≤ c.2.1) &&
              !decide ((n : ℤ) ∣ (((trim p).length - 1 : ℕ) : ℤ) * c.1)) then
            match (cs.filter fun c ↦ !superTestGF n p c).length with
            | 0 => some true
            | 1 => some false
            | _ => none
          else none
        else none

lemma toPoly_cpolyPow {F : Type*} [Field F] [DecidableEq F] (p : CPoly F) :
    ∀ k : ℕ, toPoly (cpolyPow p k) = (toPoly p) ^ k
  | 0 => by simp [cpolyPow, CPoly.toPoly]
  | k + 1 => by rw [cpolyPow, toPoly_trim, toPoly_mul, toPoly_cpolyPow p k, pow_succ']

lemma sum_range_filter_map {R : Type*} [AddCommMonoid R] (f : ℕ → R) (pred : ℕ → Bool) :
    ∀ m : ℕ, (∀ j, pred j = false → f j = 0) →
      ∑ r ∈ Finset.range m, f (r + 1) =
        ((((List.range m).map (· + 1)).filter pred).map f).sum
  | 0, _ => by simp
  | m + 1, hf => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.filter_append,
      List.map_append, List.sum_append, sum_range_filter_map f pred m hf]
    rcases hp : pred (m + 1) with _ | _
    · simp [List.filter, hp, hf (m + 1) hp]
    · simp [List.filter, hp]

lemma sum_terms_auxF {E α : Type*} [Field E] [CharZero E] [Differential E]
    (t : α → E) (test : α → Bool) :
    ∀ cs : List α,
      (∀ c ∈ cs, HasElementaryIntegral (t c) ↔ test c = true) →
      ((cs.filter fun c ↦ !test c).length = 0 → HasElementaryIntegral (cs.map t).sum) ∧
      ((cs.filter fun c ↦ !test c).length = 1 → ¬ HasElementaryIntegral (cs.map t).sum)
  | [], _ => ⟨fun _ ↦ by simpa using hasElementaryIntegral_of_deriv (0 : E), fun h ↦ by simp at h⟩
  | c :: cs, h => by
    have ih := sum_terms_auxF t test cs fun d hd ↦ h d (List.mem_cons_of_mem _ hd)
    have hc := h c List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rcases hb : test c with _ | _
    · have hnc : ¬ HasElementaryIntegral (t c) := fun hh ↦ by rw [hc.mp hh] at hb; cases hb
      simp only [List.filter_cons, hb, Bool.not_false, ite_true, List.length_cons]
      refine ⟨fun h0 ↦ by omega, fun h1 ↦ ?_⟩
      rw [hasElementaryIntegral_add_iff_left (ih.1 (by omega))]
      exact hnc
    · have hyes : HasElementaryIntegral (t c) := hc.mpr hb
      simp only [List.filter_cons, hb, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [add_comm, hasElementaryIntegral_add_iff_left hyes]
      exact ih

set_option maxHeartbeats 3200000 in
theorem curveNFFast_spec {Kc E F : Type*} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    [Field F] [DecidableEq F] [CharZero F]
    (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (n : ℕ) (p : CPoly F) (A : List (CPoly F)) (D : CPoly F)
    (hy : y ^ n = aeval x ((toPoly p).map ι)) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (ans : Bool) (h : curveNFFast n p A D = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) := by
  unfold curveNFFast at h
  split_ifs at h with hgate
  dsimp only at h
  have hgate' : (squarefreeCheck p && decide (2 ≤ (trim p).length) && !isZero D &&
      decide (1 < n)) = true := by
    rcases hb : (squarefreeCheck p && decide (2 ≤ (trim p).length) && !isZero D &&
      decide (1 < n)) with _ | _
    · exfalso; exact hgate (by simp [hb])
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hgate'
  obtain ⟨⟨⟨hsqc, hlen⟩, hDz⟩, hn1⟩ := hgate'
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(CPoly.isZero_iff D).mpr h0] at hDz; cases hDz
  have hDmap : (toPoly D).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hD
  split_ifs at h with hempty
  · obtain rfl := Option.some.inj h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range m,
        aeval x ((toPoly (A.getD (k + 1) [])).map ι) / aeval x ((toPoly D).map ι) *
          y ^ (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkz : isZero (A.getD (k + 1) []) = true := by
        by_contra hnz
        have hmem : k + 1 ∈ (((List.range m).map (· + 1)).filter
            fun j ↦ !isZero (A.getD j [])) := by
          rw [List.mem_filter]
          exact ⟨List.mem_map.mpr ⟨k, List.mem_range.mpr (Finset.mem_range.mp hk), rfl⟩,
            by simpa using hnz⟩
        have hempty' := List.isEmpty_iff.mp hempty
        simp only [Nat.add_sub_cancel] at hempty'
        rw [hempty'] at hmem; cases hmem
      rw [(CPoly.isZero_iff _).mp hkz]
      simp
    rw [hrest, zero_add, pow_zero, mul_one]
    have hrat : HasElementaryIntegral
        (aeval x ((toPoly (A.getD 0 [])).map ι) / aeval x ((toPoly D).map ι)) := by
      have hr := hasElementaryIntegral_rational_in (R := Kc) hC x hx
        ((toPoly (A.getD 0 [])).map ι) ((toPoly D).map ι) hDmap 0
      simpa using hr
    exact ⟨fun _ ↦ hrat, fun _ ↦ rfl⟩
  · obtain ⟨⟨k, Q⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h with hkQ hcs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hkQ
    obtain ⟨hk1, hpkEq⟩ := hkQ
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcs
    have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
    have htr : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
    have hdeg : (toPoly p).natDegree = (trim p).length - 1 := by
      have hL := length_trim htr; omega
    have hpd : 0 < (toPoly p).natDegree := by omega
    have htrK : Transcendental Kc x :=
      transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
    have hDv : aeval x ((toPoly D).map ι) ≠ 0 :=
      fun h0 ↦ htrK ⟨(toPoly D).map ι, hDmap, h0⟩
    have hpv : aeval x ((toPoly p).map ι) ≠ 0 :=
      fun h0 ↦ htrK ⟨(toPoly p).map ι, (Polynomial.map_ne_zero_iff ι.injective).mpr hsq.ne_zero, h0⟩
    have hpk_poly : (toPoly p) ^ k = toPoly Q * toPoly D := by
      have h1 := sub_eq_zero.mp
        (by rw [← toPoly_sub (R := F)]; exact (CPoly.isZero_iff _).mp hpkEq)
      rwa [toPoly_cpolyPow, toPoly_mul] at h1
    have hpk_ev : aeval x ((toPoly p).map ι) ^ k =
        aeval x ((toPoly Q).map ι) * aeval x ((toPoly D).map ι) := by
      have h1 := congrArg (fun R : F[X] ↦ aeval x (R.map ι)) hpk_poly
      simpa [Polynomial.map_pow, Polynomial.map_mul] using h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hrat : HasElementaryIntegral
        (aeval x ((toPoly (A.getD 0 [])).map ι) / aeval x ((toPoly D).map ι) * y ^ 0) := by
      rw [pow_zero, mul_one]
      have hr := hasElementaryIntegral_rational_in (R := Kc) hC x hx
        ((toPoly (A.getD 0 [])).map ι) ((toPoly D).map ι) hDmap 0
      simpa using hr
    set js := (List.range m).map (· + 1) |>.filter fun j ↦ !isZero (A.getD j [])
    set cs : List (STermF F) := js.map fun j ↦ (j, k, trim (CPoly.mul (A.getD j []) Q))
    let tVal : STermF F → E := fun c ↦
      aeval x ((toPoly c.2.2).map ι) * y ^ c.1 / aeval x ((toPoly p).map ι) ^ c.2.1
    have hsum_eq : (∑ r ∈ Finset.range m,
        aeval x ((toPoly (A.getD (r + 1) [])).map ι) / aeval x ((toPoly D).map ι) *
          y ^ (r + 1)) = (cs.map tVal).sum := by
      have hQv : aeval x ((toPoly Q).map ι) ≠ 0 :=
        fun h0 ↦ pow_ne_zero k hpv (by rw [hpk_ev, h0, zero_mul])
      let fTerm : ℕ → E := fun j ↦
        aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j
      let gTerm : ℕ → E := fun j ↦ tVal (j, k, trim (CPoly.mul (A.getD j []) Q))
      have hfg : ∀ j ∈ js, fTerm j = gTerm j := by
        intro j _
        dsimp only [fTerm, gTerm, tVal]
        rw [toPoly_trim, toPoly_mul, Polynomial.map_mul, map_mul, hpk_ev]
        field_simp
      rw [sum_range_filter_map fTerm (fun j ↦ !isZero (A.getD j [])) m (fun j hj ↦ by
        have hjz : isZero (A.getD j []) = true := by simpa using hj
        dsimp only [fTerm]; rw [(CPoly.isZero_iff _).mp hjz]; simp)]
      simp only [cs, List.map_map]
      congr 1
      exact List.map_congr_left hfg
    rw [hsum_eq, hasElementaryIntegral_add_iff_left hrat]
    have hterm : ∀ c ∈ cs, HasElementaryIntegral (tVal c) ↔ superTestGF (m + 1) p c = true := by
      intro c hc
      obtain ⟨⟨⟨hj0, hjn⟩, hk⟩, hnd⟩ := hcs c hc
      exact Differential.super_decides_pow_gen hC hCall x y hx ι (m + 1) p hsq hpd hy hgen
        c.1 hj0 hjn (by rw [hdeg]; exact_mod_cast of_decide_eq_false hnd) c.2.1 hk c.2.2
    obtain ⟨h0, h1⟩ := sum_terms_auxF tVal (superTestGF (m + 1) p) cs hterm
    split at h
    · rename_i hl; obtain rfl := Option.some.inj h; exact ⟨fun _ ↦ h0 hl, fun _ ↦ rfl⟩
    · rename_i hl; obtain rfl := Option.some.inj h
      exact ⟨fun hh ↦ Bool.noConfusion hh, fun hh ↦ absurd hh (h1 hl)⟩
    · cases h

end FastBranch

/-! ### Branches B & C: Jacobian torsion (`gcd(n, deg p) = 1`) and Möbius (`n ∣ deg p`) over `NF M` -/

section ExtBranches

/-- Computable lift of `CPoly (NF M₀)` into `CPoly (NF M)` sending the generator of `NF M₀` to
`θ₀ : NF M`. -/
def mapExt {M₀ M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (θ₀ : NF M)
    (q : CPoly (NF M₀)) : CPoly (NF M) :=
  q.map fun c ↦ evalQK c.1 θ₀

lemma evalQK_eq_nfHom (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    [Fact (Irreducible (toPoly M))] (θ₀ : NF M) (hθ₀ : aeval θ₀ (toPoly M₀) = 0) (c : NF M₀) :
    evalQK c.1 θ₀ = nfHom M₀ θ₀ hθ₀ c :=
  (Sup.embG_apply M₀ hθ₀ c).symm

lemma toPoly_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ q : CPoly R, toPoly (q.map f) = (toPoly q).map f
  | [] => by change (0 : S[X]) = Polynomial.map f 0; exact (Polynomial.map_zero f).symm
  | a :: q => by
    simp only [List.map_cons, toPoly_cons, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, toPoly_map_ringHom f q]

lemma getD_map_hom {α β : Type*} (f : α → β) (d : α) :
    ∀ (L : List α) (j : ℕ), (L.map f).getD j (f d) = f (L.getD j d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, j + 1 => getD_map_hom f d xs j

lemma toPoly_mapExt (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    [Fact (Irreducible (toPoly M))] (θ₀ : NF M) (hθ₀ : aeval θ₀ (toPoly M₀) = 0)
    (q : CPoly (NF M₀)) :
    toPoly (mapExt θ₀ q) = (toPoly q).map (nfHom M₀ θ₀ hθ₀) := by
  unfold mapExt
  have hfn : (fun c : NF M₀ ↦ evalQK c.1 θ₀) = ⇑(nfHom M₀ θ₀ hθ₀) := by
    funext c; exact evalQK_eq_nfHom M₀ M θ₀ hθ₀ c
  rw [hfn]
  exact toPoly_map_ringHom (nfHom M₀ θ₀ hθ₀) q

/-- Find a root `θ₀ ∈ NF M` of `M₀`, if one exists in `NF M`. -/
def findRootM0 (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M))] : Option (NF M) :=
  if M == M₀ then some (NFC.mk M [0, 1])
  else
    ((NFC.rootsInZ M (EllQuad.liftK (K := NF M) M₀)).getD []).find? fun θ ↦
      decide (evalQK M₀ θ = 0)

/-- Primitive `n`-th root of unity in `NF M` (`-1` when `n = 2`, `nfZeta M n` otherwise). -/
def findZeta (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (n : ℕ) : Option (NF M) :=
  if n = 2 then some (-1) else nfZeta M n

/-- Untrusted extension builder for `gcd(n, deg p) = 1`: starting from `M₀`, adjoins `ζₙ`, the
non-branch pole roots of `nbPartK f D`, and `n`-th roots of `f(α)` while `deg M ≤ cap`. -/
def buildPtsExtNF (cap n : ℕ) (M₀ : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    (p D : CPoly (NF M₀)) : ℕ → CPoly ℚ → CPoly ℚ
  | 0, M => M
  | fuel + 1, M =>
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      if cap < Kron.degC M then M
      else
        match findRootM0 M₀ M with
        | none => M
        | some θ₀ =>
          if (findZeta M n).isNone then
            match NFC.extStep M (divMod (xnMinus n (1 : NF M)) [-1, 1]).1 with
            | some ⟨M', _⟩ => buildPtsExtNF cap n M₀ p D fuel M'
            | none => M
          else
            let fM := trim (mapExt θ₀ p)
            let DM := trim (mapExt θ₀ D)
            let S := sqfreePart (trim (nbPartK fM DM))
            let rs := (nfRoots M S).dedup
            if rs.length + 1 < (trim S).length then
              match NFC.extStep M (divMod S (prodLin rs)).1 with
              | some ⟨M', _⟩ => buildPtsExtNF cap n M₀ p D fuel M'
              | none => M
            else
              match rs.find? (fun α ↦
                  ((NFC.rootsInZ M (xnMinus n (evalC fM α))).getD []).isEmpty) with
              | some α =>
                match NFC.extStep M (xnMinus n (evalC fM α)) with
                | some ⟨M', _⟩ => buildPtsExtNF cap n M₀ p D fuel M'
                | none => M
              | none => M
    else M

/-- Untrusted extension builder for `n ∣ deg p` (Möbius branch-point move): adjoins one root `e₀`
of `p`, `ζₙ`, and any non-branch pole roots/ordinates of the transformed curve while `deg M ≤ cap`. -/
def buildMobExtNF (cap n : ℕ) (M₀ : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    (p : CPoly (NF M₀)) (A : List (CPoly (NF M₀))) (D : CPoly (NF M₀)) :
    ℕ → CPoly ℚ → Option (CPoly ℚ × CPoly ℚ)
  | 0, M =>
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      (findRootM0 M₀ M).bind fun θ₀ ↦
        ((nfRoots M (trim (mapExt θ₀ p))).head?).map fun e₀ ↦ (M, e₀.1)
    else none
  | fuel + 1, M =>
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      match findRootM0 M₀ M with
      | none => none
      | some θ₀ =>
        let fM := trim (mapExt θ₀ p)
        match (nfRoots M fM).head? with
        | none =>
          if cap < Kron.degC M then none
          else
            match NFC.extStep M fM with
            | some ⟨M', _⟩ => buildMobExtNF cap n M₀ p A D fuel M'
            | none => none
        | some e₀ =>
          if (findZeta M n).isNone then
            if cap < Kron.degC M then none
            else
              match NFC.extStep M (divMod (xnMinus n (1 : NF M)) [-1, 1]).1 with
              | some ⟨M', _⟩ => buildMobExtNF cap n M₀ p A D fuel M'
              | none => some (M, e₀.1)
          else
            let AM := A.map (fun a ↦ trim (mapExt θ₀ a))
            let DM := trim (mapExt θ₀ D)
            match mobData fM n e₀ AM DM with
            | none => none
            | some (P, _, D') =>
              let S := sqfreePart (trim (nbPartK P D'))
              let rs := (nfRoots M S).dedup
              if rs.length + 1 < (trim S).length then
                if cap < Kron.degC M then some (M, e₀.1)
                else
                  match NFC.extStep M (divMod S (prodLin rs)).1 with
                  | some ⟨M', _⟩ => buildMobExtNF cap n M₀ p A D fuel M'
                  | none => some (M, e₀.1)
              else
                match rs.find? (fun α ↦
                    ((NFC.rootsInZ M (xnMinus n (evalC P α))).getD []).isEmpty) with
                | some α =>
                  if cap < Kron.degC M then some (M, e₀.1)
                  else
                    match NFC.extStep M (xnMinus n (evalC P α)) with
                    | some ⟨M', _⟩ => buildMobExtNF cap n M₀ p A D fuel M'
                    | none => some (M, e₀.1)
                | none => some (M, e₀.1)
    else none

/-- Fast torsion oracle on `NF M`: direct principal search `N ≤ 2` (`torsSearch`), then
`torsOracleF` with prime hints (`PF.hintT`). -/
def torsNF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (B np maxOrd : ℕ)
    (P : CPoly (NF M)) (n : ℕ) : List (NF M × NF M × ℕ) → Option (Option ℕ) :=
  torsOr (torsSearch P n 2)
    (torsOracleF (nfRedAt (M := M) (M.map Rat.num)) (searchCert P n)
      (PF.hintT (nfRedAt (M := M) (M.map Rat.num)) (searchCert P n)
        (primesBelow B) np maxOrd P n)
      P n)

lemma torsNF_spec (M : CPoly ℚ) (hM : Kron.irredQ M = true)
    [Fact (Irreducible (toPoly M))] (B np maxOrd : ℕ)
    (P : CPoly (NF M)) {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree (toPoly P)) (hcop : Nat.Coprime n (P.length - 1)) :
    TorsSpecN P n (torsNF M B np maxOrd P n) := by
  have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M (int_of_irredQ hM)).symm
  exact torsOr_spec (torsSearch_spec P hn 2)
    (torsOracleF_spec (nfRedAt (M := M) (M.map Rat.num)) (searchCert P n)
      (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ hsq hcop)

/-- **Branch B (`gcd(n, deg p) = 1`, general poles)**: decision over an extension `NF M` of
`NF M₀`. -/
def curveNFPtsAt (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    (n : ℕ) (p : CPoly (NF M₀)) (A : List (CPoly (NF M₀))) (D : CPoly (NF M₀))
    (B np maxOrd : ℕ) : Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    match findRootM0 M₀ M, findZeta M n with
    | some θ₀, some ζ =>
      if evalQK M₀ θ₀ = 0 ∧ 0 < n ∧ isPrimRoot M n ζ = true then
        let fM := trim (mapExt θ₀ p)
        let AM := A.map (fun a ↦ trim (mapExt θ₀ a))
        let DM := trim (mapExt θ₀ D)
        let nthF : NF M → NF M := if n = 2 then nfSqrt M else nfNth M n
        superFrontPtsG fM n ζ (torsNF M B np maxOrd fM n) (nfRoots M) nthF AM DM
      else none
    | _, _ => none
  else none

set_option maxHeartbeats 3200000 in
theorem curveNFPtsAt_spec {K' F' : Type u} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0)
    (x y : F') (hx : x′ = 1) (hgen : ∀ z : F', z ∈ K'⟮x⟯⟮y⟯)
    (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    (ι₀ : NF M₀ →+* K')
    (n : ℕ) (p : CPoly (NF M₀)) (A : List (CPoly (NF M₀))) (D : CPoly (NF M₀))
    (hy : y ^ n = aeval x ((toPoly p).map ι₀))
    (B np maxOrd : ℕ) (ans : Bool)
    (h : curveNFPtsAt M₀ M n p A D B np maxOrd = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι₀) / aeval x ((toPoly D).map ι₀) * y ^ j) := by
  unfold curveNFPtsAt at h
  by_cases hM : Kron.irredQ M = true
  swap; · simp only [hM] at h; cases h
  simp only [hM, ↓reduceDIte] at h
  have hMirr : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  rcases hθ : findRootM0 M₀ M with _ | θ₀ <;> rw [hθ] at h
  · cases h
  rcases hζ : findZeta M n with _ | ζ <;> rw [hζ] at h
  · cases h
  dsimp only at h
  by_cases hchk : evalQK M₀ θ₀ = 0 ∧ 0 < n ∧ isPrimRoot M n ζ = true
  swap; · simp only [hchk] at h; cases h
  simp only [hchk] at h
  obtain ⟨hθ0, hn, hprim⟩ := hchk
  rw [superFrontPtsG_eq] at h
  have hθ₀ : aeval θ₀ (toPoly M₀) = 0 := by rw [← EllQuad.evalQK_eq]; exact hθ0
  obtain ⟨E', iFE, iDE, iCE, φ, ι_M, _, hx', hgen', hext, hiff⟩ :=
    exists_nf_ext hC x y hx hgen M₀ M θ₀ hθ₀ ι₀
  letI := iFE; letI := iDE; letI := iCE
  letI : Differential (constants E') := ⟨0⟩
  haveI : DifferentialAlgebra (constants E') E' :=
    ⟨fun c ↦ by rw [show c′ = 0 from rfl, map_zero]; exact c.2⟩
  have hC' : ∀ c : constants E', c′ = 0 := fun _ ↦ rfl
  set j₀ : NF M₀ →+* NF M := nfHom M₀ θ₀ hθ₀
  -- Map identity: `aeval (φ x) ((toPoly (trim (mapExt θ₀ q))).map ι_M) = φ (aeval x ((toPoly q).map ι₀))`
  have hmap_ev : ∀ q : CPoly (NF M₀),
      aeval (φ x) ((toPoly (trim (mapExt θ₀ q))).map ι_M) =
        φ (aeval x ((toPoly q).map ι₀)) := by
    intro q
    rw [toPoly_trim, toPoly_mapExt M₀ M θ₀ hθ₀ q, Polynomial.map_map, aeval_def, eval₂_map,
      aeval_def, eval₂_map]
    have hcomp : ((algebraMap (constants E') E').comp (ι_M.comp j₀)) =
        φ.comp ((algebraMap K' F').comp ι₀) := by
      ext r; exact hext r
    rw [hcomp]
    symm
    exact hom_eval₂ (toPoly q) ((algebraMap K' F').comp ι₀) φ x
  have hy' : (φ y) ^ n = aeval (φ x) ((toPoly (trim (mapExt θ₀ p))).map ι_M) := by
    rw [hmap_ev p, ← map_pow, hy]
  have hspec := superFrontPts_spec hC' (φ x) (φ y) hx' ι_M (trim (mapExt θ₀ p)) hn hy' hgen'
    (isPrimRoot_spec hn hprim) _
    (fun hsq hcop ↦ torsNF_spec M hM B np maxOrd _ hn hsq hcop) _ _ _ _ ans h
  rw [hiff, hspec]
  refine Iff.of_eq (congrArg HasElementaryIntegral ?_)
  rw [map_sum φ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hAj : (A.map (fun a ↦ trim (mapExt θ₀ a))).getD j ([] : CPoly (NF M)) =
      trim (mapExt θ₀ (A.getD j ([] : CPoly (NF M₀)))) :=
    getD_map_hom (fun a : CPoly (NF M₀) ↦ trim (mapExt θ₀ a)) ([] : CPoly (NF M₀)) A j
  change aeval (φ x) ((toPoly ((A.map (fun a ↦ trim (mapExt θ₀ a))).getD j ([] : CPoly (NF M)))).map ι_M) /
      aeval (φ x) ((toPoly (trim (mapExt θ₀ D))).map ι_M) * (φ y) ^ j =
    φ (aeval x ((toPoly (A.getD j ([] : CPoly (NF M₀)))).map ι₀) /
      aeval x ((toPoly D).map ι₀) * y ^ j)
  rw [hAj, hmap_ev, hmap_ev, map_mul, map_div₀, map_pow]

/-- **Branch C (`n ∣ deg p`, Möbius move at a branch point `e₀`)**: decision over an extension
`NF M` of `NF M₀`. -/
def curveNFMobAt (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    (e₀ : CPoly ℚ) (n : ℕ) (p : CPoly (NF M₀)) (A : List (CPoly (NF M₀))) (D : CPoly (NF M₀))
    (B np maxOrd : ℕ) : Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    match findRootM0 M₀ M, findZeta M n with
    | some θ₀, some ζ =>
      if evalQK M₀ θ₀ = 0 ∧ 0 < n ∧ isPrimRoot M n ζ = true then
        let fM := trim (mapExt θ₀ p)
        let AM := A.map (fun a ↦ trim (mapExt θ₀ a))
        let DM := trim (mapExt θ₀ D)
        let nthF : NF M → NF M := if n = 2 then nfSqrt M else nfNth M n
        superFrontMobF fM n ζ (fun P ↦ torsNF M B np maxOrd P n) (nfRoots M) nthF
          (NFC.mk M e₀) AM DM
      else none
    | _, _ => none
  else none

set_option maxHeartbeats 3200000 in
theorem curveNFMobAt_spec {K' F' : Type u} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0)
    (x y : F') (hx : x′ = 1) (hgen : ∀ z : F', z ∈ K'⟮x⟯⟮y⟯)
    (M₀ M : CPoly ℚ) [Fact (Irreducible (toPoly M₀))]
    (ι₀ : NF M₀ →+* K')
    (e₀ : CPoly ℚ) (n : ℕ) (p : CPoly (NF M₀)) (A : List (CPoly (NF M₀))) (D : CPoly (NF M₀))
    (hy : y ^ n = aeval x ((toPoly p).map ι₀))
    (B np maxOrd : ℕ) (ans : Bool)
    (h : curveNFMobAt M₀ M e₀ n p A D B np maxOrd = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι₀) / aeval x ((toPoly D).map ι₀) * y ^ j) := by
  unfold curveNFMobAt at h
  by_cases hM : Kron.irredQ M = true
  swap; · simp only [hM] at h; cases h
  simp only [hM, ↓reduceDIte] at h
  have hMirr : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  rcases hθ : findRootM0 M₀ M with _ | θ₀ <;> rw [hθ] at h
  · cases h
  rcases hζ : findZeta M n with _ | ζ <;> rw [hζ] at h
  · cases h
  dsimp only at h
  by_cases hchk : evalQK M₀ θ₀ = 0 ∧ 0 < n ∧ isPrimRoot M n ζ = true
  swap; · simp only [hchk] at h; cases h
  simp only [hchk] at h
  obtain ⟨hθ0, hn, hprim⟩ := hchk
  rw [superFrontMobF_eq] at h
  have hθ₀ : aeval θ₀ (toPoly M₀) = 0 := by rw [← EllQuad.evalQK_eq]; exact hθ0
  obtain ⟨E', iFE, iDE, iCE, φ, ι_M, _, hx', hgen', hext, hiff⟩ :=
    exists_nf_ext hC x y hx hgen M₀ M θ₀ hθ₀ ι₀
  letI := iFE; letI := iDE; letI := iCE
  letI : Differential (constants E') := ⟨0⟩
  haveI : DifferentialAlgebra (constants E') E' :=
    ⟨fun c ↦ by rw [show c′ = 0 from rfl, map_zero]; exact c.2⟩
  have hC' : ∀ c : constants E', c′ = 0 := fun _ ↦ rfl
  set j₀ : NF M₀ →+* NF M := nfHom M₀ θ₀ hθ₀
  have hmap_ev : ∀ q : CPoly (NF M₀),
      aeval (φ x) ((toPoly (trim (mapExt θ₀ q))).map ι_M) =
        φ (aeval x ((toPoly q).map ι₀)) := by
    intro q
    rw [toPoly_trim, toPoly_mapExt M₀ M θ₀ hθ₀ q, Polynomial.map_map, aeval_def, eval₂_map,
      aeval_def, eval₂_map]
    have hcomp : ((algebraMap (constants E') E').comp (ι_M.comp j₀)) =
        φ.comp ((algebraMap K' F').comp ι₀) := by
      ext r; exact hext r
    rw [hcomp]
    symm
    exact hom_eval₂ (toPoly q) ((algebraMap K' F').comp ι₀) φ x
  have hy' : (φ y) ^ n = aeval (φ x) ((toPoly (trim (mapExt θ₀ p))).map ι_M) := by
    rw [hmap_ev p, ← map_pow, hy]
  have hspec := superFrontMob_spec hC' (φ x) (φ y) hx' ι_M (trim (mapExt θ₀ p)) hn hy' hgen'
    (isPrimRoot_spec hn hprim) _
    (fun P hsq hcop ↦ torsNF_spec M hM B np maxOrd P hn hsq hcop) _ _ (NFC.mk M e₀) _ _ ans h
  rw [hiff, hspec]
  refine Iff.of_eq (congrArg HasElementaryIntegral ?_)
  rw [map_sum φ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hAj : (A.map (fun a ↦ trim (mapExt θ₀ a))).getD j ([] : CPoly (NF M)) =
      trim (mapExt θ₀ (A.getD j ([] : CPoly (NF M₀)))) :=
    getD_map_hom (fun a : CPoly (NF M₀) ↦ trim (mapExt θ₀ a)) ([] : CPoly (NF M₀)) A j
  change aeval (φ x) ((toPoly ((A.map (fun a ↦ trim (mapExt θ₀ a))).getD j ([] : CPoly (NF M)))).map ι_M) /
      aeval (φ x) ((toPoly (trim (mapExt θ₀ D))).map ι_M) * (φ y) ^ j =
    φ (aeval x ((toPoly (A.getD j ([] : CPoly (NF M₀)))).map ι₀) /
      aeval x ((toPoly D).map ι₀) * y ^ j)
  rw [hAj, hmap_ev, hmap_ev, map_mul, map_div₀, map_pow]

end ExtBranches

/-! ### Full per-factor decision and `UOK` wrapper -/

section TopLevel

/-- Extract a constant root node `(m, C, c)` with `akcC C = true` and `polyOf C = some [c]`. -/
def cstRootNF (t : UE) : Option (ℕ × UE × ℚ) :=
  match t with
  | .root m C =>
    if akcC C then
      match polyOf C with
      | some [c] => some (m, C, c)
      | _ => none
    else none
  | _ => none

/-- Combined decision on `yⁿ = p(x)` over one irreducible factor `M₀` of `Xᵐ − c`:
1. Normalizes `e` on `yⁿ = p(x)` over `NF M₀`;
2. Tries fast residue-free `curveNFFast`;
3. If `gcd(n, deg p) = 1`, builds pole-splitting extension `M` (`deg M ≤ 12`) and runs
   `curveNFPtsAt`;
4. If `n ∣ deg p`, builds branch-point extension `(M, e₀)` (`deg M ≤ 12`) and runs
   `curveNFMobAt`. -/
def curveNFFor (M₀ : CPoly ℚ) (n : ℕ) (rκ a₀ e : UE) : Option Bool :=
  if hM₀ : Kron.irredQ M₀ = true then
    if 1 < n then
      haveI : Fact (Irreducible (toPoly M₀)) := ⟨Kron.irredQ_sound M₀ hM₀⟩
      let k₀ : NF M₀ := NFC.mk M₀ [0, 1]
      let cst : UE → Option (NF M₀) := fun s ↦ if s = rκ then some k₀ else none
      (UE.polyC cst a₀).bind fun p0 ↦
        let p := trim p0
        -- Require genus ≥ 1 (`n = 2 ∧ deg p ≥ 3`, or `n ≥ 3 ∧ deg p ≥ 2`) and squarefree `p`
        let degp := p.length - 1
        if squarefreeCheck p && decide ((n = 2 ∧ 3 ≤ degp) ∨ (3 ≤ n ∧ 2 ≤ degp)) then
          (normCurveNF n p rκ (.root n a₀) k₀ e).bind fun ⟨A, D⟩ ↦
            (curveNFFast n p A D).orElse fun _ ↦
              -- (a134) extensions built from fields of degree at most 4 and used only up to
              -- degree 8: the factorizations over larger fields and the torsion search there
              -- take tens of seconds (`1/((x² + 1)√(x³ + √2 x + 1))`: degree 16, 11 s to build)
              if Nat.Coprime n degp then
                let M := buildPtsExtNF 4 n M₀ p D 6 M₀
                if Kron.degC M ≤ 8 then curveNFPtsAt M₀ M n p A D 300 10 400 else none
              else if n ∣ degp then
                (buildMobExtNF 4 n M₀ p A D 6 M₀).bind fun ⟨M, e₀⟩ ↦
                  if Kron.degC M ≤ 8 then curveNFMobAt M₀ M e₀ n p A D 300 10 400 else none
              else none
        else none
    else none
  else none

lemma polyC_single_nodes {R : Type*} [Field R] [DecidableEq R] (rκ : UE) (k₀ : R) :
    ∀ (u : UE) (p : CPoly R),
      UE.polyC (fun s ↦ if s = rκ then some k₀ else none) u = some p →
      ∀ nd ∈ u.nodes, nd ∈ rκ.nodes
  | .x, _, _, _, hnd | .cst _, _, _, _, hnd => by simp [UE.nodes] at hnd
  | .neg u, _, h, nd, hnd => by
    simp only [UE.polyC] at h
    obtain ⟨p₁, h₁, _⟩ := Option.bind_eq_some_iff.mp h
    exact polyC_single_nodes rκ k₀ u p₁ h₁ nd hnd
  | .inv u, _, h, nd, hnd => by
    simp only [UE.polyC] at h
    obtain ⟨p₁, h₁, _⟩ := Option.bind_eq_some_iff.mp h
    exact polyC_single_nodes rκ k₀ u p₁ h₁ nd hnd
  | .add u v, _, h, nd, hnd => by
    simp only [UE.polyC] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_append.mp hnd with hnd | hnd
    exacts [polyC_single_nodes rκ k₀ u p₁ h₁ nd hnd, polyC_single_nodes rκ k₀ v p₂ h₂ nd hnd]
  | .mul u v, _, h, nd, hnd => by
    simp only [UE.polyC] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_append.mp hnd with hnd | hnd
    exacts [polyC_single_nodes rκ k₀ u p₁ h₁ nd hnd, polyC_single_nodes rκ k₀ v p₂ h₂ nd hnd]
  | .root m u, _, h, nd, hnd => by
    simp only [UE.polyC] at h
    by_cases heq : UE.root m u = rκ
    · rwa [heq] at hnd
    · simp only [heq, ↓reduceIte] at h; cases h
  | .exp _, _, h, _, _ | .log _, _, h, _, _ | .atan _, _, h, _, _ => by
    simp [UE.polyC] at h

set_option maxHeartbeats 3200000 in
theorem curveNFFor_spec {K' F' : Type u} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (M₀ : CPoly ℚ) (n : ℕ) (rκ a₀ e : UE) (ans : Bool)
    (h : curveNFFor M₀ n rκ a₀ e = some ans)
    (hrκ_nd : ∀ nd ∈ rκ.nodes, nd = rκ)
    (hrY_mem : UE.root n a₀ ∈ e.nodes)
    (hC : ∀ c : K', c′ = 0)
    (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hκ' : (ρ rκ)′ = 0) (hroot : aeval (ρ rκ) (toPoly M₀) = 0) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold curveNFFor at h
  by_cases hM₀ : Kron.irredQ M₀ = true
  swap; · simp only [hM₀] at h; cases h
  simp only [hM₀, ↓reduceDIte] at h
  by_cases hn1 : 1 < n
  swap; · simp only [hn1, ↓reduceIte] at h; cases h
  simp only [hn1, ↓reduceIte] at h
  have hM₀irr : Fact (Irreducible (toPoly M₀)) := ⟨Kron.irredQ_sound M₀ hM₀⟩
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hpg : (squarefreeCheck (trim p0) &&
      decide ((n = 2 ∧ 3 ≤ (trim p0).length - 1) ∨ (3 ≤ n ∧ 2 ≤ (trim p0).length - 1))) = true
  swap; · simp only [hpg] at h; cases h
  simp only [hpg, ↓reduceIte] at h
  obtain ⟨⟨A, D⟩, hnorm, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨κ₀, hκ₀⟩ := hconst (ρ rκ) hκ'
  have hrootK : aeval κ₀ (toPoly M₀) = 0 := by
    apply (algebraMap K' F').injective
    rw [map_zero, NFC.aeval_ringHom_rat, hκ₀]
    exact hroot
  let ι₀ : NF M₀ →+* K' := nfHom M₀ κ₀ hrootK
  let ι₀F : NF M₀ →+* F' := (algebraMap K' F').comp ι₀
  have hι₀_gen : ι₀F (NFC.mk M₀ [0, 1]) = ρ rκ := by
    change algebraMap K' F' (nfHom M₀ κ₀ hrootK (NFC.mk M₀ [0, 1])) = ρ rκ
    rw [nfHom_gen, hκ₀]
  have htrK : Transcendental K' x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hinj : ∀ P : (NF M₀)[X], eval₂ ι₀F x P = 0 → P = 0 := by
    intro P hP
    have hP' : aeval x (P.map ι₀) = 0 := by rwa [aeval_def, eval₂_map]
    by_contra hne
    exact htrK ⟨P.map ι₀, (Polynomial.map_ne_zero_iff ι₀.injective).mpr hne, hP'⟩
  set p := trim p0
  set y := ρ (.root n a₀)
  have hp_val : UE.val x ρ a₀ = eval₂ ι₀F x (toPoly p) := by
    rw [toPoly_trim]
    exact UE.polyC_val x ρ (fun s ↦ if s = rκ then some (NFC.mk M₀ [0, 1]) else none) ι₀F
      (fun s r hs ↦ by split_ifs at hs with heq; obtain rfl := Option.some.inj hs; rw [heq, hι₀_gen])
      a₀ p0 hp0
  have hy_eval : y ^ n = eval₂ ι₀F x (toPoly p) := by
    rw [← hp_val]; exact hR.1 n a₀ hrY_mem
  have hy : y ^ n = aeval x ((toPoly p).map ι₀) := by
    rwa [aeval_def, eval₂_map]
  have hgen_xy : ∀ z : F', z ∈ K'⟮x⟯⟮y⟯ := by
    have ha₀_nd : ∀ nd ∈ a₀.nodes, nd = rκ :=
      fun nd hnd ↦ hrκ_nd nd (polyC_single_nodes rκ (NFC.mk M₀ [0, 1]) a₀ p0 hp0 nd hnd)
    have hrY_nd : ∀ nd ∈ (UE.root n a₀).nodes, nd = rκ ∨ nd = .root n a₀ := by
      intro nd hnd
      simp only [UE.nodes, List.mem_append, List.mem_singleton] at hnd
      exact hnd.imp (ha₀_nd nd) id
    have he_nd : ∀ nd ∈ e.nodes, nd = rκ ∨ nd = .root n a₀ := by
      intro nd hnd
      rcases normCurveNF_nodes n p rκ (.root n a₀) (NFC.mk M₀ [0, 1]) e (A, D) hnorm nd hnd with
        h1 | h2
      · exact hrY_nd nd h1
      · exact Or.inl (hrκ_nd nd h2)
    set Lxy : IntermediateField K' F' := (K'⟮x⟯⟮y⟯).restrictScalars K'
    intro z
    suffices hz : z ∈ Lxy from hz
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (hw | ⟨nd, hnd, rfl⟩)
    · rw [hw]; exact (K'⟮x⟯⟮y⟯).algebraMap_mem ⟨x, mem_adjoin_simple_self K' x⟩
    · rcases he_nd nd hnd with hndK | hndY
      · rw [hndK, ← hκ₀]; exact Lxy.algebraMap_mem κ₀
      · rw [hndY]; exact mem_adjoin_simple_self _ y
  obtain ⟨_, _, hval_e⟩ := normCurveNF_val ι₀F x y ρ hinj n hn1 p rκ (.root n a₀)
    (NFC.mk M₀ [0, 1]) rfl hι₀_gen hy_eval e (A, D) hnorm
  have hval_sum : UE.val x ρ e = ∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι₀) / aeval x ((toPoly D).map ι₀) * y ^ j := by
    rw [hval_e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [aeval_def, eval₂_map]
    rfl
  rw [hval_sum]
  rcases hfast : curveNFFast n p A D with _ | b
  · rw [hfast] at h
    simp only [Option.orElse_none] at h
    split_ifs at h with hcop hdeg hdvd
    all_goals first
      | exact curveNFPtsAt_spec hC x y hx hgen_xy M₀ _ ι₀ n p A D hy 300 10 400 ans h
      | cases h
      | (obtain ⟨⟨M, e₀⟩, _, hmob⟩ := Option.bind_eq_some_iff.mp h
         split_ifs at hmob
         all_goals first
           | exact curveNFMobAt_spec hC x y hx hgen_xy M₀ M ι₀ e₀ n p A D hy 300 10 400 ans hmob
           | cases hmob)
  · rw [hfast] at h
    obtain rfl := Option.some.inj h
    exact curveNFFast_spec hC hconst x y hx ι₀ n p A D hy hgen_xy b hfast

/-- Run `curveNFFor` across all irreducible factors of `kᵐ − c = s ∏ fs`, answering when all
factors agree. -/
def runCurveNF (fs : List (CPoly ℚ)) (s : ℚ) (m : ℕ) (C : UE) (c : ℚ)
    (n : ℕ) (a₀ e : UE) : Option Bool :=
  if decide (0 < m) && (polyOf C == some [c]) &&
      decide (UE.root m C ∈ e.nodes) && decide (UE.root n a₀ ∈ e.nodes) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC m c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (curveNFFor f₀ n (.root m C) a₀ e).bind fun b ↦
        if fs'.all (fun f ↦ curveNFFor f n (.root m C) a₀ e == some b) then some b else none
  else none

theorem runCurveNF_spec {K' F' : Type u} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (fs : List (CPoly ℚ)) (s : ℚ) (m : ℕ) (C : UE) (c : ℚ) (n : ℕ) (a₀ e : UE) (ans : Bool)
    (h : runCurveNF fs s m C c n a₀ e = some ans)
    (hC : ∀ c : K', c′ = 0)
    (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runCurveNF at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hm, hpC⟩, hrκ_mem⟩, hrY_mem⟩, hprod⟩ := hchk
  have hCn : C.nodes = [] := polyOf_nodes_nil C [c] hpC
  have hrκ_nd : ∀ nd ∈ (UE.root m C).nodes, nd = .root m C := by
    intro nd hnd; simp [UE.nodes, hCn] at hnd; exact hnd
  have hκm : ρ (.root m C) ^ m = (c : F') := by
    rw [← P_cst x c, ← polyOf_val x ρ C [c] hpC]
    exact hR.1 m C hrκ_mem
  have hκ' := kappa_deriv m hm c _ hκm
  obtain ⟨f, hfs, hf0⟩ := kappa_root fs s m hm c hprod _ hκm
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    dsimp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : curveNFFor f n (.root m C) a₀ e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact curveNFFor_spec f n (.root m C) a₀ e b hfb hrκ_nd hrY_mem hC hconst x ρ hx hR hG hκ' hf0

end TopLevel

end Uni.CurveNF

namespace Uni

open UE CPoly Uni.CurveNF

/-- **Computable genus ≥ 1 hyperelliptic / superelliptic curve decider over algebraic number fields
`ℚ(κ)` (`Uni.UOK`).**
Decides integrands on `yⁿ = p(x)` (`n ≥ 2`, `p ∈ ℚ(κ)[x]` squarefree of genus ≥ 1), such as
`1/√(x³ + √2 x + 1)`, `(x + √2)/√(x³ + √2 x + 1)`, `(√2 x + 3)/(x √(x³ + 2 x² + 2√2 x + 1))`,
`1/√(x⁴ + √2 x + 1)`, `1/∛(x⁴ + √2 x + 1)`, etc. -/
def uDecideCurveNF (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  let csts := ns.filterMap cstRootNF
  let rads := ns.filterMap fun t ↦ match t with
    | .root n a₀ => if 2 ≤ n && !(akcC a₀) then some (n, a₀) else none
    | _ => none
  match csts, rads with
  | [(m, C, c)], [(n, a₀)] =>
    if 0 < m ∧ m ≤ 12 then
      runCurveNF (autoK m c).1 (autoK m c).2 m C c n a₀ e
    else none
  | _, _ => none

/-- **`uDecideCurveNF` is unconditionally sound (`Uni.UOK`).** -/
theorem uDecideCurveNF_ok : UOK uDecideCurveNF := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideCurveNF at h
  dsimp only at h
  split at h
  · split_ifs at h
    exact runCurveNF_spec _ _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

end Uni
