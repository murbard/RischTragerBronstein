import RischTragerBronstein.Mixed.EigSumUni189
import RischTragerBronstein.Mixed.ExactSplit183

/-!
# Eigen-terms whose character fails `HJ`: the radical of lower order (a193)

On `yⁿ = G(x)` a term `R(x) yʲ` is outside a189's `eigSumDec` when `n ∣ j aᵢ` for a multiplicity
`aᵢ` of `G` (`EigCurve.HJ` fails): `root(x²(x + 1)³, 6)³ = ± x (x + 1) √(x + 1)`. Such a power
is a radical of lower order: with `d = gcd(n, j₁, …)` over the exponents present, `n' = n/d` and
`G = ρ^{n'} G₁` (a checked identity of polynomials),

  `v = y^d/ρ(x)` satisfies `v^{n'} = G₁(x)` and `R yʲ = R ρ^{j/d} v^{j/d}`.

The sum lies in `M = Kc(x, v)`, a differential subfield over which the field `Kc(x, y)` of the
input is algebraic (`y^d = ρ v`), so that the sum has an elementary integral over `Kc(x, y)` iff
it has one over `M` (`hasElementaryIntegral_isAlgebraic_iff`), and there a189's `eigSumDec_spec`
decides it on the curve `v^{n'} = G₁` when the hypotheses hold for the reduced curve.

* `EigU.eigRedDec n G ts`, **`EigU.eigRedDec_spec`**;
* `Uni.uDecideEigRed`, **`Uni.uDecideEigRed_ok : UOK uDecideEigRed`**;
* `Uni.uDecideEigMix k`, **`Uni.uDecideEigMix_ok`**: a sum over several classes of exponents
  (`gcd(j, n)`): a class decided elementary is split off (a183's `ES.exactSplit_ok`: `f + h` with
  `f` elementary is elementary iff `h` is), up to `k` times. A sum in which two classes have no
  elementary integral is **not** decided: that needs "elementary implies every class is"
  (a trace to `Kc(x, y^d)`), which is not formalised here.

No choice of a root of unity and no branch is involved: `v` is defined from `y` (the sign of
`√(x + 1)` above is the one that `y³/(x (x + 1))` has).
-/

open Polynomial Differential IntermediateField

namespace EigU

open CPoly Biquad

/-- `D₀ = G`, `Dᵢ₊₁ = gcd(Dᵢ, Dᵢ′)` (not trusted). -/
def sfChain : ℕ → CPoly ℚ → List (CPoly ℚ)
  | 0, _ => []
  | f + 1, D =>
    let D := trim D
    if D.length ≤ 1 then [D] else D :: sfChain f (gcd D (deriv D))

/-- The proposal `(ρ, G₁)` with `G = ρ^{n'} G₁` (not trusted): `ρ` is the product of the prime
factors of `G` to the powers `⌊aᵢ/n'⌋`. -/
def redProp (n' : ℕ) (G : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let ch := sfChain (G.length + 1) G
  let S : ℕ → CPoly ℚ := fun k ↦ trim (divMod (ch.getD (k - 1) [1]) (ch.getD k [1])).1
  let ρ := trim ((List.range (ch.length / n')).foldl
    (fun (acc : CPoly ℚ) (m : ℕ) ↦ mul acc (S ((m + 1) * n'))) [1])
  let ρ := if isZero ρ then [1] else trim (smul (1 / lead ρ) ρ)
  (ρ, trim (divMod G (powC ρ n')).1)

/-- `(R, yʲ) ↦ (R ρ^{j/d}, v^{j/d})`. -/
def redT (d : ℕ) (ρ : CPoly ℚ) (t : ℕ × CPoly ℚ × CPoly ℚ) : ℕ × CPoly ℚ × CPoly ℚ :=
  (t.1 / d, mul t.2.1 (powC ρ (t.1 / d)), t.2.2)

/-- The gcd of the order and of the exponents present. -/
def redD (n : ℕ) (ts : List (ℕ × CPoly ℚ × CPoly ℚ)) : ℕ :=
  ts.foldl (fun (g : ℕ) (t : ℕ × CPoly ℚ × CPoly ℚ) ↦ Nat.gcd g t.1) n

/-- **The decision for `∑ (Rn/Rd) yʲ` on `yⁿ = G` through the radical of lower order**
`v = y^d/ρ`, `v^{n/d} = G₁`. -/
def eigRedDec (n : ℕ) (G : CPoly ℚ) (ts : List (ℕ × CPoly ℚ × CPoly ℚ)) : Option Bool :=
  if beq G (mul (powC (redProp (n / redD n ts) G).1 (n / redD n ts))
        (redProp (n / redD n ts) G).2) &&
      !isZero (redProp (n / redD n ts) G).1 && decide (0 < redD n ts) &&
      decide (redD n ts * (n / redD n ts) = n) &&
      ts.all (fun t ↦ decide (redD n ts ∣ t.1)) then
    eigSumDec (n / redD n ts) (redProp (n / redD n ts) G).2
      (ts.map (redT (redD n ts) (redProp (n / redD n ts) G).1))
  else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma aevalQ_mem (N : IntermediateField Kc E) (x : E) (hx : x ∈ N) (q : ℚ[X]) :
    aeval x q ∈ N := by
  have h1 : aeval x q = aeval x (q.map (algebraMap ℚ Kc)) := by
    rw [aeval_map_algebraMap]
  rw [h1]
  exact Algebra.adjoin_le (S := N.toSubalgebra) (Set.singleton_subset_iff.mpr hx)
    (Polynomial.aeval_mem_adjoin_singleton Kc x)

set_option maxHeartbeats 1600000 in
-- the subfield, its derivation, the transfer
/-- **`eigRedDec` is correct**: its answer is the decision for the sum in the field
`Kc(x, y)`, `yⁿ = G(x)`. -/
theorem eigRedDec_spec (n : ℕ) (G : CPoly ℚ) (ts : List (ℕ × CPoly ℚ × CPoly ℚ)) (ans : Bool)
    (h : eigRedDec n G ts = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (hy : y ^ n = P x G) (hy0 : y ≠ 0)
    (hn : n ≠ 0) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral ((ts.map fun t ↦ fr x t.2 * y ^ t.1).sum) := by
  classical
  unfold eigRedDec at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hGe, hρ0⟩, hd⟩, hdn⟩, hdiv⟩ := hok
  generalize redD n ts = d at *
  generalize hn' : n / d = n' at *
  generalize (redProp n' G).1 = ρ at *
  generalize (redProp n' G).2 = G₁ at *
  have hn'0 : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [← hdn, h0, mul_zero])
  have hPρ : P x ρ ≠ 0 := Curves.MT.Front.P_ne_zero hC x hx ρ hρ0
  have hpc : ∀ k : ℕ, P x (powC ρ k) = P x ρ ^ k := fun k ↦ by simp [P]
  have hGe' : P x G = P x ρ ^ n' * P x G₁ := by
    have h1 := (beq_iff _ _).mp hGe
    rw [← hpc, ← P_mul]
    simp only [P]
    rw [h1]
  set v : E := y ^ d / P x ρ with hvdef
  have hv : v ^ n' = P x G₁ := by
    rw [hvdef, div_pow, ← pow_mul, hdn, hy, hGe']
    field_simp
  have hv0 : v ≠ 0 := div_ne_zero (pow_ne_zero _ hy0) hPρ
  have hsum : (ts.map fun t ↦ fr x t.2 * y ^ t.1).sum =
      ((ts.map (redT d ρ)).map fun t ↦ fr x t.2 * v ^ t.1).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
    obtain ⟨k, hk⟩ := hdiv t ht
    simp only [Function.comp, redT, fr, hk, Nat.mul_div_cancel_left k hd, P_mul, hpc]
    rw [hvdef, div_pow, ← pow_mul]
    field_simp
  -- the subfield `M = Kc(x, v)`
  let M : IntermediateField Kc E := adjoin Kc ({x} ∪ {v})
  have hxM : x ∈ M := subset_adjoin Kc _ (Or.inl rfl)
  have hvM : v ∈ M := subset_adjoin Kc _ (Or.inr rfl)
  have hv' : v′ ∈ M := by
    have h1 : (v ^ n')′ = (P x G₁)′ := by rw [hv]
    rw [Derivation.leibniz_pow, P, deriv_aeval_rat x hx] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have hvn : (n' : E) * v ^ (n' - 1) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hn'0.ne') (pow_ne_zero _ hv0)
    have h2 : v′ = aeval x (derivative (toPoly G₁)) / ((n' : E) * v ^ (n' - 1)) := by
      rw [eq_div_iff hvn]
      linear_combination h1
    rw [h2]
    exact div_mem (aevalQ_mem M x hxM _) (mul_mem (IntermediateField.natCast_mem M n') (pow_mem hvM _))
  have hM : DerivClosed M := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set ({x} ∪ {v}) (by
      rintro w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw, hx]; exact one_mem _
      · rw [Set.mem_singleton_iff.mp hw]
        exact (le_sup_right : adjoin Kc ({x} ∪ {v} : Set E) ≤
          ⊥ ⊔ adjoin Kc ({x} ∪ {v} : Set E)) hv')
    rwa [bot_sup_eq] at h
  letI : Differential M := differentialOfDerivClosed hM
  haveI : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hM
  haveI : DifferentialAlgebra Kc M := ⟨fun k ↦ Subtype.ext (by
    change (algebraMap Kc E k)′ = algebraMap Kc E k′
    rw [deriv_algebraMap])⟩
  let x₁ : M := ⟨x, hxM⟩
  let v₁ : M := ⟨v, hvM⟩
  have hPc : ∀ q : CPoly ℚ, ((P x₁ q : M) : E) = P x q := fun q ↦ by
    change algebraMap M E (aeval x₁ (toPoly q)) = aeval x (toPoly q)
    rw [← aeval_algebraMap_apply]
    rfl
  have hx₁ : x₁′ = 1 := Subtype.ext hx
  have hv₁ : v₁ ^ n' = P x₁ G₁ := Subtype.ext (by
    rw [hPc]
    exact hv)
  have hgen₁ : ∀ z : M, z ∈ Kc⟮x₁⟯⟮v₁⟯ := by
    intro z
    let T : IntermediateField Kc M := (Kc⟮x₁⟯⟮v₁⟯).restrictScalars Kc
    have hle : M ≤ T.map M.val := adjoin_le_iff.mpr (by
      rintro w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨x₁, (Kc⟮x₁⟯⟮v₁⟯).algebraMap_mem
          ⟨x₁, mem_adjoin_simple_self Kc x₁⟩, rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨v₁, mem_adjoin_simple_self _ v₁, rfl⟩)
    obtain ⟨w, hw, hwz⟩ := hle z.2
    have hwz' : w = z := Subtype.ext hwz
    exact hwz' ▸ hw
  have key := eigSumDec_spec n' G₁ _ ans h hC x₁ v₁ hx₁ hv₁ hgen₁
  -- `E` is algebraic over `M`
  have halg : Algebra.IsAlgebraic M E := by
    refine ⟨fun z ↦ ?_⟩
    have hz : z ∈ adjoin Kc ({x} ∪ {y} : Set E) := by
      rw [← adjoin_adjoin_left]
      exact hgen z
    have hyA : IsAlgebraic M y := by
      refine ⟨X ^ d - C (P x₁ ρ * v₁), X_pow_sub_C_ne_zero hd _, ?_⟩
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      change y ^ d - ((P x₁ ρ * v₁ : M) : E) = 0
      rw [MulMemClass.coe_mul, hPc]
      change y ^ d - P x ρ * v = 0
      rw [hvdef]
      field_simp
      ring
    let A : IntermediateField Kc E := (algebraicClosure M E).restrictScalars Kc
    have hle : adjoin Kc ({x} ∪ {y} : Set E) ≤ A := adjoin_le_iff.mpr (by
      rintro w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw]
        exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap x₁)
      · rw [Set.mem_singleton_iff.mp hw]
        exact mem_algebraicClosure_iff.mpr hyA)
    exact mem_algebraicClosure_iff.mp (hle hz)
  have hval : algebraMap M E (((ts.map (redT d ρ)).map fun t ↦ fr x₁ t.2 * v₁ ^ t.1).sum) =
      ((ts.map (redT d ρ)).map fun t ↦ fr x t.2 * v ^ t.1).sum := by
    rw [map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    simp only [Function.comp, fr, map_mul, map_div₀, map_pow]
    change ((P x₁ _ : M) : E) / ((P x₁ _ : M) : E) * v ^ _ = _
    rw [hPc, hPc]
  rw [hsum, key, ← hval, hasElementaryIntegral_isAlgebraic_iff halg]

end EigU

namespace Uni

open UE CPoly Biquad EigU

/-- **A sum of terms `R(x) · root(n, G)^e` whose exponents have a common factor with `n`, or
whose radicand has `n/d`-th powers**: read on the radical of lower order (`EigU.eigRedDec`). -/
def uDecideEigRed (e : UE) : Option Bool :=
  match e.nodes.head? with
  | some (.root n g) =>
    if nodesIn e [.root n g] = true then
      (polyOf g).bind fun p ↦
        if isZero p || n == 0 then none
        else (readAll (n, g) (summands e)).bind fun ts ↦ eigRedDec n p (ts.map (normT n p))
    else none
  | _ => none

universe u

/-- **`uDecideEigRed` is correct.** -/
theorem uDecideEigRed_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideEigRed e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideEigRed at h
  split at h
  · next n g hhead =>
    split_ifs at h with hN
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hc
    obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
    obtain ⟨hp0, hn⟩ := hc
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦
      Curves.MT.Front.P_ne_zero hC x hx q hq
    have hy : ρ (.root n g) ^ n = P x p :=
      (hR.1 _ _ (hmem _ (List.mem_singleton.mpr rfl))).trans (polyOf_val x ρ _ p hp)
    have hy0 : ρ (.root n g) ≠ 0 := fun h0 ↦ hP p hp0 (by rw [← hy, h0, zero_pow hn])
    have hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮ρ (.root n g)⟯ := fun z ↦ by
      have hz : z ∈ adjoin Kc ({x} ∪ {ρ (.root n g)} : Set E) :=
        gen_mono hG [.root n g] hsub _ (Or.inl rfl)
          (fun s hs ↦ Or.inr (by rw [List.mem_singleton.mp hs]; rfl)) z
      rw [← adjoin_adjoin_left] at hz
      exact hz
    rw [summands_val x ρ e, readAll_val x ρ hP (n, g) hy0 _ ts hts,
      ← norm_sum x (ρ (.root n g)) n hn p hy hy0 ts]
    exact eigRedDec_spec n p _ ans h hC x _ hx hy hy0 hn hgen
  · cases h

/-- **`uDecideEigRed` is a correct decision function of unified expressions.** -/
theorem uDecideEigRed_ok : UOK uDecideEigRed :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ uDecideEigRed_spec e ans h hC x ρ hx hR hG

/-- The data of the decision of `uDecideEigRed` (for the text of the answer; not trusted):
the order, the radicand, `d`, `ρ`, `G₁`, the data of the reduced curve, the rational part, the
terms by exponent of `v`. -/
def eigRedInfo (e : UE) :
    Option (ℕ × CPoly ℚ × ℕ × CPoly ℚ × CPoly ℚ × EigU.Data × (CPoly ℚ × CPoly ℚ) ×
      List (ℕ × EigU.TD)) :=
  match e.nodes.head? with
  | some (.root n g) =>
    (polyOf g).bind fun p ↦ (readAll (n, g) (summands e)).bind fun ts0 ↦
      let ts1 := ts0.map (normT n p)
      let d := redD n ts1
      let n' := n / d
      let r := redProp n' p
      (EigU.mkData n' r.2 [1] [1]).map fun d0 ↦
        let ts := ts1.map (redT d r.1)
        (n, trim p, d, r.1, r.2, d0, coef 0 ts,
          ((List.range n').filter fun j ↦ decide (j ≠ 0) && !isZero (coef j ts).1).map fun j ↦
            (j, mkTerm d0.P d0.Θ j (coef j ts)))
  | _ => none

/-- The first answer of two decision functions. -/
def orD193 (D D' : UE → Option Bool) (e : UE) : Option Bool := (D e).orElse fun _ ↦ D' e

lemma orD193_ok {D D' : UE → Option Bool} (h : UOK D) (h' : UOK D') : UOK (orD193 D D') := by
  intro e ans he
  unfold orD193 at he
  cases hD : D e with
  | none =>
    rw [hD] at he
    exact h' e ans he
  | some b =>
    rw [hD] at he
    obtain rfl := Option.some.inj he
    exact h e b hD

/-- a189's decision for a sum, then the radical of lower order. -/
def eigD : UE → Option Bool := orD193 uDecideEigSum uDecideEigRed

theorem eigD_ok : UOK eigD := orD193_ok uDecideEigSum_ok uDecideEigRed_ok

/-- The class of a summand on `root(n, g)`: `gcd(n, j)` for the exponent `j` of the radical
(`n` for a rational summand, `0` when the summand is not read). Not trusted. -/
def eigKey (n : ℕ) (g : UE) (t : UE) : ℕ :=
  match readT (n, g) t with
  | some q => Nat.gcd n (q.1 % (n : ℤ)).toNat
  | none => 0

/-- The masks: one for each class of exponents present (not trusted). -/
def eigMasks (e : UE) : List (List Bool) :=
  match e.nodes.head? with
  | some (.root n g) =>
    let ks := (summands e).map (eigKey n g)
    (ks.eraseDups.filter fun k ↦ decide (k ≠ n) && decide (k ≠ 0)).map fun k ↦
      ks.map fun k' ↦ decide (k' = k)
  | _ => []

/-- **Sums over several classes of exponents**: `eigD`, else a class that `eigD` decides
elementary is split off and the rest decided in the same way, up to `k` times. -/
def uDecideEigMix : ℕ → UE → Option Bool
  | 0 => eigD
  | k + 1 => orD193 eigD fun e ↦ ES.exactSplitL eigD (uDecideEigMix k) (eigMasks e) e

/-- **`uDecideEigMix k` is a correct decision function of unified expressions.** -/
theorem uDecideEigMix_ok : ∀ k : ℕ, UOK (uDecideEigMix k)
  | 0 => eigD_ok
  | k + 1 => orD193_ok eigD_ok fun e ans h ↦
      ES.exactSplitL_ok eigD_ok (uDecideEigMix_ok k) (eigMasks e) e ans h

/-- The classes split off by `uDecideEigMix` and the class left (for the text; not trusted):
the masks used, in order. -/
def eigMixTrace : ℕ → UE → List (List Bool)
  | 0, _ => []
  | k + 1, e =>
    if (eigD e).isSome then [] else
    match (eigMasks e).find? fun m ↦ (ES.exactSplit eigD (uDecideEigMix k) m e).isSome with
    | some m => m :: eigMixTrace k (ES.ovU (ES.splitM e m).2.1)
    | none => []

end Uni
