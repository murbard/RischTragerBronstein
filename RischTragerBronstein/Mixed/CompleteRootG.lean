import RischTragerBronstein.Mixed.RootRestrict
import RischTragerBronstein.Mixed.CompleteRootP

/-!
# Roots over a tower, total: components `eⱼ θʲ` with `gcd(j, n) > 1`

`krDecideC`, `kvDecideC`, `kyDecideC` (hence `compNP`, `compLP` of `Mixed/CompleteRoot.lean`,
`Mixed/CompleteRootP.lean`) require `gcd(j, n) = 1` over an exponential, and with poles also over
a logarithm, so a component `e θʲ` with `g = gcd(j, n) > 1` (`x ∜(eˣ + 1)²`, `∛(eˣ + 1)` written
`⁶√(eˣ + 1)²`) was never decided. Here `ψ = θ^g` satisfies `ψ^(n/g) = A`,
`gcd(j/g, n/g) = 1` and `e θʲ = e ψ^(j/g)` lies in `Fₘ₊₁(ψ)`:

* `MTower.root_reduce` (`Mixed/RootRestrict.lean`): the tower realized in `L' = Fₘ₊₁(ψ)`, with
  `ψ` a root of `A` of order `n/g` generating it, and the elementarity of `∫ e ψᵏ` the same in
  `L'` and in `L`.
* `compRed`: the component decided at `(n/g, j/g)` by `compLP`; `compG`: `compLP` at `(n, j)`,
  else `compRed`. `compG_spec` (every answer is correct, through `root_reduce`), `compG_total`
  (on `compChkG`, the checks of `compLP` at `(n, j)` or at `(n/g, j/g)`).
* `frontRootG`, `frontRootG_sound`, `frontRootG_total`; on `UE`: `runRootG`, `runRootG_spec`,
  `clsGAt`, `runRootG_total`, `decideG` (by `Nat.find`), `decideG_spec`; `clsRTG`, `decRTG`.
* `Problem.clsRG ⊇ Problem.clsRP`, `Problem.decideClassRG`, **`Problem.decideClassRG_spec`**.
-/

open Polynomial Differential IntermediateField Finset

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly CPoly.Kron Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX Tower.Sys

/-- The arithmetic of the reduction: `g = gcd(j, n)`, `0 < j/g < n/g`, `n/g` prime to `deg A`. -/
lemma red_arith (n j d : ℕ) (hj0 : 0 < j) (hjn : j < n) (hcop : Nat.Coprime n d) :
    0 < Nat.gcd j n ∧ Nat.gcd j n ∣ j ∧ Nat.gcd j n ∣ n ∧ 0 < j / Nat.gcd j n ∧
      j / Nat.gcd j n < n / Nat.gcd j n ∧ Nat.Coprime (n / Nat.gcd j n) d := by
  have hg0 : 0 < Nat.gcd j n := Nat.gcd_pos_of_pos_left n hj0
  have hgj : Nat.gcd j n ∣ j := Nat.gcd_dvd_left j n
  have hgn : Nat.gcd j n ∣ n := Nat.gcd_dvd_right j n
  refine ⟨hg0, hgj, hgn, Nat.div_pos (Nat.le_of_dvd hj0 hgj) hg0,
    Nat.div_lt_div_of_lt_of_dvd hgn hjn, Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hgn) hcop⟩

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

/-! ### The eventual-answer theorems for `gcd(j, n) = g > 1`

`kr_decided`, `kv_decided`, `ky_decided` at `(n/g, j/g)`, applied to the realization in
`Fₘ₊₁(θ^g)` of `root_reduce_hom`, decide the component `e θʲ` itself. -/

/-- **`kr_decided` for any `j`**: over an exponential without poles, `krDecideL` at
`(n/g, j/g)`, `g = gcd(j, n)`, answers for every large bound at suitable residues, and its answer
decides `∫ B θʲ / (tᵏ Aˡ)`. -/
theorem kr_decidedG (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {a : LC m} (hk : ks m = .exp a)
    (n j g : ℕ) (hg : Nat.gcd j n = g) [Fact (Irreducible (toPoly (cycK Fc m (n / g))))]
    (A : GPoly (LC m))
    (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true) (hdegpos : 0 < degG (MO Fc ks m) A)
    (hcop : Nat.Coprime n (degG (MO Fc ks m) A)) (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (hn1 : 1 < n / g) (hj0 : 0 < j) (hjn : j < n)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd → ∃ b,
      krDecideL Fc ks lv m (n / g) (j / g) A B kt l (primesBelow Bd) Bd rs = some b ∧
      (HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) ↔ b = true) := by
  subst hg
  obtain ⟨hg0, hgj, hgn, hj0', hjn', hcop'⟩ := red_arith n j _ hj0 hjn hcop
  obtain ⟨L', _, _, _, _, _, T', ψ, ι, hT'n, hψ, hgen', hιψ, -, hιevP, hιts, hιE⟩ :=
    T.root_reduce_hom m hn n _ (by omega) hg0 hgn A θ hθ hgen
  obtain ⟨rs, B0, h⟩ := T'.kr_decided hmon hdeg m hT'n hc hk _ _ A hsqc hdegpos hcop' ψ hψ hgen'
    B kt l hn1 hj0' hjn' (Nat.coprime_div_gcd_div_gcd hg0) ha0
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  obtain ⟨b, hb, hiff⟩ := h Bd hBd
  refine ⟨b, hb, ?_⟩
  rw [← hiff, ← hιE, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hιevP, hιevP, hιts,
    hιψ, ← pow_mul, Nat.mul_div_cancel' hgj]

/-- **`kv_decided` for any `j`**: over a logarithm with ordinary poles, `kvDecideL` at
`(n/g, j/g)`, `g = gcd(j, n)`, answers for every large bound at suitable residues, and its answer
decides `∫ B θʲ / (∏ (t − c_q) Aˡ)`. -/
theorem kv_decidedG (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hk : ks m = .prim η)
    (n j g : ℕ) (hg : Nat.gcd j n = g) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n / g) (hj0 : 0 < j) (hjn : j < n) (hr0 : cs.length ≠ 0)
    (hok : kqOK Fc ks m A B l cs = true)
    (hF : kvConst Fc ks m (n / g) (j / g) η A B l cs = true →
      kvFieldOK Fc ks m (n / g) (j / g) η A B l cs M zN gs = true) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd →
      ∃ b, kvDecideL Fc ks lv m (n / g) (j / g) η M zN gs A B l cs (primesBelow Bd) Bd rs =
        some b ∧
        (HasElementaryIntegral (T.ev (m + 1) ((B, kvDen Fc ks m A l cs) : LC (m + 1)) * θ ^ j) ↔
          b = true) := by
  subst hg
  obtain ⟨hg0, hgj, hgn, hj0', hjn', hcop'⟩ := red_arith n j _ hj0 hjn hcop
  obtain ⟨L', _, _, _, _, _, T', ψ, ι, hT'n, hψ, hgen', hιψ, hιev, -, -, hιE⟩ :=
    T.root_reduce_hom m hn n _ (by omega) hg0 hgn A θ hθ hgen
  obtain ⟨rs, B0, h⟩ := T'.kv_decided hmon hdeg m hT'n hc hk _ _ M zN gs A hsqc hdegpos hcop' ψ
    hψ hgen' B l cs hn1 hj0' hjn' (Nat.coprime_div_gcd_div_gcd hg0) hr0 hok hF
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  obtain ⟨b, hb, hiff⟩ := h Bd hBd
  refine ⟨b, hb, ?_⟩
  rw [← hiff, ← hιE, map_mul, map_pow, hιψ, ← pow_mul, Nat.mul_div_cancel' hgj]
  exact Iff.of_eq (congrArg (fun z ↦ HasElementaryIntegral (z * θ ^ j)) (hιev (m + 1) _).symm)

/-- **`ky_decided` for any `j`**: over an exponential with ordinary poles, `kyDecideL` at
`(n/g, j/g)`, `g = gcd(j, n)`, answers and decides `∫ B θʲ / (tᵏ ∏ (t − c_q) Aˡ)` for every large
bound at suitable residues, outside the Mordell–Weil case of `ky_decided` (at `n/g`). -/
theorem ky_decidedG (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {a : LC m} (hk : ks m = .exp a)
    (n j g : ℕ) (hg : Nat.gcd j n = g) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n / g) (hj0 : 0 < j) (hjn : j < n) (hr0 : cs.length ≠ 0)
    (hok : kxOK Fc ks m A B kt l cs = true)
    (hF : kyConst Fc ks m (n / g) (j / g) a A B kt l cs = true →
      kyFieldOK Fc ks m (n / g) (j / g) a A B kt l cs M zN gs = true) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd →
      (∃ b, kyDecideL Fc ks lv m (n / g) (j / g) a M zN gs A B kt l cs (primesBelow Bd) Bd rs =
          some b ∧
        (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
          b = true)) ∨
      ((((List.range (M.length - 1)).filter (kyNZ (n / g) (j / g) M zN gs cs.length)).map
          (kyTorsC Fc ks m (n / g) (j / g) M a A B kt l cs zN gs (fun fK ↦ localCert fK (n / g))
            (primesBelow Bd) Bd rs)).any (· == some none) = true ∧
        ((krZ Fc ks lv m (n / g) A = none ∧ ∃ ℓ, ℓ.Prime ∧ ℓ ∣ n / g ∧
            (krZ Fc ks lv m ℓ A).isSome) ∨
          ∃ z, krZ Fc ks lv m (n / g) A = some z ∧ ∃ k < n / g,
            kyZeroQ Fc ks m (n / g) M A zN z (kyKap Fc ks m (n / g) A z)
              (fun fK ↦ localCert fK (n / g)) (primesBelow Bd) Bd rs k = some none)) := by
  subst hg
  obtain ⟨hg0, hgj, hgn, hj0', hjn', hcop'⟩ := red_arith n j _ hj0 hjn hcop
  obtain ⟨L', _, _, _, _, _, T', ψ, ι, hT'n, hψ, hgen', hιψ, hιev, -, -, hιE⟩ :=
    T.root_reduce_hom m hn n _ (by omega) hg0 hgn A θ hθ hgen
  obtain ⟨rs, B0, h⟩ := T'.ky_decided hmon hdeg m hT'n hc hk _ _ M zN gs A hsqc hdegpos hcop' ψ
    hψ hgen' B kt l cs hn1 hj0' hjn' (Nat.coprime_div_gcd_div_gcd hg0) hr0 hok hF
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  rcases h Bd hBd with ⟨b, hb, hiff⟩ | h2
  · refine Or.inl ⟨b, hb, ?_⟩
    rw [← hiff, ← hιE, map_mul, map_pow, hιψ, ← pow_mul, Nat.mul_div_cancel' hgj]
    exact Iff.of_eq (congrArg (fun z ↦ HasElementaryIntegral (z * θ ^ j)) (hιev (m + 1) _).symm)
  · exact Or.inr h2

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

/-! ### One component, reduced by `g = gcd(j, n)` -/

section CompG

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc (lineC c0))))]

/-- **A component `q₁ θʲ` decided at `(n/g, j/g)`**, `g = gcd(j, n)`: `compLP` for the root
`ψ = θ^g` of `A` of order `n/g`. -/
def compRed (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ) (A : GPoly (LC m))
    (q1 : LC (m + 1)) (d : CData) (Bd : ℕ) : Option Bool :=
  if h : 0 < n / Nat.gcd j n then
    haveI : Fact (Irreducible (toPoly (cycK (lineC c0) m (n / Nat.gcd j n)))) :=
      ⟨cycK_irr_linear c0 m _ h⟩
    compLP c0 m K lv (n / Nat.gcd j n) (j / Nat.gcd j n) A q1 d Bd
  else none

/-- **One component**: `compLP` at `(n, j)`, otherwise at `(n/g, j/g)` (`compRed`). -/
def compG (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (A : GPoly (LC m)) (q1 : LC (m + 1))
    (d : CData) (Bd : ℕ) : Option Bool :=
  (compLP c0 m K lv n j A q1 d Bd).orElse fun _ ↦ compRed c0 m K lv n j A q1 d Bd

/-- **The checks of `compG`**: those of `compLP` at `(n, j)` or at `(n/g, j/g)`. -/
def compChkG (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ) (A : GPoly (LC m))
    (q1 : LC (m + 1)) : Bool :=
  compChkP c0 m K lv n j A q1 || compChkP c0 m K lv (n / Nat.gcd j n) (j / Nat.gcd j n) A q1

universe u

variable {c0} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `compG` is correct**: at `(n/g, j/g)` through `MTower.root_reduce`. -/
theorem compG_spec (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (q1 : LC (m + 1)) (d : CData) (Bd : ℕ) (b : Bool)
    (hb : compG c0 m ks lv n j A q1 d Bd = some b) :
    HasElementaryIntegral (T.ev (m + 1) q1 * θ ^ j) ↔ b = true := by
  unfold compG at hb
  rcases Uni.orElse_eq_some hb with hb | hb
  · exact compLP_spec T m hn hc n j hj0 hjn A hsqc hdegpos hcop θ hθ hgen q1 d Bd b hb
  · unfold compRed at hb
    split_ifs at hb with hpos
    obtain ⟨hg0, hgj, hgn, hj0', hjn', hcop'⟩ := Curves.MT.red_arith n j _ hj0 hjn hcop
    obtain ⟨L', _, _, _, _, _, T', ψ, hT'n, hψ, hgen', hiff⟩ :=
      T.root_reduce m hn n (Nat.gcd j n) (by omega) hg0 hgn A θ hθ hgen
    have : Fact (Irreducible (toPoly (cycK (lineC c0) m (n / Nat.gcd j n)))) :=
      ⟨cycK_irr_linear c0 m _ hpos⟩
    rw [← Nat.mul_div_cancel' hgj, ← hiff]
    exact compLP_spec T' m hT'n hc _ _ hj0' hjn' A hsqc hdegpos hcop' ψ hψ hgen' q1 d Bd b hb

/-- **`compG` answers on its checks.** -/
theorem compG_total (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (q1 : LC (m + 1)) (hchk : compChkG c0 m ks lv n j A q1 = true) :
    ∃ d : CData, ∃ B0, ∀ Bd, B0 ≤ Bd → (compG c0 m ks lv n j A q1 d Bd).isSome = true := by
  unfold compChkG at hchk
  rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
  · obtain ⟨d, B0, h⟩ := compLP_total T m hn hc n j hj0 hjn A hsqc hdegpos hcop q1 h1
    exact ⟨d, B0, fun Bd hBd ↦ Uni.isSome_orElse_left (h Bd hBd)⟩
  · obtain ⟨hg0, hgj, hgn, hj0', hjn', hcop'⟩ := Curves.MT.red_arith n j _ hj0 hjn hcop
    have hpos : 0 < n / Nat.gcd j n := by omega
    have : Fact (Irreducible (toPoly (cycK (lineC c0) m (n / Nat.gcd j n)))) :=
      ⟨cycK_irr_linear c0 m _ hpos⟩
    obtain ⟨d, B0, h⟩ := compLP_total T m hn hc _ _ hj0' hjn' A hsqc hdegpos hcop' q1 h2
    refine ⟨d, B0, fun Bd hBd ↦ Uni.isSome_orElse_right ?_⟩
    unfold compRed
    rw [dif_pos hpos]
    exact h Bd hBd

end CompG

/-! ### The front end -/

section FrontG

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc (lineC c0))))]

universe v

variable {c0} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type v} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]


variable (c0) in
/-- **The front end for `∫ ∑_{j<n} eⱼ θʲ`, `θⁿ = a`, with ordinary poles and `gcd(j, n) > 1`**: `e₀` by
`elM` at the bound `N`, the components by `compG` with the data `ds[j]` and the bound `N`. -/
def frontRootG (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (a : EE) (es : List EE)
    (ds : List CData) (N : ℕ) : Option Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => none
  | m + 1 =>
    let E := rspE a es []
    let K := ksOf (lineC c0) E
    let lv := lvOf (lineC c0) E
    let O := MO (lineC c0) K m
    if !(curveShape (lineC c0) && certC (lineC c0) K lv (m + 1)) then none else
    match comp (lineC c0) E.nodesOf K (m + 1) a, comp (lineC c0) E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some f0 =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ Nat.gcd n (degG O A) ≠ 1 ∨ n = 0 ∨
        n < es.length then none else
      let dj : ℕ → Option Bool := fun j ↦
        match comp (lineC c0) E.nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compG c0 m K lv n j A q (ds.getD j ([], [], [], [])) N
        | none => none
      match elM (lineC c0) K lv (m + 1) f0 N,
        allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j) with
      | some b0, some bs => some (b0 && bs.all id)
      | _, _ => none
    | _, _ => none

variable (c0) in
/-- **The checks of `frontRootG`** (a Boolean function of the input, no decision run). -/
def chkG (n : ℕ) (a : EE) (es : List EE) : Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => false
  | m + 1 =>
    let E := rspE a es []
    let K := ksOf (lineC c0) E
    let lv := lvOf (lineC c0) E
    let O := MO (lineC c0) K m
    curveShape (lineC c0) && certC (lineC c0) K lv (m + 1) &&
    match comp (lineC c0) E.nodesOf K (m + 1) a, comp (lineC c0) E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some _ =>
      decide (degG O qa.2 = 0) && !GPoly.isZero O qa.2 &&
        GPoly.squarefreeCheck O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) &&
        decide (degG O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) ≠ 0) &&
        decide (Nat.gcd n (degG O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero))))) = 1) &&
        decide (n ≠ 0) && decide (es.length ≤ n) &&
        (List.range n).all fun j ↦ decide (j = 0) ||
          match comp (lineC c0) E.nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
          | some q => compChkG c0 m K lv n j (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) q
          | none => false
    | _, _ => false

/-- **What an answer of `frontRootG` certifies about `a`.** -/
lemma frontRootG_data (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))]
    (a : EE) (es : List EE) (ds : List CData) (N : ℕ) (b : Bool)
    (hb : frontRootG c0 n a es ds N = some b) :
    ∃ (m : ℕ) (qa : LC (m + 1)), (rspE a es []).nodesOf.length = m + 1 ∧
      certC (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es [])) (m + 1) = true ∧
      comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a = some qa ∧
      degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = 0 ∧
      GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero)))) = true ∧
      0 < degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero)))) ∧ 0 < n := by
  classical
  unfold frontRootG at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb
  dsimp only at hb
  by_cases hcs : (curveShape (lineC c0) && certC (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es []))
      (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.mp hcs
  rcases hqa : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  by_cases hd1 : degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  by_cases hd2 : (!GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
      (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
        (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero))))) = true ∨
      degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero)))) = 0 ∨
      Nat.gcd n (degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero))))) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, -, hn0, -⟩ := hd2
  exact ⟨m, qa, hlen, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hsq,
    Nat.pos_of_ne_zero hdegpos, Nat.pos_of_ne_zero hn0⟩

/-- **Every answer of `frontRootG` is correct**: for every realization `T` of the compiled tower
and every `n`-th root `θ` of `a` generating `L` over it, `∫ ∑_{j<n} eⱼ θʲ` is elementary iff the
answer is `true`. -/
theorem frontRootG_sound (hmon : (toB (lineC c0)).Monic) (hdeg : (toB (lineC c0)).natDegree = cvN (lineC c0)) (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))]
    (a : EE) (es : List EE) (ds : List CData) (N : ℕ) (b : Bool)
    (hb : frontRootG c0 n a es ds N = some b)
    (T : MTower (lineC c0) (ksOf (lineC c0) (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE (lineC c0) T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE (lineC c0) T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootG at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape (lineC c0) && certC (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es []))
      (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf (lineC c0) (rspE a es [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  rcases hqa : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  have hva := comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr a qa hqa
  by_cases hd1 : degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul
    ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
      (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A) = true ∨
      degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A = 0 ∨
      Nat.gcd n (degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, hgcd, hn0, hlen'⟩ := hd2
  have hsqc : GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A = true := by
    simpa using hsq
  have hdegpos' : 0 < degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A := by omega
  have hnpos : 0 < n := by omega
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  set dj : ℕ → Option Bool := fun j ↦
    match comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0)) with
    | some q => compG c0 m (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es [])) n j A q
        (ds.getD j ([], [], [], [])) N
    | none => none with hdj
  rcases hb0 : elM (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es [])) (m + 1) f0 N with _ | b0
  · rw [hb0] at hb; cases hb
  rcases hbs : allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j)
    with _ | bs
  · rw [hb0, hbs] at hb; cases hb
  rw [hb0, hbs] at hb
  obtain rfl := (Option.some.inj hb).symm
  obtain ⟨hbl, hbget⟩ := allSomeL_spec false _ bs hbs
  simp only [List.length_map, List.length_range] at hbl hbget
  have hdjs : ∀ j < n, j ≠ 0 → dj j = some (bs.getD j false) := by
    intro j hjn hj0
    simpa [List.getD_eq_getElem?_getD, List.getElem?_range hjn, hj0] using hbget j hjn
  have hbs0 : bs.getD 0 false = true := by
    have := hbget 0 hnpos
    simpa [List.getD_eq_getElem?_getD, List.getElem?_range hnpos] using this.symm
  -- the components
  have hcomp : ∀ j, 0 < j → j < n → ∃ bj, dj j = some bj ∧
      (HasElementaryIntegral (evE (lineC c0) T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
        bj = true) := by
    intro j hj0 hjn
    have hbj := hdjs j hjn (by omega)
    refine ⟨_, hbj, ?_⟩
    have hbj' := hbj
    simp only [hdj] at hbj'
    rcases hq : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
      (es.getD j (EE.cst 0)) with _ | q
    · rw [hq] at hbj'; cases hbj'
    rw [hq] at hbj'
    rw [← comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr _ q hq]
    exact compG_spec T m hn hc n j hj0 hjn A hsqc hdegpos' hgcd θ hθA hgen q _ N _
      hbj'
  -- `L` is algebraic and elementary over `Fₘ₊₁`
  have hθmem : θ ^ n ∈ T.F (m + 1) := by
    rw [hθA, ← T.sem_poly_code m hTr]
    exact SetLike.coe_mem _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨X ^ n - C ⟨θ ^ n, hθmem⟩, monic_X_pow_sub_C _ hn0, ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C]
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  -- the part `e₀` in the subtower
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have hs0 := elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen f0 N b0 hb0
  have hT'v : algebraMap (T.F (m + 1)) L (T'.ev (m + 1) f0) = T.ev (m + 1) f0 :=
    hT'ev (m + 1) le_rfl f0
  have hv0 := comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr _ f0 hf0
  have h0 : HasElementaryIntegral (T.ev (m + 1) f0) ↔ b0 = true := by
    rw [← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
    exact hs0.1
  rw [Bool.and_eq_true, all_id_iff, hbl]
  constructor
  · intro hf
    set cs : ℕ → LC (m + 1) := fun j ↦
      (comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0))).getD f0 with hcsdef
    have hcsv : ∀ j < n, T.ev (m + 1) (cs j) =
        evE (lineC c0) T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) := by
      intro j hjn
      by_cases hj0 : j = 0
      · subst hj0
        simp only [hcsdef, hf0, Option.getD_some]
        exact hv0
      · have hbj' := hdjs j hjn hj0
        simp only [hdj] at hbj'
        rcases hq : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
          (es.getD j (EE.cst 0)) with _ | q
        · rw [hq] at hbj'; cases hbj'
        simp only [hcsdef, hq, Option.getD_some]
        exact comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr _ q hq
    have hf' : HasElementaryIntegral (∑ j ∈ Finset.range n, T.ev (m + 1) (cs j) * θ ^ j) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcsv j (Finset.mem_range.mp hj)]]
      exact hf
    have hcomps := T.kl_componentsW hmon hdeg m hn hc A n hnpos hsqc hdegpos' θ hθA hgen cs hf'
    refine ⟨?_, fun j hjm ↦ ?_⟩
    · have := hcomps 0 hnpos
      rw [pow_zero, mul_one, hcsv 0 hnpos, ← hv0] at this
      exact h0.mp this
    · have hjn : j < n := hjm
      by_cases hj0 : j = 0
      · rw [hj0]; exact hbs0
      · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjn
        have := hcomps j hjn
        rw [hcsv j hjn] at this
        rw [hdjs j hjn hj0] at hbj
        rw [Option.some.inj hbj]
        exact hiff.mp this
  · rintro ⟨h0t, hall⟩
    refine HasElementaryIntegral.sum _ _ fun j hjm ↦ ?_
    have hjn := Finset.mem_range.mp hjm
    by_cases hj0 : j = 0
    · subst hj0
      rw [pow_zero, mul_one, ← hv0]
      exact h0.mpr h0t
    · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjn
      rw [hdjs j hjn hj0] at hbj
      exact hiff.mpr (Option.some.inj hbj ▸ hall j hjn)

/-- **Roots over a tower with ordinary poles and `gcd(j, n) > 1`, total**: on the checks `chkG`, there are
component data and a bound from which `frontRootG` answers. -/
theorem frontRootG_total (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (a : EE) (es : List EE)
    (h : chkG c0 n a es = true) :
    ∃ ds : List CData, ∃ N₀, ∀ N, N₀ ≤ N →
      (frontRootG c0 n a es ds N).isSome = true := by
  classical
  have hmon := lineC_monic c0
  have hdeg := lineC_deg c0
  unfold chkG at h
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at h; cases h
    · exact ⟨m, rfl⟩
  rw [hlen] at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hsh, hc⟩, h⟩ := h
  rcases hqa : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a
    with _ | qa
  · rw [hqa] at h; cases h
  rcases hf0 : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at h; cases h
  rw [hqa, hf0] at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd0, hz⟩, hsq⟩, hdne⟩, hgcd⟩, hn0⟩, hlen'⟩, hall⟩ := h
  set K := ksOf (lineC c0) (rspE a es [])
  set lv := lvOf (lineC c0) (rspE a es [])
  set A := qa.1.map ((MO (lineC c0) K m).mul ((MO (lineC c0) K m).inv
    (qa.2.getD 0 (MO (lineC c0) K m).zero))) with hA
  -- a realization of the tower
  obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hTn, hgenT⟩ := MTower.exists_line c0 K (m + 1)
  have hgen' : ∀ z : L, z ∈ T.F (m + 1) := fun z ↦ by have := hgenT z; rwa [hTn] at this
  -- the part `e₀`
  obtain ⟨N₀, hN₀⟩ := elM_decides_any (lv := lv) hmon hdeg hsh T (m + 1) hTn hc hgen' f0
  -- the components
  have hcomp : ∀ j < n, j ≠ 0 → ∃ d B0, ∀ Bd, B0 ≤ Bd →
      (match comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compG c0 m K lv n j A q d Bd
        | none => none).isSome = true := by
    intro j hjn hj0
    have hj := (hall j hjn).resolve_left hj0
    rcases hq : comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0))
      with _ | q
    · rw [hq] at hj; cases hj
    rw [hq] at hj
    exact compG_total T m hTn hc n j (Nat.pos_of_ne_zero hj0) hjn A hsq
      (Nat.pos_of_ne_zero hdne) hgcd q hj
  obtain ⟨ds, B0, hrls⟩ := exists_ds n _ hcomp
  refine ⟨ds, max N₀ B0, fun N hN ↦ ?_⟩
  have hall' : (allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else
      (match comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compG c0 m K lv n j A q (ds.getD j ([], [], [], [])) N
        | none => none))).isSome = true := by
    refine allSomeL_isSome _ fun o ho ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    by_cases hj0 : j = 0
    · rw [if_pos hj0]; rfl
    · rw [if_neg hj0]
      exact hrls N (le_of_max_le_right hN) j (List.mem_range.mp hj) hj0
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hall'
  obtain ⟨b0, hb0, -⟩ := hN₀ N (le_of_max_le_left hN)
  unfold frontRootG
  rw [hlen]
  dsimp only
  have hcs : (curveShape (lineC c0) && certC (lineC c0) (ksOf (lineC c0) (rspE a es []))
      (lvOf (lineC c0) (rspE a es [])) (m + 1)) = true := by rw [hsh]; exact hc
  rw [if_neg (by rw [hcs]; decide), hqa, hf0]
  dsimp only
  have hz' : ¬ GPoly.isZero (MO (lineC c0) K m) qa.2 = true := by rw [hz]; decide
  have hsq' : ¬ (!GPoly.squarefreeCheck (MO (lineC c0) K m) A) = true := by rw [hsq]; decide
  rw [if_neg (by push Not; exact ⟨hd0, hz'⟩),
    if_neg (by push Not; exact ⟨hsq', hdne, hgcd, hn0, by omega⟩)]
  rw [hb0, hbs]
  rfl

/-- The splitting `s = ∑ⱼ eⱼ θʲ` is correct for every realization (as `frontRootAutoX_split`). -/
lemma frontRootG_split (hmon : (toB (lineC c0)).Monic) (hdeg : (toB (lineC c0)).natDegree = cvN (lineC c0)) (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (a : EE) (s : SE) (ds : List CData)
    (N : ℕ) (b : Bool) (hb : frontRootG c0 n a (s.splitN n a) ds N = some b)
    (T : MTower (lineC c0) (ksOf (lineC c0) (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE (lineC c0) T (rapE n a s []).nodesOf a) :
    evS T (rapE n a s []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE (lineC c0) T (rapE n a s []).nodesOf ((s.splitN n a).getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootG_data n a (s.splitN n a) ds N b hb
  have hTn : T.n = m + 1 := by rw [hn]; exact hlen
  have MS := T.mspecs hmon hdeg (lvOf (lineC c0) (rapE n a s [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec (lineC c0) T (rapE n a s []).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ n = T.evP m (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rapE n a s [])) m).mul
      ((MO (lineC c0) (ksOf (lineC c0) (rapE n a s [])) m).inv
        (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rapE n a s [])) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  refine SE.splitN_spec T _ n hn0 a θ hθ (T.F T.n).toSubfield (evE_mem T _) ?_ s
  intro w hw h0
  exact theta_indep T m hTr _ hsqc hdegpos n hn0 θ hθA w (fun i ↦ by rw [← hTn]; exact hw i) h0

end FrontG

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

/-! ### One radical over a tower with ordinary poles and `gcd(j, n) > 1`, on unified expressions -/

/-- **A radical `ⁿ√a` over a tower of exponentials and logarithms, with poles over a
logarithm**: `towerOK`, then `frontRootG` on the splitting of the expression, with the component
data `ds` and the bound `N`. -/
def runRootG (n : ℕ) (a : UE) (ds : List CData) (N : ℕ) (e : UE) : Option Bool :=
  if hn : 0 < n then
    haveI : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
      fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
    (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
      if towerOK n a e ae s (rapE n ae s []) then
        frontRootG [0, -1] n ae (s.splitN n ae) ds N
      else none
  else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runRootG` is the decision.** -/
theorem runRootG_spec (n : ℕ) (a : UE) (ds : List CData) (N : ℕ) (e : UE) (ans : Bool)
    (h : runRootG n a ds N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootG at h
  split_ifs at h with hn
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval, frontRootG_split (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s ds N ans h T hTn
    _ hθ]
  exact (frontRootG_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae (s.splitN n ae) ds N
    ans h T hTn _ hθ hgen).symm

/-- **The class of `runRootG`** (a Boolean function of the expression): `0 < n`, the reading
of the expression as a radical over a tower (`towerOK`), and the checks `chkG`. -/
def clsGAt (n : ℕ) (a e : UE) : Bool :=
  decide (0 < n) &&
    match toEEt a, toSEr (.root n a) e with
    | some ae, some s =>
      towerOK n a e ae s (rapE n ae s []) && chkG [0, -1] n ae (s.splitN n ae)
    | _, _ => false

/-- **Roots over a tower with ordinary poles and `gcd(j, n) > 1`, total**: on the class, `runRootG` answers
at some component data and bound. -/
theorem runRootG_total (n : ℕ) (a e : UE) (h : clsGAt n a e = true) :
    ∃ ds N, (runRootG n a ds N e).isSome = true := by
  unfold clsGAt at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  rcases hae : toEEt a with _ | ae
  · rw [hae] at h; cases h
  rcases hs : toSEr (.root n a) e with _ | s
  · rw [hae, hs] at h; cases h
  rw [hae, hs] at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hok, hchk⟩ := h
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ds, N₀, hN⟩ := frontRootG_total n ae _ hchk
  refine ⟨ds, N₀, ?_⟩
  unfold runRootG
  rw [dif_pos hn, hae, hs]
  simp only [Option.bind_some]
  rw [if_pos hok]
  exact hN N₀ le_rfl

/-- `runRootG` with the component data and the bound read from one natural number. -/
def runRootGk (n : ℕ) (a : UE) (k : ℕ) (e : UE) : Option Bool :=
  match (Encodable.decode k : Option (List CData × ℕ)) with
  | some c => runRootG n a c.1 c.2 e
  | none => none

theorem runRootGk_total (n : ℕ) (a e : UE) (h : clsGAt n a e = true) :
    ∃ k, (runRootGk n a k e).isSome = true := by
  obtain ⟨ds, N, h'⟩ := runRootG_total n a e h
  refine ⟨Encodable.encode (ds, N), ?_⟩
  unfold runRootGk
  rw [Encodable.encodek]
  exact h'

/-- **The total decision for one radical over a tower with ordinary poles and `gcd(j, n) > 1`**: the first
code at which `runRootG` answers (`Nat.find`). No bound, no search argument. -/
def decideG (n : ℕ) (a e : UE) (h : clsGAt n a e = true) : Bool :=
  (runRootGk n a (Nat.find (runRootGk_total n a e h)) e).get
    (Nat.find_spec (runRootGk_total n a e h))

/-- **`decideG` is the decision**, in every realization. -/
theorem decideG_spec (n : ℕ) (a e : UE) (h : clsGAt n a e = true) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    decideG n a e h = true ↔ HasElementaryIntegral (val x ρ e) := by
  have hs : runRootGk n a (Nat.find (runRootGk_total n a e h)) e = some (decideG n a e h) :=
    (Option.some_get _).symm
  unfold runRootGk at hs
  split at hs
  · exact runRootG_spec n a _ _ e _ hs hC x ρ hx hR hG
  · cases hs

/-- **The class of one radical over a tower with ordinary poles and `gcd(j, n) > 1`.** -/
def clsRTG (e : UE) : Bool := (rtCands e).any fun c ↦ clsGAt c.1 c.2 e

/-- The total decision at the first candidate in the class. -/
def decRTG (e : UE) : Option Bool :=
  (rtCands e).findSome? fun c ↦
    if h : clsGAt c.1 c.2 e = true then some (decideG c.1 c.2 e h) else none

theorem decRTG_total (e : UE) (h : clsRTG e = true) : (decRTG e).isSome = true :=
  findSome_isSome_of_any (fun c hc ↦ by rw [dif_pos hc]; rfl) h

theorem decRTG_spec (e : UE) (ans : Bool) (h : decRTG e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hc with h1
  cases hc
  exact decideG_spec c.1 c.2 e h1 hC x ρ hx hR hG

/-- **The decision tried first** at each candidate radical: the fields `ℚ` (`M = X`), `ℚ(i)`,
`ℚ(ζ₃)`, with `γ_q = ±1` for `k ≤ 4` poles, no residue at bound `0`, then the residues `2` at
bound `30`. Every answer is the decision (`rtDecideG_spec`); not total (the total function is
`decRTG`). -/
def rtDecideG (e : UE) : Option Bool :=
  (rtCands e).findSome? fun c ↦
    let fs : List (CPoly ℚ × CPoly ℚ × List (CPoly ℚ)) :=
      ([([0, 1] : CPoly ℚ), [1, 0, 1], [1, 1, 1]]).flatMap fun M ↦
        ([([1] : CPoly ℚ), [-1]]).flatMap fun g ↦ ([1, 2, 3, 4] : List ℕ).map fun k ↦
          (M, (if M = [0, 1] then [-1] else [0, 1] : CPoly ℚ), List.replicate k g)
    fs.findSome? fun f ↦
      (runRootG c.1 c.2 ((List.range c.1).map fun _ ↦ ([], f)) 0 e).orElse
        fun _ ↦ runRootG c.1 c.2 ((List.range c.1).map fun _ ↦ (List.replicate 8 2, f)) 30 e

theorem rtDecideG_spec (e : UE) (ans : Bool) (h : rtDecideG e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨M, -, hM⟩ := List.exists_of_findSome?_eq_some hc
  rcases orElse_eq_some hM with hM | hM
  · exact runRootG_spec c.1 c.2 _ _ e ans hM hC x ρ hx hR hG
  · exact runRootG_spec c.1 c.2 _ _ e ans hM hC x ρ hx hR hG

/-! ### The class of `Problem`, extended -/
namespace Problem

/-- **The class decided totally**, with one radical over a tower, ordinary poles allowed and
components `eⱼ θʲ` with `gcd(j, n) > 1` (`Problem.clsRP` and `clsRTG`). -/
def clsRG : Problem → Bool
  | .uni e => uClassC e || clsRT e || clsRTP e || clsRTG e
  | .trig e => tClassC e
  | .curve F e => clsCurve F e

theorem clsRG_of_clsRP (p : Problem) (h : p.clsRP = true) : p.clsRG = true := by
  cases p with
  | uni e =>
    simp only [clsRP, Bool.or_eq_true] at h
    simp only [clsRG, Bool.or_eq_true]
    exact Or.inl h
  | trig e => exact h
  | curve F e => exact h

/-- The decision with `none` outside the class. -/
def runRG : Problem → Option Bool
  | .uni e => (((uDecideC e).orElse fun _ ↦ decRT e).orElse fun _ ↦ decRTP e).orElse
      fun _ ↦ decRTG e
  | .trig e => tDecideC e
  | .curve F e => decideCurve F e

theorem runRG_total (p : Problem) (h : p.clsRG = true) : p.runRG.isSome = true := by
  cases p with
  | uni e =>
    simp only [clsRG, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (uDecideC_total e h)))
    · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_right (decRT_total e h)))
    · exact isSome_orElse_left (isSome_orElse_right (decRTP_total e h))
    · exact isSome_orElse_right (decRTG_total e h)
  | trig e => exact tDecideC_total e h
  | curve F e => exact decideCurve_total F e h

/-- **The total decision on the extended class**: `elementary` (`true`) or `not elementary`
(`false`). No bound, no certificate, no search argument, no `Option`. -/
def decideClassRG (p : Problem) (h : p.clsRG = true) : Bool := p.runRG.get (p.runRG_total h)

/-- **The completeness theorem on the extended class**: in every model, the total decision is
`true` exactly when the value has an elementary integral. -/
theorem decideClassRG_spec (p : Problem) (h : p.clsRG = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClassRG h = true ↔ HasElementaryIntegral v := by
  have hs : p.runRG = some (p.decideClassRG h) := (Option.some_get _).symm
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    rcases orElse_eq_some hs with hs | hs
    · rcases orElse_eq_some hs with hs | hs
      · rcases orElse_eq_some hs with hs | hs
        · exact uDecideC_spec e _ hs hC hconst x ρ hx hR hG
        · exact decRT_spec e _ hs hC x ρ hx hR hG
      · exact decRTP_spec e _ hs hC x ρ hx hR hG
    · exact decRTG_spec e _ hs hC x ρ hx hR hG
  | trig e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact tDecideC_spec e _ hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | curve F e =>
    obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
    exact decideCurve_spec F e _ hs hC hconst x y hx hy hgen

end Problem

end Uni
