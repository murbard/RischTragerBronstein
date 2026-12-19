import RischTragerBronstein.Mixed.UnifiedRootPoleF
import RischTragerBronstein.Mixed.UnifiedSqrtBranch
import RischTragerBronstein.Mixed.UnifiedSqrtQuick
import RischTragerBronstein.Mixed.UnifiedKappa
import RischTragerBronstein.Mixed.TanSub

/-!
# `L = tan u` (`u = atan L`) beside an `n`-th root of `c (1 + L²)` (`r507`)

Extends `TanSub` (`L = tan u` beside `√(1 + L²)`) to `C = root(n, c (1 + L²))` (`n ≥ 2`, `c ≠ 0`),
deciding `r507`: `(3x + 2)² atan(3x + 2) / (9x² + 12x + 5)^{1/3}` (`9x² + 12x + 5 = 1 + (3x + 2)²`).

1. **`krDecideBr` and `uDecideKRBr`**: when `θⁿ = A(t)` over an exponential level `t` has
   `A(0) = 0`, `A` squarefree of degree prime to `n`, and no finite poles off `t = 0` and
   `A(t) = 0`, there is a single totally ramified place above `t = 0` (`ordAt t = n`) and one
   above `∞`. For any `w ≠ 0` with `Supp w` (no zeros or poles over `t ≠ 0`), `wⁿ t⁻ʳ`
   (`r = ord_{(0,0)} w`) has order `0` at every finite place, hence lies in the base constants
   (`const_of_ordAt_zero`), so every nonzero Fourier projection `four j (dl w)` (`0 < j < n`)
   vanishes (`SuperData.four_dl_branch`). Plugging into `MTower.kr_forward_of_proj` and
   `MTower.rde_backward_N` proves `krDecideBr_correct` without any torsion oracle or cyclotomic
   number field, wrapped into `uDecideKRBr` (`uDecideKRBr_ok : UOK`).

2. **`ext_const_sq` and `tnRadDecide`**: adjoining `i` (`i² = −1`, `i′ = 0`) in a finite constant
   extension `F₁ = F(i)` (`AdjoinRoot`, `isElementaryExtension_of_finiteDimensional`), set
   `z = 2 i atan L` and `W = (1 + i L)/(1 − i L)`. Under the rescaled derivation
   `d₁ = ((1 + L²)/(2 i p)) d/dx`, `d₁ z = 1`, `d₁ W = W` (`W = exp z`), `1 + L² = 4 W/(W + 1)²`,
   `L = −i (W − 1)/(W + 1)`, and `Y = (W + 1) C` satisfies `Yⁿ = 4 c W (W + 1)^{n − 2}` (for
   `n = 3`, `Y³ = 4 c W (W + 1)`, squarefree of degree `2` with `A(0) = 0`). Tracking `i`-parity
   (`1` vs `i`) produces a `ℚ`-coefficient `UE` in `z`, `W = exp z`, `Y` up to a nonzero constant
   factor (`1` or `i`), decided by `uDecideKRBr`, `uDecideRPF`, `uDecideSQ`, `uDecideBr`, or
   `uDecideS`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

/-! ### Part 1: `n`-th roots over an exponential level with a branch point above `t = 0` -/

namespace Differential.SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]

/-- **Vanishing of the `yʲ`-projection of `dl w` (`0 < j < n`) when `p(0) = 0` and
`gcd(n, deg p) = 1`**: there is a single place `(0, 0)` above `x = 0` where `ordAt x = n`, so
`wⁿ x⁻ʳ` has order `0` at all finite places, hence lies in `C`. -/
theorem four_dl_branch (S : SuperData C L) (η : C)
    (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (ζ : C) (hζ : IsPrimitiveRoot ζ S.n)
    (hp0 : (S.p.map (algebraMap C K)).eval 0 = 0)
    (hcop : Nat.Coprime S.n S.p.natDegree)
    (j : Fin S.n) (hj : (j : ℕ) ≠ 0)
    (w : C⟮S.x⟯⟮S.y⟯) (hw0 : w ≠ 0) (hw : S.Supp (K := K) w) :
    S.four ζ hζ j (S.dl (Polynomial.C η * X) hx w) = 0 := by
  set r : ℤ := S.ordAt K w 0 0
  set y1 : C⟮S.x⟯⟮S.y⟯ := w ^ (S.n : ℤ) * S.xE ^ (-r)
  have hwz : w ^ (S.n : ℤ) ≠ 0 := zpow_ne_zero _ hw0
  have hxz : S.xE ^ (-r) ≠ 0 := zpow_ne_zero _ S.xE_ne
  have hy10 : y1 ≠ 0 := mul_ne_zero hwz hxz
  have hord : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K y1 α β = 0 := by
    intro α β hv
    rw [S.ordAt_mul hv hwz hxz, S.ordAt_zpow hv, S.ordAt_zpow hv, S.ordAt_xE α β hv]
    by_cases hα : α = 0
    · subst hα
      rw [hp0] at hv
      have hβ : β = 0 := (pow_eq_zero_iff S.hn.ne').mp hv
      subst hβ
      simp only [↓reduceIte]
      change (S.n : ℤ) * r + -r * (S.n : ℤ) = 0
      ring
    · rw [if_neg hα, hw α β hv hα]
      simp
  obtain ⟨γ, hγ⟩ := S.const_of_ordAt_zero K hcop y1 hy10 hord
  have hy1c : y1 = S.cst γ := Subtype.ext hγ
  have hlx : S.dl (Polynomial.C η * X) hx S.xE = S.cst η := by
    apply Subtype.ext
    rw [S.coe_dl, S.xE_val, logDeriv, hx, map_mul, aeval_C, aeval_X, mul_div_assoc,
      div_self S.x_ne_zero, mul_one]
    rfl
  have hdl : ((S.n : ℤ) : C⟮S.x⟯⟮S.y⟯) * S.dl (Polynomial.C η * X) hx w +
      ((-r : ℤ) : C⟮S.x⟯⟮S.y⟯) * S.cst η = S.cst (logDeriv γ) := by
    have h1 : S.dl (Polynomial.C η * X) hx y1 = S.cst (logDeriv γ) := by
      rw [hy1c, S.dl_cst]
    rw [← h1, S.dl_mul _ _ _ _ hwz hxz, S.dl_zpow _ _ _ hw0, S.dl_zpow _ _ _ S.xE_ne, hlx]
  have h4 := congrArg (S.four ζ hζ j) hdl
  rw [S.four_add, S.four_intCast_mul, S.four_intCast_mul, S.four_cst ζ hζ j hj η,
    S.four_cst ζ hζ j hj (logDeriv γ), mul_zero, add_zero] at h4
  have hn0 : ((S.n : ℤ) : C⟮S.x⟯⟮S.y⟯) ≠ 0 := by
    intro h0
    have hL : ((S.n : ℤ) : L) = 0 := by simpa using congrArg Subtype.val h0
    exact (Nat.cast_ne_zero.mpr S.hn.ne' : (S.n : L) ≠ 0) (by simpa using hL)
  exact (mul_eq_zero.mp h4).resolve_left hn0

end Differential.SuperData

namespace Curves.MT

open Sup Curves.LT CPoly Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

/-- **Decision for `B(t) θʲ / (tᵏ A(t)ˡ)` (`θⁿ = A(t)`, `0 < j < n`) when `A(0) = 0`**, over an
exponential level `t` (`A` squarefree of degree prime to `n`): reduces directly to one Risch
equation `rdeOKFr`. -/
def krDecideBr (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)
    (m n j : ℕ) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  if 1 < n ∧ 0 < j ∧ j < n then
    if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true then
      some (rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m j n A) ((B, denC Fc ks m kt l A) : LC (m + 1)))
    else none
  else none

namespace MTower

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`krDecideBr` is unconditionally correct** (for any `n ≥ 2` and any `0 < j < n`). -/
theorem krDecideBr_correct (T : MTower Fc ks Cc L) (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (b : Bool)
    (hdec : krDecideBr Fc ks lv m n j A B kt l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  classical
  obtain ⟨hTr, hsq, hdegA, hcopA, hM, hspecA, hA0⟩ :=
    T.kr_setup (lv := lv) hmon hdeg m hn hc n j A hsqc hdegpos hcop
  unfold krDecideBr at hdec
  split_ifs at hdec with hchk ha0
  obtain ⟨hn1, hj0, hjn⟩ := hchk
  have hn0 : 0 < n := by omega
  obtain rfl := (Option.some.inj hdec).symm
  have hrhs : T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j =
      T.ev (m + 1) ((B, denC Fc ks m kt l A) : LC (m + 1)) * θ ^ j := by
    rw [T.ev_rhs m hTr A B]
  constructor
  · intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ζ, ι, sI, c, u, v, hTEn, hθE, -, -, hζ, hζ', hcd, hu, hv,
        heq⟩ :=
      T.kr_lift m hn n hn0 A θ hθ hgen B kt l j hf 1 one_ne_zero
    obtain ⟨ω, hω, -⟩ := TE.root_in_F m n ζ hζ hζ'
    obtain ⟨hTrE, hsqE, hdegAE, hcopAE, hME, hspecE, -⟩ :=
      TE.kr_setup (lv := lv) hmon hdeg m hTEn hc n j A hsqc hdegpos hcop
    have hp0 : ((TE.krS m hTrE A hsqE hdegAE n hn0 θE hθE).p.map
        (algebraMap (TE.F m) (AlgebraicClosure (TE.F m)))).eval 0 = 0 := by
      rw [TE.krS_eval0 m hTrE A hsqE hdegAE n hn0 θE hθE,
        ((TE.MP m hTrE.of_succ).isZero_iff _).mp ha0, map_zero]
    exact TE.kr_forward_of_proj m hTrE A hsqE hdegAE n hn0 θE hθE hME (by omega) hk ω hω j hj0 hjn
      hspecE (fun W hW0 hsW ↦
        (TE.krS m hTrE A hsqE hdegAE n hn0 θE hθE).four_dl_branch (TE.val m g)′
          (TE.krS_hx m hTrE A hsqE hdegAE n hn0 θE hθE (by omega) hk) ω hω hp0 hcopAE ⟨j, hjn⟩
          (by simp; omega) W hW0 hsW)
      B kt l sI c u hcd hu v hv heq
  · intro h
    rw [hrhs]
    exact (T.rde_backward_N m n j hn0 hTr A θ hθ hA0 hspecA _ h).hasElementaryIntegral

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

/-- Decision for one component `q₁ θʲ` (`0 < j < n`) over an exponential level when `A(0) = 0` and
there are no poles outside `t = 0` and `A(t) = 0`. -/
def rootCompBr (Fc : BPoly ℚ) (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)
    (n j : ℕ) (A : GPoly (LC m)) (q1 : LC (m + 1)) : Option Bool :=
  let O := MO Fc K m
  let a1 := stripG O (tX Fc K m) A.length A
  let s1 := stripG O a1.1 q1.2.length q1.2
  let st := stripG O (tX Fc K m) s1.1.length s1.1
  if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none
  else
    let epad := a1.2 * s1.2 - st.2
    let kt := st.2 - a1.2 * s1.2
    let B := GPoly.mul O (monoG Fc K m epad) (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero))))
    krDecideBr Fc K lv m n j A B kt s1.2

/-- Front end for `∫ ∑_{j < n} eⱼ θʲ`, `θⁿ = a`, over an exponential level with `A(0) = 0` and no
other finite poles. -/
def frontRootSumBr (Fc : BPoly ℚ) (n : ℕ) (a : EE) (es : List EE) (N : ℕ) : Option Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => none
  | m + 1 =>
    let E := rspE a es []
    let K := ksOf Fc E
    let lv := lvOf Fc E
    let O := MO Fc K m
    if !(curveShape Fc && certC Fc K lv (m + 1)) then none else
    match comp Fc E.nodesOf K (m + 1) a, comp Fc E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some f0 =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ Nat.gcd n (degG O A) ≠ 1 ∨ n < 2 ∨
          n < es.length then none else
      let dj : ℕ → Option Bool := fun j ↦
        match comp Fc E.nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q =>
          if es.getD j (EE.cst 0) = EE.cst 0 then some true else
          match K m with
          | .prim _ => none
          | .exp _ => rootCompBr Fc m K lv n j A q
        | none => none
      match elM Fc K lv (m + 1) f0 N,
        allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j) with
      | some b0, some bs => some (b0 && bs.all id)
      | _, _ => none
    | _, _ => none

universe u

variable {Fc : BPoly ℚ} [Fact (Irreducible (toPoly (fKc Fc)))]
variable {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

theorem rootCompBr_spec (T : MTower Fc ks Cc L) (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (q1 : LC (m + 1)) (b : Bool) (hb : rootCompBr Fc m ks lv n j A q1 = some b) :
    HasElementaryIntegral (T.ev (m + 1) q1 * θ ^ j) ↔ b = true := by
  classical
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  unfold rootCompBr at hb
  dsimp only at hb
  have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m hTm) q) := fun q ↦
    (T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q).symm
  set a1 := stripG (MO Fc ks m) (tX Fc ks m) A.length A
  set s1 := stripG (MO Fc ks m) a1.1 q1.2.length q1.2
  set st := stripG (MO Fc ks m) (tX Fc ks m) s1.1.length s1.1
  by_cases hd3 : degG (MO Fc ks m) st.1 ≠ 0 ∨ GPoly.isZero (MO Fc ks m) st.1 = true
  · rw [if_pos hd3] at hb; cases hb
  rw [if_neg hd3] at hb
  push Not at hd3
  obtain ⟨hcv, hcne⟩ := evP_const T m hTm _ hd3.1 (by simpa using hd3.2)
  have ha1 := stripG_spec (MO Fc ks m) (T.MP m hTm) (tX Fc ks m) A.length A
  have hs1 := stripG_spec (MO Fc ks m) (T.MP m hTm) a1.1 q1.2.length q1.2
  have hst := stripG_spec (MO Fc ks m) (T.MP m hTm) (tX Fc ks m) s1.1.length s1.1
  have hAv : T.evP m A = T.ts m ^ a1.2 * T.evP m a1.1 := by
    rw [haev A, ha1, map_mul, map_pow, T.toPoly_tX m hTm, aeval_X, ← haev]
  have hq2a : T.evP m q1.2 = T.evP m a1.1 ^ s1.2 * T.evP m s1.1 := by
    rw [haev q1.2, hs1, map_mul, map_pow, ← haev, ← haev]
  have hs1v : T.evP m s1.1 =
      T.ts m ^ st.2 * T.ev m (st.1.getD 0 (MO Fc ks m).zero) := by
    rw [haev s1.1, hst, map_mul, map_pow, T.toPoly_tX m hTm, aeval_X, ← haev, ← hcv]
  set epad := a1.2 * s1.2 - st.2
  set kt := st.2 - a1.2 * s1.2
  set cc := st.1.getD 0 (MO Fc ks m).zero
  set B := GPoly.mul (MO Fc ks m) (monoG Fc ks m epad)
    (q1.1.map ((MO Fc ks m).mul ((MO Fc ks m).inv cc)))
  have htr : Transcendental (T.F m) (T.ts m) := hTr m (by omega)
  have hts0 : T.ts m ≠ 0 := fun h0 ↦ htr ⟨X, X_ne_zero, by simp [h0]⟩
  have hinv : T.ev m ((MO Fc ks m).inv cc) = (T.ev m cc)⁻¹ := by
    rw [← T.sem_MP m hTm, (T.MP m hTm).sem_inv, IntermediateField.coe_inv, T.sem_MP m hTm]
  have hexp_eq : st.2 + epad = kt + a1.2 * s1.2 := by omega
  have heq_ev : T.ev (m + 1) q1 = T.evP m B / (T.ts m ^ kt * T.evP m A ^ s1.2) := by
    rw [show T.ev (m + 1) q1 = T.evP m q1.1 / T.evP m q1.2 from rfl,
      haev B, GPoly.toPoly_mul, map_mul, ← haev, ← haev, T.evP_monoG m hTm,
      T.evP_mapMul m hTm, hinv, hq2a, hs1v, hAv, mul_pow]
    by_cases hA1z : T.evP m a1.1 ^ s1.2 = 0
    · rw [hA1z]; simp
    have hpow1 : T.ts m ^ kt * (T.ts m ^ a1.2) ^ s1.2 = T.ts m ^ st.2 * T.ts m ^ epad := by
      rw [← pow_mul, ← pow_add, ← pow_add, hexp_eq]
    rw [show T.ts m ^ kt * ((T.ts m ^ a1.2) ^ s1.2 * T.evP m a1.1 ^ s1.2) =
      (T.ts m ^ kt * (T.ts m ^ a1.2) ^ s1.2) * T.evP m a1.1 ^ s1.2 by ring, hpow1]
    have hts_ep : T.ts m ^ epad ≠ 0 := pow_ne_zero _ hts0
    have hts_st : T.ts m ^ st.2 ≠ 0 := pow_ne_zero _ hts0
    field_simp [hcne, hA1z, hts_ep, hts_st]
  rw [heq_ev]
  exact T.krDecideBr_correct hmon hdeg m hn hc hk n j A hsqc hdegpos hcop θ hθ hgen B kt s1.2 b hb

set_option maxHeartbeats 3200000 in
-- component-by-component lift and backward sum over an algebraic extension of the tower
theorem frontRootSumBr_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumBr Fc n a es N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootSumBr at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (rspE a es []))
      (lvOf Fc (rspE a es [])) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  rcases hqa : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
      (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  have hva := comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr a qa hqa
  by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
    (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m) A) = true ∨
      degG (MO Fc (ksOf Fc (rspE a es [])) m) A = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es [])) m) A) ≠ 1 ∨ n < 2 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, hgcd, hn2, _⟩ := hd2
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m) A = true := by
    simpa using hsq
  have hdegpos' : 0 < degG (MO Fc (ksOf Fc (rspE a es [])) m) A := by omega
  have hnpos : 0 < n := by omega
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  set dj : ℕ → Option Bool := fun j ↦
    match comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0)) with
    | some q =>
      if es.getD j (EE.cst 0) = EE.cst 0 then some true else
      match ksOf Fc (rspE a es []) m with
      | .prim _ => none
      | .exp _ => rootCompBr Fc m (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es [])) n j A q
    | none => none with hdj
  rcases hb0 : elM Fc (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es [])) (m + 1) f0 N with _ | b0
  · rw [hb0] at hb; cases hb
  rcases hbs : allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j) with _ | bs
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
  have hcomp : ∀ j, 0 < j → j < n → ∃ bj, dj j = some bj ∧
      (HasElementaryIntegral (evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
        bj = true) := by
    intro j hj0 hjn
    have hbj := hdjs j hjn (by omega)
    refine ⟨_, hbj, ?_⟩
    have hbj' := hbj
    simp only [hdj] at hbj'
    rcases hq : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0)) with _ | q
    · rw [hq] at hbj'; cases hbj'
    rw [hq] at hbj'
    dsimp only at hbj'
    by_cases hz : es.getD j (EE.cst 0) = EE.cst 0
    · rw [if_pos hz] at hbj'
      rw [← Option.some.inj hbj', hz]
      simp only [evE, Rat.cast_zero, zero_mul, iff_true]
      simpa using hasElementaryIntegral_of_deriv (0 : L)
    rw [if_neg hz] at hbj'
    rw [← comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr _ q hq]
    rcases hkk : ksOf Fc (rspE a es []) m with η | g
    · simp [hkk] at hbj'
    · have hkg := hkk
      simp only [hkk] at hbj'
      exact rootCompBr_spec T hmon hdeg m hn hc hkg n j A hsqc hdegpos' hgcd θ hθA hgen q _ hbj'
  have hθmem : θ ^ n ∈ T.F (m + 1) := by
    rw [hθA, ← T.sem_poly_code m hTr]; exact SetLike.coe_mem _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨X ^ n - C ⟨θ ^ n, hθmem⟩, monic_X_pow_sub_C _ (by omega), ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C]
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have hs0 := elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen f0 N b0 hb0
  have hT'v : algebraMap (T.F (m + 1)) L (T'.ev (m + 1) f0) = T.ev (m + 1) f0 :=
    hT'ev (m + 1) le_rfl f0
  have hv0 := comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr _ f0 hf0
  have h0 : HasElementaryIntegral (T.ev (m + 1) f0) ↔ b0 = true := by
    rw [← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]; exact hs0.1
  rw [Bool.and_eq_true, all_id_iff, hbl]
  constructor
  · intro hf
    set cs : ℕ → LC (m + 1) := fun j ↦
      (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0))).getD f0 with hcsdef
    have hcsv : ∀ j < n,
        T.ev (m + 1) (cs j) = evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) := by
      intro j hjn
      by_cases hj0 : j = 0
      · subst hj0; simp only [hcsdef, hf0, Option.getD_some]; exact hv0
      · have hbj' := hdjs j hjn hj0
        simp only [hdj] at hbj'
        rcases hq : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
            (es.getD j (EE.cst 0)) with _ | q
        · rw [hq] at hbj'; cases hbj'
        simp only [hcsdef, hq, Option.getD_some]
        exact comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr _ q hq
    have hf' : HasElementaryIntegral (∑ j ∈ Finset.range n, T.ev (m + 1) (cs j) * θ ^ j) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcsv j (Finset.mem_range.mp hj)]]; exact hf
    have hcomps := T.kl_componentsW hmon hdeg m hn hc A n hnpos hsqc hdegpos' θ hθA hgen cs hf'
    refine ⟨?_, fun j hjm ↦ ?_⟩
    · have := hcomps 0 hnpos
      rw [pow_zero, mul_one, hcsv 0 hnpos, ← hv0] at this; exact h0.mp this
    · by_cases hj0 : j = 0
      · rw [hj0]; exact hbs0
      · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjm
        have := hcomps j hjm
        rw [hcsv j hjm] at this
        rw [hdjs j hjm hj0] at hbj
        rw [Option.some.inj hbj]; exact hiff.mp this
  · rintro ⟨h0t, hall⟩
    refine HasElementaryIntegral.sum _ _ fun j hjm ↦ ?_
    have hjn := Finset.mem_range.mp hjm
    by_cases hj0 : j = 0
    · subst hj0; rw [pow_zero, mul_one, ← hv0]; exact h0.mpr h0t
    · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjn
      rw [hdjs j hjn hj0] at hbj
      exact hiff.mpr (Option.some.inj hbj ▸ hall j hjn)

def frontRootAutoBr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (n : ℕ)
    (a : EE) (s : SE) (es : List EE) (N : ℕ) : Option Bool :=
  if compsAgree Fc (rspE a es []) n (s.splitN n a) es then
    frontRootSumBr Fc n a es N
  else none

theorem frontRootAutoBr_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) (a : EE) (s : SE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootAutoBr Fc n a s es N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rspE a es []).nodesOf θ s) ↔ b = true := by
  classical
  unfold frontRootAutoBr at hb
  split_ifs at hb with hag
  have hdata : ∃ (m : ℕ) (qa : LC (m + 1)), (rspE a es []).nodesOf.length = m + 1 ∧
      certC Fc (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es [])) (m + 1) = true ∧
      comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1) a = some qa ∧
      degG (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = 0 ∧
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) = true ∧
      0 < degG (MO Fc (ksOf Fc (rspE a es [])) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) ∧ 0 < n := by
    have hb1 := hb
    unfold frontRootSumBr at hb1
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb1; cases hb1
    rw [h0] at hb1; dsimp only at hb1
    by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (rspE a es []))
        (lvOf Fc (rspE a es [])) (m + 1)) = true
    swap
    · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb1; cases hb1
    rw [if_neg (by rw [hcs]; decide)] at hb1
    obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.mp hcs
    rcases hqa : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1) a with _ | qa
    · rw [hqa] at hb1; cases hb1
    rcases hf0 : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
        (es.getD 0 (EE.cst 0)) with _ | f0
    · rw [hqa, hf0] at hb1; cases hb1
    rw [hqa, hf0] at hb1; dsimp only at hb1
    by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 ≠ 0 ∨
        GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = true
    · rw [if_pos hd1] at hb1; cases hb1
    rw [if_neg hd1] at hb1; push Not at hd1
    by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero))))) = true ∨
        degG (MO Fc (ksOf Fc (rspE a es [])) m)
          (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
            (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) = 0 ∨
        Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es [])) m)
          (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
            (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero))))) ≠ 1 ∨ n < 2 ∨ n < es.length
    · rw [if_pos hd2] at hb1; cases hb1
    push Not at hd2
    obtain ⟨hsq, hdegpos, -, hn2, -⟩ := hd2
    exact ⟨m, qa, rfl, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hsq,
      Nat.pos_of_ne_zero hdegpos, by omega⟩
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ := hdata
  have hTn : T.n = m + 1 := by rw [hn]; exact hlen
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ n = T.evP m (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul
      ((MO Fc (ksOf Fc (rspE a es [])) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  have hsplit := SE.splitN_spec T _ n hn0 a θ hθ (T.F T.n).toSubfield (evE_mem T _)
    (fun w hw h0 ↦ theta_indep T m hTr _ hsqc hdegpos n hn0 θ hθA w
      (fun i ↦ by rw [← hTn]; exact hw i) h0) s
  have hag' := compsAgree_spec (rspE a es []) n (s.splitN n a) es hag T m hlen hTr
  have hsum : evS T (rspE a es []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j := by
    rw [hsplit]
    unfold valV
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hag' j (Finset.mem_range.mp hj)]
  rw [hsum]
  exact frontRootSumBr_sound hmon hdeg n a es N b hb T hn θ hθ hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- Unified decider for one `n`-th root (`n ≥ 2`) over an exponential tower with a branch point
above `t = 0` and no other finite poles. -/
def runRootTowerBr (n : ℕ) (aU : UE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root n aU) e).bind fun s ↦
    let es := s.splitN n ae
    if towerOK n aU e ae s (rspE ae es []) then
      frontRootAutoBr (lineC [0, -1]) n ae s es 6
    else none

/-- **`uDecideKRBr`**: finds the single non-exp/log root node `.root n aU` (`2 ≤ n`) and decides by
`runRootTowerBr`. -/
def uDecideKRBr (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n aU] => if 2 ≤ n then runRootTowerBr n aU e else none
  | _ => none

theorem uDecideKRBr_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideKRBr e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideKRBr at h
  split at h
  · rename_i n aU _
    split_ifs at h with hn2
    unfold runRootTowerBr at h
    obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h with hok
    obtain ⟨T, hTn, hθ, hval, hgen⟩ :=
      tower_core n aU e ae s (rspE ae (s.splitN n ae) []) hae hs hok hC x ρ hx hR hG
    rw [← hval]
    exact (frontRootAutoBr_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s (s.splitN n ae)
      6 ans h T hTn (ρ (.root n aU)) hθ hgen).symm
  · cases h

theorem uDecideKRBr_ok : UOK uDecideKRBr :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKRBr_spec e ans h hC hc x ρ hx hR hG

/-! ### Part 2: Finite constant square-root extension `F(√κ)` -/

/-- **Adjoining a constant square root `γ² = κ` (`κ ∈ ℚ \ {0}`) in `Type`**: builds a finite
(hence elementary) differential extension `F₁` of `F` with `γ′ = 0`, `γ ≠ 0`, and `F₁` generated
over `constants F₁` by the image of `F`. -/
theorem ext_const_sq (K F : Type) [Field K] [Field F] [Algebra K F]
    [Differential K] [Differential F] [DifferentialAlgebra K F] [CharZero K] [CharZero F]
    (κ : ℚ) (hκ : κ ≠ 0) :
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Differential F₁) (_ : Algebra F F₁)
      (_ : DifferentialAlgebra F F₁) (_ : CharZero F₁),
      IsElementaryExtension F F₁ ∧
      ∃ γ : F₁, γ ^ 2 = (κ : F₁) ∧ γ ≠ 0 ∧ γ′ = 0 ∧
        (∀ z : F₁, z ∈ adjoin (constants F₁) (Set.range (algebraMap F F₁))) := by
  classical
  set P : F[X] := X ^ 2 - Polynomial.C ((κ : ℚ) : F) with hP
  have hPdeg : P.natDegree = 2 := by rw [hP]; exact natDegree_X_pow_sub_C
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPdeg; omega
  have hPu : ¬IsUnit P := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hg, hgP⟩ := WfDvdMonoid.exists_irreducible_factor hPu hP0
  have : Fact (Irreducible g) := ⟨hg⟩
  have : FiniteDimensional F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let : Differential (AdjoinRoot g) := differentialFiniteDimensional F (AdjoinRoot g)
  have : DifferentialAlgebra F (AdjoinRoot g) := differentialAlgebraFiniteDimensional
  have : CharZero (AdjoinRoot g) :=
    charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective
  set γ : AdjoinRoot g := AdjoinRoot.root g
  have hγP : aeval γ P = 0 := by
    obtain ⟨q, hq⟩ := hgP
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hγ2 : γ ^ 2 = ((κ : ℚ) : AdjoinRoot g) := by
    have e1 : aeval γ P = γ ^ 2 - algebraMap F (AdjoinRoot g) ((κ : ℚ) : F) := by
      rw [hP, map_sub, map_pow, aeval_X, aeval_C]
    rw [e1, map_ratCast, sub_eq_zero] at hγP
    exact hγP
  have hκ1 : ((κ : ℚ) : AdjoinRoot g) ≠ 0 := by exact_mod_cast hκ
  have hγ0 : γ ≠ 0 := fun h0 ↦ hκ1 (by rw [← hγ2, h0]; ring)
  have hγ' : γ′ = 0 := by
    apply deriv_eq_zero_of_isAlgebraic
    refine ⟨X ^ 2 - Polynomial.C κ, fun h0 ↦ ?_, ?_⟩
    · have := congrArg natDegree h0
      rw [natDegree_X_pow_sub_C, natDegree_zero] at this; omega
    · rw [map_sub, map_pow, aeval_X, aeval_C, hγ2, eq_ratCast, sub_self]
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isElementaryExtension_of_finiteDimensional, γ, hγ2, hγ0, hγ', fun z ↦ ?_⟩
  set M := adjoin (constants (AdjoinRoot g)) (Set.range (algebraMap F (AdjoinRoot g)))
  have hγM : γ ∈ M := M.algebraMap_mem ⟨γ, hγ'⟩
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  induction q using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact subset_adjoin _ _ ⟨c, rfl⟩
  | add q s hq hs => rw [map_add]; exact add_mem hq hs
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact mul_mem ih hγM

/-! ### Part 3: `L = tan u` (`u = atan L`) beside `C = root(n, c (1 + L²))` -/

namespace TNR

/-- Plan data for `u = atan L` (`L = q + p x`, `p ≠ 0`) beside `C = root(n, R)` with
`R = c (1 + L²)` (`n ≥ 2`, `c ≠ 0`). -/
structure Dat where
  L : UE
  n : ℕ
  R : UE
  q : ℚ
  p : ℚ
  c : ℚ
  deriving DecidableEq, Repr

def Dat.th (d : Dat) : UE := .atan d.L
def Dat.C (d : Dat) : UE := .root d.n d.R

/-- `W = exp z`. -/
def wExp : UE := .exp .x

/-- `uᵏ` as a `UE` tree. -/
def upowU (t : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul (upowU t k) t

lemma upowU_val {M : Type*} [Field M] (x : M) (ρ : UE → M) (t : UE) :
    ∀ k : ℕ, UE.val x ρ (upowU t k) = UE.val x ρ t ^ k
  | 0 => by simp [upowU, UE.val]
  | k + 1 => by rw [upowU, UE.val, upowU_val x ρ t k, pow_succ]

lemma upowU_nodes (t : UE) : ∀ (k : ℕ), ∀ s ∈ (upowU t k).nodes, s ∈ t.nodes
  | 0, _, hs => by simp [upowU, UE.nodes] at hs
  | k + 1, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · exact upowU_nodes t k s h
    · exact h

/-- `4 c W (W + 1)^{n − 2}`. -/
def radU (d : Dat) : UE :=
  .mul (.cst (4 * d.c)) (.mul wExp (upowU (.add wExp (.cst 1)) (d.n - 2)))

/-- `Y = root(n, 4 c W (W + 1)^{n − 2})`. -/
def yNode (d : Dat) : UE := .root d.n (radU d)

lemma radU_nodes (d : Dat) : ∀ s ∈ (radU d).nodes, s = wExp := by
  intro s hs
  simp only [radU, UE.nodes, List.nil_append] at hs
  rcases List.mem_append.mp hs with hs | hs
  · simpa [wExp, UE.nodes] using hs
  · have h1 := upowU_nodes (.add wExp (.cst 1)) (d.n - 2) s hs
    simpa [wExp, UE.nodes] using h1

/-- `L = i · (-(W - 1)/(W + 1))` (`i`-factor stripped). -/
def lU : UE := .neg (.mul (.add wExp (.cst (-1))) (.inv (.add wExp (.cst 1))))

/-- `L² = -(W - 1)²/(W + 1)²`. -/
def l2U : UE := .neg (.mul lU lU)

/-- `C = Y / (W + 1)`. -/
def cU (d : Dat) : UE := .mul (yNode d) (.inv (.add wExp (.cst 1)))

/-- `atan L = i · ((-1/2) z)` (`i`-factor stripped). -/
def thU : UE := .mul (.cst (-1 / 2)) .x

/-- `dx/dz = i · ((-2 / p) W / (W + 1)²)` (`i`-factor stripped). -/
def dxdzU (d : Dat) : UE :=
  .mul (.cst (-2 / d.p)) (.mul wExp (.inv (.mul (.add wExp (.cst 1)) (.add wExp (.cst 1)))))

/-- Polynomial composition `P(a₀ + a₁ X)`. -/
def cpolyCompLin (a0 a1 : ℚ) : CPoly ℚ → CPoly ℚ
  | [] => []
  | c :: cs => CPoly.add [c] (CPoly.mul [a0, a1] (cpolyCompLin a0 a1 cs))

lemma P_cpolyCompLin {M : Type*} [Field M] [CharZero M] (x : M) (a0 a1 : ℚ) :
    ∀ p : CPoly ℚ, P x (cpolyCompLin a0 a1 p) = P ((a0 : M) + (a1 : M) * x) p
  | [] => by simp [cpolyCompLin, P, CPoly.toPoly]
  | c :: cs => by
    simp only [cpolyCompLin, P_add, P_mul, P_cpolyCompLin x a0 a1 cs]
    have hlin : P x [a0, a1] = (a0 : M) + (a1 : M) * x := by
      simp [P, CPoly.toPoly]
    have hcons : P ((a0 : M) + (a1 : M) * x) (c :: cs) =
        (c : M) + ((a0 : M) + (a1 : M) * x) * P ((a0 : M) + (a1 : M) * x) cs := by
      simp [P, CPoly.toPoly]
    rw [P_cst, hlin, hcons]

/-- Read an even polynomial `c₀ + c₂ L² + …` using `u2 = l2U`. -/
def evenPolyU (u2 : UE) : CPoly ℚ → Option UE
  | [] => some (.cst 0)
  | [c0] => some (.cst c0)
  | c0 :: c1 :: cs =>
    if c1 == 0 then (evenPolyU u2 cs).map fun r ↦ .add (.cst c0) (.mul u2 r)
    else none

lemma evenPolyU_nodes (u2 : UE) : ∀ (p : CPoly ℚ) (u : UE), evenPolyU u2 p = some u →
    ∀ s ∈ u.nodes, s ∈ u2.nodes
  | [], _, h, _, hs => by obtain rfl := Option.some.inj h; simp [UE.nodes] at hs
  | [c0], _, h, _, hs => by obtain rfl := Option.some.inj h; simp [UE.nodes] at hs
  | c0 :: c1 :: cs, u, h, s, hs => by
    simp only [evenPolyU] at h
    split_ifs at h with hc1
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.nodes, List.nil_append] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hs
    · exact evenPolyU_nodes u2 cs r hr s hs

lemma evenPolyU_val {M : Type*} [Field M] [CharZero M] (z L : M) (ρ : UE → M) (u2 : UE)
    (hu2 : UE.val z ρ u2 = L ^ 2) :
    ∀ (p : CPoly ℚ) (u : UE), evenPolyU u2 p = some u → UE.val z ρ u = P L p
  | [], _, h => by obtain rfl := Option.some.inj h; simp [UE.val, P, CPoly.toPoly]
  | [c0], _, h => by obtain rfl := Option.some.inj h; simp [UE.val, P, CPoly.toPoly]
  | c0 :: c1 :: cs, u, h => by
    simp only [evenPolyU] at h
    split_ifs at h with hc1
    have hc10 : c1 = 0 := beq_iff_eq.mp hc1
    subst hc10
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, hu2, evenPolyU_val z L ρ u2 hu2 cs r hr]
    have hcons : P L (c0 :: 0 :: cs) = (c0 : M) + L * (0 + L * P L cs) := by
      simp [P, CPoly.toPoly]
    rw [hcons]; ring

/-- Read a polynomial subexpression `m` in `L = q + p x` if purely even or odd in `L`. -/
def polyInLU (d : Dat) (m : UE) : Option (Bool × UE) :=
  (UE.polyOf m).bind fun pm ↦
    if CPoly.trim (cpolyCompLin d.q d.p (CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm))) ==
        CPoly.trim pm then
      match evenPolyU l2U (CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm)) with
      | some u0 => some (false, u0)
      | none =>
        match CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm) with
        | [] => some (false, .cst 0)
        | c0 :: cs =>
          if c0 == 0 then (evenPolyU l2U cs).map fun r ↦ (true, .mul lU r)
          else none
    else none

/-- Two-state `i`-parity reading `(odd, u)`: `φ (val_x m) = (if odd then i else 1) · val_z u`. -/
def sgW (d : Dat) (m : UE) : Option (Bool × UE) :=
  match polyInLU d m with
  | some r => some r
  | none =>
    match m with
    | .x => none
    | .cst q => some (false, .cst q)
    | .neg a => (sgW d a).map fun pa ↦ (pa.1, .neg pa.2)
    | .add a b =>
      (sgW d a).bind fun pa ↦ (sgW d b).bind fun pb ↦
        if pa.1 == pb.1 then some (pa.1, .add pa.2 pb.2) else none
    | .mul a b =>
      (sgW d a).bind fun pa ↦ (sgW d b).map fun pb ↦
        match pa.1, pb.1 with
        | false, false => (false, .mul pa.2 pb.2)
        | true, false => (true, .mul pa.2 pb.2)
        | false, true => (true, .mul pa.2 pb.2)
        | true, true => (false, .neg (.mul pa.2 pb.2))
    | .inv a =>
      (sgW d a).map fun pa ↦
        if pa.1 then (true, .neg (.inv pa.2)) else (false, .inv pa.2)
    | .root k a =>
      if UE.root k a = d.C then some (false, cU d) else none
    | .atan a =>
      if UE.atan a = d.th then some (true, thU) else none
    | .exp _ => none
    | .log _ => none

lemma lU_nodes : ∀ s ∈ lU.nodes, s = wExp := by
  intro s hs; simpa [lU, wExp, UE.nodes] using hs

lemma l2U_nodes : ∀ s ∈ l2U.nodes, s = wExp := by
  intro s hs
  simp only [l2U, UE.nodes] at hs
  rcases List.mem_append.mp hs with h | h <;> exact lU_nodes s h

lemma polyInLU_nodes (d : Dat) (m : UE) (p : Bool) (u : UE) (h : polyInLU d m = some (p, u)) :
    ∀ s ∈ u.nodes, s = wExp := by
  unfold polyInLU at h
  obtain ⟨pm, hpm, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  rcases hev : evenPolyU l2U (CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm)) with _ | u0
  · rw [hev] at h
    rcases hpl : CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm) with _ | ⟨c0, cs⟩
    · rw [hpl] at h
      dsimp only at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      intro s hs; simp [UE.nodes] at hs
    · rw [hpl] at h
      dsimp only at h
      split_ifs at h with hc0
      obtain ⟨r, hr, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact lU_nodes s hs
      · exact l2U_nodes s (evenPolyU_nodes l2U cs r hr s hs)
  · rw [hev] at h
    dsimp only at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    intro s hs
    exact l2U_nodes s (evenPolyU_nodes l2U _ u0 hev s hs)

lemma sgW_nodes (d : Dat) : ∀ (m : UE) (p : Bool) (u : UE), sgW d m = some (p, u) →
    ∀ s ∈ u.nodes, s = wExp ∨ s = yNode d
  | m, p, u, h, s, hs => by
    unfold sgW at h
    rcases hpl : polyInLU d m with _ | ⟨p0, u0⟩
    · rw [hpl] at h
      dsimp only at h
      cases m with
      | x | exp _ | log _ => simp at h
      | cst _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hs
      | neg a =>
        obtain ⟨⟨pa, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact sgW_nodes d a pa ua ha s hs
      | add a b =>
        obtain ⟨⟨pa, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨pb, ub⟩, hb, hif⟩ := Option.bind_eq_some_iff.mp h
        split_ifs at hif
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
        rcases List.mem_append.mp hs with hs | hs
        · exact sgW_nodes d a pa ua ha s hs
        · exact sgW_nodes d b pb ub hb s hs
      | mul a b =>
        obtain ⟨⟨pa, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨pb, ub⟩, hb, heq⟩ := Option.map_eq_some_iff.mp h
        cases pa <;> cases pb <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        · rcases List.mem_append.mp hs with hs | hs
          · exact sgW_nodes d a false ua ha s hs
          · exact sgW_nodes d b false ub hb s hs
        · rcases List.mem_append.mp hs with hs | hs
          · exact sgW_nodes d a false ua ha s hs
          · exact sgW_nodes d b true ub hb s hs
        · rcases List.mem_append.mp hs with hs | hs
          · exact sgW_nodes d a true ua ha s hs
          · exact sgW_nodes d b false ub hb s hs
        · simp only [UE.nodes] at hs
          rcases List.mem_append.mp hs with hs | hs
          · exact sgW_nodes d a true ua ha s hs
          · exact sgW_nodes d b true ub hb s hs
      | inv a =>
        obtain ⟨⟨pa, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
        cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        · exact sgW_nodes d a false ua ha s hs
        · exact sgW_nodes d a true ua ha s hs
      | root k a =>
        dsimp only at h
        split_ifs at h with hC
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [cU, UE.nodes, List.append_nil] at hs
        rcases List.mem_append.mp hs with hs | hs
        · rcases List.mem_append.mp hs with hs | hs
          · exact Or.inl (radU_nodes d s hs)
          · exact Or.inr (List.mem_singleton.mp hs)
        · exact Or.inl (by simpa [wExp, UE.nodes] using hs)
      | atan a =>
        dsimp only at h
        split_ifs at h with hth
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp [thU, UE.nodes] at hs
    · rw [hpl] at h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Or.inl (polyInLU_nodes d m p0 u0 hpl s hs)
termination_by m => sizeOf m

lemma polyInLU_val {E F₁ : Type*} [Field E] [CharZero E] [Field F₁] [CharZero F₁]
    (φ : E →+* F₁) (d : Dat) (x : E) (ρ : UE → E) (z i Lv : F₁) (ρ' : UE → F₁)
    (hLv : Lv = (d.q : F₁) + (d.p : F₁) * φ x)
    (hlU : i * UE.val z ρ' lU = Lv) (hl2U : UE.val z ρ' l2U = Lv ^ 2)
    (m : UE) (p : Bool) (u : UE) (h : polyInLU d m = some (p, u)) :
    φ (UE.val x ρ m) = (if p then i else 1) * UE.val z ρ' u := by
  unfold polyInLU at h
  obtain ⟨pm, hpm, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  have hcomp : CPoly.trim (cpolyCompLin d.q d.p
      (CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm))) = CPoly.trim pm :=
    beq_iff_eq.mp hchk
  have hmval : φ (UE.val x ρ m) = P (φ x) pm := by
    rw [UE.polyOf_val x ρ m pm hpm]
    unfold P
    have := Polynomial.hom_eval₂ (toPoly pm) (algebraMap ℚ E) φ x
    have hcompQ : φ.comp (algebraMap ℚ E) = algebraMap ℚ F₁ := Subsingleton.elim _ _
    rw [hcompQ] at this
    simpa [aeval_def] using this
  have hpLval : P (φ x) pm = P Lv (CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm)) := by
    rw [← P_trim' (φ x) pm, ← hcomp, P_trim', P_cpolyCompLin (φ x) d.q d.p _, hLv]
  rw [hmval, hpLval]
  rcases hev : evenPolyU l2U (CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm)) with _ | u0
  · rw [hev] at h
    rcases hpl : CPoly.trim (cpolyCompLin (-d.q * d.p⁻¹) d.p⁻¹ pm) with _ | ⟨c0, cs⟩
    · rw [hpl] at h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [UE.val, P, CPoly.toPoly]
    · rw [hpl] at h
      dsimp only at h
      split_ifs at h with hc0
      have hc00 : c0 = 0 := beq_iff_eq.mp hc0
      subst hc00
      obtain ⟨r, hr, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [↓reduceIte, UE.val, ← mul_assoc, hlU,
        evenPolyU_val z Lv ρ' l2U hl2U cs r hr]
      simp [P, CPoly.toPoly]
  · rw [hev] at h
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul,
      evenPolyU_val z Lv ρ' l2U hl2U _ u0 hev]

lemma sgW_val {E F₁ : Type*} [Field E] [CharZero E] [Field F₁] [CharZero F₁]
    (φ : E →+* F₁) (d : Dat) (x : E) (ρ : UE → E) (z i Lv : F₁) (ρ' : UE → F₁)
    (hi2 : i ^ 2 = -1)
    (hLv : Lv = (d.q : F₁) + (d.p : F₁) * φ x)
    (hlU : i * UE.val z ρ' lU = Lv) (hl2U : UE.val z ρ' l2U = Lv ^ 2)
    (hcU : UE.val z ρ' (cU d) = φ (ρ d.C))
    (hthU : i * UE.val z ρ' thU = φ (ρ d.th)) :
    ∀ (m : UE) (p : Bool) (u : UE), sgW d m = some (p, u) →
      φ (UE.val x ρ m) = (if p then i else 1) * UE.val z ρ' u
  | m, p, u, h => by
    unfold sgW at h
    rcases hpl : polyInLU d m with _ | ⟨p0, u0⟩
    · rw [hpl] at h
      dsimp only at h
      cases m with
      | x | exp _ | log _ => simp at h
      | cst q =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp [UE.val, map_ratCast]
      | neg a =>
        obtain ⟨⟨pa, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [UE.val, map_neg,
          sgW_val φ d x ρ z i Lv ρ' hi2 hLv hlU hl2U hcU hthU a pa ua ha, mul_neg]
      | add a b =>
        obtain ⟨⟨pa, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨pb, ub⟩, hb, hif⟩ := Option.bind_eq_some_iff.mp h
        split_ifs at hif with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
        have hpb : pb = pa := (beq_iff_eq.mp hp).symm
        rw [hpb] at hb
        simp only [UE.val, map_add,
          sgW_val φ d x ρ z i Lv ρ' hi2 hLv hlU hl2U hcU hthU a pa ua ha,
          sgW_val φ d x ρ z i Lv ρ' hi2 hLv hlU hl2U hcU hthU b pa ub hb]
        ring
      | mul a b =>
        obtain ⟨⟨pa, ua⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨pb, ub⟩, hb, heq⟩ := Option.map_eq_some_iff.mp h
        have iha := sgW_val φ d x ρ z i Lv ρ' hi2 hLv hlU hl2U hcU hthU a pa ua ha
        have ihb := sgW_val φ d x ρ z i Lv ρ' hi2 hLv hlU hl2U hcU hthU b pb ub hb
        cases pa <;> cases pb <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
          simp only [UE.val, map_mul, iha, ihb, ↓reduceIte, Bool.false_eq_true]
        · ring
        · ring
        · ring
        · linear_combination (UE.val z ρ' ua * UE.val z ρ' ub) * hi2
      | inv a =>
        obtain ⟨⟨pa, ua⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
        have iha := sgW_val φ d x ρ z i Lv ρ' hi2 hLv hlU hl2U hcU hthU a pa ua ha
        cases pa <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        · simp [UE.val, map_inv₀, iha]
        · simp only [UE.val, map_inv₀, iha, ↓reduceIte]
          have hiinv : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by linear_combination -hi2)
          rw [mul_inv, hiinv]; ring
      | root k a =>
        dsimp only at h
        split_ifs at h with hC
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hcU]
        rw [← hC]; rfl
      | atan a =>
        dsimp only at h
        split_ifs at h with hth
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [↓reduceIte, hthU]
        rw [← hth]; rfl
    · rw [hpl] at h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact polyInLU_val φ d x ρ z i Lv ρ' hLv hlU hl2U m p0 u0 hpl
termination_by m => sizeOf m

/-- Validity checks on a plan `d`: `2 ≤ d.n`, `d.p ≠ 0`, `d.c ≠ 0`, `L = q + p x`, `R = c (1 + L²)`
as polynomials, `θ` and `C` are the nodes of `e`. -/
def ok (d : Dat) (e : UE) : Bool :=
  decide (2 ≤ d.n) && decide (AT.linOf d.L = some (d.q, d.p)) &&
    decide (d.p ≠ 0) && decide (d.c ≠ 0) &&
    decide (((UE.polyOf d.R).map CPoly.trim) =
      ((UE.polyOf (.add (.cst 1) (.mul d.L d.L))).map fun p1 ↦ CPoly.trim (CPoly.smul d.c p1))) &&
    (UE.polyOf d.R).isSome &&
    decide (d.th ∈ e.nodes) && decide (d.C ∈ e.nodes) &&
    e.nodes.all (fun nd ↦ decide (nd = d.th ∨ nd = d.C))

/-- The padded substituted `UE` in `z`, `W = exp z`, `Y = yNode d`. -/
def mkNewE (d : Dat) (p : Bool) (u : UE) : UE :=
  let core := if p then .neg (.mul (dxdzU d) u) else .mul (dxdzU d) u
  .add core (.mul (.cst 0) (.add wExp (yNode d)))

lemma mkNewE_nodes (d : Dat) (p : Bool) (u : UE)
    (hu : ∀ s ∈ u.nodes, s = wExp ∨ s = yNode d) :
    ∀ s ∈ (mkNewE d p u).nodes, s = wExp ∨ s = yNode d := by
  intro s hs
  unfold mkNewE at hs
  dsimp only at hs
  rcases List.mem_append.mp hs with hs | hs
  · cases p <;> simp only [↓reduceIte, Bool.false_eq_true, UE.nodes] at hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl (by simpa [dxdzU, wExp, UE.nodes] using hs)
      · exact hu s hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl (by simpa [dxdzU, wExp, UE.nodes] using hs)
      · exact hu s hs
  · simp only [UE.nodes, List.nil_append] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl (by simpa [wExp, UE.nodes] using hs)
    · rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl (radU_nodes d s hs)
      · exact Or.inr (List.mem_singleton.mp hs)

lemma mem_mkNewE_wExp (d : Dat) (p : Bool) (u : UE) : wExp ∈ (mkNewE d p u).nodes := by
  unfold mkNewE; dsimp only
  refine List.mem_append_right _ ?_
  simp [wExp, UE.nodes]

lemma mem_mkNewE_yNode (d : Dat) (p : Bool) (u : UE) : yNode d ∈ (mkNewE d p u).nodes := by
  unfold mkNewE; dsimp only
  refine List.mem_append_right _ ?_
  simp [yNode, UE.nodes]

/-- Candidate plans extracted from `e.nodes`. -/
def cands (e : UE) : List Dat :=
  let ats := e.nodes.eraseDups.filterMap fun nd ↦ match nd with
    | .atan L =>
      match AT.linOf L with
      | some (q, p) => if p ≠ 0 then some (L, q, p) else none
      | none => none
    | _ => none
  let rts := e.nodes.eraseDups.filterMap fun nd ↦ match nd with
    | .root n R => if 2 ≤ n then some (n, R) else none
    | _ => none
  ats.flatMap fun (L, q, p) ↦
    rts.filterMap fun (n, R) ↦ do
      let pR ← UE.polyOf R
      let p1 ← UE.polyOf (.add (.cst 1) (.mul L L))
      let lr ← (CPoly.trim pR).getLast?
      let l1 ← (CPoly.trim p1).getLast?
      let c := lr / l1
      if c ≠ 0 ∧ CPoly.trim pR = CPoly.trim (CPoly.smul c p1) then
        some ⟨L, n, R, q, p, c⟩
      else none

/-- Generic `L = tan u` radical substitution decider parameterized by a `UOK` decider `D`. -/
def tnRadD (D : UE → Option Bool) (e : UE) : Option Bool :=
  (cands e).findSome? fun d ↦
    if ok d e then
      match sgW d e with
      | some (p, u) => D (mkNewE d p u)
      | none => none
    else none

/-- Inspection helper for CLI display: `(d, newE, ans)`. -/
def tnRadPlan (D : UE → Option Bool) (e : UE) : Option (Dat × UE × Bool) :=
  (cands e).findSome? fun d ↦
    if ok d e then
      match sgW d e with
      | some (p, u) =>
        let eW := mkNewE d p u
        (D eW).map fun ans ↦ (d, eW, ans)
      | none => none
    else none

set_option maxHeartbeats 6400000 in
-- extension to F(i), rescaled derivation d₁ = ((1 + L²)/(2 i p)) d/dx, realization and generation
/-- **Core correctness of `tnRadD`**: any `UOK` decider on `mkNewE d p u` decides `e`. -/
theorem tnRadCore_spec {D : UE → Option Bool} (hD : UOK D) (d : Dat) (e : UE)
    (p : Bool) (u : UE) (ans : Bool)
    (hok : ok d e = true) (hs : sgW d e = some (p, u)) (h : D (mkNewE d p u) = some ans)
    (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isSome_iff_exists] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn2, hlin⟩, hp0⟩, hc0⟩, hpoly⟩, ⟨pR, hpR⟩⟩, hth⟩, hCm⟩, hnodes⟩ := hok
  -- Step 1: Adjoin `i` (`i² = -1`, `i′ = 0`)
  obtain ⟨F₁, _, dF₁, _, _, _, hel₁, i, hi2, hi0, hi', hgenF₁⟩ :=
    ext_const_sq Kc E (-1) (by norm_num)
  let φ : E →+* F₁ := algebraMap E F₁
  have hφd : ∀ w : E, (φ w)′ = φ w′ := fun w ↦ deriv_algebraMap w
  have hi2' : i ^ 2 = (-1 : F₁) := by simpa using hi2
  -- Step 2: Values and derivatives of `L`, `θ = atan L`, `C = root(n, R)` in `F₁`
  have hLvE : UE.val x ρ d.L = (d.q : E) + (d.p : E) * x := AT.linOf_val x ρ d.L d.q d.p hlin
  set Lv : F₁ := φ (UE.val x ρ d.L) with hLvdef
  have hLv : Lv = (d.q : F₁) + (d.p : F₁) * φ x := by
    rw [hLvdef, hLvE]; simp [φ, map_ratCast]
  have hpF0 : (d.p : F₁) ≠ 0 := Rat.cast_ne_zero.mpr hp0
  have hcF0 : (d.c : F₁) ≠ 0 := Rat.cast_ne_zero.mpr hc0
  have hLv' : Lv′ = (d.p : F₁) := by
    have hEL' : (UE.val x ρ d.L)′ = (d.p : E) := by
      rw [hLvE, map_add, Derivation.leibniz, Differential.deriv_ratCast_L,
        Differential.deriv_ratCast_L, hx]; simp
    rw [hLvdef, hφd, hEL', map_ratCast]
  have h1L2_neE : 1 + UE.val x ρ d.L ^ 2 ≠ 0 := (hR.2.2.2.1 d.L hth).2
  have h1L2_ne : 1 + Lv ^ 2 ≠ 0 := by
    have : φ (1 + UE.val x ρ d.L ^ 2) ≠ 0 := (map_ne_zero φ).mpr h1L2_neE
    simpa [hLvdef] using this
  set thv : F₁ := φ (ρ d.th) with hthvdef
  have hthv' : thv′ = (d.p : F₁) / (1 + Lv ^ 2) := by
    have h1 := (hR.2.2.2.1 d.L hth).1
    have h2 : (φ (ρ (.atan d.L)))′ = φ ((ρ (.atan d.L))′) := hφd _
    rw [show thv = φ (ρ (.atan d.L)) from rfl, h2, h1]
    simp only [map_div₀, map_add, map_one, map_pow, ← hφd, ← hLvdef, hLv']
  set Cv : F₁ := φ (ρ d.C) with hCvdef
  have hCvn : Cv ^ d.n = (d.c : F₁) * (1 + Lv ^ 2) := by
    have h1 := hR.1 d.n d.R hCm
    obtain ⟨p1, hp1⟩ : ∃ p1, UE.polyOf (.add (.cst 1) (.mul d.L d.L)) = some p1 := by
      rw [hpR] at hpoly
      cases h : UE.polyOf (.add (.cst 1) (.mul d.L d.L)) with
      | none => rw [h] at hpoly; simp at hpoly
      | some p1 => exact ⟨p1, rfl⟩
    rw [hpR, hp1] at hpoly
    simp only [Option.map_some, Option.some.injEq] at hpoly
    have hRval : UE.val x ρ d.R = (d.c : E) * (1 + UE.val x ρ d.L ^ 2) := by
      rw [UE.polyOf_val x ρ _ _ hpR, ← P_trim' x pR, hpoly, P_trim', P_smul,
        ← UE.polyOf_val x ρ _ _ hp1]
      simp [UE.val, sq]
    have h2 : φ (ρ (.root d.n d.R) ^ d.n) = φ ((d.c : E) * (1 + UE.val x ρ d.L ^ 2)) := by
      rw [h1, hRval]
    simpa [Cv, Dat.C, map_ratCast, hLvdef] using h2
  -- Step 3: `z = 2 i θ`, `W = (1 + i L)/(1 - i L)`, `Y = (W + 1) C`
  have hfacL : (1 + i * Lv) * (1 - i * Lv) = 1 + Lv ^ 2 := by
    linear_combination -(Lv ^ 2) * hi2'
  have h1pL : 1 + i * Lv ≠ 0 := fun h0 ↦ h1L2_ne (by rw [← hfacL, h0, zero_mul])
  have h1mL : 1 - i * Lv ≠ 0 := fun h0 ↦ h1L2_ne (by rw [← hfacL, h0, mul_zero])
  set z : F₁ := 2 * i * thv with hzdef
  set W : F₁ := (1 + i * Lv) / (1 - i * Lv) with hWdef
  have hW0 : W ≠ 0 := div_ne_zero h1pL h1mL
  have hW1 : W + 1 = 2 / (1 - i * Lv) := by
    rw [hWdef]; field_simp [h1mL]; ring
  have hW1_0 : W + 1 ≠ 0 := by rw [hW1]; exact div_ne_zero two_ne_zero h1mL
  have hWm1 : W - 1 = 2 * i * Lv / (1 - i * Lv) := by
    rw [hWdef]; field_simp [h1mL]; ring
  have hLv_W : i * (-((W - 1) * (W + 1)⁻¹)) = Lv := by
    rw [hWm1, hW1]; field_simp [h1mL]; rw [hi2']; ring
  have h1L2_W : 1 + Lv ^ 2 = 4 * W / (W + 1) ^ 2 := by
    rw [← hfacL, hWdef, hW1]; field_simp [h1mL]; ring
  set Y : F₁ := (W + 1) * Cv with hYdef
  have hYn : Y ^ d.n = (4 * d.c : F₁) * W * (W + 1) ^ (d.n - 2) := by
    have hn_split : d.n = 2 + (d.n - 2) := by omega
    rw [hYdef, mul_pow, hCvn, h1L2_W]
    conv_lhs => rw [hn_split, pow_add]
    field_simp [hW1_0]
  -- Step 4: Derivatives and rescaled derivation `rescale dF₁ ψ` (`ψ = (1 + L²)/(2 i p)`)
  have hz' : z′ = 2 * i * (d.p : F₁) / (1 + Lv ^ 2) := by
    have h2' : (2 : F₁)′ = 0 := by
      simpa using (Differential.deriv_ratCast_L 2 : ((2 : ℚ) : F₁)′ = 0)
    have h2i' : (2 * i)′ = 0 := by
      rw [Derivation.leibniz, hi', h2']; simp
    rw [hzdef, Derivation.leibniz, h2i', hthv']
    simp only [smul_eq_mul, mul_zero, add_zero]; ring
  have hW' : W′ = z′ * W := by
    have hiL1 : (1 + i * Lv)′ = i * (d.p : F₁) := by
      rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hi', hLv']
      simp [smul_eq_mul]
    have hiL2 : (1 - i * Lv)′ = -(i * (d.p : F₁)) := by
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz, hi', hLv']
      simp [smul_eq_mul]
    rw [hWdef, Derivation.leibniz_div, hiL1, hiL2, hz', ← hfacL]
    simp only [smul_eq_mul]
    field_simp [h1pL, h1mL]; ring
  set ψ : F₁ := (1 + Lv ^ 2) / (2 * i * (d.p : F₁)) with hψdef
  have h2ip0 : 2 * i * (d.p : F₁) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hi0) hpF0
  have hψ0 : ψ ≠ 0 := div_ne_zero h1L2_ne h2ip0
  have hd₁ : ∀ w : F₁, (rescale dF₁ ψ).deriv w = ψ * w′ := fun _ ↦ rfl
  have hdz : (rescale dF₁ ψ).deriv z = 1 := by
    rw [hd₁, hψdef, hz']; field_simp [h1L2_ne, h2ip0]
  have hdW : (rescale dF₁ ψ).deriv W = (rescale dF₁ ψ).deriv z * W := by
    rw [hdz, one_mul, hd₁, hW', ← mul_assoc, ← hd₁, hdz, one_mul]
  -- Step 5: Realization of `eW = mkNewE d p u` in `(F₁, d₁)`
  set eW := mkNewE d p u with heWdef
  set ρ' : UE → F₁ := fun nd ↦
    if nd = wExp then W else if nd = yNode d then Y else 0 with hρ'def
  have hwneY : wExp ≠ yNode d := by simp [wExp, yNode]
  have hρW : ρ' wExp = W := by simp [hρ'def]
  have hρY : ρ' (yNode d) = Y := by simp [hρ'def, hwneY.symm]
  have hvW : UE.val z ρ' wExp = W := hρW
  have hvY : UE.val z ρ' (yNode d) = Y := hρY
  have hlU_v : i * UE.val z ρ' lU = Lv := by
    simp only [lU, UE.val, hvW, Rat.cast_neg, Rat.cast_one]
    rw [show W + -1 = W - 1 by ring]; exact hLv_W
  have hl2U_v : UE.val z ρ' l2U = Lv ^ 2 := by
    have h1 : UE.val z ρ' l2U = -(UE.val z ρ' lU * UE.val z ρ' lU) := by simp [l2U, UE.val]
    rw [h1, ← hlU_v]; linear_combination -(UE.val z ρ' lU ^ 2) * hi2'
  have hcU_v : UE.val z ρ' (cU d) = Cv := by
    simp only [cU, UE.val, hvY, hvW, Rat.cast_one, hYdef]
    field_simp [hW1_0]
  have hthU_v : i * UE.val z ρ' thU = thv := by
    simp only [thU, UE.val, hzdef]; push_cast
    calc i * (-1 / 2 * (2 * i * thv)) = -(i ^ 2) * thv := by ring
      _ = thv := by rw [hi2']; ring
  have hu_val := sgW_val φ d x ρ z i Lv ρ' hi2' hLv hlU_v hl2U_v hcU_v hthU_v e p u hs
  have hdxdz_v : i * UE.val z ρ' (dxdzU d) = ψ := by
    simp only [dxdzU, UE.val, hvW, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]
    rw [hψdef, h1L2_W]; field_simp [hW0, hW1_0, hi0, hpF0]; rw [hi2']; ring
  have heW_val : (if p then (1 : F₁) else i) * UE.val z ρ' eW = ψ * φ (UE.val x ρ e) := by
    have hcore : UE.val z ρ' eW =
        UE.val z ρ' (if p then .neg (.mul (dxdzU d) u) else .mul (dxdzU d) u) := by
      simp [heWdef, mkNewE, UE.val]
    rw [hcore, hu_val, ← hdxdz_v]
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, UE.val]
    · ring
    · linear_combination -(UE.val z ρ' (dxdzU d) * UE.val z ρ' u) * hi2'
  have hReW : @UE.Realizes F₁ _ _ (rescale dF₁ ψ) z ρ' eW := by
    have hnd := mkNewE_nodes d p u (sgW_nodes d e p u hs)
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn _ _ _ ↦ ?_⟩
    · rcases hnd _ hn with h1 | h1
      · simp [wExp] at h1
      · simp only [yNode, UE.root.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [show UE.root d.n (radU d) = yNode d from rfl, hρY]
        simp only [radU, UE.val, upowU_val, hvW, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one]
        rw [hYn]; ring
    · rcases hnd _ hn with h1 | h1
      · simp only [wExp, UE.exp.injEq] at h1
        subst h1
        rw [show UE.exp .x = wExp from rfl, hρW]
        exact ⟨hdW, hW0⟩
      · simp [yNode] at h1
    · rcases hnd _ hn with h1 | h1 <;> simp [wExp, yNode] at h1
    · rcases hnd _ hn with h1 | h1 <;> simp [wExp, yNode] at h1
    · rcases hnd _ hn with h1 | h1 <;> simp [wExp, yNode] at h1
  -- Step 6: Constants and field generation of `(F₁, rescale dF₁ ψ)`
  let sfK₁ : Subfield F₁ :=
    { carrier := {c : F₁ | (rescale dF₁ ψ).deriv c = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        change ψ * (a * b)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        have hb' : b′ = 0 := (mul_eq_zero.mp hb).resolve_left hψ0
        rw [Derivation.leibniz, ha', hb']; simp
      one_mem' := by change ψ * (1 : F₁)′ = 0; simp
      add_mem' := fun {a b} ha hb ↦ by
        change ψ * (a + b)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        have hb' : b′ = 0 := (mul_eq_zero.mp hb).resolve_left hψ0
        rw [map_add, ha', hb']; simp
      zero_mem' := by change ψ * (0 : F₁)′ = 0; simp
      neg_mem' := fun {a} ha ↦ by
        change ψ * (-a)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        rw [map_neg, ha']; simp
      inv_mem' := fun {a} ha ↦ by
        change ψ * (a⁻¹)′ = 0
        have ha' : a′ = 0 := (mul_eq_zero.mp ha).resolve_left hψ0
        rw [Derivation.leibniz_inv, ha']; simp }
  let dK₁ : Differential sfK₁ := ⟨0⟩
  have hDA₁ : @DifferentialAlgebra sfK₁ F₁ _ _ _ dK₁ (rescale dF₁ ψ) :=
    @DifferentialAlgebra.mk sfK₁ F₁ _ _ _ dK₁ (rescale dF₁ ψ) (fun c ↦ c.2)
  have hCK₁ : ∀ c : sfK₁, dK₁.deriv c = 0 := fun _ ↦ rfl
  have hCZ₁ : CharZero sfK₁ := inferInstance
  have hconst₁ : ∀ w : F₁, (rescale dF₁ ψ).deriv w = 0 → w ∈ Set.range (algebraMap sfK₁ F₁) :=
    fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩
  have hGeW : @UE.Gen F₁ _ sfK₁ _ _ z ρ' eW := by
    intro w
    set M := adjoin sfK₁ (insert z (ρ' '' {s | s ∈ eW.nodes}))
    have hcM : ∀ c : F₁, c′ = 0 → c ∈ M := fun c hc ↦
      M.algebraMap_mem ⟨c, by change ψ * c′ = 0; rw [hc, mul_zero]⟩
    have hiM : i ∈ M := hcM i hi'
    have hzM : z ∈ M := subset_adjoin _ _ (Or.inl rfl)
    have hWM : W ∈ M := by
      rw [← hρW]; exact subset_adjoin _ _ (Or.inr ⟨wExp, mem_mkNewE_wExp d p u, rfl⟩)
    have hYM : Y ∈ M := by
      rw [← hρY]; exact subset_adjoin _ _ (Or.inr ⟨yNode d, mem_mkNewE_yNode d p u, rfl⟩)
    have hW1M : W + 1 ∈ M := add_mem hWM (one_mem M)
    have hthM : thv ∈ M := by
      have : thv = z * (2 * i)⁻¹ := by rw [hzdef]; field_simp [hi0]
      rw [this]; exact mul_mem hzM (inv_mem (mul_mem (ofNat_mem M 2) hiM))
    have hCM : Cv ∈ M := by
      have : Cv = Y * (W + 1)⁻¹ := by rw [hYdef]; field_simp [hW1_0]
      rw [this]; exact mul_mem hYM (inv_mem hW1M)
    have hLvM : Lv ∈ M := by
      rw [← hLv_W]
      exact mul_mem hiM (neg_mem (mul_mem (sub_mem hWM (one_mem M)) (inv_mem hW1M)))
    have hxM : φ x ∈ M := by
      have : φ x = (d.p : F₁)⁻¹ * (Lv - (d.q : F₁)) := by
        rw [hLv]; field_simp [hpF0]; ring
      rw [this]
      exact mul_mem (inv_mem (hcM _ (Differential.deriv_ratCast_L d.p)))
        (sub_mem hLvM (hcM _ (Differential.deriv_ratCast_L d.q)))
    let M₀ : IntermediateField Kc E :=
      (M.toSubfield.comap φ).toIntermediateField fun c ↦ by
        change φ (algebraMap Kc E c) ∈ M
        exact hcM _ (by rw [hφd, deriv_algebraMap, hC c, map_zero, map_zero])
    have hEM : ∀ v : E, φ v ∈ M := by
      intro v
      have hle : adjoin Kc (insert x (ρ '' {t | t ∈ e.nodes})) ≤ M₀ := by
        rw [adjoin_le_iff]
        rintro v (rfl | ⟨nd, hnd, rfl⟩)
        · exact hxM
        · rcases hnodes nd hnd with rfl | rfl
          · exact hthM
          · exact hCM
      exact hle (hG v)
    have hleF₁ : adjoin (constants F₁) (Set.range φ) ≤
        M.toSubfield.toIntermediateField (fun c ↦ hcM c.1 c.2) := by
      rw [adjoin_le_iff]
      rintro v ⟨u0, rfl⟩
      exact hEM u0
    exact hleF₁ (hgenF₁ w)
  -- Step 7: Transfer decision from `(F₁, rescale dF₁ ψ)` back to `(F₁, dF₁)` and `E`
  have key :=
    @hD eW ans h sfK₁ F₁ _ _ _ dK₁ (rescale dF₁ ψ) hDA₁ hCZ₁ _ hCK₁ hconst₁ z ρ' hdz hReW hGeW
  rw [key, ← hasElementaryIntegral_elementary_iff hel₁ (UE.val x ρ e),
    ← hasElementaryIntegral_rescale_iff dF₁ ψ (φ (UE.val x ρ e)) hψ0]
  set κc : F₁ := if p then 1 else i with hκc
  have hκc0 : κc ≠ 0 := by rw [hκc]; cases p <;> simp [hi0]
  have hκc' : (rescale dF₁ ψ).deriv κc = 0 := by
    change ψ * κc′ = 0
    rw [hκc]; cases p <;> simp [hi']
  have hκcinv' : (rescale dF₁ ψ).deriv κc⁻¹ = 0 := by
    change ψ * (κc⁻¹)′ = 0
    have hk0 : κc′ = 0 := (mul_eq_zero.mp hκc').resolve_left hψ0
    rw [Derivation.leibniz_inv, hk0]; simp
  rw [← heW_val]
  constructor
  · intro h1
    exact @HasElementaryIntegral.const_mul F₁ _ (rescale dF₁ ψ) _ h1 κc hκc'
  · intro h1
    have h2 := @HasElementaryIntegral.const_mul F₁ _ (rescale dF₁ ψ) _ h1 κc⁻¹ hκcinv'
    rwa [← mul_assoc, inv_mul_cancel₀ hκc0, one_mul] at h2

/-- **`tnRadD` is a `UOK` decider** for every `UOK` decider `D`. -/
theorem tnRadD_ok {D : UE → Option Bool} (hD : UOK D) : UOK (tnRadD D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tnRadD at h
  obtain ⟨d, _, hd⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hd with hok
  rcases hs : sgW d e with _ | ⟨p, u⟩
  · rw [hs] at hd; cases hd
  rw [hs] at hd
  exact tnRadCore_spec hD d e p u ans hok hs hd Kc E hC hconst x ρ hx hR hG

/-- Combined radical-over-exponential `UE` decider after `L = tan u`: `uDecideKRBr`,
`uDecideRPF`, `uDecideSQ`, `uDecideBr`, and `uDecideS`. -/
def tnRadUD (search : UE → (α : Type) → (UCert → Option α) → Option α) : UE → Option Bool :=
  fun e ↦
    ((((uDecideKRBr e).orElse fun _ ↦ uDecideRPF e).orElse fun _ ↦ uDecideSQ e).orElse fun _ ↦
      uDecideBr .x e).orElse fun _ ↦ uDecideS (search e) e

theorem tnRadUD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α) :
    UOK (tnRadUD search) := by
  have hrpf : UOK uDecideRPF :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideRPF_spec e ans h hC hc x ρ hx hR hG
  have hsq : UOK uDecideSQ :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideSQ_spec e ans h hC hc x ρ hx hR hG
  have hbr : UOK (uDecideBr .x) :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideBr_spec .x e ans h hC hc x ρ hx hR hG
  have hs : UOK (fun e ↦ uDecideS (search e) e) :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideS_spec (search e) e ans h hC hc x ρ hx hR hG
  exact UOK.orElse (UOK.orElse (UOK.orElse (UOK.orElse uDecideKRBr_ok hrpf) hsq) hbr) hs

/-- **The `L = tan u` (`u = atan L`) radical decider** (`r507` and generalizations). -/
def tnRadDecide (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  tnRadD (tnRadUD search) e

/-- **`tnRadDecide` is unconditionally correct** (`UOK` and `uDecideS_spec` shape). -/
theorem tnRadDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α) :
    UOK (tnRadDecide search) :=
  tnRadD_ok (tnRadUD_ok search)

theorem tnRadDecide_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (e : UE) (ans : Bool) (h : tnRadDecide search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  tnRadDecide_ok search e ans h Kc E hC hconst x ρ hx hR hG

end TNR

end Uni
