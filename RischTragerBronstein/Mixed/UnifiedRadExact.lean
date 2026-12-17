import RischTragerBronstein.Mixed.UnifiedExact
import RischTragerBronstein.Mixed.UnifiedRepl
import RischTragerBronstein.Mixed.CompleteDep
import RischTragerBronstein.Mixed.UnifiedMobRad

/-!
# Exact derivatives with a radical of a polynomial

`exDecide` (`UnifiedExact.lean`) recognises `(q F)′ + R` by formal identities in the atoms `x`
and the nodes; a radical `y = root(p, n)` of a polynomial that is not a monomial is a free atom
there: `y` cannot be inverted and `yⁿ` is not reduced, so `x² eˣᐟ²/∛(x³+1)² + ∛(x³+1) eˣᐟ²/2`,
the derivative of `eˣᐟ² ∛(x³+1)`, is not recognised. Here:

* `y` is known nonzero (`yⁿ = p(x)`, `p` a nonzero polynomial in `x`): `1/y²` is a Laurent
  monomial;
* the identity test reduces `yᵏ` to `yᵏ ᵐᵒᵈ ⁿ pᵏ ᐟ ⁿ` (`radRed`, `pev_radRed`) before the zero test
  (`propR`, `propR_val`).

`rexCheck e F R n a`: `e − R ≡ q F′` modulo `yⁿ = p`, `R` a sum of terms of `ldDecide`; then
`e` is elementary (`rexCheck_hei`). `rexDecide` proposes `F`, `R` as `exDecide` does (the terms of
`e`, the nodes `log`, `atan`), with the powers `yʲ`, `x yʲ`, `yʲ θ` (`θ` an exponential, a
logarithm or an arctangent) as further candidates, the coefficients by Gaussian elimination
modulo `yⁿ = p`: untrusted, every proposal is checked. It answers *elementary* only
(`rexDecide_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace RX

open LD EX

/-- `Pʲ`. -/
def ppow (P : Pol) : ℕ → Pol
  | 0 => EX.pone
  | j + 1 => clean rl0 (pmul (ppow P j) P)

/-- A term with `yᵏ` (`y` the atom `iy`, `yⁿ M = p`) as `yᵏ ᵐᵒᵈ ⁿ · pᵏ ᐟ ⁿ · M^(K − k/n)`: the
term times `Mᴷ`. -/
def redT (iy n K : ℕ) (pP : Pol) (M : List ℕ) (t : List ℕ × ℚ) : Pol :=
  pmul [(t.1.set iy (t.1.getD iy 0 % n), t.2)]
    (pmul (ppow pP (t.1.getD iy 0 / n)) [(mpow M (K - t.1.getD iy 0 / n), 1)])

/-- The largest `k/n`. -/
def radK (iy n : ℕ) (P : Pol) : ℕ := (P.map fun t ↦ t.1.getD iy 0 / n).foldr max 0

/-- The reduction modulo `yⁿ M = p` (the polynomial times `M^K`). -/
def radRed (iy n : ℕ) (pP : Pol) (M : List ℕ) (P : Pol) : Pol :=
  P.flatMap (redT iy n (radK iy n P) pP M)

/-- Cleaned, reduced, cleaned. -/
def radC (rl : Rel) (iy n : ℕ) (pP : Pol) (M : List ℕ) (P : Pol) : Pol :=
  clean rl (radRed iy n pP M (clean rl P))

/-- `r = q s` modulo `yⁿ M = p`, for some `q ∈ ℚ` (cross multiplication). -/
def propR (rl : Rel) (iy n : ℕ) (pP : Pol) (M : List ℕ) (r s : NF) : Bool :=
  radC rl iy n pP M (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++
    pneg (pscale (ratio rl (radC rl iy n pP M (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
      (radC rl iy n pP M (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
      (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))) = []

/-- The formal derivative of a polynomial in `x` (atom `0`). -/
def dX (P : Pol) : Pol := P.map fun t ↦ ([t.1.headD 0 - 1], t.2 * (t.1.headD 0 : ℚ))

/-- `P = A T + B`, `T` the atom `iT ≠ 0`, `A`, `B` polynomials in `x`. -/
def splitT (iT : ℕ) : Pol → Option (Pol × Pol)
  | [] => some ([], [])
  | t :: P => (splitT iT P).bind fun AB ↦
      if t.1 = [] then some (AB.1, ([], t.2) :: AB.2)
      else if t.1 = [t.1.headD 0] then some (AB.1, ([t.1.headD 0], t.2) :: AB.2)
      else if t.1 = t.1.headD 0 :: (List.replicate (iT - 1) 0 ++ [1]) then
        some (([t.1.headD 0], t.2) :: AB.1, AB.2)
      else none

/-- `B (A′ + A a′) − A B′`: zero when `A T + B = 0` and `T′ = a′ T`. -/
def linW (A B Pa : Pol) : Pol := pmul B (dX A ++ pmul A (dX Pa)) ++ pneg (pmul A (dX B))

section Sem

variable {E : Type*} [Field E] [CharZero E]

lemma pev_ppow (g : ℕ → E) (P : Pol) : ∀ j, pev g (ppow P j) = pev g P ^ j
  | 0 => by simp [ppow, pev_pone]
  | j + 1 => by
    rw [ppow, pev_clean g rl0 (fun _ _ _ _ h ↦ by simp [rl0] at h), pev_pmul, pev_ppow g P j,
      pow_succ]

lemma mev_set (n : ℕ) : ∀ (m : List ℕ) (iy : ℕ) (g : ℕ → E),
    mev g m = mev g (m.set iy (m.getD iy 0 % n)) * g iy ^ (n * (m.getD iy 0 / n))
  | [], iy, g => by simp [mev]
  | a :: m, 0, g => by
    simp only [List.set_cons_zero, List.getD_cons_zero, mev]
    conv_lhs => rw [← Nat.mod_add_div a n]
    rw [pow_add]
    ring
  | a :: m, iy + 1, g => by
    simp only [List.set_cons_succ, List.getD_cons_succ, mev]
    rw [mev_set n m iy (fun i ↦ g (i + 1))]
    ring

lemma pev_redT (g : ℕ → E) (iy n K : ℕ) (pP : Pol) (M : List ℕ)
    (hy : g iy ^ n * mev g M = pev g pP) (t : List ℕ × ℚ) (hK : t.1.getD iy 0 / n ≤ K) :
    pev g (redT iy n K pP M t) = pev g [t] * mev g M ^ K := by
  obtain ⟨d, hd⟩ : ∃ d, K = t.1.getD iy 0 / n + d := ⟨K - t.1.getD iy 0 / n, by omega⟩
  rw [redT, hd, Nat.add_sub_cancel_left, pev_pmul, pev_pmul, pev_single, pev_single, pev_ppow,
    pev_single, mev_mpow, ← hy, mul_pow, ← pow_mul, mev_set n t.1 iy g, pow_add]
  push_cast
  ring

lemma radK_le (iy n : ℕ) : ∀ (P : Pol), ∀ t ∈ P, t.1.getD iy 0 / n ≤ radK iy n P
  | [], t, ht => by cases ht
  | s :: P, t, ht => by
    simp only [radK, List.map_cons, List.foldr_cons] at ⊢
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (radK_le iy n P t ht) (le_max_right _ _)

lemma pev_flat (g : ℕ → E) (iy n K : ℕ) (pP : Pol) (M : List ℕ)
    (hy : g iy ^ n * mev g M = pev g pP) :
    ∀ P : Pol, (∀ t ∈ P, t.1.getD iy 0 / n ≤ K) →
      pev g (P.flatMap (redT iy n K pP M)) = pev g P * mev g M ^ K
  | [], _ => by simp [pev]
  | t :: P, hK => by
    have ih := pev_flat g iy n K pP M hy P fun s hs ↦ hK s (List.mem_cons_of_mem _ hs)
    rw [List.flatMap_cons, pev_append, ih, pev_redT g iy n K pP M hy t (hK t List.mem_cons_self)]
    simp only [pev_cons, pev_nil, add_zero]
    ring

lemma pev_radC (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl) (iy n : ℕ) (pP : Pol) (M : List ℕ)
    (hy : g iy ^ n * mev g M = pev g pP) (P : Pol) :
    ∃ K, pev g (radC rl iy n pP M P) = pev g P * mev g M ^ K := by
  refine ⟨radK iy n (clean rl P), ?_⟩
  rw [radC, pev_clean g rl hrl, radRed, pev_flat g iy n _ pP M hy _ (radK_le iy n _),
    pev_clean g rl hrl]

lemma propR_val (g : ℕ → E) (rl : Rel) (hrl : RelOK g rl) (iy n : ℕ) (pP : Pol) (M : List ℕ)
    (hy : g iy ^ n * mev g M = pev g pP) (hM : mev g M ≠ 0) (r s : NF)
    (h : propR rl iy n pP M r s = true)
    (hr : mev g r.2.1 ≠ 0) (hrq : pev g r.2.2 ≠ 0)
    (hs : mev g s.2.1 ≠ 0) (hsq : pev g s.2.2 ≠ 0) : ∃ q : ℚ,
      pev g r.1 * (mev g r.2.1 * pev g r.2.2)⁻¹ =
        q * (pev g s.1 * (mev g s.2.1 * pev g s.2.2)⁻¹) := by
  unfold propR at h
  simp only [decide_eq_true_eq] at h
  set q := ratio rl (radC rl iy n pP M (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
    (radC rl iy n pP M (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
  refine ⟨q, ?_⟩
  obtain ⟨K, hK⟩ := pev_radC g rl hrl iy n pP M hy
    (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++ pneg (pscale q (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
  rw [h, pev_nil] at hK
  have h0 := (mul_eq_zero.mp hK.symm).resolve_right (pow_ne_zero _ hM)
  rw [pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_pmul, pev_pmul,
    pev_single, pev_single] at h0
  simp only [Rat.cast_one, one_mul] at h0
  field_simp
  linear_combination h0

/-! The test of a nonzero polynomial linear in an exponential. -/

lemma mev_T (g : ℕ → E) (h : ℕ) : ∀ j : ℕ,
    mev g (h :: (List.replicate j 0 ++ [1])) = g 0 ^ h * g (j + 1)
  | 0 => by simp [mev]
  | j + 1 => by
    have := mev_T (fun i ↦ g (i + 1)) 0 j
    simp only [List.replicate_succ, List.cons_append, mev, pow_zero, one_mul] at this ⊢
    rw [this]

lemma splitT_val (g : ℕ → E) (iT : ℕ) (hT : iT ≠ 0) : ∀ (P A B : Pol), splitT iT P = some (A, B) →
    pev g P = pev g A * g iT + pev g B ∧ pureX A = true ∧ pureX B = true
  | [], A, B, h => by
    simp only [splitT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [pev, pureX]
  | t :: P, A, B, h => by
    simp only [splitT] at h
    obtain ⟨⟨A₀, B₀⟩, hAB, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih, hA, hB⟩ := splitT_val g iT hT P A₀ B₀ hAB
    split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · refine ⟨?_, hA, by simp [pureX] at hB ⊢; exact hB⟩
      rw [pev_cons, ih, pev_cons, h1]
      ring
    · refine ⟨?_, hA, by simp [pureX] at hB ⊢; exact hB⟩
      rw [pev_cons, ih, pev_cons, ← h2]
      ring
    · refine ⟨?_, by simp [pureX] at hA ⊢; exact hA, hB⟩
      rw [pev_cons, ih, pev_cons, h3, mev_T g _ (iT - 1), Nat.sub_add_cancel (by omega)]
      simp only [mev, mul_one, List.headD_cons]
      ring

lemma toPolyP_dX : ∀ (P : Pol), toPolyP (dX P) = derivative (toPolyP P)
  | [] => by simp [dX, toPolyP]
  | t :: P => by
    have ih := toPolyP_dX P
    simp only [dX, toPolyP, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, derivative_add, derivative_C_mul_X_pow]
    simp

lemma pureX_dX (P : Pol) : pureX (dX P) = true := by
  simp [dX, pureX]

end Sem

section SemD

variable {E : Type*} [Field E] [CharZero E] [Differential E]

private lemma deriv_aeval_q (x : E) (hx : x′ = 1) (P : ℚ[X]) :
    (aeval x P)′ = aeval x (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, derivative_add, map_add, hP, hQ]
  | monomial n a =>
    simp only [aeval_monomial, derivative_monomial, eq_ratCast, Derivation.leibniz, smul_eq_mul,
      Differential.deriv_ratCast_L, mul_zero, add_zero]
    rcases n with _ | n
    · simp
    · rw [Derivation.leibniz_pow, hx]
      simp only [nsmul_eq_mul, smul_eq_mul, mul_one, Nat.add_sub_cancel]
      push_cast
      ring

lemma pev_dX (x : E) (hx : x′ = 1) (g : ℕ → E) (hg : g 0 = x) (P : Pol) (hP : pureX P = true) :
    (pev g P)′ = pev g (dX P) := by
  rw [pev_pure g P hP, pev_pure g _ (pureX_dX P), toPolyP_dX, hg]
  exact deriv_aeval_q x hx _

end SemD


end RX

/-! ### Inverses of products split -/

/-- `u⁻¹`, a product split into its factors. -/
def invS : UE → UE
  | .mul u v => .mul (invS u) (invS v)
  | .inv u => u
  | u => .inv u

/-- The inverses of products split (outside the nodes): `1/(4 y³ q)` as `1/4 · 1/y³ · 1/q`, so
that a denominator mixing the radical and a polynomial in `x` can be inverted. -/
def sInv : UE → UE
  | .add a b => .add (sInv a) (sInv b)
  | .mul a b => .mul (sInv a) (sInv b)
  | .neg a => .neg (sInv a)
  | .inv a => invS (sInv a)
  | u => u

lemma nodes_invS : ∀ u : UE, (invS u).nodes = u.nodes
  | .mul u v => by simp [invS, UE.nodes, nodes_invS u, nodes_invS v]
  | .inv u => rfl
  | .x | .cst _ | .add _ _ | .neg _ | .root _ _ | .exp _ | .log _ | .atan _ => rfl

lemma nodes_sInv : ∀ u : UE, (sInv u).nodes = u.nodes
  | .add a b => by simp [sInv, UE.nodes, nodes_sInv a, nodes_sInv b]
  | .mul a b => by simp [sInv, UE.nodes, nodes_sInv a, nodes_sInv b]
  | .neg a => by simp [sInv, UE.nodes, nodes_sInv a]
  | .inv a => by simp [sInv, UE.nodes, nodes_invS, nodes_sInv a]
  | .x | .cst _ | .root _ _ | .exp _ | .log _ | .atan _ => rfl

section ValS

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma val_invS : ∀ u : UE, UE.val x ρ (invS u) = (UE.val x ρ u)⁻¹
  | .mul u v => by simp only [invS, UE.val, val_invS u, val_invS v, mul_inv]
  | .inv u => by simp only [invS, UE.val, inv_inv]
  | .x | .cst _ | .add _ _ | .neg _ | .root _ _ | .exp _ | .log _ | .atan _ => rfl

lemma val_sInv : ∀ u : UE, UE.val x ρ (sInv u) = UE.val x ρ u
  | .add a b => by simp only [sInv, UE.val, val_sInv a, val_sInv b]
  | .mul a b => by simp only [sInv, UE.val, val_sInv a, val_sInv b]
  | .neg a => by simp only [sInv, UE.val, val_sInv a]
  | .inv a => by simp only [sInv, UE.val, val_invS, val_sInv a]
  | .x | .cst _ | .root _ _ | .exp _ | .log _ | .atan _ => rfl

end ValS

/-! ### A radicand known nonzero -/

/-- The normal form over the atoms of `e`, without the radical inverted. -/
abbrev nf0 (e : UE) : UE → Option EX.NF :=
  EX.nf3 (.x :: e.nodes) (LD.nzA (.x :: e.nodes)) (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes)))
    (exNZ e)

/-- **`P` is nonzero**: `P = A T + B` with `T = exp a` a node, `a`, `A`, `B` polynomials in `x`,
`A ≠ 0` and `B (A′ + A a′) − A B′ ≠ 0` (from `A T + B = 0`, `T′ = a′ T` that polynomial would
vanish). -/
def nzLin (e : UE) (P : LD.Pol) : Bool :=
  (List.range (e.nodes.length + 1)).any fun iT ↦
    match (UE.x :: e.nodes).getD iT (.cst 0) with
    | .exp a =>
      match nf0 e a, RX.splitT iT P with
      | some (Pa, Ma, Qa), some (Ap, Bp) =>
        decide (iT ≠ 0) && decide (Ma = []) && decide (Qa = EX.pone) && EX.pureX Pa &&
          EX.pxNZ Ap && EX.pxNZ (RX.linW Ap Bp Pa)
      | _, _ => false
    | _ => false

lemma nzLin_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (P : LD.Pol) (h : nzLin e P = true) :
    LD.pev (LD.gA x ρ (.x :: e.nodes)) P ≠ 0 := by
  unfold nzLin at h
  obtain ⟨iT, -, h⟩ := List.any_eq_true.mp h
  set g := LD.gA x ρ (.x :: e.nodes)
  have hg0 : g 0 = x := by simp [g, LD.gA, UE.val]
  split at h
  · next a hget =>
    split at h
    · next Pa Ma Qa Ap Bp hPa hsp =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hT, rfl⟩, rfl⟩, hpa⟩, hA⟩, hW⟩ := h
      have hmem : UE.exp a ∈ e.nodes := by
        rcases ex_memA e iT with h0 | h0
        · rw [hget] at h0; cases h0
        · rw [hget] at h0
          rcases List.mem_cons.mp h0 with h1 | h1
          · cases h1
          · exact h1
      have hgT : g iT = ρ (.exp a) := by simp only [g, LD.gA, hget, UE.val]
      obtain ⟨-, -, hva⟩ := EX.nf3_val x ρ _ _ _ _ (ex_hf x ρ hR hx) (ex_hrl x ρ hR hx)
        (exNZ_ne x ρ hR hx) a _ hPa
      simp only [LD.mev, EX.pev_pone, mul_one, inv_one] at hva
      obtain ⟨hTd, -⟩ := hR.2.1 a hmem
      have ha' : (UE.val x ρ a)′ = LD.pev g (RX.dX Pa) := by
        rw [hva]; exact RX.pev_dX x hx g hg0 Pa hpa
      obtain ⟨hsplit, hpA, hpB⟩ := RX.splitT_val g iT hT P Ap Bp hsp
      have hα : LD.pev g Ap ≠ 0 := EX.pxNZ_ne x hx g hg0 Ap hA
      have hWv : LD.pev g (RX.linW Ap Bp Pa) ≠ 0 := EX.pxNZ_ne x hx g hg0 _ hW
      intro h0
      rw [hsplit] at h0
      have hd := congrArg (fun z : E ↦ z′) h0
      simp only [map_add, Derivation.leibniz, smul_eq_mul, map_zero] at hd
      rw [RX.pev_dX x hx g hg0 Ap hpA, RX.pev_dX x hx g hg0 Bp hpB, hgT, hTd, ha'] at hd
      rw [hgT] at h0
      apply hWv
      simp only [RX.linW, LD.pev_append, LD.pev_pmul, LD.pev_pneg]
      linear_combination (LD.pev g (RX.dX Ap) + LD.pev g Ap * LD.pev g (RX.dX Pa)) * h0 -
        LD.pev g Ap * hd
    · simp at h
  · simp at h

/-! ### The check -/

/-- **The check**: `y = root(a, n)` a node of `e`, `a = p/M` (`p` a polynomial known nonzero:
in `x` alone, or linear in an exponential, `nzLin`; `M` a monomial in nonzero atoms), `F`, `R`
with nodes among those of `e`, `R` a sum of terms of `ldDecide`, and `e − R ≡ q F′` modulo
`yⁿ M = p`, `y` inverted as a nonzero atom, the inverses of products split (`sInv`). -/
def rexCheck (e F R : UE) (n : ℕ) (a : UE) : Bool :=
  match LD.aIdx (.root n a) (.x :: e.nodes), nf0 e a with
  | some iy, some (pP, M, Q) =>
    decide (0 < n) && decide (UE.root n a ∈ e.nodes) && decide (Q = EX.pone) &&
      (exNZ e pP || nzLin e pP) && F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
      R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && LD.ldSum (.x :: e.nodes) R &&
      match dUE F with
      | none => false
      | some d =>
        match EX.nf3 (.x :: e.nodes) (fun i ↦ LD.nzA (.x :: e.nodes) i || decide (i = iy))
            (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (fun P ↦ exNZ e P || nzLin e P)
            (sInv (.add e (.neg R))),
          EX.nf3 (.x :: e.nodes) (fun i ↦ LD.nzA (.x :: e.nodes) i || decide (i = iy))
            (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (fun P ↦ exNZ e P || nzLin e P)
            (sInv d) with
        | some r, some s =>
          RX.propR (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) iy n pP M r s
        | _, _ => false
  | _, _ => false

theorem rexCheck_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F R : UE) (n : ℕ) (a : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rexCheck e F R n a = true) :
    HasElementaryIntegral (UE.val x ρ e) := by
  unfold rexCheck at h
  split at h
  · next iy pP M Q hiy hpa =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hn, hmem⟩, rfl⟩, hpnz⟩, hF⟩, hRn⟩, hl⟩, hm⟩ := h
    have hf := ex_hf x ρ hR hx
    have hrl := ex_hrl x ρ hR hx
    have hX := exNZ_ne x ρ hR hx
    set g := LD.gA x ρ (.x :: e.nodes)
    -- the radical
    have hgy : g iy = ρ (.root n a) := by
      simp only [g, LD.gA, LD.aIdx_getD _ _ iy hiy, UE.val]
    obtain ⟨hMnz, -, hva⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX a _ hpa
    simp only [EX.pev_pone, mul_one] at hva
    have hM : LD.mev g M ≠ 0 := LD.mev_ne_zero _ _ _ hf hMnz
    have hp0 : LD.pev g pP ≠ 0 := by
      rcases hpnz with h1 | h1
      · exact hX pP h1
      · exact nzLin_ne x ρ e hR hx pP h1
    have hy : g iy ^ n * LD.mev g M = LD.pev g pP := by
      rw [hgy, hR.1 n a hmem, hva]
      exact inv_mul_cancel_right₀ hM _
    have hy0 : g iy ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne', zero_mul] at hy
      exact hp0 hy.symm
    have hf' : ∀ i, (LD.nzA (.x :: e.nodes) i || decide (i = iy)) = true → g i ≠ 0 := by
      intro i hi
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | rfl
      · exact hf i hi
      · exact hy0
    have hX' : ∀ P, (exNZ e P || nzLin e P) = true → LD.pev g P ≠ 0 := by
      intro P hP
      simp only [Bool.or_eq_true] at hP
      rcases hP with h1 | h1
      · exact hX P h1
      · exact nzLin_ne x ρ e hR hx P h1
    split at hm
    · simp at hm
    · next d hd =>
      split at hm
      · next r s hr hs =>
        obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x ρ _ _ _ _ hf' hrl hX' _ r hr
        obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x ρ _ _ _ _ hf' hrl hX' _ s hs
        rw [val_sInv] at v₁ v₂
        obtain ⟨q, hq⟩ := RX.propR_val g _ hrl iy n pP M hy hM r s hm
          (LD.mev_ne_zero _ _ _ hf' n₁) q₁ (LD.mev_ne_zero _ _ _ hf' n₂) q₂
        have hdv := dUE_val x ρ hR hx F d hF hd
        have hRe := ldSum_hei x ρ hR hx R hRn hl
        have h1 : UE.val x ρ e + -UE.val x ρ R = q * UE.val x ρ d := by
          have := v₁
          simp only [UE.val] at this
          rw [this, hq, ← v₂]
        have heq : UE.val x ρ e = ((q : E) * UE.val x ρ F)′ + UE.val x ρ R := by
          rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul,
            ← hdv]
          linear_combination h1
        rw [heq]
        exact (hasElementaryIntegral_of_deriv _).add hRe
      · simp at hm
  · simp at h

namespace RXS

open EXS

/-- The pointwise maximum of two monomials. -/
def mmax : List ℕ → List ℕ → List ℕ
  | [], n => n
  | a :: m, [] => a :: m
  | a :: m, b :: n => max a b :: mmax m n

/-- The rows of the linear system, modulo `yⁿ = p`. -/
def sysRowsR (rl : LD.Rel) (iy n : ℕ) (pP : LD.Pol) (M : List ℕ) (cols : List EX.NF) (tgt : EX.NF) :
    List (List ℚ) :=
  let all := tgt :: cols
  let mAll := all.foldl (fun m r ↦ mmax m r.2.1) []
  let qs := (all.map (·.2.2)).dedup.filter (· ≠ EX.pone)
  let vec : EX.NF → LD.Pol := fun r ↦
    RX.radC rl iy n pP M (LD.pmul r.1 (qs.foldl (fun acc Q ↦
      if Q = r.2.2 then acc else LD.clean rl (LD.pmul acc Q))
      [(trim0 (mdiv mAll r.2.1), 1)]))
  let vs := all.map vec
  let keys := (vs.flatMap fun v ↦ v.map (·.1)).dedup
  keys.map fun k ↦ (vs.tail.map (coef k)) ++ [coef k (vs.headD [])]

/-- (a151) **`sysRowsR` with the size gate** `B`: each product of the fold and the last one
bounded (`none`: no proposal). -/
def sysRowsRB (B : ℕ) (rl : LD.Rel) (iy n : ℕ) (pP : LD.Pol) (M : List ℕ) (cols : List EX.NF)
    (tgt : EX.NF) : Option (List (List ℚ)) := do
  let all := tgt :: cols
  let mAll := all.foldl (fun m r ↦ mmax m r.2.1) []
  let qs := (all.map (·.2.2)).dedup.filter (· ≠ EX.pone)
  let vec : EX.NF → Option LD.Pol := fun r ↦ do
    let acc ← qs.foldlM (fun acc Q ↦
      if Q = r.2.2 then some acc
      else if B < acc.length * Q.length then none
      else some (LD.clean rl (LD.pmul acc Q))) [(trim0 (mdiv mAll r.2.1), 1)]
    if B < r.1.length * acc.length * (n + 1) then none else
    some (RX.radC rl iy n pP M (LD.pmul r.1 acc))
  let vs ← all.mapM vec
  let keys := (vs.flatMap fun v ↦ v.map (·.1)).dedup
  pure (keys.map fun k ↦ (vs.tail.map (coef k)) ++ [coef k (vs.headD [])])

/-- **The proposals** `(F, R)` for the radical `root(a, n)`. -/
def cands (e : UE) (n : ℕ) (a : UE) : List (UE × UE) :=
  let A := UE.x :: e.nodes
  let f := LD.nzA A
  let rl := LD.relA A f
  match LD.aIdx (.root n a) A, nf0 e a with
  | some iy, some (pP, M, _) =>
    let f' : ℕ → Bool := fun i ↦ f i || decide (i = iy)
    let nfr : UE → Option EX.NF := fun u ↦
      EX.nf3B EX.nfBound A f' rl (fun P ↦ exNZ e P || nzLin e P) (sInv u)
    let ts := (terms e).dedup
    let recs := ts.filter (LD.ldTerm A)
    let unrec := ts.filter fun t ↦ !LD.ldTerm A t
    if unrec.isEmpty then [] else
    let ths := e.nodes.filter fun u ↦
      match u with
      | .exp _ | .log _ | .atan _ => true
      | _ => false
    let ys := (List.range n).tail.map fun j ↦ pw (.root n a) j
    -- the radicals of constants, as factors
    let crs := e.nodes.eraseDups.filter fun u ↦
      match u with
      | .root _ c => c.nodes.isEmpty && (UE.polyOf c).any fun q ↦ decide ((CPoly.trim q).length ≤ 1)
      | _ => false
    let st : List UE := (ys.flatMap fun yj ↦ yj :: UE.mul .x yj :: ths.map fun u ↦ UE.mul yj u) ++
      ((laNodes e).flatMap fun u ↦ [u, UE.mul .x u])
    let cs : List UE := ((st ++ crs.flatMap fun c ↦ st.map fun t ↦ UE.mul c t) ++
      ((laNodes e).map fun u ↦ UE.mul u u) ++
      (unrec.flatMap fun t ↦ [core t, UE.mul .x (core t)])).dedup.take 40
    let cc : List (UE × EX.NF) := cs.filterMap fun F ↦
      (dUE F).bind fun d ↦ (nfr d).map fun r ↦ (F, r)
    let rc : List (UE × EX.NF) := recs.filterMap fun t ↦ (nfr t).map fun r ↦ (t, r)
    if 48 < cc.length + rc.length then [] else
    match nfr e with
    | none => []
    | some tgt =>
      match sysRowsRB EX.rowBound rl iy n pP M ((cc ++ rc).map (·.2)) tgt with
      | none => []
      | some rows =>
      match solveLin (cc.length + rc.length) rows with
      | none => []
      | some sol =>
        [(sumC (cc.map (·.1)) (sol.take cc.length), sumC (rc.map (·.1)) (sol.drop cc.length))]
  | _, _ => []

end RXS

/-- **Exact derivatives with a radical of a polynomial, plus terms of `ldDecide`: elementary.**
The radicals of `e` in turn. -/
def rexDecide (e : UE) : Option Bool :=
  if e.nodes.eraseDups.any (fun nd ↦
      match nd with
      | .root n a => (RXS.cands e n a).any fun p ↦ rexCheck e p.1 p.2 n a
      | _ => false) then some true else none

theorem rexDecide_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : rexDecide e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rexDecide at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  obtain ⟨nd, -, hnd⟩ := List.any_eq_true.mp ht
  cases nd with
  | root n a =>
    obtain ⟨p, _, hp⟩ := List.any_eq_true.mp hnd
    exact ⟨fun _ ↦ rexCheck_hei x ρ e p.1 p.2 n a hR hx hp, fun _ ↦ rfl⟩
  | _ => simp at hnd

/-- **`rexDecide` after the normalization of dependent nodes** (`exp(−x)` as `1/exp(x)`, the
roots of one radicand as powers of one root; `normDep`). -/
def rexDecideD (e : UE) : Option Bool :=
  if depOK e then rexDecide (normDep e) else none

/-- **Every answer of `rexDecideD` is the decision in the function semantics** (`RealizesF`:
`exp(m a) = exp(a)ᵐ` for the exponential nodes, the roots of one radicand powers of one
branch). -/
theorem rexDecideD_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    [CharZero E] (e : UE) (ans : Bool) (h : rexDecideD e = some ans) (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rexDecideD at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', -, hv'⟩ := normDep_spec e hd x ρ hRF hG
  rw [← hv']
  exact rexDecide_spec _ ans h x ρ' hx hR'

/-- **When to try `rexDecide` first** (the tool's order, no part of the theorem): an exponential,
a logarithm or an arctangent and one radical of a non-constant function, not of a Möbius
transformation of `x` (`mobEarly`). -/
def rexEarly (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  !mobEarly e && ns.any (fun n ↦ match n with
    | .exp _ | .log _ | .atan _ => true
    | _ => false) && (ns.filter rootNC).length == 1

end Uni
