import RischTragerBronstein.Mixed.UnifiedAsinEx

/-!
# Radicals of transcendental functions: exact derivatives with logarithms of `g + √a`

Integrands with a radical whose radicand has an exponential, a logarithm or an arctangent
(`√(eˣ + 1)`, `√(1 − log²(x² + 2))`, `√(x + (x − eˣ + 1)²)`) are outside the classes of the
total deciders. Many are derivatives of elementary functions that `axDecide`
(`UnifiedAsinEx.lean`) recognises (an exact derivative `q F′` plus logarithmic and arctangent
terms), except for the integrals of the shape `∫ g′/√(α g² + h)`: `log(g + √(g² + h))` and
`atan(g/√(κ − g²))` are functions of a new argument.

* **Logarithmic terms** (`lgUE`): `c · D′ · D⁻¹` for any expression `D` over the nodes of `e`;
  each has an elementary integral (`hei_logDeriv`: `c log D`, or `0` when `D = 0`).
* **The check** `rtCheck e F R T Ls`: with `L` the sum of the logarithmic terms of `Ls`, the
  nodes of `L` among those of `e`, and `axCheckF` on `e − L` (`e − L − R − T ≡ q F′` in the
  normal forms reduced by the relations of the radicals, `R` terms of `ldDecide`, `T` arctangent
  terms `B′/(B² + c)`); then `e` has an elementary integral (`rtCheck_hei`).
* **The proposals** (`RTS.cands`, untrusted): those of `AXS.cands` with, for every square root
  `r = √a` whose radicand has a summand `α g²` (`a = α g² + h`), the logarithm `log(s g + r)`
  when `α = s²`, and the arctangent term with `B = g/r`, `c = −1/α` when `h = κ` is a nonzero
  constant (`B′/(B² + c) = −α g′/(κ r)·…`, the derivative of `atan`/`atanh` of `g/r`); the
  coefficients by the same linear algebra modulo a prime.
* `rtDecide` (`rtDecide_spec`): *elementary* when a proposal passes the check. `rtDecideD`,
  `axSD` (`rtDecideD_spec`, `axSD_spec`): `rtDecide` (proposals with `F` of at most `200`
  constructors, `rtDecideS`), `axS` after the normalization of dependent
  nodes (`normDep`: `exp(−x)` as `1/exp(x)`, `exp(x/2)` and `exp(x)` as powers of one node), in
  the function semantics (`RealizesF`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace RTX

open LD AX

/-! ### Logarithmic terms -/

/-- The sum of the logarithmic terms `c · D′ · D⁻¹` of `Ls` (`D′` the symbolic derivative). -/
def lgUE : List (ℚ × UE) → Option UE
  | [] => some (.cst 0)
  | (c, D) :: Ls => do
    let d ← dUE D
    let r ← lgUE Ls
    pure (.add (.mul (.cst c) (.mul d (.inv D))) r)

section Sem

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

/-- **The logarithmic terms have an elementary integral.** -/
lemma lgUE_hei (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ (Ls : List (ℚ × UE)) (L : UE), (∀ p ∈ Ls, ∀ n ∈ p.2.nodes, n ∈ e.nodes) →
      lgUE Ls = some L → HasElementaryIntegral (UE.val x ρ L)
  | [], L, _, h => by
    obtain rfl := Option.some.inj h
    have : UE.val x ρ (.cst 0) = (0 : E)′ := by simp [UE.val]
    rw [this]
    exact hasElementaryIntegral_of_deriv _
  | (c, D) :: Ls, L, hn, h => by
    simp only [lgUE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, r, hr, rfl⟩ := h
    have hD : ∀ n ∈ D.nodes, n ∈ e.nodes := hn (c, D) List.mem_cons_self
    have hdv := dUE_val x ρ hR hx D d hD hd
    have h1 := lgUE_hei e hR hx Ls r (fun p hp ↦ hn p (List.mem_cons_of_mem _ hp)) hr
    have h2 : HasElementaryIntegral (UE.val x ρ (.mul (.cst c) (.mul d (.inv D)))) := by
      simp only [UE.val]
      rw [hdv]
      exact hei_logDeriv c (UE.val x ρ D)
    simp only [UE.val] at h1 h2 ⊢
    exact h2.add h1

/-- Realization depends on the nodes only. -/
lemma realizes_of_sub {e₁ e₂ : UE} (h : ∀ n ∈ e₁.nodes, n ∈ e₂.nodes)
    (hR : Realizes x ρ e₂) : Realizes x ρ e₁ :=
  ⟨fun k a hn ↦ hR.1 k a (h _ hn), fun a hn ↦ hR.2.1 a (h _ hn), fun a hn ↦ hR.2.2.1 a (h _ hn),
    fun a hn ↦ hR.2.2.2.1 a (h _ hn), fun c hn ↦ hR.2.2.2.2 c (h _ hn)⟩

end Sem

/-! The square root of an expanded radicand: `a = P/M` in the Laurent normal form over the
atoms, `P M = α G² + κ` by the leading terms in the lexicographic order (`sqrtP`), so that
`a = α (G/M)² + κ/M²`. -/

/-- Monomials without trailing zeros. -/
def mT (m : List ℕ) : List ℕ := EXS.trim0 m

/-- Like monomials merged, zero coefficients removed. -/
def pN (P : Pol) : Pol :=
  (P.foldl (fun (acc : Pol) t ↦
    match acc.find? (fun s ↦ s.1 = mT t.1) with
    | some _ => acc.map fun s ↦ if s.1 = mT t.1 then (s.1, s.2 + t.2) else s
    | none => acc ++ [(mT t.1, t.2)]) []).filter fun s ↦ s.2 ≠ 0

/-- The lexicographic order on monomials (`a < b`). -/
def mLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], b :: n => decide (0 < b) || (decide (b = 0) && mLt [] n)
  | a :: m, [] => decide (a = 0) && mLt m []
  | a :: m, b :: n => decide (a < b) || (decide (a = b) && mLt m n)

/-- The leading term. -/
def lead (P : Pol) : Option (List ℕ × ℚ) :=
  P.foldl (fun acc t ↦ match acc with
    | none => some t
    | some s => if mLt s.1 t.1 then some t else some s) none

/-- `m − n`, when `n` divides `m`. -/
def mSub : List ℕ → List ℕ → Option (List ℕ)
  | m, [] => some m
  | [], b :: n => if b = 0 then mSub [] n else none
  | a :: m, b :: n => if b ≤ a then (mSub m n).map ((a - b) :: ·) else none

/-- **The square root by the leading terms**: `P = α G² + κ`, `G` monic, `κ` constant. -/
def sqrtP (P : Pol) : Option (ℚ × Pol × ℚ) := do
  let (m, c) ← lead (pN P)
  if c = 0 ∨ m.any (· % 2 = 1) then none
  let m2 := m.map (· / 2)
  let T := pN (P.map fun t ↦ (t.1, t.2 / c))
  let rec go : ℕ → Pol → Option Pol
    | 0, _ => none
    | k + 1, G =>
      let R := pN (T ++ (pmul G G).map fun t ↦ (t.1, -t.2))
      if R.all (fun t ↦ mT t.1 = []) then some G
      else do
        let (m', c') ← lead R
        let t ← mSub m' m2
        if !(mLt t m2) then none
        go k (G ++ [(t, c' / 2)])
  let G ← go 40 [(m2, 1)]
  let R := pN (T ++ (pmul G G).map fun t ↦ (t.1, -t.2))
  pure (c, G, c * (R.map (·.2)).sum)

/-! ### Polynomials known nonzero by their derivative -/

/-- **The nonzero test with derivatives**: `nzT` (one level of elimination), or the numerator of
the derivative of the polynomial (without its monomial factor in nonzero atoms) known nonzero by
the same test (a zero has a zero derivative): `log x + log(log x)`, whose derivative has the
numerator `log x + 1`, whose derivative is `1/x`. -/
def nzD (e : UE) (f : ℕ → Bool) : ℕ → Pol → Bool
  | 0, P => nzT e f 1 P
  | k + 1, P =>
    nzT e f 1 P ||
      (decide ((clE e P).length ≤ 12) &&
        match dUE (RN.polUE (UE.x :: e.nodes) (splitC f (clE e P))) with
        | none => false
        | some d =>
          match nf4 (UE.x :: e.nodes) f (clE e) (nzD e f k) (smE e f) d with
          | some r => nzD e f k r.1
          | none => false) ||
      (match sqrtP (clE e P) with
        | some (α, G, κ) =>
          decide (κ ≠ 0) && decide (α ≠ 0) &&
            decide (clE e (P ++ pneg (pscale α (pmul G G)) ++ [([], -κ)]) = []) &&
            match dUE (RN.polUE (UE.x :: e.nodes) G) with
            | none => false
            | some d =>
              match nf4 (UE.x :: e.nodes) f (clE e) (nzD e f k) (smE e f) d with
              | some r => nzD e f k r.1
              | none => false
        | none => false)

/-- An atom known nonzero, with `nzD`: `atomNZ` with the test `nzD` at depth `2`. -/
def atomNZD (e : UE) (f : ℕ → Bool) (u : UE) : Bool :=
  logCst u ||
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: e.nodes) f (clE e) (nzD e f 1) (smE e f) a with
      | some r => nzD e f 1 r.1
      | none => false
  | .log _ | .atan _ =>
      match dUE u with
      | some d =>
        match nf4 (UE.x :: e.nodes) f (clE e) (nzD e f 1) (smE e f) d with
        | some r => nzD e f 1 r.1
        | none => false
      | none => false
  | _ => false

/-- One round of the atoms known nonzero. -/
def fRoundD (e : UE) (fl : List Bool) : List Bool :=
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || nzA (UE.x :: e.nodes) i ||
      atomNZD e (fun j ↦ fl.getD j false) ((UE.x :: e.nodes).getD i (.cst 0))

/-- `k` rounds, after `fList e 2`. -/
def fListD (e : UE) : ℕ → List Bool
  | 0 => fList e 2
  | k + 1 => fRoundD e (fListD e k)

section SemNZ

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma nzD_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0) :
    ∀ (k : ℕ) (P : Pol), nzD e f k P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0
  | 0, P, h => nzT_ne x ρ e hR hx f hf 1 P h
  | k + 1, P, h => by
    simp only [nzD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | ⟨-, h⟩) | h
    · exact nzT_ne x ρ e hR hx f hf 1 P h
    rotate_left
    · -- `P = α G² + κ`, `κ ≠ 0`, `G′ ≠ 0`
      split at h
      · next α G κ _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hκ, hα⟩, hQ⟩, h⟩ := h
        split at h
        · cases h
        · next d hd =>
          split at h
          · next r hr =>
            intro h0
            set g := gA x ρ (UE.x :: e.nodes)
            have hQ' : pev g (P ++ pneg (pscale α (pmul G G)) ++ [([], -κ)]) = 0 := by
              rw [← pev_clE x ρ e hR hx, hQ, pev_nil]
            simp only [pev_append, pev_pneg, pev_pscale, pev_pmul, pev_single, mev, h0] at hQ'
            have hG2 : (α : E) * (pev g G * pev g G) = -κ := by
              push_cast at hQ'
              linear_combination -hQ'
            have hG0 : pev g G ≠ 0 := by
              intro hg
              rw [hg, mul_zero, mul_zero] at hG2
              exact hκ (by exact_mod_cast (neg_eq_zero.mp hG2.symm))
            have hd0 : (pev g G)′ = 0 := by
              have h2 := congrArg (fun z : E ↦ z′) hG2
              simp only [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero,
                smul_eq_mul, map_neg, neg_zero] at h2
              have h3 : (α : E) * (2 * pev g G) * (pev g G)′ = 0 := by linear_combination h2
              have hα' : (α : E) ≠ 0 := by exact_mod_cast hα
              rcases mul_eq_zero.mp h3 with h4 | h4
              · rcases mul_eq_zero.mp h4 with h5 | h5
                · exact absurd h5 hα'
                · exact absurd ((mul_eq_zero.mp h5).resolve_left two_ne_zero) hG0
              · exact h4
            obtain ⟨⟨hn, hq⟩, hv⟩ := nf4_val x ρ _ f (clE e) (nzD e f k) hf (pev_clE x ρ e hR hx)
              (smE e f) (smE_ok x ρ e hR hx f hf) (nzD_ne f hf k) d r hr
            simp only [AX.ev] at hv
            have hdv := dUE_val x ρ hR hx _ d (RN.nodes_polUE_e e _) hd
            rw [RN.val_polUE, hd0] at hdv
            rw [hdv] at hv
            have hm := mev_ne_zero _ _ _ hf hn
            rcases mul_eq_zero.mp hv.symm with h1 | h1
            · exact nzD_ne f hf k r.1 h h1
            · exact inv_ne_zero (mul_ne_zero hm hq) h1
          · cases h
      · cases h
    · split at h
      · cases h
      · next d hd =>
        split at h
        · next r hr =>
          intro h0
          have h0' : pev (gA x ρ (UE.x :: e.nodes)) (splitC f (clE e P)) = 0 := by
            have h1 : pev (gA x ρ (UE.x :: e.nodes)) (clE e P) = 0 := by
              rw [pev_clE x ρ e hR hx P]
              exact h0
            simp only [splitC]
            split_ifs with hs
            · obtain ⟨hP, hg⟩ := hs
              rw [← hP, pev_pmul, pev_single] at h1
              have mg := mev_ne_zero _ _ _ hf hg
              simp only [Rat.cast_one, one_mul] at h1
              exact (mul_eq_zero.mp h1).resolve_left mg
            · exact h1
          obtain ⟨⟨hn, hq⟩, hv⟩ := nf4_val x ρ _ f (clE e) (nzD e f k) hf (pev_clE x ρ e hR hx)
            (smE e f) (smE_ok x ρ e hR hx f hf) (nzD_ne f hf k) d r hr
          simp only [AX.ev] at hv
          have hdv := dUE_val x ρ hR hx _ d (RN.nodes_polUE_e e _) hd
          rw [RN.val_polUE, h0', map_zero] at hdv
          rw [hdv] at hv
          have hm := mev_ne_zero _ _ _ hf hn
          rcases mul_eq_zero.mp hv.symm with h1 | h1
          · exact nzD_ne f hf k r.1 h h1
          · exact inv_ne_zero (mul_ne_zero hm hq) h1
        · cases h

lemma atomNZD_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (u : UE) (hu : u ∈ e.nodes) (h : atomNZD e f u = true) : UE.val x ρ u ≠ 0 := by
  unfold atomNZD at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact logCst_ne x ρ e hR hx u hu h
  have hX := nzD_ne x ρ e hR hx f hf 1
  have hcl := pev_clE x ρ e hR hx
  cases u with
  | root n a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, h⟩ := h
    split at h
    · next r hr =>
      obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
        hX a r hr
      simp only [AX.ev] at hv
      have ha : UE.val x ρ a ≠ 0 := by
        rw [hv]
        exact mul_ne_zero (hX _ h) (inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq))
      intro h0
      have h1 := hR.1 n a hu
      simp only [UE.val] at h0
      rw [h0, zero_pow hn.ne'] at h1
      exact ha h1.symm
    · cases h
  | log a =>
    simp only at h
    split at h
    · next d hd =>
      split at h
      · next r hr =>
        obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
          hX d r hr
        simp only [AX.ev] at hv
        have hdv := dUE_val x ρ hR hx (.log a) d (nodes_sub e _ hu) hd
        intro h0
        rw [h0, map_zero, hv] at hdv
        rcases mul_eq_zero.mp hdv with h1 | h1
        · exact hX _ h h1
        · exact inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq) h1
      · cases h
    · cases h
  | atan a =>
    simp only at h
    split at h
    · next d hd =>
      split at h
      · next r hr =>
        obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
          hX d r hr
        simp only [AX.ev] at hv
        have hdv := dUE_val x ρ hR hx (.atan a) d (nodes_sub e _ hu) hd
        intro h0
        rw [h0, map_zero, hv] at hdv
        rcases mul_eq_zero.mp hdv with h1 | h1
        · exact hX _ h h1
        · exact inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq) h1
      · cases h
    · cases h
  | x => simp at h
  | cst _ => simp at h
  | add _ _ => simp at h
  | mul _ _ => simp at h
  | neg _ => simp at h
  | inv _ => simp at h
  | exp _ => simp at h

lemma fListD_ok : ∀ (k i : ℕ), (fListD e k).getD i false = true →
    gA x ρ (UE.x :: e.nodes) i ≠ 0
  | 0, i, h => fList_ok x ρ e hR hx 2 i h
  | k + 1, i, h => by
    have hf : ∀ j, (fListD e k).getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0 :=
      fListD_ok k
    simp only [fListD, fRoundD] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
    by_cases hi : i < e.nodes.length + 1
    · rw [List.getElem?_range hi] at h
      simp only [Option.map_some, Option.getD_some, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact hf i h
      · exact ex_hf x ρ hR hx i h
      · show UE.val x ρ ((UE.x :: e.nodes).getD i (.cst 0)) ≠ 0
        rcases ex_memA e i with h0 | h0
        · rw [h0] at h
          simp [atomNZD, logCst] at h
        · rcases List.mem_cons.mp h0 with h1 | h1
          · rw [h1] at h
            simp [atomNZD, logCst] at h
          · exact atomNZD_ne x ρ e hR hx _ hf _ h1 h
    · rw [List.getElem?_eq_none (by simpa using hi)] at h
      simp at h

end SemNZ

/-- **`axCheckF` with the nonzero test `nzD`** (depth `2`). -/
def axCheckD (fl : List Bool) (e F R T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && LD.ldSum (UE.x :: e.nodes) R && atSum T &&
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
        (nzD e (fun j ↦ fl.getD j false) 1) (smE e (fun j ↦ fl.getD j false)) F with
    | none => false
    | some rs =>
      match nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
          (nzD e (fun j ↦ fl.getD j false) 1) (smE e (fun j ↦ fl.getD j false))
          (sInv (.add e (.neg (.add R T)))) with
      | some r => propG (clE e) r rs.2
      | none => false

theorem axCheckD_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (fl : List Bool) (e F R T : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCheckD fl e F R T = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold axCheckD at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hF, hRn⟩, hTn⟩, hl⟩, ht⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX := nzD_ne x ρ e hR hx _ hfl 1
  split at hm
  · simp at hm
  · next rr hd =>
    split at hm
    · next r hr =>
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨q, hq⟩ := propG_val (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have hRe := ldSum_hei x ρ hR hx R hRn hl
      have hTe := atSum_hei x ρ e hR hx T hTn ht
      have h1 : UE.val x ρ e + -(UE.val x ρ R + UE.val x ρ T) = q * (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this
        rw [this, hq, hdv]
        rfl
      have heq : UE.val x ρ e =
          ((q : E) * UE.val x ρ F)′ + (UE.val x ρ R + UE.val x ρ T) := by
        rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
        linear_combination h1
      rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add (hRe.add hTe)
    · simp at hm

/-! ### The check -/

/-- **The check**: the logarithmic terms `Ls` over the nodes of `e`, their sum `L` with nodes
among those of `e`, and `axCheckD` on `e − L`. -/
def rtCheck (e F R T : UE) (Ls : List (ℚ × UE)) : Bool :=
  Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
    match lgUE Ls with
    | some L =>
      L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
        axCheckD (fListD (.add e (.neg L)) 1) (.add e (.neg L)) F R T
    | none => false

theorem rtCheck_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F R T : UE) (Ls : List (ℚ × UE)) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rtCheck e F R T Ls = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold rtCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hm⟩ := h
  split at hm
  · next L hL =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hLn, hc⟩ := hm
    have hR' : Realizes x ρ (.add e (.neg L)) := realizes_of_sub x ρ (by
      intro n hn'
      simp only [UE.nodes, List.mem_append] at hn'
      rcases hn' with hn' | hn'
      · exact hn'
      · exact hLn n hn') hR
    have h1 := axCheckD_hei x ρ _ _ F R T hR' hx (fListD_ok x ρ _ hR' hx 1) hc
    have h2 := lgUE_hei x ρ e hR hx Ls L (fun p hp n hn' ↦ hn p hp n hn') hL
    have heq : UE.val x ρ e = UE.val x ρ (.add e (.neg L)) + UE.val x ρ L := by
      simp only [UE.val]
      ring
    rw [heq]
    exact h1.add h2
  · simp at hm

/-! ### The proposals (untrusted) -/

namespace RTS

open AXS

/-- The summands of a sum. -/
def sumTs : UE → List UE
  | .add a b => sumTs a ++ sumTs b
  | t => [t]

/-- A sum of a list. -/
def sumL : List UE → UE
  | [] => .cst 0
  | [a] => a
  | a :: l => .add a (sumL l)

/-- `t = α g²` syntactically: `(α, g)`. -/
def sqOf : UE → Option (ℚ × UE)
  | .mul g g' =>
    if g = g' then some (1, g)
    else match g with
      | .cst k => (sqOf g').map fun p ↦ (k * p.1, p.2)
      | _ => none
  | .neg t => (sqOf t).map fun p ↦ (-p.1, p.2)
  | _ => none

/-- The decompositions `a = α g² + h`, `h` the other summands. -/
def decomps (a : UE) : List (ℚ × UE × UE) :=
  let ts := sumTs a
  (List.range ts.length).filterMap fun i ↦
    (sqOf (ts.getD i (.cst 0))).map fun p ↦ (p.1, p.2, sumL (ts.eraseIdx i))

/-- The value of a constant expression. -/
def cstVal : UE → Option ℚ
  | .cst q => some q
  | .add a b => do pure ((← cstVal a) + (← cstVal b))
  | .mul a b => do pure ((← cstVal a) * (← cstVal b))
  | .neg a => (cstVal a).map (- ·)
  | .inv a => (cstVal a).map (·⁻¹)
  | _ => none

/-- A rational square root. -/
def ratSqrt (q : ℚ) : Option ℚ :=
  let n := q.num.natAbs.sqrt
  let d := q.den.sqrt
  if 0 ≤ q ∧ (n * n : ℕ) = q.num.natAbs ∧ d * d = q.den then some ((n : ℚ) / d) else none

/-- The square roots of `e` with their radicands. -/
def sqRoots (e : UE) : List (UE × UE) :=
  e.nodes.eraseDups.filterMap fun r ↦
    match r with
    | .root 2 a => some (r, a)
    | _ => none

/-- The decompositions of an expanded radicand: `(α, g, κ?)`, `κ` when the remainder is a
constant. -/
def sqDecs (A : List UE) (a : UE) : List (ℚ × UE × Option ℚ) :=
  match LD.nf A (LD.nzA A) (LD.relA A (LD.nzA A)) a with
  | some (P, M) =>
    let P' := if M = [] then P else pmul P [(M, 1)]
    match sqrtP P' with
    | some (α, G, κ) =>
      let g := if M = [] then RN.polUE A G else .mul (RN.polUE A G) (.inv (RN.monoUE A M))
      if 2 ≤ G.length then [(α, g, if M = [] then some κ else none)] else []
    | none => []
  | none => []

/-- All decompositions `(α, g, κ?)` of the radicand of `r`: syntactic, then expanded. -/
def allDecs (e : UE) (a : UE) : List (ℚ × UE × Option ℚ) :=
  ((decomps a).map fun d ↦ (d.1, d.2.1, cstVal d.2.2)) ++ sqDecs (UE.x :: e.nodes) a

/-- The arctangent proposals `(g/r, −1/α)` for `r = √(α g² + κ)`. -/
def extraT (e : UE) : List (UE × ℚ) :=
  (sqRoots e).flatMap fun ra ↦ (allDecs e ra.2).filterMap fun d ↦
    if d.1 = 0 then none else
    d.2.2.bind fun κ ↦
      if κ = 0 then none else some (UE.mul d.2.1 (.inv ra.1), -1 / d.1)

/-- The constants `c` of the subterms `u + c` of `e` (`c + u`), with `u`. -/
def addCs : UE → List (UE × ℚ)
  | .add a b =>
    (match a, b with
      | u, .cst c => if c ≠ 0 then [(u, c)] else []
      | .cst c, u => if c ≠ 0 then [(u, c)] else []
      | _, _ => []) ++ addCs a ++ addCs b
  | .mul a b => addCs a ++ addCs b
  | .neg a => addCs a
  | .inv a => addCs a
  | _ => []

/-- The arctangent proposals `(r, c)` for a square root `r = √a` and a subterm `a + c` of `e`
(`B = r`, `B² + c = a + c`). -/
def extraR (e : UE) : List (UE × ℚ) :=
  let cs := addCs e
  (sqRoots e).flatMap fun ra ↦ (cs.filter fun uc ↦ decide (uc.1 = ra.2)).map fun uc ↦
    (ra.1, uc.2)

/-- The logarithm proposals `s g + r` for `r = √(s² g² + h)`. -/
def extraL (e : UE) : List UE :=
  (sqRoots e).flatMap fun ra ↦ (allDecs e ra.2).filterMap fun d ↦
    (ratSqrt d.1).bind fun s ↦
      if s = 0 then none else some (UE.add (if s = 1 then d.2.1 else .mul (.cst s) d.2.1) ra.1)

/-- **A numerical filter** (untrusted, for speed only): `e − L − R − T − F′` vanishes modulo `ℓ`
at two fresh points (other seeds than those of the linear system), so that a wrong proposal is
not sent to the check, whose normal forms can take long. `true` when no point is found. -/
def numOK (A : List UE) (e F R T : UE) (Ls : List (ℚ × UE)) : Bool :=
  match lgUE Ls with
  | none => false
  | some L =>
    (pointsAux A 2 40 1000 []).all fun p ↦
      match evD A p e, evD A p F, evD A p R, evD A p T, evD A p L with
      | some (ve, _), some (_, dF), some (vR, _), some (vT, _), some (vL, _) =>
        (ve + 4 * ell - vR - vT - vL - dF) % ell == 0
      | _, _, _, _, _ => true

/-- **The proposals** `(F, R, T, Ls)`: those of `AXS.cands`, with the logarithm and arctangent
proposals of `extraL`, `extraT`; the coefficients modulo `ℓ`, by rational reconstruction.
The check of these proposals is stronger than that of `axDecide` (`nzD`). -/
def cands (e : UE) : List (UE × UE × UE × List (ℚ × UE)) :=
  let A := UE.x :: e.nodes
  let xT := extraT e ++ extraR e
  let xL := (extraL e).dedup
  let ts := (EXS.terms e).dedup
  let recs := ts.filter (LD.ldTerm A)
  let unrec := ts.filter fun t ↦ !LD.ldTerm A t
  let pre := points A 3 60
  if pre.isEmpty then [] else
  let us : List (UE × UE) := (UE.x :: e.nodes.eraseDups).filterMap fun u ↦
    (dUE u).bind fun du ↦
      if pre.all (fun p ↦ ((evD A p u).map (·.2)) = some 0) then none else some (u, du)
  let cP : List UE := unrec.flatMap fun t ↦ us.map fun p ↦ UE.mul p.1 (.mul t (.inv p.2))
  let cL : List UE := ((EXS.laNodes e).flatMap fun u ↦ [u, UE.mul u u, UE.mul .x u] ++
    -- the logarithms of an argument with a radical, times the atoms (`x² log(g + √a)`)
    (match u with
      | .log a => if (sqRoots a).isEmpty && !(a.nodes.any fun n ↦ match n with
            | .root _ _ => true
            | _ => false) then []
          else UE.mul (.mul .x .x) u ::
            us.filterMap fun v ↦ if v.1 = .x then none else some (UE.mul v.1 u)
      | _ => [])).dedup
  let cs : List UE := cL ++ cP
  let rq : List (UE × ℚ) := e.nodes.eraseDups.filterMap fun r ↦
    match r with
    | .root 2 a => (radPoly? a).bind fun p ↦
        match CPoly.trim p with
        | [_, β, γ] =>
          if γ ≠ 0 then some (UE.mul (.add .x (.cst (β / (2 * γ)))) (.inv r), -1 / γ) else none
        | _ => none
    | _ => none
  let ac : List UE := (atCands e ++ rq ++ xT).dedup.filterMap fun Bc ↦
    (dUE Bc.1).map fun dB ↦ UE.mul dB (.inv (.add (.mul Bc.1 Bc.1) (.cst Bc.2)))
  let lc : List (UE × UE) := xL.filterMap fun D ↦ (dUE D).map fun d ↦ (D, UE.mul d (.inv D))
  let n := cs.length + recs.length + ac.length + lc.length
  if 200 < n then [] else
  let pts := points A (n + 6) (8 * n + 80)
  let rows : List (List ℕ) := pts.filterMap fun p ↦ do
    let tv ← unrec.mapM fun t ↦ evD A p t
    let uv ← us.mapM fun q ↦ do pure (← evD A p q.1, ← evD A p q.2)
    let cF₁ ← tv.flatMap (fun tt ↦ uv.map fun ud ↦
        let (t, t') := tt
        let ((u, u'), (d, d')) := ud
        if d % ell = 0 then none else
        let i := invM d
        some (((u' * t + u * t') % ell * i + (ell - u * t % ell * d' % ell * i % ell * i % ell))
          % ell)) |>.mapM id
    let cF₂ ← cL.mapM fun F ↦ (evD A p F).map (·.2)
    let cF := cF₂ ++ cF₁
    let cR ← recs.mapM fun t ↦ (evD A p t).map (·.1)
    let cT ← ac.mapM fun t ↦ (evD A p t).map (·.1)
    let cG ← lc.mapM fun t ↦ (evD A p t.2).map (·.1)
    let (v, _) ← evD A p e
    pure (cT ++ cG ++ cR ++ cF ++ [v])
  if rows.length < n + 2 then [] else
  match solveM n rows with
  | none => []
  | some sol =>
    match sol.mapM ratRec with
    | none => []
    | some q =>
      let qT := q.take ac.length
      let qG := (q.drop ac.length).take lc.length
      let qR := (q.drop (ac.length + lc.length)).take recs.length
      let qF := q.drop (ac.length + lc.length + recs.length)
      let c := (EXS.sumC cs qF, EXS.sumC recs qR, EXS.sumC ac qT,
        ((qG.zip (lc.map (·.1))).filter fun p ↦ p.1 ≠ 0))
      if numOK A e c.1 c.2.1 c.2.2.1 c.2.2.2 then [c] else []

end RTS

/-- The number of constructors. -/
def uSize : UE → ℕ
  | .add a b => uSize a + uSize b + 1
  | .mul a b => uSize a + uSize b + 1
  | .neg a => uSize a + 1
  | .inv a => uSize a + 1
  | .root _ a => uSize a + 1
  | .exp a => uSize a + 1
  | .log a => uSize a + 1
  | .atan a => uSize a + 1
  | _ => 1

/-! ### The decisions -/

/-- **Exact derivatives with logarithms of `g + √a` and arctangents of `g/√a`: elementary.** -/
def rtDecide (e : UE) : Option Bool :=
  let cs := RTS.cands e
  if cs.isEmpty then none
  else if cs.any (fun p ↦ rtCheck e p.1 p.2.1 p.2.2.1 p.2.2.2) then some true else none

theorem rtDecide_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : rtDecide e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [rtDecide] at h
  split_ifs at h with h0 ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ rtCheck_hei x ρ e p.1 p.2.1 p.2.2.1 p.2.2.2 hR hx hp, fun _ ↦ rfl⟩

lemma rtDecide_ok : UOK rtDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
  rtDecide_spec e ans h x ρ hx hR

/-- **`rtDecide` with the proposals of at most `N` constructors in `F`** (the tool's bound: the
normal forms of large proposals take long). -/
def rtDecideS (N : ℕ) (e : UE) : Option Bool :=
  let cs := (RTS.cands e).filter fun p ↦ decide (uSize p.1 ≤ N)
  if cs.isEmpty then none
  else if cs.any (fun p ↦ rtCheck e p.1 p.2.1 p.2.2.1 p.2.2.2) then some true else none

theorem rtDecideS_spec {E : Type*} [Field E] [CharZero E] [Differential E] (N : ℕ) (e : UE)
    (ans : Bool) (h : rtDecideS N e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1)
    (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [rtDecideS] at h
  split_ifs at h with h0 ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ rtCheck_hei x ρ e p.1 p.2.1 p.2.2.1 p.2.2.2 hR hx hp, fun _ ↦ rfl⟩

/-- **`rtDecideS 200` after the normalization of dependent nodes** (`normDep`). -/
def rtDecideD (e : UE) : Option Bool :=
  if depOK e then rtDecideS 200 (normDep e) else none

/-- **Every answer of `rtDecideD` is the decision in the function semantics** (`RealizesF`). -/
theorem rtDecideD_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    [CharZero E] (e : UE) (ans : Bool) (h : rtDecideD e = some ans) (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rtDecideD at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', -, hv'⟩ := normDep_spec e hd x ρ hRF hG
  rw [← hv']
  exact rtDecideS_spec 200 _ ans h x ρ' hx hR'

/-- **`axS` after the normalization of dependent nodes** (`normDep`). -/
def axSD (e : UE) : Option Bool :=
  if depOK e then AX.axS (normDep e) else none

/-- **Every answer of `axSD` is the decision in the function semantics** (`RealizesF`). -/
theorem axSD_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : axSD e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold axSD at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', hG', hv'⟩ := normDep_spec e hd x ρ hRF hG
  rw [← hv']
  exact AX.axS_spec _ ans h hC hconst x ρ' hx hR' hG'

/-- A radical whose radicand has a radical. -/
def nestedRoot (e : UE) : Bool :=
  e.nodes.any fun n ↦ match n with
    | .root _ a => a.nodes.any fun m ↦ match m with
      | .root _ _ => true
      | _ => false
    | _ => false

/-- **When to try these routes** (the tool's choice, no part of a theorem): a radical whose
radicand has an exponential, a logarithm or an arctangent (`rexEarlyN`), in an expression of at
most `260` constructors, `150` with nested radicals (the normal forms of larger ones take long,
and fail). -/
def rtGate (e : UE) : Bool :=
  rexEarlyN e && decide (uSize e ≤ (if nestedRoot e then 150 else 260))

end RTX

end Uni
