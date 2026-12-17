import RischTragerBronstein.Mixed.UnifiedAntiProp
import RischTragerBronstein.Mixed.UnifiedDepExpF
import RischTragerBronstein.Mixed.OneRadPt

/-!
# The antiderivative of a checked proposal; a norm certificate for the nonzero test (a146)

`apDecide` (`UnifiedAntiProp.lean`, a143) answers *elementary* when a proposal `F`, `Ls` of the
ansatz passes `RTX.rtCheckE`: `e − L = q F′` in the normal forms, `L = ∑ c D′/D`, for the ratio
`q ∈ ℚ` of the cross multiplication (`propG`). The check proves more than the decision: with that
`q` made explicit, **`q F + ∑ c log D` is an antiderivative**.

* `RTX.propQ`, `RTX.propG_valQ`: the ratio of `propG`, explicit;
* `RTX.axQG nz fl e F`: the check of `axCheckE` (with `R = T = 0`) for any sound nonzero test `nz`
  and any sound list of nonzero atoms `fl`, returning `q`; **`RTX.axQG_eq`**: `e = (q F)′`;
* `RTX.lgUE_val`: the value of the logarithmic terms is `∑ c D′ D⁻¹`;
* `RTX.rtQG nz fl e F Ls`, **`RTX.rtQG_eq`**: `e = (q F)′ + ∑ c D′ D⁻¹`; `RTX.rtQG_hei`;
  with `nz = nzE`, `fl = fListD · 1` this is exactly the check `rtCheckE e F 0 0 Ls`.
* **The norm certificate** (`RTX.normNZ`, `RTX.nzN`, `RTX.normNZ_ne`): `nzE` knows
  `P = (eˣ + 3)^{1/3} √(log x + 2) + 2` nonzero only through `B² − A² p`, which is still a
  polynomial in the cube root. A cofactor `Z` (untrusted: `conjZ`, the product of the other
  conjugates in one radical: `A − B y` for a square root, the adjugate row for a cube root,
  the odd powers negated for an even index) with `P Z`, reduced by the relations of the radicals,
  known nonzero (by `nzE`, or again by a cofactor) gives `P ≠ 0`: `pev (P Z) = pev P · pev Z`.
  Nothing about `Z` is needed for the soundness. `RTX.fListN`: the radicals whose radicand is
  known nonzero by `nzN` flagged nonzero (`RTX.fListN_sound`); `RTX.rtDecideG`,
  `RTX.rtDecidePNG` (`UOK`) with any sound test. **Not wired into `apRun`**: on survey 0378 the
  certificate reduces `(eˣ + 3)^{1/3} √(log x + 2) + 2 ≠ 0` to `64 − (log x + 2)³ (eˣ + 3)² ≠ 0`,
  which the derivative tests (`nzE`, `nzD` at depth 3) do not prove (it needs the algebraic
  independence of `x`, `log x`, `eˣ`), and the failing tests cost 98 s over the proposals.
* `apRun` (the search of `apDecide`, the same stages, proposals, order and decisions): the proposal
  with its `q` when it passed `rtQG nzE` (= `rtCheckE`) on the integrand itself, else the
  decision of `rtDecidePN` (the normalization of a radical of a rational radicand), without the
  antiderivative.
  **`apRun_ok`** (`UOK`), **`apRun_anti`** (the identity, in every differential field realizing
  the nodes of `e`, every choice of the roots).
* `apDepRun`: `apRun` after `normDep` (`exp(2x) = (eˣ)²`); **`apDepRun_okF`** (`UOKF`, the
  function semantics).
* **Genus 2 parts** (`1/(√p + √q)`, `q` quintic): the part `√q/(q − p)` has its poles at the
  roots `α` of the quintic `q − p`, with ordinates `√p(α)`: the point lies over a field of degree
  10, beyond the bound 8 of `uDecideSHP` (a104, one pole at a time; the certificate prime below
  5000). `uDecideSHP10` (radicand of degree 3 or 5): the field of the point up to degree 10, the
  certificate prime below 50000 (`SHP10_ok`); `bqPartQ = bqPartP, then uDecideSHP10`
  (**`bqPartQ_ok`**). The elliptic part `√p/(q − p)` of survey 1141 (`p` cubic, poles at the
  roots of a quintic) is decided the same way.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace RTX

open LD AX

/-- The ratio `q` of `propG` (`r = q s`). -/
def propQ (cl : Pol → Pol) (r s : EX.NF) : ℚ :=
  ratio rl0 (cl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2))) (cl (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))

/-- `propG_val` with its `q` explicit. -/
lemma propG_valQ {E : Type*} [Field E] [CharZero E] (cl : Pol → Pol) (g : ℕ → E)
    (hcl : ∀ P, pev g (cl P) = pev g P) (r s : EX.NF)
    (h : propG cl r s = true)
    (hr : mev g r.2.1 ≠ 0) (hrq : pev g r.2.2 ≠ 0)
    (hs : mev g s.2.1 ≠ 0) (hsq : pev g s.2.2 ≠ 0) :
      pev g r.1 * (mev g r.2.1 * pev g r.2.2)⁻¹ =
        (propQ cl r s : E) * (pev g s.1 * (mev g s.2.1 * pev g s.2.2)⁻¹) := by
  unfold propG at h
  unfold propQ
  simp only [decide_eq_true_eq] at h
  set q := ratio rl0 (cl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
    (cl (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
  have h0 := hcl
    (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++ pneg (pscale q (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
  rw [h, pev_nil, pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_pmul, pev_pmul,
    pev_single, pev_single] at h0
  push_cast at h0
  field_simp
  linear_combination -h0

/-- A sound nonzero test (as `nzE_ne`). -/
def NZSound (nz : UE → (ℕ → Bool) → Pol → Bool) : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE),
    Realizes x ρ e → x′ = 1 → ∀ f : ℕ → Bool,
      (∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0) →
      ∀ P, nz e f P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0

/-- A sound list of atoms known nonzero (as `fListD_ok`). -/
def FLSound (fl : UE → List Bool) : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE),
    Realizes x ρ e → x′ = 1 →
      ∀ j, (fl e).getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0

lemma nzE_sound : NZSound nzE := fun x ρ e hR hx f hf P h ↦ nzE_ne x ρ e hR hx f hf P h

lemma fListD1_sound : FLSound (fun e ↦ fListD e 1) := fun x ρ e hR hx ↦ fListD_ok x ρ e hR hx 1

/-- **The check of `axCheckE` (`R = T = 0`) with the test `nz` and the atoms `fl`**, returning
the ratio `q` (`e = q F′`). -/
def axQG (nz : UE → (ℕ → Bool) → Pol → Bool) (fl : List Bool) (e F : UE) : Option ℚ :=
  if F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) then
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
        (nz e (fun j ↦ fl.getD j false)) (smE e (fun j ↦ fl.getD j false)) F with
    | none => none
    | some rs =>
      match nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
          (nz e (fun j ↦ fl.getD j false)) (smE e (fun j ↦ fl.getD j false))
          (sInv (.add e (.neg (.add (.cst 0) (.cst 0))))) with
      | some r => if propG (clE e) r rs.2 then some (propQ (clE e) r rs.2) else none
      | none => none
  else none

/-- **The identity behind the check**: `e = (q F)′`. -/
theorem axQG_eq {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (nz : UE → (ℕ → Bool) → Pol → Bool) (hnz : NZSound nz)
    (fl : List Bool) (e F : UE) (q : ℚ) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axQG nz fl e F = some q) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ := by
  unfold axQG at h
  split_ifs at h with hF
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  have hcl := pev_clE x ρ e hR hx
  have hX := hnz x ρ e hR hx _ hfl
  split at h
  · simp at h
  · next rr hd =>
    split at h
    · next r hr =>
      split_ifs at h with hm
      obtain rfl := Option.some.inj h
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      have hq' := propG_valQ (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have h1 : UE.val x ρ e + -(UE.val x ρ (.cst 0) + UE.val x ρ (.cst 0)) =
          (propQ (clE e) r rr.2 : E) * (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this ⊢
        rw [this, hq', hdv]
        rfl
      simp only [UE.val, Rat.cast_zero, add_zero, neg_zero] at h1
      rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
      exact h1
    · simp at h

/-- **The value of the logarithmic terms**: `∑ c D′ D⁻¹`. -/
lemma lgUE_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e : UE) (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ (Ls : List (ℚ × UE)) (L : UE), (∀ p ∈ Ls, ∀ n ∈ p.2.nodes, n ∈ e.nodes) →
      lgUE Ls = some L → UE.val x ρ L =
        (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum
  | [], L, _, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val]
  | (c, D) :: Ls, L, hn, h => by
    simp only [lgUE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, r, hr, rfl⟩ := h
    have hD : ∀ n ∈ D.nodes, n ∈ e.nodes := hn (c, D) List.mem_cons_self
    have hdv := dUE_val x ρ hR hx D d hD hd
    have h1 := lgUE_val x ρ e hR hx Ls r (fun p hp ↦ hn p (List.mem_cons_of_mem _ hp)) hr
    simp only [UE.val, List.map_cons, List.sum_cons] at h1 ⊢
    rw [hdv, h1]
    ring

/-- **The check of `rtCheckE e F 0 0 Ls` with the test `nz` and the atoms `fl`**, returning the
ratio `q`. -/
def rtQG (nz : UE → (ℕ → Bool) → Pol → Bool) (fl : UE → List Bool) (e F : UE)
    (Ls : List (ℚ × UE)) : Option ℚ :=
  if Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) then
    match lgUE Ls with
    | some L =>
      if L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) then
        axQG nz (fl (.add e (.neg L))) (.add e (.neg L)) F
      else none
    | none => none
  else none

/-- **The identity behind `rtQG`**: `e = (q F)′ + ∑ c D′ D⁻¹`, i.e. `q F + ∑ c log D` is an
antiderivative of `e`. -/
theorem rtQG_eq {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (nz : UE → (ℕ → Bool) → Pol → Bool) (hnz : NZSound nz)
    (fl : UE → List Bool) (hfl : FLSound fl)
    (e F : UE) (Ls : List (ℚ × UE)) (q : ℚ) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rtQG nz fl e F Ls = some q) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ +
      (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum := by
  unfold rtQG at h
  split_ifs at h with hn
  simp only [List.all_eq_true, decide_eq_true_eq] at hn
  split at h
  · next L hL =>
    split_ifs at h with hLn
    simp only [List.all_eq_true, decide_eq_true_eq] at hLn
    have hR' : Realizes x ρ (.add e (.neg L)) := realizes_of_sub x ρ (by
      intro n hn'
      simp only [UE.nodes, List.mem_append] at hn'
      rcases hn' with hn' | hn'
      · exact hn'
      · exact hLn n hn') hR
    have h1 := axQG_eq x ρ nz hnz _ _ F q hR' hx (hfl x ρ _ hR' hx) h
    have h2 := lgUE_val x ρ e hR hx Ls L (fun p hp n hn' ↦ hn p hp n hn') hL
    simp only [UE.val] at h1
    rw [← h2]
    linear_combination h1
  · simp at h

/-- `rtQG` gives an elementary integral. -/
theorem rtQG_hei {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (nz : UE → (ℕ → Bool) → Pol → Bool) (hnz : NZSound nz)
    (fl : UE → List Bool) (hfl : FLSound fl)
    (e F : UE) (Ls : List (ℚ × UE)) (q : ℚ) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rtQG nz fl e F Ls = some q) : HasElementaryIntegral (UE.val x ρ e) := by
  rw [rtQG_eq x ρ nz hnz fl hfl e F Ls q hR hx h]
  clear h
  refine (hasElementaryIntegral_of_deriv _).add ?_
  induction Ls with
  | nil => simpa using hasElementaryIntegral_of_deriv (0 : E)
  | cons p Ls ih =>
    simp only [List.map_cons, List.sum_cons]
    refine HasElementaryIntegral.add ?_ ih
    have := hei_logDeriv (E := E) p.1 (UE.val x ρ p.2)
    rwa [← mul_assoc] at this

/-- `rtQG` as a decider (*elementary* only). -/
def rtDecideG (nz : UE → (ℕ → Bool) → Pol → Bool) (fl : UE → List Bool) (F : UE)
    (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  (rtQG nz fl e F Ls).map fun _ ↦ true

lemma rtDecideG_ok (nz : UE → (ℕ → Bool) → Pol → Bool) (hnz : NZSound nz)
    (fl : UE → List Bool) (hfl : FLSound fl) (F : UE) (Ls : List (ℚ × UE)) :
    UOK (rtDecideG nz fl F Ls) := by
  intro e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fun _ ↦ rtQG_hei x ρ nz hnz fl hfl e F Ls q hR hx hq, fun _ ↦ rfl⟩

/-- `rtDecideG` after the normalization of a radical of a rational radicand (as `rtDecidePN`). -/
def rtDecidePNG (nz : UE → (ℕ → Bool) → Pol → Bool) (fl : UE → List Bool) (F : UE)
    (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  match RNG.stepD e with
  | some (y, t, _) =>
    RNG.rnRun (rtDecideG nz fl (repl y t F) (Ls.map fun p ↦ (p.1, repl y t p.2))) e
  | none => none

lemma rtDecidePNG_ok (nz : UE → (ℕ → Bool) → Pol → Bool) (hnz : NZSound nz)
    (fl : UE → List Bool) (hfl : FLSound fl) (F : UE) (Ls : List (ℚ × UE)) :
    UOK (rtDecidePNG nz fl F Ls) := by
  intro e ans h
  unfold rtDecidePNG at h
  split at h
  · next y t _ _ => exact RNG.rnRun_ok _ (rtDecideG_ok nz hnz fl hfl _ _) e ans h
  · cases h

/-! ### The norm certificate -/

/-- The coefficients of `P` in the powers `0, …, n − 1` of the atom `i`. -/
def coefsAt (i n : ℕ) (P : Pol) : List Pol :=
  (List.range n).map fun k ↦
    (P.filter fun t ↦ decide (t.1.getD i 0 = k)).map fun t ↦ (t.1.set i 0, t.2)

/-- The monomial `(atom i)ᵏ`. -/
def monoAt (i k : ℕ) : Pol := [(mpow (amono i) k, 1)]

/-- **A cofactor** (untrusted; only `P Z` known nonzero matters): for a radical `y` (`yⁿ = a`,
atom `i`), the product of the other conjugates of `P` in `y`: `A − B y` (`n = 2`), the adjugate
row `(C₀² − C₁C₂a) + (C₂²a − C₀C₁) y + (C₁² − C₀C₂) y²` (`n = 3`), the odd powers negated
(`n` even). -/
def conjZ (r : ℕ × ℕ × Pol) (P : Pol) : Option Pol :=
  let i := r.1
  let n := r.2.1
  let a := r.2.2
  if P.any (fun t ↦ decide (n ≤ t.1.getD i 0)) then none
  else
    let C := coefsAt i n P
    if n = 3 then
      let c0 := C.getD 0 []
      let c1 := C.getD 1 []
      let c2 := C.getD 2 []
      some ((pmul c0 c0 ++ pneg (pmul (pmul c1 c2) a)) ++
        pmul (pmul (pmul c2 c2) a ++ pneg (pmul c0 c1)) (monoAt i 1) ++
        pmul (pmul c1 c1 ++ pneg (pmul c0 c2)) (monoAt i 2))
    else if n % 2 = 0 ∧ 0 < n then
      some ((List.range n).flatMap fun k ↦
        if k % 2 = 0 then pmul (C.getD k []) (monoAt i k)
        else pneg (pmul (C.getD k []) (monoAt i k)))
    else none

/-- **The norm certificate**: `P Z` (reduced) known nonzero by `nzE`, or again by a cofactor,
for a cofactor `Z` in one radical of `e` that occurs in `P`; at most `k` rounds. -/
def normNZ (e : UE) (f : ℕ → Bool) : ℕ → Pol → Bool
  | 0, _ => false
  | k + 1, P =>
    let P' := clE e P
    decide (P'.length ≤ 48) && (radsOf e).any fun r ↦
      P'.any (fun t ↦ decide (t.1.getD r.1 0 ≠ 0)) &&
        match conjZ r P' with
        | some Z =>
          let Q := clE e (pmul P' Z)
          nzE e f Q || normNZ e f k Q
        | none => false

/-- **The nonzero test with the norm certificate**: `nzE`, else `normNZ` (two rounds). -/
def nzN (e : UE) (f : ℕ → Bool) (P : Pol) : Bool :=
  nzE e f P || normNZ e f 2 P

section SemN

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma normNZ_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0) :
    ∀ (k : ℕ) (P : Pol), normNZ e f k P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0
  | 0, P, h => by simp [normNZ] at h
  | k + 1, P, h => by
    simp only [normNZ, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨-, r, -, -, h⟩ := h
    split at h
    · next Z hZ =>
      have hQ : pev (gA x ρ (UE.x :: e.nodes)) (clE e (pmul (clE e P) Z)) ≠ 0 := by
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact nzE_ne x ρ e hR hx f hf _ h
        · exact normNZ_ne f hf k _ h
      rw [pev_clE x ρ e hR hx, pev_pmul, pev_clE x ρ e hR hx] at hQ
      exact left_ne_zero_of_mul hQ
    · cases h

lemma nzN_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (P : Pol) (h : nzN e f P = true) : pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := by
  unfold nzN at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact nzE_ne x ρ e hR hx f hf P h
  · exact normNZ_ne x ρ e hR hx f hf 2 P h

end SemN

lemma nzN_sound : NZSound nzN := fun x ρ e hR hx f hf P h ↦ nzN_ne x ρ e hR hx f hf P h

/-- A radical whose radicand has a numerator known nonzero by `nzN`. -/
def rootNZ (e : UE) (f : ℕ → Bool) : UE → Bool
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: e.nodes) f (clE e) (nzN e f) (smE e f) a with
      | some r => nzN e f r.1
      | none => false
  | _ => false

/-- One round: the radicals of `rootNZ` added to the atoms known nonzero. -/
def fRoundN (e : UE) (fl : List Bool) : List Bool :=
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || rootNZ e (fun j ↦ fl.getD j false) ((UE.x :: e.nodes).getD i (.cst 0))

/-- The atoms known nonzero for the test `nzN`: `fListD e 1`, then two rounds of `fRoundN`. -/
def fListN (e : UE) : List Bool := fRoundN e (fRoundN e (fListD e 1))

section SemF

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma rootNZ_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (u : UE) (hu : u ∈ e.nodes) (h : rootNZ e f u = true) : UE.val x ρ u ≠ 0 := by
  have hX := nzN_ne x ρ e hR hx f hf
  have hcl := pev_clE x ρ e hR hx
  cases u with
  | root n a =>
    simp only [rootNZ, Bool.and_eq_true, decide_eq_true_eq] at h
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
  | x => simp [rootNZ] at h
  | cst _ => simp [rootNZ] at h
  | add _ _ => simp [rootNZ] at h
  | mul _ _ => simp [rootNZ] at h
  | neg _ => simp [rootNZ] at h
  | inv _ => simp [rootNZ] at h
  | exp _ => simp [rootNZ] at h
  | log _ => simp [rootNZ] at h
  | atan _ => simp [rootNZ] at h

lemma fRoundN_ok (fl : List Bool)
    (hf : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0) :
    ∀ i, (fRoundN e fl).getD i false = true → gA x ρ (UE.x :: e.nodes) i ≠ 0 := by
  intro i h
  simp only [fRoundN] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  by_cases hi : i < e.nodes.length + 1
  · rw [List.getElem?_range hi] at h
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf i h
    · change UE.val x ρ ((UE.x :: e.nodes).getD i (.cst 0)) ≠ 0
      rcases ex_memA e i with h0 | h0
      · rw [h0] at h
        simp [rootNZ] at h
      · rcases List.mem_cons.mp h0 with h1 | h1
        · rw [h1] at h
          simp [rootNZ] at h
        · exact rootNZ_ne x ρ e hR hx _ hf _ h1 h
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    simp at h

end SemF

lemma fListN_sound : FLSound fListN := fun x ρ e hR hx ↦
  fRoundN_ok x ρ e hR hx _ (fRoundN_ok x ρ e hR hx _ (fListD_ok x ρ e hR hx 1))

end RTX

/-- One proposal of the ansatz: passed by `rtQG nzE` (the check `rtCheckE`) on `e` itself
(`(true, some (q, F, Ls))`, with the ratio `q`), else the decision of `rtDecidePN` (after the
normalization of a radical of a rational radicand), without the antiderivative. The same
decisions as `rtDecidePR`. -/
def apAntiOf (FL : UE × List (ℚ × UE)) (e : UE) :
    Option (Bool × Option (ℚ × UE × List (ℚ × UE))) :=
  match RTX.rtQG RTX.nzE (fun e ↦ RTX.fListD e 1) e FL.1 FL.2 with
  | some q => some (true, some (q, FL.1, FL.2))
  | none => (RTX.rtDecidePN FL.1 FL.2 e).map fun b ↦ (b, none)

/-- **The search of `apDecide` with the antiderivative**: the same stages, proposals and order. -/
def apRun (e : UE) : Option (Bool × Option (ℚ × UE × List (ℚ × UE))) :=
  let St := AP.stagesOf e
  St.2.findSome? fun ts ↦ (AP.propOf e St.1 ts).bind fun FL ↦ apAntiOf FL e

lemma apAntiOf_ok (FL : UE × List (ℚ × UE)) :
    UOK (fun e ↦ (apAntiOf FL e).map (·.1)) := by
  intro e ans h
  change (apAntiOf FL e).map (·.1) = some ans at h
  cases hA : apAntiOf FL e with
  | none => simp [hA] at h
  | some r =>
    rw [hA, Option.map_some, Option.some.injEq] at h
    subst h
    unfold apAntiOf at hA
    split at hA
    · next q hq =>
      rw [← Option.some.inj hA]
      exact RTX.rtDecideG_ok _ RTX.nzE_sound _ RTX.fListD1_sound FL.1 FL.2 e true (by
        simp [RTX.rtDecideG, hq])
    · obtain ⟨b, hb, hbr⟩ := Option.map_eq_some_iff.mp hA
      rw [← hbr]
      unfold RTX.rtDecidePN at hb
      split at hb
      · next y t _ _ => exact RNG.rnRun_ok _ (RTX.rtDecideP_ok _ _) e b hb
      · cases hb

/-- **Every answer of `apRun` is the decision.** -/
theorem apRun_ok : UOK (fun e ↦ (apRun e).map (·.1)) := by
  intro e ans h
  change (apRun e).map (·.1) = some ans at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ts, -, h⟩ := List.exists_of_findSome?_eq_some hr
  obtain ⟨FL, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact apAntiOf_ok FL e r.1 (by show (apAntiOf FL e).map (·.1) = _; rw [h]; rfl)

/-- **The printed antiderivative is one**: when `apRun` returns a proposal with its ratio `q`,
`e = (q F)′ + ∑ c D′ D⁻¹` (`q F + ∑ c log D` is an antiderivative of `e`) in every differential
field of characteristic zero realizing the nodes of `e` (any choice of the roots), `x′ = 1`. -/
theorem apRun_anti (e : UE) (b : Bool) (q : ℚ) (F : UE) (Ls : List (ℚ × UE))
    (h : apRun e = some (b, some (q, F, Ls)))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ +
      (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum := by
  obtain ⟨ts, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨FL, -, h⟩ := Option.bind_eq_some_iff.mp h
  unfold apAntiOf at h
  split at h
  · next q' hq' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact RTX.rtQG_eq x ρ _ RTX.nzE_sound _ RTX.fListD1_sound e FL.1 FL.2 q' hR hx hq'
  · obtain ⟨b', -, h⟩ := Option.map_eq_some_iff.mp h
    simp at h

/-- **One square root of a cubic or a quintic, one pole at a time** (a104's `certRNPP`): the
field of the point of degree at most `10`, the certificate prime below `50000`. -/
def uDecideSHP10 (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    if ((UE.polyOf a).map fun p ↦ (CPoly.trim p).length) = some 6 ∨
        ((UE.polyOf a).map fun p ↦ (CPoly.trim p).length) = some 4 then
      (Prep.rad n a).run (Curves.MT.Front.certRNPP 10 50000 400 12 400 MO8) e
    else none
  | _ => none

theorem SHP10_ok : UOK uDecideSHP10 := by
  intro e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold uDecideSHP10 at h
  split at h
  · split_ifs at h
    exact Prep.run_spec _
      (Curves.MT.Front.rawSoundN_certPP 10 50000 400 12 400 MO8) _ e ans h hC hc x ρ hx hR hG
  · cases h

/-- The parts of the biquadratic split: `bqPartP` (a143), then `uDecideSHP10`. -/
def bqPartQ : UE → Option Bool := orD bqPartP uDecideSHP10

theorem bqPartQ_ok : UOK bqPartQ := orD_ok bqPartP_ok SHP10_ok

/-- **Dependent exponentials** (`exp(2x)` beside `eˣ`): `apRun` after `normDep` (the nodes
`exp(k a)` as powers of one exponential, checked by `DepPlan.ok`). -/
def apDepRun : UE → Option Bool := normDepRun fun e ↦ (apRun e).map (·.1)

/-- **Every answer of `apDepRun` is the decision in the function semantics** (`RealizesF`:
`exp(k a) = exp(a)ᵏ` for the exponential nodes, the roots of one radicand powers of one branch). -/
theorem apDepRun_okF : UOKF apDepRun := normDepRun_okF _ apRun_ok

end Uni
