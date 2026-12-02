import RischTragerBronstein.Mixed.UnifiedHermiteS

/-!
# The Hermite steps checked as polynomial identities in `ℚ[x][T]`

`uDecideHS` (`UnifiedHermiteS.lean`) checks each Hermite step `eᵢ₋₁ = Fᵢ′ + eᵢ` in the normal forms
of the nodes of `e` (`REL.hermCheck`: the symbolic derivative `dUE`, then `zeroNF`). The derivative
of `Fᵢ = bᵢ √a/(T − c)ᵏ` brings the inverse of `(T − c)²ᵏ`, whose nonzero test (`nzT`) costs most
of the time: quintuple poles and the heavier quadruple poles took 11 to 12 s.

Here a step is checked as **one identity of polynomials in `T` with coefficients in `ℚ[x]`**, with
derivatives computed on the polynomials (`bder`: `x′ = 1`, `T′ = η T`), and linked to the
semantics once:

* `BP` (lists of `CPoly ℚ`), `badd`, `bmul`, `bder`, the value `bev x T` and its lemmas
  (`bev_add`, `bev_mul`, **`bev_der`**: `(bev p)′ = bev (bder η p)` when `T′ = (P x η) T`);
* `mkE t r N D = (N/D) · r` (the polynomials written as expressions, `bUE`, **`val_bUE`**);
* the step `(N/D) θ = ((U/V) θ)′ + (N'/D') θ` (`θ² = a`) follows from
  `2 a V² D' N = D D' (2a (U′V − U V′) + U V a′) + 2 a V² D N'` and `V, D, D' ≠ 0`
  (**`step_alg`**; the case `θ = 0` apart). The nonzero factors: polynomials in `x`
  (`P_ne_zero`), `T − c` with `c ≠ 0` (`T′ = η T`, `η ≠ 0`), others by `zeroNF` of `f·f⁻¹ − 1`
  (`Fac.ok`, **`fac_ne`**);
* `chainP`, **`chainP_spec`**; `hermP D` (the link `e = (N₀/D₀) √a` by `zeroNF`, the radicand
  read exactly by `bOf`), **`hermP_ok`** (`UOK D → UOK (hermP D)`, for every proposal);
* `hpProp` (untrusted: `HM.stepsS`, the coefficients over `ℚ(x)` cleared of their
  denominators), `uDecideHP b = hermP (relDHQ b)`, **`uDecideHP_spec`**.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace HP

/-! ### Polynomials in `T` over `ℚ[x]` -/

/-- Polynomials in `T` with coefficients polynomials in `x` (`T⁰` first). -/
abbrev BP := List (CPoly ℚ)

def badd : BP → BP → BP
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => CPoly.add a b :: badd p q

def bneg (p : BP) : BP := p.map CPoly.neg

def bsc (c : CPoly ℚ) (p : BP) : BP := p.map (CPoly.mul c)

def bmul : BP → BP → BP
  | [], _ => []
  | a :: p, q => badd (bsc a q) ([] :: bmul p q)

/-- The derivative for `x′ = 1`, `T′ = η T`. -/
def bder (η : CPoly ℚ) : BP → BP
  | [] => []
  | a :: p => CPoly.deriv a :: badd (bsc η p) (bder η p)

/-- All coefficients zero. -/
def bzero (p : BP) : Bool := p.all CPoly.isZero

section Sem

variable {M : Type*} [Field M] [CharZero M]

/-- The value at `x`, `T`. -/
noncomputable def bev (x T : M) : BP → M
  | [] => 0
  | a :: p => P x a + T * bev x T p

lemma P_cons (x : M) (a : ℚ) (c : CPoly ℚ) : P x (a :: c) = (a : M) + x * P x c := by
  simp [P, CPoly.toPoly]

lemma bev_add (x T : M) : ∀ p q : BP, bev x T (badd p q) = bev x T p + bev x T q
  | [], q => by simp [badd, bev]
  | a :: p, [] => by simp [badd, bev]
  | a :: p, b :: q => by
    simp only [badd, bev, P_add, bev_add x T p q]
    ring

lemma bev_neg (x T : M) : ∀ p : BP, bev x T (bneg p) = -bev x T p
  | [] => by simp [bneg, bev]
  | a :: p => by
    have := bev_neg x T p
    simp only [bneg, List.map_cons, bev] at this ⊢
    rw [this, P_neg]
    ring

lemma bev_sc (x T : M) (c : CPoly ℚ) : ∀ p : BP, bev x T (bsc c p) = P x c * bev x T p
  | [] => by simp [bsc, bev]
  | a :: p => by
    have := bev_sc x T c p
    simp only [bsc, List.map_cons, bev] at this ⊢
    rw [this, P_mul]
    ring

lemma bev_shift (x T : M) (p : BP) : bev x T (([] : CPoly ℚ) :: p) = T * bev x T p := by
  simp [bev, P_nil]

lemma bev_mul (x T : M) : ∀ p q : BP, bev x T (bmul p q) = bev x T p * bev x T q
  | [], q => by simp [bmul, bev]
  | a :: p, q => by
    simp only [bmul, bev_add, bev_sc, bev_mul x T p q, bev, P_nil]
    ring

lemma P_zero_of (x : M) (c : CPoly ℚ) (h : CPoly.isZero c = true) : P x c = 0 := by
  unfold P
  rw [(CPoly.isZero_iff c).mp h, map_zero]

lemma bev_zero (x T : M) : ∀ p : BP, bzero p = true → bev x T p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [bzero, List.all_cons, Bool.and_eq_true] at h
    simp only [bev, P_zero_of x a h.1, bev_zero x T p h.2, mul_zero, add_zero]

lemma bev_eq_of_zero (x T : M) (p q : BP) (h : bzero (badd p (bneg q)) = true) :
    bev x T p = bev x T q := by
  have := bev_zero x T _ h
  rw [bev_add, bev_neg] at this
  linear_combination this

variable [Differential M]

lemma P_deriv (x : M) (hx : x′ = 1) (c : CPoly ℚ) : (P x c)′ = P x (CPoly.deriv c) := by
  unfold P
  rw [toPoly_deriv]
  exact Differential.deriv_aeval_rat x hx _

/-- **The derivative of the value.** -/
lemma bev_der (x T : M) (hx : x′ = 1) (η : CPoly ℚ) (hT : T′ = P x η * T) :
    ∀ p : BP, (bev x T p)′ = bev x T (bder η p)
  | [] => by simp [bev, bder]
  | a :: p => by
    simp only [bev, bder, bev_add, bev_sc]
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, P_deriv x hx,
      hT, bev_der x T hx η hT p]
    ring

end Sem

/-! ### The expressions -/

/-- A polynomial in `x` as an expression (Horner). -/
def cUE (c : CPoly ℚ) : UE := c.foldr (fun a acc ↦ .add (.cst a) (.mul .x acc)) (.cst 0)

/-- A polynomial in the node `t` over `ℚ[x]` as an expression (Horner). -/
def bUE (t : UE) (p : BP) : UE := p.foldr (fun a acc ↦ .add (cUE a) (.mul t acc)) (.cst 0)

/-- `(N/D) · r`. -/
def mkE (t r : UE) (N D : BP) : UE := .mul (.mul (bUE t N) (.inv (bUE t D))) r

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma val_cUE : ∀ c : CPoly ℚ, UE.val x ρ (cUE c) = P x c
  | [] => by simp [cUE, UE.val, P_nil]
  | a :: c => by
    have := val_cUE c
    simp only [cUE, List.foldr_cons, UE.val] at this ⊢
    rw [this, P_cons]

lemma nodes_cUE : ∀ c : CPoly ℚ, (cUE c).nodes = []
  | [] => by simp [cUE, UE.nodes]
  | a :: c => by
    have := nodes_cUE c
    simp only [cUE, List.foldr_cons, UE.nodes] at this ⊢
    rw [this]; rfl

lemma val_bUE (t : UE) : ∀ p : BP, UE.val x ρ (bUE t p) = bev x (UE.val x ρ t) p
  | [] => by simp [bUE, UE.val, bev]
  | a :: p => by
    have := val_bUE t p
    simp only [bUE, List.foldr_cons, UE.val] at this ⊢
    rw [this, val_cUE, bev]

lemma nodes_bUE (t : UE) : ∀ p : BP, ∀ n ∈ (bUE t p).nodes, n ∈ t.nodes
  | [] => by simp [bUE, UE.nodes]
  | a :: p => by
    intro n hn
    have ih := nodes_bUE t p
    simp only [bUE, List.foldr_cons, UE.nodes, List.mem_append, nodes_cUE] at hn ih
    rcases hn with hn | hn | hn
    · simp at hn
    · exact hn
    · exact ih n hn

lemma nodes_mkE (t r : UE) (N D : BP) : ∀ n ∈ (mkE t r N D).nodes, n ∈ t.nodes ∨ n ∈ r.nodes := by
  intro n hn
  simp only [mkE, UE.nodes, List.mem_append] at hn
  rcases hn with (hn | hn) | hn
  · exact Or.inl (nodes_bUE t N n hn)
  · exact Or.inl (nodes_bUE t D n hn)
  · exact Or.inr hn

end Val

/-- **The radicand read exactly** as a polynomial in the node `t` over `ℚ[x]`. -/
def bOf (t : UE) : UE → Option BP
  | .x => some [[0, 1]]
  | .cst q => some [[q]]
  | .add a b => do pure (badd (← bOf t a) (← bOf t b))
  | .mul a b => do pure (bmul (← bOf t a) (← bOf t b))
  | .neg a => (bOf t a).map bneg
  | u => if u = t then some [[], [1]] else none

lemma val_bOf {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (t : UE) :
    ∀ (a : UE) (p : BP), bOf t a = some p → UE.val x ρ a = bev x (UE.val x ρ t) p
  | .x, p, h => by
    simp only [bOf, Option.some.injEq] at h; subst h
    simp [bev, UE.val, P_cons, P_nil]
  | .cst q, p, h => by
    simp only [bOf, Option.some.injEq] at h; subst h
    simp [bev, UE.val, P_cons, P_nil]
  | .add a b, p, h => by
    simp only [bOf] at h
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, val_bOf x ρ t a pa ha, val_bOf x ρ t b pb hb, bev_add]
  | .mul a b, p, h => by
    simp only [bOf] at h
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, val_bOf x ρ t a pa ha, val_bOf x ρ t b pb hb, bev_mul]
  | .neg a, p, h => by
    simp only [bOf] at h
    obtain ⟨pa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, val_bOf x ρ t a pa ha, bev_neg]
  | .inv a, p, h => by
    simp only [bOf] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    rw [← ht]; simp [bev, P_nil, P_one]
  | .root n a, p, h => by
    simp only [bOf] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    rw [← ht]; simp [bev, P_nil, P_one]
  | .exp a, p, h => by
    simp only [bOf] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    rw [← ht]; simp [bev, P_nil, P_one]
  | .log a, p, h => by
    simp only [bOf] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    rw [← ht]; simp [bev, P_nil, P_one]
  | .atan a, p, h => by
    simp only [bOf] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    rw [← ht]; simp [bev, P_nil, P_one]

/-! ### The nonzero factors -/

/-- A factor known nonzero: a polynomial in `x`, `T − c` (`c ≠ 0`), or any polynomial whose
expression passes `zeroNF e (f f⁻¹ − 1)`. -/
inductive Fac
  | px (p : CPoly ℚ)
  | lin (c : ℚ)
  | gen (p : BP)

def Fac.bp : Fac → BP
  | .px p => [p]
  | .lin c => [[-c], [1]]
  | .gen p => p

def Fac.ok (e t : UE) (η : CPoly ℚ) : Fac → Bool
  | .px p => !CPoly.isZero p
  | .lin c => decide (c ≠ 0) && !CPoly.isZero η
  | .gen p => REL.zeroNF e (.add (.mul (bUE t p) (.inv (bUE t p))) (.neg (.cst 1)))

def prodF (fs : List Fac) : BP := fs.foldr (fun f acc ↦ bmul f.bp acc) [[1]]

/-- The factors pass and their product is `D`. -/
def facsOK (e t : UE) (η : CPoly ℚ) (fs : List Fac) (D : BP) : Bool :=
  fs.all (Fac.ok e t η) && bzero (badd D (bneg (prodF fs)))

section Fac

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma fac_ne (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e t : UE)
    (hR : Realizes x ρ e) (η : CPoly ℚ) (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t)
    (f : Fac) (hf : f.ok e t η = true) : bev x (UE.val x ρ t) f.bp ≠ 0 := by
  cases f with
  | px p =>
    simp only [Fac.ok, Bool.not_eq_true'] at hf
    simp only [Fac.bp, bev, mul_zero, add_zero]
    exact P_ne_zero hC x hx p hf
  | lin c =>
    simp only [Fac.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hf
    simp only [Fac.bp, bev, mul_zero, add_zero, P_cons, P_nil]
    intro h0
    push_cast at h0
    have hTc : UE.val x ρ t = (c : E) := by linear_combination h0
    have hη := P_ne_zero hC x hx η hf.2
    have h1 : (UE.val x ρ t)′ = 0 := by rw [hTc]; exact Differential.deriv_ratCast_L c
    rw [hT, hTc] at h1
    have hc : (c : E) ≠ 0 := by exact_mod_cast hf.1
    exact hη ((mul_eq_zero.mp h1).resolve_right hc)
  | gen p =>
    simp only [Fac.ok] at hf
    have h0 := REL.zeroNF_val x ρ e _ hR hx hf
    simp only [UE.val, val_bUE] at h0
    simp only [Fac.bp]
    intro hz
    rw [hz, zero_mul] at h0
    norm_num at h0

lemma prodF_ne (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e t : UE)
    (hR : Realizes x ρ e) (η : CPoly ℚ) (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t) :
    ∀ fs : List Fac, fs.all (Fac.ok e t η) = true → bev x (UE.val x ρ t) (prodF fs) ≠ 0
  | [], _ => by simp [prodF, bev, P_cons, P_nil]
  | f :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [prodF, List.foldr_cons, bev_mul]
    exact mul_ne_zero (fac_ne hC x ρ hx e t hR η hT f h.1)
      (prodF_ne hC x ρ hx e t hR η hT fs h.2)

lemma facsOK_ne (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e t : UE)
    (hR : Realizes x ρ e) (η : CPoly ℚ) (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t)
    (fs : List Fac) (D : BP) (h : facsOK e t η fs D = true) : bev x (UE.val x ρ t) D ≠ 0 := by
  simp only [facsOK, Bool.and_eq_true] at h
  rw [bev_eq_of_zero _ _ D _ h.2]
  exact prodF_ne hC x ρ hx e t hR η hT fs h.1

end Fac

/-! ### One step -/

/-- A step: `F = (U/V) θ` with the factors of `V`, the next coefficient `N/D` with the factors
of `D`. -/
structure HSt where
  U : BP
  V : BP
  vf : List Fac
  N : BP
  D : BP
  df : List Fac

/-- **The identity of a step**:
`2 A V² D' N = D D' (2A (U′V − U V′) + U V A′) + 2 A V² D N'`. -/
def idOK (A : BP) (η : CPoly ℚ) (Np Dp : BP) (s : HSt) : Bool :=
  let two : CPoly ℚ := [2]
  let V2 := bmul s.V s.V
  let lhs := bsc two (bmul A (bmul V2 (bmul s.D Np)))
  let inner := badd (bsc two (bmul A (badd (bmul (bder η s.U) s.V) (bneg (bmul s.U (bder η s.V))))))
    (bmul s.U (bmul s.V (bder η A)))
  let rhs := badd (bmul Dp (bmul s.D inner)) (bsc two (bmul A (bmul V2 (bmul Dp s.N))))
  bzero (badd lhs (bneg rhs))

/-- **The algebra of a step.** -/
lemma step_alg {E : Type*} [Field E] [CharZero E] (θ θ' a a' u u' v v' w w' np dp nn dn : E)
    (hθ : θ * θ = a) (hθ' : θ' * θ + θ * θ' = a') (hθ0 : θ = 0 → θ' = 0)
    (hv : v ≠ 0) (hdp : dp ≠ 0) (hdn : dn ≠ 0) (hw : w * v = u) (hw' : w' * v + w * v' = u')
    (hid : 2 * (a * (v * v * (dn * np))) =
      dp * (dn * (2 * (a * (u' * v + -(u * v'))) + u * (v * a'))) + 2 * (a * (v * v * (dp * nn)))) :
    np * dp⁻¹ * θ = (w' * θ + w * θ') + nn * dn⁻¹ * θ := by
  by_cases h0 : θ = 0
  · rw [hθ0 h0, h0]; ring
  subst hθ
  have hw1 : w = u * v⁻¹ := by rw [← hw, mul_assoc, mul_inv_cancel₀ hv, mul_one]
  have hw2 : w' = (u' - w * v') * v⁻¹ := by
    rw [← hw']
    field_simp
    ring
  have ht2 : θ' = a' * (2 * θ)⁻¹ := by
    rw [← hθ']
    field_simp
    ring
  have key : np * dp⁻¹ * θ - ((w' * θ + w * θ') + nn * dn⁻¹ * θ) =
      θ * (2 * (θ * θ) * (v * v) * dp * dn)⁻¹ *
        (2 * ((θ * θ) * (v * v * (dn * np))) -
          (dp * (dn * (2 * ((θ * θ) * (u' * v + -(u * v'))) + u * (v * a'))) +
            2 * ((θ * θ) * (v * v * (dp * nn))))) := by
    rw [hw2, ht2, hw1]
    field_simp
    ring
  rw [hid, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

/-! ### The chain -/

/-- **The chain of steps**: at each step the identity and the factors of `V` and of the next
denominator; at the end `D` on `(N/D) r`, or *elementary* when the last numerator is `0`. -/
def chainP (D : UE → Option Bool) (e t r : UE) (A : BP) (η : CPoly ℚ) :
    BP → BP → List HSt → Option Bool
  | Np, Dp, [] =>
    if bzero Np then some true
    else if e.nodes.all (fun n ↦ decide (n ∈ (mkE t r Np Dp).nodes)) then D (mkE t r Np Dp)
    else none
  | Np, Dp, s :: rest =>
    if idOK A η Np Dp s && facsOK e t η s.vf s.V && facsOK e t η s.df s.D then
      chainP D e t r A η s.N s.D rest
    else none

section Chain

variable {K F : Type} [Field K] [Field F] [Algebra K F] [Differential K] [Differential F]
  [DifferentialAlgebra K F] [CharZero K] [CharZero F]

lemma val_mkE (x : F) (ρ : UE → F) (t r : UE) (N D : BP) :
    UE.val x ρ (mkE t r N D) =
      bev x (UE.val x ρ t) N * (bev x (UE.val x ρ t) D)⁻¹ * UE.val x ρ r := by
  simp only [mkE, UE.val, val_bUE]

/-- **One step in values**: under the identity and the nonzero factors,
`(Np/Dp) θ = ((U/V) θ)′ + (N/D) θ`. -/
lemma step_val (x T θ : F) (hx : x′ = 1) (η : CPoly ℚ) (hT : T′ = P x η * T) (A : BP)
    (hθ : θ * θ = bev x T A) (Np Dp : BP) (s : HSt) (hid : idOK A η Np Dp s = true)
    (hv : bev x T s.V ≠ 0) (hdp : bev x T Dp ≠ 0) (hdn : bev x T s.D ≠ 0) :
    bev x T Np * (bev x T Dp)⁻¹ * θ =
      (bev x T s.U * (bev x T s.V)⁻¹ * θ)′ + bev x T s.N * (bev x T s.D)⁻¹ * θ := by
  have hw : bev x T s.U * (bev x T s.V)⁻¹ * bev x T s.V = bev x T s.U := by
    rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
  have hw' : (bev x T s.U * (bev x T s.V)⁻¹)′ * bev x T s.V +
      bev x T s.U * (bev x T s.V)⁻¹ * bev x T (bder η s.V) = bev x T (bder η s.U) := by
    have := congrArg (fun z : F ↦ z′) hw
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, bev_der x T hx η hT,
      bev_der x T hx η hT] at this
    linear_combination this
  have hθ' : θ′ * θ + θ * θ′ = bev x T (bder η A) := by
    have := congrArg (fun z : F ↦ z′) hθ
    rw [Derivation.leibniz, bev_der x T hx η hT] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  have hθ0 : θ = 0 → θ′ = 0 := fun h0 ↦ by rw [h0, map_zero]
  simp only [idOK] at hid
  have hid' := bev_eq_of_zero x T _ _ hid
  simp only [bev_add, bev_mul, bev_sc, bev_neg, P_cst] at hid'
  push_cast at hid'
  have key := step_alg θ θ′ (bev x T A) (bev x T (bder η A)) (bev x T s.U)
    (bev x T (bder η s.U)) (bev x T s.V) (bev x T (bder η s.V))
    (bev x T s.U * (bev x T s.V)⁻¹) (bev x T s.U * (bev x T s.V)⁻¹)′ (bev x T Np)
    (bev x T Dp) (bev x T s.N) (bev x T s.D) hθ hθ' hθ0 hv hdp hdn hw hw'
    (by linear_combination hid')
  have hd := Derivation.leibniz (Differential.deriv (R := F))
    (bev x T s.U * (bev x T s.V)⁻¹) θ
  rw [key, hd, smul_eq_mul, smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
-- the induction
/-- **The chain is correct**, from the facts on the nodes `t` (`T′ = η T`) and `r` (`r² = A`). -/
theorem chainP_spec (D : UE → Option Bool) (hD : UOK D) (hC : ∀ c : K, c′ = 0)
    (hconst : ∀ z : F, z′ = 0 → z ∈ Set.range (algebraMap K F))
    (x : F) (ρ : UE → F) (hx : x′ = 1) (e t r : UE) (hR : Realizes x ρ e) (hG : Gen K x ρ e)
    (ht : t ∈ e.nodes) (hr : r ∈ e.nodes) (A : BP) (η : CPoly ℚ)
    (hθ : UE.val x ρ r * UE.val x ρ r = bev x (UE.val x ρ t) A)
    (hT : (UE.val x ρ t)′ = P x η * UE.val x ρ t) :
    ∀ (L : List HSt) (Np Dp : BP) (ans : Bool), bev x (UE.val x ρ t) Dp ≠ 0 →
      chainP D e t r A η Np Dp L = some ans →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ (mkE t r Np Dp)))
  | [], Np, Dp, ans, _, h => by
    unfold chainP at h
    split_ifs at h with hz hn
    · obtain rfl := Option.some.inj h
      rw [val_mkE, bev_zero x _ Np hz, zero_mul, zero_mul]
      have h0 := hasElementaryIntegral_of_deriv (0 : F)
      rw [map_zero] at h0
      exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
    · simp only [List.all_eq_true, decide_eq_true_eq] at hn
      have hsub : ∀ n ∈ (mkE t r Np Dp).nodes, n ∈ e.nodes := fun n hn' ↦ by
        rcases nodes_mkE t r Np Dp n hn' with h' | h'
        · exact nodes_sub e t ht n h'
        · exact nodes_sub e r hr n h'
      have hG' : Gen K x ρ (mkE t r Np Dp) := fun z ↦
        IntermediateField.adjoin.mono K _ _
          (Set.insert_subset_insert (Set.image_mono fun s hs ↦ hn s hs)) (hG z)
      exact hD _ ans h K F hC hconst x ρ hx (RTX.realizes_of_sub x ρ hsub hR) hG'
  | s :: rest, Np, Dp, ans, hDp, h => by
    unfold chainP at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hid, hV⟩, hDn⟩ := hc
    have hv := facsOK_ne hC x ρ hx e t hR η hT s.vf s.V hV
    have hdn := facsOK_ne hC x ρ hx e t hR η hT s.df s.D hDn
    have ih := chainP_spec D hD hC hconst x ρ hx e t r hR hG ht hr A η hθ hT rest s.N s.D ans
      hdn h
    have heq : UE.val x ρ (mkE t r Np Dp) =
        (UE.val x ρ (mkE t r s.U s.V))′ + UE.val x ρ (mkE t r s.N s.D) := by
      simp only [val_mkE]
      exact step_val x _ _ hx η hT A hθ Np Dp s hid hv hDp hdn
    rw [ih, heq]
    constructor
    · intro he
      exact (hasElementaryIntegral_of_deriv _).add he
    · intro he
      have : UE.val x ρ (mkE t r s.N s.D) =
          ((UE.val x ρ (mkE t r s.U s.V))′ + UE.val x ρ (mkE t r s.N s.D)) -
            (UE.val x ρ (mkE t r s.U s.V))′ := by ring
      rw [this]
      exact he.sub (hasElementaryIntegral_of_deriv _)

end Chain

/-! ### The decision -/

/-- **The Hermite steps checked as polynomial identities**: `t = exp g` (`g` a polynomial in
`x`), `r = √a` with `a` read exactly by `bOf`, the link `e = (N₀/D₀) r` by `zeroNF`, the factors
of `D₀`, then the chain. -/
def hermP (D : UE → Option Bool) (t r : UE) (Np Dp : BP) (d0f : List Fac) (L : List HSt)
    (e : UE) : Option Bool :=
  match t, r with
  | .exp g, .root 2 aU =>
    match polyOf g, bOf (.exp g) aU with
    | some gp, some A =>
      if decide (UE.exp g ∈ e.nodes) && decide (UE.root 2 aU ∈ e.nodes) &&
          facsOK e (.exp g) (CPoly.deriv gp) d0f Dp &&
          REL.zeroNF e (.add e (.neg (mkE (.exp g) (.root 2 aU) Np Dp))) then
        chainP D e (.exp g) (.root 2 aU) A (CPoly.deriv gp) Np Dp L
      else none
    | _, _ => none
  | _, _ => none

set_option maxHeartbeats 1600000 in
-- the facts on the nodes
/-- **`hermP` is correct** for every correct `D` and every proposal. -/
theorem hermP_ok (D : UE → Option Bool) (hD : UOK D) (t r : UE) (Np Dp : BP) (d0f : List Fac)
    (L : List HSt) : UOK (hermP D t r Np Dp d0f L) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold hermP at h
  split at h
  · rename_i g aU
    split at h
    · rename_i gp A hgp hA
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨ht, hr⟩, hf0⟩, hz⟩ := hc
      have hT : (UE.val x ρ (.exp g))′ = P x (CPoly.deriv gp) * UE.val x ρ (.exp g) := by
        have h1 := (hR.2.1 g ht).1
        simp only [UE.val] at h1 ⊢
        rw [h1, polyOf_val x ρ g gp hgp, P_deriv x hx]
      have hθ : UE.val x ρ (.root 2 aU) * UE.val x ρ (.root 2 aU) =
          bev x (UE.val x ρ (.exp g)) A := by
        have h1 := hR.1 2 aU hr
        simp only [UE.val] at h1 ⊢
        rw [← pow_two, h1]
        exact val_bOf x ρ (.exp g) aU A hA
      have hDp := facsOK_ne hC x ρ hx e (.exp g) hR (CPoly.deriv gp) hT d0f Dp hf0
      have key := chainP_spec D hD hC hconst x ρ hx e (.exp g) (.root 2 aU) hR hG ht hr A
        (CPoly.deriv gp) hθ hT L Np Dp ans hDp h
      have h0 := REL.zeroNF_val x ρ e _ hR hx hz
      simp only [UE.val] at h0
      have hv : UE.val x ρ e = UE.val x ρ (mkE (.exp g) (.root 2 aU) Np Dp) := by
        linear_combination h0
      rw [hv]
      exact key
    · cases h
  · cases h

end HP

/-! ### The proposal (untrusted) -/

namespace HP

open TW HM

/-- `p/(T − c)` when the division is exact (synthetic division from the top). -/
def bdivLin (c : ℚ) (p : BP) : Option BP :=
  match p.reverse with
  | [] => some []
  | an :: rest =>
    let st := rest.foldl (fun (st : BP × CPoly ℚ) a ↦
      (st.2 :: st.1, CPoly.add a (CPoly.smul c st.2))) ([], an)
    if CPoly.isZero st.2 then some st.1 else none

/-- Without the zero coefficients at the top. -/
def btrim (p : BP) : BP := ((p.map CPoly.trim).reverse.dropWhile List.isEmpty).reverse

/-- The factors `T − c` of `D` divided out (at most `fuel` times). -/
def stripLin (c : ℚ) : ℕ → BP → ℕ × BP
  | 0, D => (0, D)
  | fuel + 1, D =>
    if (btrim D).length ≤ 1 then (0, D) else
    match bdivLin c (btrim D) with
    | some q => let r := stripLin c fuel q; (r.1 + 1, r.2)
    | none => (0, D)

/-- **The factors of a denominator**: `T − c` for the constants `c` of `cs`, the rest a
polynomial in `x` or a factor to test. -/
def facOf (cs : List ℚ) (D : BP) : List Fac :=
  let res := cs.foldl (fun (acc : List Fac × BP) c ↦ if c = 0 then acc else
      let r := stripLin c (acc.2.length + 1) acc.2
      (acc.1 ++ List.replicate r.1 (Fac.lin c), r.2)) ([], btrim D)
  let R := btrim res.2
  res.1 ++ (if R.length ≤ 1 then [Fac.px (R.headD [])] else [Fac.gen R])

/-- `(T − c)ᵏ`. -/
def linPowB (c : ℚ) (k : ℕ) : BP := (List.range k).foldl (fun acc _ ↦ bmul [[-c], [1]] acc) [[1]]

/-- A polynomial over `ℚ(x)` as `N̂/L`, `N̂` over `ℚ[x]`. -/
def tpToB (N : TP) : BP × CPoly ℚ :=
  let L := N.foldl (fun acc a ↦ HM.lcmQ acc a.den) [1]
  (N.map fun a ↦ CPoly.mul a.num (Curves.MT.Front.KS.qdiv L a.den), L)

/-- `N/D` over `ℚ(x)` as `(L_D N̂)/(L_N D̂)`: the numerator, the denominator, `L_N`, `D̂`. -/
def ndToB (N D : TP) : BP × BP × CPoly ℚ × BP :=
  let n := tpToB N
  let d := tpToB D
  (bsc d.2 n.1, bsc n.2 d.1, n.2, d.1)

/-- **The proposal**: as `HM.hermPropS` (the steps of `HM.stepsS`), the data of `hermP`: the
node `T`, the root, `N₀`, `D₀` and its factors, the steps. -/
def hpProp (e : UE) : Option (UE × UE × BP × BP × List Fac × List HSt) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    let r := UE.root 2 aU
    match toEEt aU, toSEr r e, toEEr r e with
    | some ae, some se, some ey =>
      match (EE.add ae ey).nodesOf with
      | [.exp g] => do
        let tU ← e.nodes.find? fun s ↦ match s with
          | .exp _ => true
          | _ => false
        let T := EE.exp g
        let e01 := se.split ae
        if e01.1 ≠ EE.cst 0 then none
        let nd ← eeToT T e01.2
        let D0 := tpTrim nd.2
        if (tpTrim nd.2).length > 12 then none
        if !(dblGate D0) then none
        let ad ← eeToT T ae
        let gd ← eeToT T g
        let ad2 := tpTrim ad.2
        if ad2.length ≠ 1 then none
        let A := tpScale (tget ad2 0).inv (tpTrim ad.1)
        let g1 := tpTrim gd.1
        let g2 := tpTrim gd.2
        if g1.length > 1 ∨ g2.length ≠ 1 then none
        if A.length > 12 then none
        let η := qfDer (QF.mul (tget g1 0) (tget g2 0).inv)
        let DA := tpAdd (A.map qfDer) (tpMul [QF.zero, η] (tpDeriv A))
        let cs := rootCands D0
        let r0 := cancelLin cs (tpTrim nd.1) D0
        let r0 := cancelA A r0.1 r0.2
        let r0 := monicND r0.1 r0.2
        let acc ← HM.stepsS A DA η 6 r0.1 r0.2 []
        let d0 := ndToB r0.1 r0.2
        let sts := acc.reverse.map fun (st : QF × ℚ × ℕ × TP × TP) ↦
          let d := ndToB st.2.2.2.1 st.2.2.2.2
          ({ U := [st.1.num], V := bsc st.1.den (linPowB st.2.1 st.2.2.1),
             vf := Fac.px st.1.den :: List.replicate st.2.2.1 (Fac.lin st.2.1),
             N := d.1, D := d.2.1, df := Fac.px d.2.2.1 :: facOf cs d.2.2.2 } : HSt)
        pure (tU, r, d0.1, d0.2.1, Fac.px d0.2.2.1 :: facOf cs d0.2.2.2, sts)
      | _ => none
    | _, _, _ => none
  | _ => none

end HP

/-! ### The decider -/

/-- **Multiple poles by Hermite steps checked as polynomial identities** (`HP.hpProp`,
`HP.hermP`), the remainder decided by `relDHQ b`. -/
def uDecideHP (b e : UE) : Option Bool :=
  (HP.hpProp e).bind fun p ↦
    HP.hermP (relDHQ b) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 e

theorem uDecideHP_ok (b : UE) : UOK (uDecideHP b) := by
  intro e ans h
  obtain ⟨p, -, hp⟩ := Option.bind_eq_some_iff.mp h
  exact HP.hermP_ok (relDHQ b) (relDHQ_ok b) _ _ _ _ _ _ e ans hp

/-- **`uDecideHP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideHP_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (b e : UE)
    (ans : Bool) (h : uDecideHP b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideHP_ok b e ans h Kc E hC hconst x ρ hx hR hG

end Uni
