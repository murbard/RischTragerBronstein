import RischTragerBronstein.Mixed.AsinRSCore
import RischTragerBronstein.Mixed.UnifiedAsinTX
import RischTragerBronstein.Mixed.UnifiedSplitNP

/-!
# A double pole at `t = −β` over two arcsines and an exponential (#823)

`(θ₃³/B)′ − 2θ₂′θ₃³/B²`, `B = exp(2x + 1) + asin(x/2)`, `θ₃ = asin(x/3)`, beside the exact derivative
of `x/atan(√(x − 2))`: after the split of `SPX` (the terms with an exponential inside a denominator),
the two real branches of the syntactic forms of `√(1 − x²/4)`, `√(1 − x²/9)` (`brFind2`), the first
conic read on a line and the second radical normalized (`asnDC`, `RNG.rnRun`, as `asnTX`), the
integrand is a rational function of the top arctangent `t` over `F(τ)(b)`, `F = ℚ(w, y)`, with a
double pole at `t = −β`, `β ∈ F[τ, τ⁻¹]`.

* **The reading** (`RS.rev`, `RS.decomp`, untrusted): `e = N/Bᵐ` (`N` a polynomial in `b`, `t`
  over `F[τ, τ⁻¹]`, `B = t + β` from a sum of the integrand), the factors `B` of the inverted
  subterms stripped by synthetic division; then `N` expanded at `t = −β`:
  `e = P(t) + a₂/B² + a₁/B`. `N = a₁ δ² + a₂′ δ − a₂ δ′` (`δ = η_t + β′`) formally (`RS.numN`).
* **The checks** (`rsCore`): the data of `TX.tx2Core` (the curve, the two primitives, the
  exponential); `e ≡ P + a₂/(B·B) + a₁/B` and `a₁ D² + a₂′ D − a₂ D′ ≡ ∑ n_k bᵏ` by zero tests in
  the normal forms with two levels of elimination (`zeroTK`, `D = (t + β)′`, the derivatives by
  `dUE`); the nodes of the parts; a power `k₀ ≥ 1` of `b` whose coefficient, a Laurent polynomial
  in `τ`, has a nonzero coefficient in `ℚ(w)` or `ℚ(w) y`.
* **`rsCore_spec`**: then `∫ e` is not elementary (`RSC.rs_not_elem`).
* `rsD` (both orders of the arctangents, the candidates `β`), `rsD₁ = asnDC (RNG.rnRun (dzRun rsD))`,
  `rsSpx = SPX.spx plans rsD₁ spxD₂`, `rsB` (the real branches of `brFind2`, or of `brFind`):
  `rsB_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RS


open UE TP XP TX CPoly

/-! ### Rational functions `N/Bᵐ` in the top arctangent (untrusted) -/

/-- The terms of `t`-degree `j`, with the `t`-degree set to `0`. -/
def tPart (R : XPol) (j : ℕ) : XPol :=
  (R.filter fun t ↦ t.1.1.2 == j).map fun t ↦ (((t.1.1.1, 0), t.1.2), t.2)

def tShift (R : XPol) (d : ℕ) : XPol := R.map fun t ↦ (((t.1.1.1, t.1.1.2 + d), t.1.2), t.2)

def tDeg (R : XPol) : ℕ := R.foldl (fun m t ↦ max m t.1.1.2) 0

/-- `B = t + β`. -/
def bPol (β : XPol) : XPol := xadd [(((0, 1), 0), feC 1)] β

def bPow (P : CPoly ℚ) (β : XPol) : ℕ → XPol
  | 0 => [(((0, 0), 0), feC 1)]
  | n + 1 => xmul P (bPow P β n) (bPol β)

/-- `N = Q (t + β) + r`, `r` free of `t` (synthetic division). -/
def divB (P : CPoly ℚ) (β : XPol) (N : XPol) : XPol × XPol :=
  let d := tDeg N
  if d = 0 then ([], N) else
  -- q_{d-1} = N_d, q_{j-1} = N_j - β q_j
  let step : ℕ → XPol → XPol × XPol := fun j qj ↦
    let qj1 := xadd (tPart N j) (xneg (xmul P β qj))
    (qj1, tShift qj1 (j - 1))
  let init := tPart N d
  let rec go : ℕ → XPol → XPol → XPol × XPol
    | 0, qj, Q => (Q, xadd (tPart N 0) (xneg (xmul P β qj)))
    | j + 1, qj, Q =>
      let r := step (j + 1) qj
      go j r.1 (xadd Q r.2)
  go (d - 1) init (tShift init (d - 1))

/-- `N/Bᵐ`. -/
abbrev RQ := XPol × ℕ

/-- A monomial `c τᵏ` and its inverse. -/
def monoInv (P : CPoly ℚ) (N : XPol) : Option XPol :=
  match N with
  | [(((0, 0), k), c)] => (feInv P c).map fun i ↦ [(((0, 0), -k), i)]
  | _ => none

/-- Strip the factors `B` of `N`. -/
def stripB (P : CPoly ℚ) (β : XPol) : ℕ → XPol → ℕ → Option (XPol × ℕ)
  | 0, _, _ => none
  | fuel + 1, N, j =>
    if tDeg N = 0 then some (N, j) else
    let qr := divB P β N
    if qr.2.isEmpty then stripB P β fuel qr.1 (j + 1) else none

def rev (P : CPoly ℚ) (yN bN tN τN : UE) (β : XPol) : UE → Option RQ
  | .x => some ([(((0, 0), 0), (([0, 1], [1]), rfC 0))], 0)
  | .cst q => some (if q = 0 then [] else [(((0, 0), 0), feC q)], 0)
  | .add a b => do
    let r ← rev P yN bN tN τN β a
    let s ← rev P yN bN tN τN β b
    let m := max r.2 s.2
    pure (xadd (xmul P r.1 (bPow P β (m - r.2))) (xmul P s.1 (bPow P β (m - s.2))), m)
  | .mul a b => do
    let r ← rev P yN bN tN τN β a
    let s ← rev P yN bN tN τN β b
    pure (xmul P r.1 s.1, r.2 + s.2)
  | .neg a => (rev P yN bN tN τN β a).map fun r ↦ (xneg r.1, r.2)
  | .inv a => do
    let r ← rev P yN bN tN τN β a
    let sj ← stripB P β 8 r.1 0
    let i ← monoInv P sj.1
    pure (xmul P i (bPow P β r.2), sj.2)
  | .root n a => if UE.root n a = yN then some ([(((0, 0), 0), (rfC 0, rfC 1))], 0) else none
  | .atan a =>
    if UE.atan a = bN then some ([(((1, 0), 0), feC 1)], 0)
    else if UE.atan a = tN then some ([(((0, 1), 0), feC 1)], 0) else none
  | .exp a => if UE.exp a = τN then some ([(((0, 0), 1), feC 1)], 0) else none
  | .log _ => none

/-- The candidates `β` for `B = t + β`: sums with one term `c t` (`c ∈ ℚ`) and the others free of
`t` and `b`. -/
def bCands (P : CPoly ℚ) (yN bN tN τN : UE) : UE → List XPol
  | .add a b =>
    let here : List XPol := match xev P yN bN tN τN (.add a b) with
      | some R =>
        let tt := R.filter fun t ↦ t.1.1 != (0, 0)
        match tt with
        | [(((0, 1), 0), c)] =>
          if TP.rfZ c.2 && trim c.1.2 == [1] && (trim c.1.1).length == 1 then
            let cq := (trim c.1.1).headD 1
            let β := (R.filter fun t ↦ t.1.1 == (0, 0)).map fun t ↦ (t.1, feSc (1 / cq) t.2)
            if β.isEmpty then [] else [β]
          else []
        | _ => []
      | none => []
    here ++ bCands P yN bN tN τN a ++ bCands P yN bN tN τN b
  | .mul a b => bCands P yN bN tN τN a ++ bCands P yN bN tN τN b
  | .neg a => bCands P yN bN tN τN a
  | .inv a => bCands P yN bN tN τN a
  | _ => []

/-- The decomposition `e = P(t) + a₂/B² + a₁/B`. -/
structure Dec where
  β : XPol
  Pp : XPol
  a2 : XPol
  a1 : XPol

def decomp (P : CPoly ℚ) (yN bN tN τN : UE) (β : XPol) (e : UE) : Option Dec := do
  let r ← rev P yN bN tN τN β e
  if r.2 = 1 then
    let qr := divB P β r.1
    pure ⟨β, qr.1, [], qr.2⟩
  else if r.2 = 2 then
    let qr := divB P β r.1
    let qr2 := divB P β qr.1
    pure ⟨β, qr2.1, qr.2, qr2.2⟩
  else none

/-- `N = a₁ δ² + a₂′ δ − a₂ δ′`, `δ = η_t + β′`. -/
def numN (P : CPoly ℚ) (ηb ηt ητ : FE) (d : Dec) : XPol :=
  let δ := xadd [(((0, 0), 0), ηt)] (xder P ηb ηt ητ d.β)
  let dδ := xder P ηb ηt ητ δ
  let da2 := xder P ηb ηt ητ d.a2
  xadd (xadd (xmul P d.a1 (xmul P δ δ)) (xmul P da2 δ)) (xneg (xmul P d.a2 dδ))


/-! ### Back to expressions -/

def zeroTK (k : ℕ) (ctx u : UE) : Bool :=
  match AX.nfK k (AX.fList ctx 2) ctx (sInv u) with
  | some r => decide (r.1 = [])
  | none => false

def bxUE (tN : UE) (βx : UE) : UE := .add tN βx

/-- `P + a₂/(B·B) + a₁/B`. -/
def rUE (Px a2x a1x Bx : UE) : UE := .add (.add Px (.mul a2x (.inv (.mul Bx Bx)))) (.mul a1x (.inv Bx))

/-- `∑ᵢ (L_i/τⁿ) bⁱ`. -/
def nUE (yN bN τN : UE) (n : ℕ) (NL : List (ℕ × List (ℕ × FE))) : UE :=
  NL.foldl (fun acc t ↦ .add acc (.mul (.mul (lUE yN τN t.2) (.inv (powUE τN n))) (powUE bN t.1)))
    (.cst 0)

/-- `a₁ D² + a₂′ D − a₂ D′ − N`. -/
def idUE (a1x a2x Dx dA dD Nx : UE) : UE :=
  .add (.add (.add (.mul a1x (.mul Dx Dx)) (.mul dA Dx)) (.neg (.mul a2x dD))) (.neg Nx)

/-- The groups of `N` by the power of `b`. -/
def nGroups (N : XPol) (n : ℕ) : List (ℕ × List (ℕ × FE)) :=
  (groupR N n).map fun t ↦ (t.1.1, t.2)

def fNZ (c : FE) : Bool := (!isZero c.1.1 && !isZero c.1.2) || (!isZero c.2.1 && !isZero c.2.2)


/-! ### Semantics of the checks -/

lemma zeroTK_val {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (k : ℕ) (ctx u : UE) (hR : Realizes x ρ ctx) (hx : x′ = 1) (h : zeroTK k ctx u = true) :
    UE.val x ρ u = 0 := by
  unfold zeroTK at h
  split at h
  · rename_i r hr
    simp only [decide_eq_true_eq] at h
    have hfl := AX.fList_ok x ρ ctx hR hx 2
    have hcl := AX.pev_clE x ρ ctx hR hx
    have hX := AX.nzT_ne x ρ ctx hR hx _ hfl k
    have hsm := AX.smE_ok x ρ ctx hR hx _ hfl
    obtain ⟨-, v⟩ := AX.nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
    rw [val_sInv] at v
    rw [v, AX.ev, h, LD.pev_nil, zero_mul]
  · cases h

/-- The group of the power `k` of `b`. -/
def lgetL (R : List (ℕ × List (ℕ × FE))) (k : ℕ) : List (ℕ × FE) :=
  ((R.find? fun t ↦ t.1 == k).map (·.2)).getD []

lemma sum_keysL {M : Type*} [AddCommMonoid M] (g : ℕ → List (ℕ × FE) → M) :
    ∀ R : List (ℕ × List (ℕ × FE)), (R.map (·.1)).Nodup →
      (R.map fun t ↦ g t.1 t.2).sum = ∑ k ∈ (R.map (·.1)).toFinset, g k (lgetL R k)
  | [], _ => by simp
  | t :: R, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), sum_keysL g R hnd.2]
    have h1 : lgetL (t :: R) t.1 = t.2 := by simp [lgetL]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≠ t.1 := fun h ↦ hnd.1 (by rw [← h]; simpa using hk)
    have h2 : lgetL (t :: R) k = lgetL R k := by
      simp only [lgetL, List.find?_cons]
      rw [show (t.1 == k) = false from by simpa using Ne.symm hk']
    rw [h2]

lemma lgetL_mem : ∀ (R : List (ℕ × List (ℕ × FE))) (k : ℕ), k ∈ R.map (·.1) →
    (k, lgetL R k) ∈ R
  | [], k, h => by simp at h
  | t :: R, k, h => by
    by_cases hk : t.1 = k
    · have : lgetL (t :: R) k = t.2 := by simp [lgetL, hk]
      rw [this, ← hk]
      exact List.mem_cons_self
    · have h2 : lgetL (t :: R) k = lgetL R k := by
        simp only [lgetL, List.find?_cons]
        rw [show (t.1 == k) = false from by simpa using hk]
      rw [h2]
      refine List.mem_cons_of_mem _ (lgetL_mem R k ?_)
      rw [List.map_cons, List.mem_cons] at h
      exact h.resolve_left (Ne.symm hk)

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma val_nUE_aux (yN bN τN : UE) (n : ℕ) : ∀ (R : List (ℕ × List (ℕ × FE))) (acc : UE),
    UE.val x ρ (R.foldl (fun acc t ↦ .add acc (.mul (.mul (lUE yN τN t.2) (.inv (powUE τN n)))
      (powUE bN t.1))) acc) =
    UE.val x ρ acc + (R.map fun t ↦ UE.val x ρ (lUE yN τN t.2) * (UE.val x ρ τN ^ n)⁻¹ *
      UE.val x ρ bN ^ t.1).sum
  | [], acc => by simp
  | t :: R, acc => by
    rw [List.foldl_cons, val_nUE_aux yN bN τN n R, List.map_cons, List.sum_cons]
    simp only [UE.val, TP.val_powUE]
    ring

lemma val_nUE (yN bN τN : UE) (n : ℕ) (R : List (ℕ × List (ℕ × FE))) :
    UE.val x ρ (nUE yN bN τN n R) = (R.map fun t ↦ UE.val x ρ (lUE yN τN t.2) *
      (UE.val x ρ τN ^ n)⁻¹ * UE.val x ρ bN ^ t.1).sum := by
  rw [nUE, val_nUE_aux]
  simp [UE.val]

end Val

/-! ### The checks -/

/-- **The checks of the answer *not elementary*** (right-nested): the data of `tx2Core`, the
reading `e ≡ P + a₂/B² + a₁/B`, the identity `a₁ D² + a₂′ D − a₂ D′ ≡ ∑ n_k bᵏ`, the coefficient
`n_{k₀}` (`k₀ ≥ 1`) with a nonzero coefficient. -/
def rsCore (d : TXD) (ev : Bool) (e : UE) (Pn : ℕ) (PG : List ((ℕ × ℕ) × List (ℕ × FE)))
    (a2x a1x βx Dx dA dD : UE) (nn : ℕ) (NL : List (ℕ × List (ℕ × FE))) (k0 : ℕ) : Bool :=
  let yN := UE.root 2 d.a
  let τN := UE.exp d.g
  let bN := if ev then UE.atan d.ue else UE.atan d.uo
  let tN := if ev then UE.atan d.uo else UE.atan d.ue
  let re := d.ηe.1.1
  let se := d.ηe.1.2
  let od := oData d.ηo.2 d.P
  let fl := AX.fList e 2
  e.nodes.all (fun m ↦ decide (m = yN ∨ m = UE.atan d.ue ∨ m = UE.atan d.uo ∨ m = τN)) &&
  (decide (polyOf d.a = some d.P) && (squarefreeCheck d.P && (decide (1 < (trim d.P).length) &&
  (primChk true d.ue re se && (squarefreeCheck se && (!isZero re &&
  (decide ((trim re).length < (trim se).length) &&
  (decide (UE.atan d.ue ∈ e.nodes) && (decide (UE.atan d.uo ∈ e.nodes) &&
  (decide (yN ∈ e.nodes) && (decide (τN ∈ e.nodes) &&
  (tpChkG fl e (.mul (rfUE (od.1, mul od.2.1 od.2.2)) (.inv yN)) (.atan d.uo) (.cst 0) &&
  (!isZero od.1 && (squarefreeCheck od.2.1 && (decide (1 < (trim od.2.1).length) &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.2.2 && (Tower.Tower2Spec.coprimeCheck od.2.1 od.1 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 d.P && (!isZero od.2.2 &&
  (TX.gChk d.g d.Gn d.Gd && (!isZero d.Gn && (!isZero d.Gd &&
  (Tower.Tower2Spec.coprimeCheck d.Gn d.Gd && (hyperexpMonomialCheck d.Gn d.Gd d.μ &&
  (TX.gOK yN τN PG &&
  (βx.nodes.all (fun m ↦ decide (m = yN ∨ m = τN)) &&
  (a1x.nodes.all (fun m ↦ decide (m = yN ∨ m = τN ∨ m = bN)) &&
  (a2x.nodes.all (fun m ↦ decide (m = yN ∨ m = τN ∨ m = bN)) &&
  (zeroTK 2 e (.add e (.neg (rUE (TX.gUE yN bN tN τN Pn PG) a2x a1x (bxUE tN βx)))) &&
  ((bxUE tN βx).nodes.all (fun m ↦ decide (m ∈ e.nodes)) &&
  (a2x.nodes.all (fun m ↦ decide (m ∈ e.nodes)) &&
  (Dx.nodes.all (fun m ↦ decide (m ∈ e.nodes)) &&
  (decide (dUE (bxUE tN βx) = some Dx) && (decide (dUE a2x = some dA) &&
  (decide (dUE Dx = some dD) &&
  (zeroTK 2 e (idUE a1x a2x Dx dA dD (nUE yN bN τN nn NL)) &&
  ((NL.map (·.1)).Nodup && (NL.all (fun t ↦ (lUE yN τN t.2).nodes.all
    fun m ↦ decide (m = yN ∨ m = τN)) &&
  (decide (k0 ≠ 0) && (decide (k0 ∈ NL.map (·.1)) &&
  (((lgetL NL k0).map (·.1)).Nodup &&
  (lgetL NL k0).any fun t ↦ fNZ t.2)))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- **The answer *not elementary* is correct**, by `RSC.rs_not_elem`. -/
theorem rsCore_spec (d : TXD) (ev : Bool) (e : UE) (Pn : ℕ)
    (PG : List ((ℕ × ℕ) × List (ℕ × FE))) (a2x a1x βx Dx dA dD : UE) (nn : ℕ)
    (NL : List (ℕ × List (ℕ × FE))) (k0 : ℕ)
    (h : rsCore d ev e Pn PG a2x a1x βx Dx dA dD nn NL k0 = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ¬HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold rsCore at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨hnodes, hPa, hPsq, hPlen, hpc, hsesq, hre0, hrese, hmemE, hmemO, hmemY, hmemT, hchkO,
    hqn0, hmqsq, hmqlen, hc1, hc2, hc3, hMq0, hgchk, hGn0, hGd0, hGcop, hGcert, hgok, hβn, ha1n,
    ha2n, hz1, hBn, ha2e, hDn, hD, hdA, hdD, hz2, hNnd, hNn, hk00, hk0, hL0nd,
    ⟨tk, htk, hkey⟩⟩ := h
  set y := ρ (UE.root 2 d.a) with hydef
  set θe := ρ (UE.atan d.ue) with hθedef
  set θo := ρ (UE.atan d.uo) with hθodef
  set τ := ρ (UE.exp d.g) with hτdef
  set re := d.ηe.1.1 with hredef
  set se := d.ηe.1.2 with hsedef
  set qn := (oData d.ηo.2 d.P).1 with hqndef
  set mq := (oData d.ηo.2 d.P).2.1 with hmqdef
  set Mq := (oData d.ηo.2 d.P).2.2 with hMqdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnzQ : ∀ q : CPoly ℚ, toPoly q ≠ 0 → isZero q = false := fun q hq ↦ by
    rcases h0 : isZero q
    · rfl
    · exact absurd ((isZero_iff q).mp h0) hq
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hdeg0 : ∀ m : CPoly ℚ, 1 < (trim m).length → 0 < (toPoly m).natDegree := fun m hm ↦ by
    have htr : trim m ≠ [] := fun h0 ↦ by rw [h0] at hm; simp at hm
    have hL := length_trim htr
    omega
  have hsqP := squarefreeCheck_sound hPsq
  -- the radical
  have hy : y ^ 2 = aeval x (toPoly d.P) := (hR.1 2 d.a hmemY).trans (polyOf_val x ρ d.a d.P hPa)
  have hP0 : aeval x (toPoly d.P) ≠ 0 := hnzE d.P (hnzQ d.P hsqP.ne_zero)
  have hy0 : y ≠ 0 := fun h0 ↦ hP0 (by rw [← hy, h0]; ring)
  -- `θ_e`
  have hθe : θe′ = aeval x (toPoly re) / aeval x (toPoly se) :=
    prim_deriv true d.ue re se hpc hC x ρ hx e hR hmemE
  -- `θ_o`
  have hmqsq' := squarefreeCheck_sound hmqsq
  have hmqMq : aeval x (toPoly mq * toPoly Mq) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hnzE mq (hnzQ mq hmqsq'.ne_zero)) (hnzE Mq hMq0)
  obtain ⟨q, hq⟩ := tpChkG_val x ρ _ e _ _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkO
  simp only [UE.val, val_rfUE, toPoly_mul, Rat.cast_zero, add_zero] at hq
  rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul] at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at hq
    exact mul_ne_zero (div_ne_zero (hnzE qn hqn0) hmqMq) (inv_ne_zero hy0) hq
  have hθo : θo′ = ((q⁻¹ : ℚ) : E) * (aeval x (toPoly qn) / aeval x (toPoly mq * toPoly Mq)) / y := by
    have hq' : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    rw [← hθodef, ← hydef] at hq
    rw [map_mul]
    calc θo′ = ((q : E))⁻¹ * ((q : E) * θo′) := by rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
      _ = ((q : E))⁻¹ * (aeval x (toPoly qn) / (aeval x (toPoly mq) * aeval x (toPoly Mq)) *
          y⁻¹) := by rw [← hq, map_mul]
      _ = _ := by rw [Rat.cast_inv]; ring
  -- `τ`
  obtain ⟨hτ1, hτ0⟩ := hR.2.1 d.g hmemT
  have hτ : τ′ = aeval x (toPoly d.Gn) / aeval x (toPoly d.Gd) * τ := by
    unfold TX.gChk at hgchk
    split at hgchk
    · next gr hgr =>
      have hu := ratOf_val x ρ (fun q hq ↦ hnzE q hq) d.g gr hgr
      have hD0 : aeval x (toPoly gr.2) ≠ 0 := hnzE _ (ratOf_den d.g gr hgr)
      have hGd0' := hnzE _ hGd0
      have hdN : (aeval x (toPoly gr.1))′ = aeval x (toPoly (CPoly.deriv gr.1)) := by
        rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
      have hdD : (aeval x (toPoly gr.2))′ = aeval x (toPoly (CPoly.deriv gr.2)) := by
        rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
      have h1 := congrArg (aeval x) ((beq_iff _ _).mp hgchk)
      simp only [toPoly_mul, toPoly_sub, map_mul, map_sub] at h1
      have hgd : (UE.val x ρ d.g)′ = aeval x (toPoly d.Gn) / aeval x (toPoly d.Gd) := by
        rw [hu]
        change (aeval x (toPoly gr.1) / aeval x (toPoly gr.2))′ = _
        rw [Derivation.leibniz_div, hdN, hdD]
        simp only [smul_eq_mul]
        rw [eq_div_iff hGd0']
        field_simp
        first
        | linear_combination -h1
        | linear_combination h1
      rw [hτ1, hgd]
    · cases hgchk
  -- the field
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θe, θo, τ} : Set E) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes m hm with rfl | rfl | rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθedef])
      · exact subset_adjoin Kc _ (by simp [hθodef])
      · exact subset_adjoin Kc _ (by simp [hτdef])
  -- the names of the nodes
  set yN := UE.root 2 d.a with hyN
  set τN := UE.exp d.g with hτN
  set bN := if ev then UE.atan d.ue else UE.atan d.uo with hbN
  set tN := if ev then UE.atan d.uo else UE.atan d.ue with htN
  have hbv : UE.val x ρ bN = if ev then θe else θo := by rw [hbN]; cases ev <;> rfl
  have htv : UE.val x ρ tN = if ev then θo else θe := by rw [htN]; cases ev <;> rfl
  have hfl := AX.fList_ok x ρ e hR hx 2
  -- the reading `e = P + a₂/B² + a₁/B`
  have hv1 := zeroTK_val x ρ 2 e _ hR hx hz1
  simp only [UE.val, rUE, bxUE] at hv1
  unfold TX.gOK at hgok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgok
  obtain ⟨hndG, hgok⟩ := hgok
  set S := (PG.map (·.1)).toFinset with hSdef
  set c : ℕ × ℕ → E := fun k ↦ UE.val x ρ (lUE yN τN (TX.gget PG k)) * (τ ^ Pn)⁻¹ with hcdef
  have hvalP : UE.val x ρ (TX.gUE yN bN tN τN Pn PG) =
      ∑ k ∈ S, c k * (if ev then θe else θo) ^ k.1 * (if ev then θo else θe) ^ k.2 := by
    rw [TX.val_gUE, TX.sum_keysG (fun k L ↦ UE.val x ρ (lUE yN τN L) * (UE.val x ρ τN ^ Pn)⁻¹ *
      (UE.val x ρ bN ^ k.1 * UE.val x ρ tN ^ k.2)) PG hndG]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hbv, htv, show UE.val x ρ τN = τ from rfl]
    simp only [hcdef]
    ring
  set M : IntermediateField Kc E := adjoin Kc ({x, y, τ} : Set E) with hMdef
  have hxM : x ∈ M := subset_adjoin Kc _ (by simp)
  have hyM : y ∈ M := subset_adjoin Kc _ (by simp)
  have hτM : τ ∈ M := subset_adjoin Kc _ (by simp)
  have hc : ∀ k ∈ S, c k ∈ M := fun k hk ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    rw [hcdef]
    dsimp only
    rw [TX.gget_of_mem PG hndG t ht]
    refine mul_mem (UE.val_mem_of_nodes x ρ M hxM _ fun m hm ↦ ?_) (inv_mem (pow_mem hτM Pn))
    rcases (hgok t ht).2 m hm with rfl | rfl
    · exact hyM
    · exact hτM
  set Mb : IntermediateField Kc E :=
    adjoin Kc ({x, y, τ, if ev then θe else θo} : Set E) with hMbdef
  have hmemb : ∀ m : UE, (∀ n ∈ m.nodes, n = yN ∨ n = τN ∨ n = bN) → UE.val x ρ m ∈ Mb :=
    fun m hm ↦ UE.val_mem_of_nodes x ρ Mb (subset_adjoin Kc _ (by simp)) _ fun n hn ↦ by
      rcases hm n hn with rfl | rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hτdef])
      · rw [show ρ bN = UE.val x ρ bN by rw [hbN]; cases ev <;> rfl, hbv]
        exact subset_adjoin Kc _ (by simp)
  have hβ : UE.val x ρ βx ∈ M := UE.val_mem_of_nodes x ρ M hxM _ fun m hm ↦ by
    rcases hβn m hm with rfl | rfl
    · exact hyM
    · exact hτM
  have ha1 := hmemb a1x ha1n
  have ha2 := hmemb a2x ha2n
  -- `δ`, `N`
  have hDv : UE.val x ρ Dx = ((if ev then θo else θe) + UE.val x ρ βx)′ := by
    rw [dUE_val x ρ hR hx (bxUE tN βx) Dx hBn hD]
    simp only [bxUE, UE.val]
    rw [htv]
  have hdAv : UE.val x ρ dA = (UE.val x ρ a2x)′ := dUE_val x ρ hR hx a2x dA ha2e hdA
  have hdDv : UE.val x ρ dD = (UE.val x ρ Dx)′ := dUE_val x ρ hR hx Dx dD hDn hdD
  have hv2 := zeroTK_val x ρ 2 e _ hR hx hz2
  simp only [idUE, UE.val] at hv2
  rw [hdAv, hdDv, val_nUE, show UE.val x ρ τN = τ from rfl] at hv2
  set Tk := (NL.map (·.1)).toFinset with hTkdef
  set nk : ℕ → E := fun k ↦ UE.val x ρ (lUE yN τN (lgetL NL k)) * (τ ^ nn)⁻¹ with hnkdef
  rw [sum_keysL (fun k L ↦ UE.val x ρ (lUE yN τN L) * (τ ^ nn)⁻¹ *
    UE.val x ρ bN ^ k) NL hNnd, hbv] at hv2
  have hN : UE.val x ρ a1x * UE.val x ρ Dx ^ 2 + (UE.val x ρ a2x)′ * UE.val x ρ Dx -
      UE.val x ρ a2x * (UE.val x ρ Dx)′ = ∑ k ∈ Tk, nk k * (if ev then θe else θo) ^ k := by
    have e1 : ∑ k ∈ Tk, nk k * (if ev then θe else θo) ^ k = ∑ k ∈ Tk,
        UE.val x ρ (lUE yN τN (lgetL NL k)) * (τ ^ nn)⁻¹ * (if ev then θe else θo) ^ k := rfl
    rw [e1]
    linear_combination hv2
  have hnk : ∀ k ∈ Tk, nk k ∈ M := fun k hk ↦ by
    have hmem := lgetL_mem NL k (List.mem_toFinset.mp hk)
    refine mul_mem (UE.val_mem_of_nodes x ρ M hxM _ fun m hm ↦ ?_) (inv_mem (pow_mem hτM nn))
    rcases hNn _ hmem m hm with rfl | rfl
    · exact hyM
    · exact hτM
  -- the coefficient `n_{k₀}`
  set L0 := lgetL NL k0 with hL0
  set Tm := (L0.map (·.1)).toFinset with hTmdef
  set b0 : ℕ → E := fun m ↦ UE.val x ρ (rfUE (lgetN L0 m).1) with hb0def
  set b1 : ℕ → E := fun m ↦ UE.val x ρ (rfUE (lgetN L0 m).2) with hb1def
  have hnk0 : nk k0 = (∑ m ∈ Tm, (b0 m + b1 m * y) * τ ^ m) / τ ^ nn := by
    simp only [hnkdef, ← hL0]
    rw [val_lUE, sum_keysN (fun k cf ↦ UE.val x ρ (feUE yN cf) *
      UE.val x ρ τN ^ k) L0 hL0nd, div_eq_mul_inv]
    have hs : ∀ k ∈ Tm, UE.val x ρ (feUE yN (lgetN L0 k)) * UE.val x ρ τN ^ k =
        (b0 k + b1 k * y) * τ ^ k := fun k _ ↦ by rw [val_feUE]; rfl
    rw [Finset.sum_congr rfl hs]
  have hbm : ∀ m ∈ Tm, b0 m ∈ adjoin Kc ({x} : Set E) ∧ b1 m ∈ adjoin Kc ({x} : Set E) :=
    fun m _ ↦ by
      simp only [hb0def, hb1def, val_rfUE]
      exact ⟨div_mem (aeval_mem_adj x _) (aeval_mem_adj x _),
        div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)⟩
  have hget : lgetN L0 tk.1 = tk.2 := lgetN_of_mem L0 hL0nd tk htk
  have hm0 : tk.1 ∈ Tm := List.mem_toFinset.mpr (List.mem_map_of_mem htk)
  have hm0z : b0 tk.1 ≠ 0 ∨ b1 tk.1 ≠ 0 := by
    unfold fNZ at hkey
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hkey
    rcases hkey with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp only [hb0def, hget, val_rfUE]
      exact div_ne_zero (hnzE _ h1) (hnzE _ h2)
    · right
      simp only [hb1def, hget, val_rfUE]
      exact div_ne_zero (hnzE _ h1) (hnzE _ h2)
  -- the theorem
  have hval : UE.val x ρ e =
      ∑ k ∈ S, c k * (if ev then θe else θo) ^ k.1 * (if ev then θo else θe) ^ k.2 +
        UE.val x ρ a2x / ((if ev then θo else θe) + UE.val x ρ βx) ^ 2 +
        UE.val x ρ a1x / ((if ev then θo else θe) + UE.val x ρ βx) := by
    rw [← hvalP, ← htv, div_eq_mul_inv, div_eq_mul_inv, pow_two]
    linear_combination hv1
  rw [hval]
  exact RSC.rs_not_elem hC x y θe θo τ hx d.P hPsq hPlen hy (toPoly re) (toPoly se) hθe
    (squarefreeCheck_sound hsesq) (degree_lt_of_trim_length_lt hrese) (hnz0 re hre0)
    (toPoly qn) (toPoly mq) (toPoly Mq) q⁻¹ (inv_ne_zero hq0) hθo (hdeg0 mq hmqlen) hmqsq'
    (Tower.coprimeCheck_sound hc1) (Tower.coprimeCheck_sound hc2) (Tower.coprimeCheck_sound hc3)
    (hnz0 Mq hMq0) d.Gn d.Gd d.μ hτ0 hτ (hnz0 _ hGn0) (hnz0 _ hGd0)
    (Tower.coprimeCheck_sound hGcop) hGcert hgen ev S c hc (UE.val x ρ βx) (UE.val x ρ a1x)
    (UE.val x ρ a2x) (UE.val x ρ Dx) hβ ha1 ha2 hDv Tk nk hnk hN k0
    (List.mem_toFinset.mpr hk0) hk00 Tm b0 b1 hbm nn hnk0 tk.1 hm0 hm0z

/-! ### The decider -/

/-- The untrusted data for one candidate `β`. -/
def prep (d : TXD) (ev : Bool) (e : UE) (β : XPol) :
    Option (ℕ × List ((ℕ × ℕ) × List (ℕ × FE)) × UE × UE × UE × UE × UE × UE × ℕ ×
      List (ℕ × List (ℕ × FE)) × ℕ) := do
  let yN := UE.root 2 d.a
  let τN := UE.exp d.g
  let bN := if ev then UE.atan d.ue else UE.atan d.uo
  let tN := if ev then UE.atan d.uo else UE.atan d.ue
  let ηb := if ev then d.ηe else d.ηo
  let ηt := if ev then d.ηo else d.ηe
  let ητ : FE := ((d.Gn, d.Gd), rfC 0)
  let dc ← decomp d.P yN bN tN τN β e
  let N := numN d.P ηb ηt ητ dc
  let nn := shiftN N
  let NL := nGroups N nn
  let k0 ← (NL.find? fun t ↦ t.1 != 0 && t.2.any fun c ↦ fNZ c.2).map (·.1)
  let Pn := shiftN dc.Pp
  let PG := groupR dc.Pp Pn
  let βx := hUE yN bN tN τN β
  let a2x := hUE yN bN tN τN dc.a2
  let a1x := hUE yN bN tN τN dc.a1
  let Dx ← dUE (bxUE tN βx)
  let dA ← dUE a2x
  let dD ← dUE Dx
  pure (Pn, PG, a2x, a1x, βx, Dx, dA, dD, nn, NL, k0)

/-- One candidate: the data checked by `rsCore`. -/
def rsTry (d : TXD) (ev : Bool) (e : UE) (β : XPol) : Option Bool :=
  match prep d ev e β with
  | some (Pn, PG, a2x, a1x, βx, Dx, dA, dD, nn, NL, k0) =>
    if rsCore d ev e Pn PG a2x a1x βx Dx dA dD nn NL k0 then some false else none
  | none => none

lemma rsTry_ok (d : TXD) (ev : Bool) (β : XPol) : UOK (fun e ↦ rsTry d ev e β) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  simp only [rsTry] at h
  split at h
  · split_ifs at h with hc
    obtain rfl := (Option.some.inj h).symm
    simp only [Bool.false_eq_true, false_iff]
    exact rsCore_spec d ev e _ _ _ _ _ _ _ _ _ _ _ hc hC x ρ hx hR hG
  · cases h

/-- **One order of the arctangents**: the candidates `β` (at most three). -/
def rsAt (d : TXD) (ev : Bool) (e : UE) : Option Bool :=
  let yN := UE.root 2 d.a
  let τN := UE.exp d.g
  let bN := if ev then UE.atan d.ue else UE.atan d.uo
  let tN := if ev then UE.atan d.uo else UE.atan d.ue
  ((bCands d.P yN bN tN τN e).eraseDups.take 3).findSome? (rsTry d ev e)

lemma rsAt_ok (d : TXD) (ev : Bool) : UOK (rsAt d ev) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  simp only [rsAt] at h
  obtain ⟨β, -, hβ⟩ := List.exists_of_findSome?_eq_some h
  exact rsTry_ok d ev β e ans hβ K' F' hC hconst x ρ hx hR hG

/-- **Two arctangents and an exponential, a double pole at `t = −β`**: both orders. -/
def rsD (e : UE) : Option Bool :=
  (findTX e).bind fun d ↦ (rsAt d true e).orElse fun _ ↦ rsAt d false e

lemma rsD_ok : UOK rsD := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold rsD at h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases res_orElse_some _ _ _ h with h1 | h1
  · exact rsAt_ok d true e ans h1 K' F' hC hconst x ρ hx hR hG
  · exact rsAt_ok d false e ans h1 K' F' hC hconst x ρ hx hR hG

/-- `rsD` after the first conic on a line and the second radical normalized (as `asnTX`). -/
def rsD₁ (e : UE) : Option Bool := asnDC (RNG.rnRun (dzRun rsD)) e

lemma rsD₁_ok : UOK rsD₁ := asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ rsD_ok))

/-- `SPX.simpRun` with the zero test at two levels of elimination (`zeroTK 2`): the remainder
`e − κ g[σ]` of #823 has the inverse of `B²` in the normal forms. -/
def simpRunK (S : UE → UE) (D : UE → Option Bool) (e : UE) : Option Bool :=
  let e' := S e
  if e'.nodes.all (fun s ↦ decide (s ∈ e.nodes)) && zeroTK 2 e (.add e (.neg e')) &&
    zOK e' (SPX.Rn e) then D e' else none

set_option maxHeartbeats 800000 in
lemma simpRunK_ok (S : UE → UE) (D : UE → Option Bool) (hD : UOK D) : UOK (simpRunK S D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold simpRunK at h
  dsimp only at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hn, hz0⟩, hz⟩ := hok
  have hv : UE.val x ρ e = UE.val x ρ (S e) := by
    have := zeroTK_val x ρ 2 e _ hR hx hz0
    simp only [UE.val] at this
    linear_combination this
  have hR' : Realizes x ρ (.add (S e) (zsum (SPX.Rn e))) := by
    refine realizes_mono (fun m hm ↦ ?_) hR
    simp only [UE.nodes, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hn m hm
    · obtain ⟨n, hn', hs⟩ := zsum_nodes _ m hm
      exact nodes_sub e n (List.mem_reverse.mp hn') m hs
  have hG' : Gen K' x ρ (.add (S e) (zsum (SPX.Rn e))) := by
    refine gen_sub hG fun s hs ↦ ?_
    simp only [UE.nodes, List.mem_append]
    exact Or.inr (nodes_zsum _ s (List.mem_reverse.mpr hs) s (self_mem_nodesU e s hs))
  have key := zsum_spec (S e) ans (fun K'' F'' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR'' hG'' ↦
    hD (S e) ans h K'' F'' hC' hc' x' ρ' hx' hR'' hG'') (SPX.Rn e) hz K' F' hC hconst x ρ hx hR' hG'
  rw [key, hv]

/-- `D₂`: `SPX.spxD₂`'s deciders after the simplification checked at two levels. -/
def rsD₂ (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UE → Option Bool :=
  simpRunK SPX.simpE fun g ↦ ((SPX.monoD g).orElse fun _ ↦ uDecideS (srch g) g).orElse fun _ ↦
    AX.axDQ g

lemma rsD₂_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (rsD₂ srch) :=
  simpRunK_ok _ _ (UOK.orElse (UOK.orElse SPX.monoD_ok
    (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec _ e ans h hC hconst x ρ hx hR hG)) AX.axDQ_ok)

/-- **The split route with `rsD₁`**: the plans of `SPX`, `rsD₁` on `g`, `rsD₂` on `e − κ g[σ]`. -/
def rsSpx (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  SPX.spx SPX.plans rsD₁ (rsD₂ srch) e

lemma rsSpx_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (rsSpx srch) :=
  SPX.spx_ok SPX.plans _ _ rsD₁_ok (rsD₂_ok srch)

/-- `rsSpx`, or `rsD₁` on the whole integrand (no plan splits a single term). -/
def rsIn (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  (rsSpx srch e).orElse fun _ ↦ rsD₁ e

lemma rsIn_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (rsIn srch) :=
  UOK.orElse (rsSpx_ok srch) rsD₁_ok

/-- **`rsIn` after the real branches** of the two plans of `brFind2`, else of the plan of
`brFind`, else directly. -/
def rsB (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  match brFind2 e with
  | some pp => brRun2 (rsIn srch) pp.1 pp.2 e
  | none =>
    match brFind e with
    | some pl => brRun (rsIn srch) pl e
    | none => rsIn srch e

/-- **`rsB` is correct**, under `RealBranch` for the plans of `brFind2` and `brFind`. -/
theorem rsB_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) (ans : Bool)
    (h : rsB srch e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB2 : ∀ pp, brFind2 e = some pp → RealBranch x ρ pp.1 ∧ RealBranch x ρ pp.2)
    (hB1 : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rsB at h
  split at h
  next pp hpp =>
    exact brRun2_spec _ (rsIn_ok srch) pp.1 pp.2 e ans h hC hconst x ρ hx hR hG (hB2 pp hpp).1
      (hB2 pp hpp).2
  next =>
    split at h
    next pl hpl => exact brRun_spec _ (rsIn_ok srch) pl e ans h hC hconst x ρ hx hR hG (hB1 pl hpl)
    next => exact rsIn_ok srch e ans h K' F' hC hconst x ρ hx hR hG

/-- **When to try `rsB`** (the tool's choice): an exponential inside an inverted sum that also
contains an arctangent of an expression with a square root (an arcsine), and at least two arcsines. -/
def rsGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  let asn : UE → Bool := fun n ↦ match n with
    | .atan a => a.nodes.any fun m ↦ match m with
      | .root 2 _ => true
      | _ => false
    | _ => false
  decide (2 ≤ (ns.filter asn).length) &&
  (ns.any fun n ↦ match n with
    | .exp _ => true
    | _ => false) &&
  invSum e
where
  /-- A sum with an exponential and an arctangent, or a product with such a factor. -/
  hasES : UE → Bool
    | .add a b => ((UE.add a b).nodes.any fun m ↦ match m with
        | .exp _ => true
        | _ => false) && ((UE.add a b).nodes.any fun m ↦ match m with
        | .atan _ => true
        | _ => false)
    | .mul u v => hasES u || hasES v
    | _ => false
  /-- An inverted sum with an exponential and an arcsine. -/
  invSum : UE → Bool
    | .inv a => hasES a || invSum a
    | .add a b => invSum a || invSum b
    | .mul a b => invSum a || invSum b
    | .neg a => invSum a
    | _ => false

end RS

end Uni
