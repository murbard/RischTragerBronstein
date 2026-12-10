import RischTragerBronstein.Mixed.OneRadCube
import RischTragerBronstein.Mixed.OneRadKap
import RischTragerBronstein.Mixed.ConstMobRoute
import RischTragerBronstein.Mixed.ConstSextic
import RischTragerBronstein.Mixed.ConstCurveFast
import RischTragerBronstein.Mixed.UnifiedTowerSearch

/-!
# One radical of a polynomial in `x`: the constant-curve deciders in the variable `x` (a124)

`∫ R(x) ⁿ√P(x) dx`, `n = 2, 3`, `deg P = 3 … 6`, rational coefficients: the curve `yⁿ = P(x)` is a
curve over `ℚ`, and the deciders built for `∫ g(eˣ) dx = ∫ g(v)/v dv` (a99 … a118: the cubic
model of a quartic, the twist by the leading coefficient, the Mumford pairs and their Cantor
chains, the quintic model of a sextic at a rational root, the full decision over the field of
the poles) apply to `R(x) ⁿ√P(x)` in the variable `x` itself: they are stated for every
expression in `x` with `x′ = 1` (`UOK`). The tool's general route went through the field of a
branch point (`hypMobFront`, `torsSearch` over a field of degree 4 to 6) and did not end on
random coefficients; here each family runs the cheap certified deciders first.

* `OneRad.info` (untrusted gate: the index, the radicand, its degree), the `UOK` forms of the
  deciders used (`SG_ok`, `SQ6Mu_ok`, `Q4E_ok`, `SHE_ok`, `S6X_ok`, `SHMob_ok`), `orD`,
  **`orD_ok`**; `OneRad.invFree` (untrusted gate: no pole outside the branch points and
  infinity);
* `kap2Run`, `kap3Run` (`kapNRun` of `OneRadKap.lean` with `κ` the leading coefficient when it
  is not a square, resp. a cube), **`kap2Run_ok`**, **`kap3Run_ok`**;
* `rnRunD`, **`rnRunD_ok`**: a radicand `q² s` read as `q √s` (`uDecideRN`'s check, any
  correct decider after it), `sqfRun`, **`sqfRun_ok`**;
* `revAny` (`revRun` of `OneRadCube.lean`: `u = 1/(x − x₀)`, the points at infinity of a sextic
  become poles above `u = 0`, where a118's model at an irrational root certifies them),
  **`revAny_ok`**;
* the chains `odd2D`, `quartD`, `sextD`, `cubeD`, and **`uDecideOR`**,
  **`uDecideOR_ok`**, **`uDecideOR_spec`** (the shape of `uDecideS_spec`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open UE CPoly Curves Curves.LT Curves.MT Curves.MT.Front GenAnti Biquad

namespace OneRad

/-- **The class** (untrusted gate): one node, a radical `ⁿ√P` of a polynomial, `n ∈ {2, 3}`,
`3 ≤ deg P ≤ 6`; the index and the trimmed radicand. -/
def info (e : UE) : Option (ℕ × CPoly ℚ) :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    (polyOf a).bind fun p ↦
      let p := CPoly.trim p
      if (n = 2 ∨ n = 3) ∧ 4 ≤ p.length ∧ p.length ≤ 7 then some (n, p) else none
  | _ => none

/-- `x` occurs outside the radical nodes. -/
def xOut : UE → Bool
  | .x => true
  | .cst _ => false
  | .add a b => xOut a || xOut b
  | .mul a b => xOut a || xOut b
  | .neg a => xOut a
  | .inv a => xOut a
  | .root _ _ => false
  | .exp _ => true
  | .log _ => true
  | .atan _ => true

/-- **No pole at a finite place outside the branch points** (untrusted gate): no inverse of an
expression in which `x` occurs outside the radical. -/
def invFree : UE → Bool
  | .add a b => invFree a && invFree b
  | .mul a b => invFree a && invFree b
  | .neg a => invFree a
  | .inv a => !xOut a
  | _ => true

end OneRad

/-! ### The deciders in the shape `UOK` -/

theorem SG_ok : UOK uDecideSG := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSG_spec e ans h hC hc x ρ hx hR hG

theorem SQ6Mu_ok : UOK uDecideSQ6Mu := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSQ6Mu_spec e ans h hC hc x ρ hx hR hG

theorem Q4E_ok : UOK uDecideQ4E := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideQ4E_spec e ans h hC hc x ρ hx hR hG

theorem SHE_ok : UOK uDecideSHE := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSHE_spec e ans h hC hc x ρ hx hR hG

theorem S6X_ok : UOK uDecideS6X := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideS6X_spec e ans h hC hc x ρ hx hR hG

theorem SHMob_ok : UOK uDecideSHMob := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSHMob_spec e ans h hC hc x ρ hx hR hG

/-- The first answer of two deciders. -/
def orD (D₁ D₂ : UE → Option Bool) (e : UE) : Option Bool := (D₁ e).orElse fun _ ↦ D₂ e

theorem orD_ok {D₁ D₂ : UE → Option Bool} (h₁ : UOK D₁) (h₂ : UOK D₂) : UOK (orD D₁ D₂) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold orD at h
  rcases orElse_some_T h with h | h
  · exact h₁ e ans h K F hC hconst x ρ hx hR hG
  · exact h₂ e ans h K F hC hconst x ρ hx hR hG

/-! ### The twists by the leading coefficient -/

/-- The twist of a square root by its leading coefficient `κ` when it is not a rational square
(`kapNRun`, `n = 2`: the points at infinity of `ŷ² = P/κ` are rational). -/
def kap2Run (D : UE → Option Bool) (e : UE) : Option Bool :=
  match OneRad.info e with
  | some (2, p) =>
    let κ := p.getLastD 1
    if (EllAlgo.qsqrt κ).isSome then none else kapNRun D κ e
  | _ => none

theorem kap2Run_ok {D : UE → Option Bool} (hD : UOK D) : UOK (kap2Run D) := by
  intro e ans h
  unfold kap2Run at h
  split at h
  · dsimp only at h
    split_ifs at h
    exact kapNRun_ok D hD _ e ans h
  · cases h

/-- `kapNRun` with `κ` the leading coefficient of a cubic radicand when it is not a rational
cube. -/
def kap3Run (D : UE → Option Bool) (e : UE) : Option Bool :=
  match OneRad.info e with
  | some (3, p) =>
    let κ := p.getLastD 1
    if (Cube.cbrtQ κ).isSome then none else kapNRun D κ e
  | _ => none

theorem kap3Run_ok {D : UE → Option Bool} (hD : UOK D) : UOK (kap3Run D) := by
  intro e ans h
  unfold kap3Run at h
  split at h
  · dsimp only at h
    split_ifs at h
    exact kapNRun_ok D hD _ e ans h
  · cases h

/-! ### A radicand with a square factor -/

/-- **`uDecideRN` with any decider**: `y = root(a, n)`, `a = N/D`, `N sdⁿ = D r₀ snⁿ` checked,
`D` on the expression with `y ↦ root(r₀, n) sn/sd`. -/
def rnRunD (D : UE → Option Bool) (n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) : Option Bool :=
  (ratOf a).bind fun ND ↦
    (rnSig (.root n a) (rnT n r₀ sn sd) e).bind fun e' ↦
      if decide (0 < n) && !CPoly.isZero ND.2 && !CPoly.isZero sn && !CPoly.isZero sd &&
          CPoly.isZero (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
            (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) &&
          e.nodes.all (fun m ↦ decide (m = .root n a)) && decide (UE.root n a ∈ e.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = .root n (ofPolyU r₀))) &&
          decide (UE.root n (ofPolyU r₀) ∈ e'.nodes) then
        D e'
      else none

set_option maxHeartbeats 1600000 in
-- the new radical (the proof of `uDecideRN_spec`, any correct decider at the end)
theorem rnRunD_ok {D : UE → Option Bool} (hD : UOK D) (n : ℕ) (r₀ sn sd : CPoly ℚ) (a : UE) :
    UOK (rnRunD D n r₀ sn sd a) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold rnRunD at h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hD0⟩, hsn0⟩, hsd0⟩, hid⟩, hen⟩, hmem⟩, he'n⟩, hmem'⟩ := hchk
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 := fun q hq ↦
    P_ne_zero hC x hx q hq
  have hA : UE.val x ρ a = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a ND hND
  obtain ⟨r, hr⟩ : ∃ r : E, r = ρ (.root n a) := ⟨_, rfl⟩
  have hrn : r ^ n = P x ND.1 / P x ND.2 := by rw [hr, ← hA]; exact hR.1 n a hmem
  have hPD := hP _ hD0
  have hPsn := hP _ hsn0
  have hPsd := hP _ hsd0
  have hidP : P x ND.1 * P x sd ^ n = P x ND.2 * (P x r₀ * P x sn ^ n) := by
    have h0 := (CPoly.isZero_iff _).mp hid
    have : P x (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
        (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) = 0 := by unfold P; rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_mul, P_cpowN, P_cpowN] at this
    exact sub_eq_zero.mp this
  obtain ⟨w, hw⟩ : ∃ w : E, w = r * P x sd / P x sn := ⟨_, rfl⟩
  have hwn : w ^ n = P x r₀ := by
    rw [hw, div_pow, mul_pow, hrn]
    field_simp
    linear_combination hidP
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ w := ⟨_, rfl⟩
  have hvP : ∀ q : CPoly ℚ, UE.val x ρ' (ofPolyU q) = P x q := fun q ↦ ofPolyU_val x ρ' q
  have ht : UE.val x ρ' (rnT n r₀ sn sd) = ρ (.root n a) := by
    show ρ' _ * (UE.val x ρ' (ofPolyU sn) * (UE.val x ρ' (ofPolyU sd))⁻¹) = _
    rw [hvP, hvP, hρ', ← hr, hw]
    field_simp
  have hval : UE.val x ρ' e' = UE.val x ρ e := rnSig_val x ρ ρ' _ _ ht e e' he'
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun b hn' ↦ ?_, fun q hn' ↦ ?_⟩
    · have := he'n _ hn'
      injection this with h1 h2
      subst h1 h2
      rw [hvP, hρ']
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

/-- **A radicand `q² s` with `s` of degree at least 3** (`n = 2`): `√(q² s) = q √s` by
`rnRunD` (the split `KS.rootSplit`, untrusted, checked by the run), then `D`. -/
def sqfRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun p ↦
      let sr := KS.rootSplit 2 (CPoly.trim p)
      if (CPoly.trim sr.2).length ≤ 1 ∨ (CPoly.trim sr.1).length < 4 then none
      else rnRunD D 2 (CPoly.trim sr.1) (CPoly.trim sr.2) [1] a e
  | _ => none

theorem sqfRun_ok {D : UE → Option Bool} (hD : UOK D) : UOK (sqfRun D) := by
  intro e ans h
  unfold sqfRun at h
  split at h
  · obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    exact rnRunD_ok hD 2 _ _ _ _ e ans h
  · cases h

/-- `revRun` at the first of a few rational `x₀` where `D` answers. -/
def revAny (D : UE → Option Bool) (e : UE) : Option Bool :=
  ([0, 1, -1, 2, -2] : List ℚ).findSome? fun x0 ↦ revRun D x0 e

theorem revAny_ok {D : UE → Option Bool} (hD : UOK D) : UOK (revAny D) := by
  intro e ans h
  obtain ⟨x0, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact revRun_ok D hD x0 e ans h

/-! ### The chains -/

/-- A square root of a polynomial of odd degree: the residue-free class, a109/a111's Mumford
pairs (only *not elementary*), the full decision over the field of the poles (both answers). -/
def odd2D : UE → Option Bool := orD uDecideSG (orD uDecideSQ6Mu uDecideSHE)

theorem odd2D_ok : UOK odd2D := orD_ok SG_ok (orD_ok SQ6Mu_ok SHE_ok)

/-- A square root of a quartic: the residue-free class, the Mumford pairs (on the curve and on
the twist), a83's cubic model with the full decision (on the curve, on the twist). -/
def quartD : UE → Option Bool :=
  orD uDecideSG (orD uDecideSQ6Mu (orD (kap2Run uDecideSQ6Mu)
    (orD uDecideQ4E (kap2Run uDecideQ4E))))

theorem quartD_ok : UOK quartD :=
  orD_ok SG_ok (orD_ok SQ6Mu_ok (orD_ok (kap2Run_ok SQ6Mu_ok)
    (orD_ok Q4E_ok (kap2Run_ok Q4E_ok))))

/-- A square root of a sextic: the residue-free class, the Mumford pairs (a rational root:
a111's quintic model), a116's quintic model at a rational root (both answers), a118's model at
an irrational root (poles; only *not elementary*), each on the curve and on the twist. -/
def sextD : UE → Option Bool :=
  orD uDecideSG (orD uDecideSQ6Mu (orD (kap2Run uDecideSQ6Mu) (orD uDecideS6X
    (orD (kap2Run uDecideS6X) (orD uDecideSHMob (orD (kap2Run uDecideSHMob)
      (revAny uDecideSHMob)))))))

theorem sextD_ok : UOK sextD :=
  orD_ok SG_ok (orD_ok SQ6Mu_ok (orD_ok (kap2Run_ok SQ6Mu_ok) (orD_ok S6X_ok
    (orD_ok (kap2Run_ok S6X_ok) (orD_ok SHMob_ok (orD_ok (kap2Run_ok SHMob_ok)
      (revAny_ok SHMob_ok)))))))

/-- A cube root of a cubic: the residue-free class, then the projection from a rational point
onto a cubic model (`cubeRunW`) with the full decision there, on the curve and on the twist by
the leading coefficient (whose point at infinity is rational). -/
def cubeD : UE → Option Bool :=
  orD uDecideSG (orD (cubeRunW uDecideSHE) (kap3Run (cubeRunW uDecideSHE)))

theorem cubeD_ok : UOK cubeD :=
  orD_ok SG_ok (orD_ok (cubeRunW_ok _ SHE_ok) (kap3Run_ok (cubeRunW_ok _ SHE_ok)))

/-- **One radical of a polynomial of degree 3 to 6**, by the family of its radicand; a radicand
with a square factor first read as `q √s`. -/
def uDecideOR (e : UE) : Option Bool :=
  match OneRad.info e with
  | some (2, p) =>
    if squarefreeCheck p then
      if p.length % 2 = 0 then odd2D e
      else if p.length = 5 then quartD e
      else sextD e
    else sqfRun (orD odd2D quartD) e
  | some (3, p) =>
    -- (a cube root of a cubic with poles is left to the routes after this one, which decide the
    -- usual ones faster; a cube root of a radicand of degree 4 to 6: the residue-free class)
    if p.length = 4 ∧ OneRad.invFree e then cubeD e else uDecideSG e
  | _ => none

theorem uDecideOR_ok : UOK uDecideOR := by
  intro e ans h
  unfold uDecideOR at h
  split at h
  · split_ifs at h
    · exact odd2D_ok e ans h
    · exact quartD_ok e ans h
    · exact sextD_ok e ans h
    · exact sqfRun_ok (orD_ok odd2D_ok quartD_ok) e ans h
  · split_ifs at h
    · exact cubeD_ok e ans h
    · exact SG_ok e ans h
  · cases h

/-- **`uDecideOR` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideOR_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideOR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideOR_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
