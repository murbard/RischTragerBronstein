import RischTragerBronstein.Mixed.UnifiedCoverFast
import RischTragerBronstein.Computable.HexpDegenerate

/-!
# The covers of a radical with factors of different multiplicities, chosen by the library

`uDecideCov`, `uDecideCovM`, `uDecideCovC`, `uDecideCovMC` decide one radical `root(a, n)`
(`a ∈ ℚ(x)`, factors of different multiplicities) on a cyclic cover `x = r + vᵏ` or a Möbius
cover `x = (α + β vᵏ)/(γ + δ vᵏ)`, for **every** choice of the cover and of the normalization
data (their checks are inside the functions). The choice was made by the tool (`covCands` in
`CLI/Parse.lean`); here it is a total function of the library, so that a decision needs no data
proposed from outside:

* `covCandsL n a`: the covers branched at the rational roots `r` of the numerator and the
  denominator of `a` (`x = r + vᵏ`, and `x = (r₁ − r₂ vᵏ)/(1 − vᵏ)` for two of them, `2 ≤ k ≤ n`),
  with the normalization `N Dⁿ⁻¹ = r₀ snⁿ` of the radical on the cover (`KS.rootSplit`) and a
  score: `0` when `r₀` is squarefree of degree prime to `n` (the residue-free decider applies),
  `1` when it is squarefree, `2` otherwise; sorted by the score;
* `mixedRadL e`: the one radical of `e` has, after the normalization, a radicand that is not
  squarefree (no squarefree model `wⁿ = p(x)` of the curve);
* `uDecideCovF e`: the candidates of score `0`, each with the one certificate of the
  residue-free decider (`uDecideCovC`, `uDecideCovMC`); **`uDecideCovF_spec`**;
* `uDecideCovS searchU e`: the first four affine candidates with `uDecideS` on the cover
  (`uDecideCov`); **`uDecideCovS_spec`**; both in turn: `uDecideCovA`, `uDecideCovA_spec`;
* `uDecideSC search e`: for a radical as in `mixedRadL`, `uDecideCovF`, then `uDecideS search e`;
  for every other expression `uDecideS search e`; **`uDecideSC_spec`**, in the shape of
  `uDecideS_spec`. Without `uDecideCovF` first, `uDecideS` does not finish on
  `cbrt((x^2+1)/(x-1))` (its reduction of a radicand with a denominator). `uDecideCovS`, whose
  total decisions on the covers can be long (`cbrt((x^3+1)^2)`, `root(x^3 (x+1), 4)/(x+2)`), is
  left to the caller, to be tried after its other deciders.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- A cover and the normalization of the radical on it: the score, the map
`x = (α + β vᵏ)/(γ + δ vᵏ)` as `(α, β, γ, δ)`, `k`, and `r₀`, `sn`, `sd`. -/
abbrev CovCand := ℕ × (ℚ × ℚ × ℚ × ℚ) × ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ

/-- The map is affine: `x = α + vᵏ`. -/
def covAffine (m : ℚ × ℚ × ℚ × ℚ) : Bool := decide (m.2.2.2 = 0 ∧ m.2.1 = 1 ∧ m.2.2.1 = 1)

/-- **The covers of one radical `root(a, n)`**, with the normalization of the radical on each
and the score, sorted by the score (the tool's `covCands`, as a function of the library). -/
def covCandsL (n : ℕ) (a : UE) : List CovCand :=
  match UE.ratOf a with
  | none => []
  | some ND =>
    let F := CPoly.trim (CPoly.mul ND.1 ND.2)
    let rs := CPoly.ratRootsF F
    let maps : List (ℚ × ℚ × ℚ × ℚ) := rs.map (fun (r : ℚ) ↦ (r, 1, 1, 0)) ++
      rs.flatMap fun (r₁ : ℚ) ↦ (rs.filter fun (r₂ : ℚ) ↦ r₁ < r₂).map
        fun (r₂ : ℚ) ↦ (r₁, -r₂, 1, -1)
    let cands := maps.flatMap fun (m : ℚ × ℚ × ℚ × ℚ) ↦
      (List.range (n - 1)).filterMap fun (i : ℕ) ↦
        let k := i + 2
        let a' := if m.2.2.2 = 0 ∧ m.2.1 = 1 ∧ m.2.2.1 = 1 then covSig m.1 k a
          else covSigX (mobU m.1 m.2.1 m.2.2.1 m.2.2.2 k) a
        (UE.ratOf a').bind fun (ND' : CPoly ℚ × CPoly ℚ) ↦
          let F' := CPoly.trim (CPoly.mul ND'.1 (cpowN ND'.2 (n - 1)))
          let sr := KS.rootSplit n F'
          let r₀ := CPoly.trim sr.1
          let score : ℕ := if CPoly.squarefreeCheck r₀ then
              (if Nat.Coprime n (r₀.length - 1) then 0 else 1) else 2
          if r₀.length < 2 then none
          else some (score, m, k, r₀, CPoly.trim sr.2, CPoly.trim ND'.2)
    cands.mergeSort (fun a b ↦ a.1 ≤ b.1)

/-- The radicand of the one radical of `e`, normalized (`KS.rootSplit`), is not squarefree: the
multiplicities of its factors differ. -/
def mixedRadL (e : UE) : Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    match UE.ratOf a with
    | some ND =>
      let F := CPoly.trim (CPoly.mul ND.1 (cpowN ND.2 (n - 1)))
      2 ≤ n && !CPoly.squarefreeCheck (CPoly.trim (KS.rootSplit n F).1)
    | none => false
  | _ => false

/-- One candidate with the one certificate of the residue-free decider for the normalized
integrand. -/
def covTryFast (n : ℕ) (a e : UE) (c : CovCand) : Option Bool :=
  let cert : UCert := .single (.rad n (ofPolyU c.2.2.2.1)) (.cert .fast)
  if covAffine c.2.1 then
    uDecideCovC cert c.2.1.1 c.2.2.1 n c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 a e
  else
    uDecideCovMC cert c.2.1.1 c.2.1.2.1 c.2.1.2.2.1 c.2.1.2.2.2 c.2.2.1 n c.2.2.2.1 c.2.2.2.2.1
      c.2.2.2.2.2 a e

/-- One candidate with `uDecideS` (and the search `searchU`) for the normalized integrand. -/
def covTryS (searchU : UE → (α : Type) → (UCert → Option α) → Option α) (n : ℕ) (a e : UE)
    (c : CovCand) : Option Bool :=
  if covAffine c.2.1 then
    uDecideCov searchU c.2.1.1 c.2.2.1 n c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 a e
  else
    uDecideCovM searchU c.2.1.1 c.2.1.2.1 c.2.1.2.2.1 c.2.1.2.2.2 c.2.2.1 n c.2.2.2.1
      c.2.2.2.2.1 c.2.2.2.2.2 a e

/-- **The decision on a cover chosen by the library, the residue-free certificate**: the
candidates of score `0` of `covCandsL`, each with the one certificate of the residue-free decider
(no search and no total decision: no long run). -/
def uDecideCovF (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => ((covCandsL n a).filter fun c ↦ c.1 == 0).findSome? (covTryFast n a e)
  | _ => none

/-- **The decision on a cover chosen by the library, with `uDecideS`**: the first four affine
candidates of `covCandsL`, `uDecideS` (with the search `searchU`) deciding on the cover. -/
def uDecideCovS (searchU : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    (((covCandsL n a).filter fun c ↦ covAffine c.2.1).take 4).findSome? (covTryS searchU n a e)
  | _ => none

/-- Both: `uDecideCovF`, then `uDecideCovS`. -/
def uDecideCovA (searchU : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  (uDecideCovF e).orElse fun _ ↦ uDecideCovS searchU e

/-- **`uDecideS` with the covers chosen by the library** for a radical whose normalized radicand
is not squarefree: `uDecideCovF` first (one cheap certificate per cover), then `uDecideS`. Every
other expression: `uDecideS`. (`uDecideCovS`, whose total decisions on the covers can be long, is
a separate decider: the tool tries it after its other deciders.) -/
def uDecideSC (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  if mixedRadL e then (uDecideCovF e).orElse fun _ ↦ uDecideS search e
  else uDecideS search e

lemma orElse_eq_someC {α : Type} {a : Option α} {f : Unit → Option α} {b : α}
    (h : a.orElse f = some b) : a = some b ∨ f () = some b := by
  cases a with
  | some a' => exact Or.inl h
  | none => exact Or.inr h

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

theorem covTryFast_spec (n : ℕ) (a e : UE) (c : CovCand) (ans : Bool)
    (h : covTryFast n a e c = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold covTryFast at h
  split_ifs at h
  · exact uDecideCovC_spec _ _ _ _ _ _ _ _ _ ans h hC hconst x ρ hx hR hG
  · exact uDecideCovMC_spec _ _ _ _ _ _ _ _ _ _ _ _ ans h hC hconst x ρ hx hR hG

theorem covTryS_spec (searchU : UE → (α : Type) → (UCert → Option α) → Option α) (n : ℕ)
    (a e : UE) (c : CovCand) (ans : Bool) (h : covTryS searchU n a e c = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold covTryS at h
  split_ifs at h
  · exact uDecideCov_spec searchU _ _ _ _ _ _ _ _ ans h hC hconst x ρ hx hR hG
  · exact uDecideCovM_spec searchU _ _ _ _ _ _ _ _ _ _ _ ans h hC hconst x ρ hx hR hG

/-- **`uDecideCovF` is correct**. -/
theorem uDecideCovF_spec (e : UE) (ans : Bool) (h : uDecideCovF e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideCovF at h
  split at h
  · next n a _ =>
    obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some h
    exact covTryFast_spec n a e c ans hc hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideCovS` is correct**, for every search. -/
theorem uDecideCovS_spec (searchU : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideCovS searchU e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideCovS at h
  split at h
  · next n a _ =>
    obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some h
    exact covTryS_spec searchU n a e c ans hc hC hconst x ρ hx hR hG
  · cases h

/-- **`uDecideCovA` is correct**, for every search. -/
theorem uDecideCovA_spec (searchU : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideCovA searchU e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  rcases orElse_eq_someC h with h1 | h1
  · exact uDecideCovF_spec e ans h1 hC hconst x ρ hx hR hG
  · exact uDecideCovS_spec searchU e ans h1 hC hconst x ρ hx hR hG

/-- **`uDecideSC` is correct**, for every search. -/
theorem uDecideSC_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideSC search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideSC at h
  split_ifs at h
  · rcases orElse_eq_someC h with h1 | h1
    · exact uDecideCovF_spec e ans h1 hC hconst x ρ hx hR hG
    · exact uDecideS_spec search e ans h1 hC hconst x ρ hx hR hG
  · exact uDecideS_spec search e ans h hC hconst x ρ hx hR hG

end Uni
