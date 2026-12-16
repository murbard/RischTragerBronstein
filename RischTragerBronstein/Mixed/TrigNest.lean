import RischTragerBronstein.Mixed.UnifiedTrigHexpA
import RischTragerBronstein.Mixed.UnifiedHexpR
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedRtX

/-!
# Sines and cosines of sines, cosines and exponentials: an exponential of `i x` as the variable (a133)

`sin(x/3) sin(sin x)`, `cos(sin(2x − 1)) tanh(3x)`, `exp(sin(eˣ))`, `cos(cos(log x))`: read with
`sin b = (τ − 1/τ)/(2i)`, `cos b = (τ + 1/τ)/2`, `τ = exp(i b)`, `i = root(−1, 2)`, also inside the
arguments, the expression has the nodes `i`, `v = exp(α x + β)` (the exponential of the linear
arguments, `α = c` or `α = c i`, `c` rational) and one or two exponentials `exp(bⱼ)` whose
arguments are `pⱼ x + Rⱼ(v)`, `Rⱼ` a rational function of `v` over `ℚ(i)` (`exp(i sin x)` is
`exp((v − 1/v)/2)` for `v = exp(i x)`). With the derivation `D = (α v)⁻¹ d/dx` (`D v = 1`) the
exponentials are hyperexponentials over `ℚ(i)(v)`: `D exp(bⱼ) = ηⱼ exp(bⱼ)`,
`ηⱼ = pⱼ/(α v) + Rⱼ′(v)`, and `θ = α x` is a logarithm of `v` (`D θ = 1/v`):

* one exponential: the tower `ℚ(i)(v)(θ)(exp b₁)`, the shape `hexpPrim` of `Tower.decide3`
  (`tqFor1`, `tqFor1_spec`);
* two exponentials, `x` only inside the nodes: the tower `ℚ(i)(v)(exp b₁)(exp b₂)`, the shape
  `hexpHexp` (independence certified by its `certs`), under the logarithm `θ` of the variable
  (`decide3_hexpHexp_log`; `tqFor2`, `tqFor2_spec`).

`ηⱼ = Gnⱼ/Gdⱼ` is proposed reduced and checked by cross multiplication over `ℚ(i)`
(`tqEtaChk`). `tqDecide` tries the exponential nodes as the variable (`tqDecide_ok`); `tqChain`
also after `u = log x`, `v = exp x` (`twBase`) and `w = root(x, k)` (`uDecideRtG`)
(`tqChain_ok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower

open CPoly GenAnti

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]

/-- **Two hyperexponentials over `R(x)`, in any differential field**: the tree decision
(`t₁′ = (Hn/Hd) t₁`, `t₂′ = (Hn₂/Hd₂) t₂`). -/
theorem decide3_hexpHexp_nat {L : Type} [Field L] [Differential L]
    (h0 : ∀ r : R, r′ = 0) (Hn Hd μ Hn₂ Hd₂ μ₂ : CPoly R)
    (hc : (Tower3Spec.hexpHexp Hn Hd μ Hn₂ Hd₂ μ₂).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁)
    (ht₂ : t₂′ = eval₂ ι x (toPoly Hn₂) / eval₂ ι x (toPoly Hd₂) * t₂)
    (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (cs : ℕ → R) (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.hexpHexp Hn Hd μ Hn₂ Hd₂ μ₂) cs e = true := by
  classical
  letI iK₁ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  exact decide3_spec h0 _ hc ι x t₁ t₂ hι hx h₁ h₂
    (fun inj₁ ↦ by
      change _ = eval₂ _ _
        (C (algebraMap R[X] (RatFunc R) (toPoly Hn) / algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁)
    (fun inj₁ inj₂ ↦ by
      change _ = eval₂ _ _
        (C (algebraMap (RatFunc R) (RatFunc (RatFunc R))
          (algebraMap R[X] (RatFunc R) (toPoly Hn₂) / algebraMap R[X] (RatFunc R) (toPoly Hd₂))) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, liftT_C, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₂)
    gen cs e

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **The shape `hexpHexp` under a logarithm of the variable.** The field is generated over its
constants by `x`, `t₁`, `t₂` and one more element `θ` with `θ′ = 1/x`: the decision of `decide3`,
taken in the subfield of `x`, `t₁`, `t₂`, is the decision in the field. -/
theorem decide3_hexpHexp_log {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [dE : Differential E] [hDA : DifferentialAlgebra Kc E] [CharZero Kc]
    [CharZero E]
    (h0 : ∀ r : R, r′ = 0) (Hn Hd μ Hn₂ Hd₂ μ₂ : CPoly R)
    (hc : (Tower3Spec.hexpHexp Hn Hd μ Hn₂ Hd₂ μ₂).certs = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (ι : R →+* E) (x t₁ t₂ θ : E) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁)
    (ht₂ : t₂′ = eval₂ ι x (toPoly Hn₂) / eval₂ ι x (toPoly Hd₂) * t₂)
    (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (hθ : θ′ = x⁻¹)
    (gen : ∀ z : E, z ∈ adjoin Kc (insert θ ({x, t₁, t₂} : Set E)))
    (cs : ℕ → R) (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.hexpHexp Hn Hd μ Hn₂ Hd₂ μ₂) cs e = true := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = ({x, t₁, t₂} : Set E) := ⟨_, rfl⟩
  rw [← hS] at gen
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hxN : x ∈ N := by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inl rfl)
  have h1N : t₁ ∈ N := by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
  have h2N : t₂ ∈ N := by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr (Or.inr rfl))
  have hιN : ∀ r, ι r ∈ N := fun r ↦ by
    obtain ⟨k, hk⟩ := hconst _ (hι r)
    rw [← hk]
    exact N.algebraMap_mem k
  have hevN : ∀ P : R[X], eval₂ ι x P ∈ N := fun P ↦ by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem (hιN _) (pow_mem hxN i)
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with h | h | h
      · rw [show w = x from h, hx]
        exact one_mem _
      · rw [show w = t₁ from h, ht₁]
        exact mul_mem (div_mem (hevN _) (hevN _)) h1N
      · rw [show w = t₂ from h, ht₂]
        exact mul_mem (div_mem (hevN _) (hevN _)) h2N)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨ιN, hιNd⟩ : ∃ ιN : R →+* N, ∀ r, ((ιN r : N) : E) = ι r :=
    ⟨ι.codRestrict N hιN, fun _ ↦ rfl⟩
  obtain ⟨xN, hxNd⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨uN, huN⟩ : ∃ u : N, (u : E) = t₁ := ⟨⟨t₁, h1N⟩, rfl⟩
  obtain ⟨vN, hvN⟩ : ∃ u : N, (u : E) = t₂ := ⟨⟨t₂, h2N⟩, rfl⟩
  have hev : ∀ P : R[X], ((eval₂ ιN xN P : N) : E) = eval₂ ι x P := fun P ↦ by
    have h := Polynomial.hom_eval₂ P ιN (algebraMap N E) xN
    have hcomp : (algebraMap N E).comp ιN = ι := RingHom.ext fun r ↦ hιNd r
    rw [hcomp] at h
    rw [← hxNd]
    exact h
  have hgenN : ∀ z : N, z ∈ Subfield.closure (({xN, uN, vN} : Set N) ∪ {c : N | c′ = 0}) := by
    intro z
    have himg : N.val '' ({xN, uN, vN} : Set N) = S := by
      rw [hS, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      show ({(xN : E), (uN : E), (vN : E)} : Set E) = _
      rw [hxNd, huN, hvN]
    have hz : (z : E) ∈ (adjoin Kc ({xN, uN, vN} : Set N)).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    obtain rfl : w = z := Subtype.ext hwz
    have hw' : w ∈ Subfield.closure
        (Set.range (algebraMap Kc N) ∪ ({xN, uN, vN} : Set N)) := hw
    refine Subfield.closure_le.mpr ?_ hw'
    rintro y (⟨k, rfl⟩ | hy)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc N k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl hy)
  have key := decide3_hexpHexp_nat (L := N) h0 Hn Hd μ Hn₂ Hd₂ μ₂ hc ιN xN uN vN
    (fun r ↦ Subtype.ext (by
      show ((ιN r : N) : E)′ = 0
      rw [hιNd]
      exact hι r))
    (Subtype.ext (by
      show ((xN : N) : E)′ = 1
      rw [hxNd, hx]))
    (Subtype.ext (by
      show ((uN : N) : E)′ = ((eval₂ ιN xN (toPoly Hn) : N) : E) /
        ((eval₂ ιN xN (toPoly Hd) : N) : E) * ((uN : N) : E)
      rw [hev, hev, huN]
      exact ht₁))
    (Subtype.ext (by
      show ((vN : N) : E)′ = ((eval₂ ιN xN (toPoly Hn₂) : N) : E) /
        ((eval₂ ιN xN (toPoly Hd₂) : N) : E) * ((vN : N) : E)
      rw [hev, hev, hvN]
      exact ht₂))
    (fun h ↦ h₁ (by rw [← huN, h]; rfl))
    (fun h ↦ h₂ (by rw [← hvN, h]; rfl))
    hgenN cs e
  have hval : ((e.ev (envEE ιN xN uN vN cs) : N) : E) = e.ev (envEE ι x t₁ t₂ cs) := by
    have h := ME.map_ev (algebraMap N E) (envEE ιN xN uN vN cs) e
    have henv : (fun i ↦ algebraMap N E (envEE ιN xN uN vN cs i)) = envEE ι x t₁ t₂ cs := by
      funext i
      match i with
      | 0 => exact hxNd
      | 1 => exact huN
      | 2 => exact hvN
      | n + 3 => exact hιNd _
    rw [henv] at h
    exact h
  rw [← key, ← hval]
  -- `E = N(θ)`, `θ` a logarithm of `x`
  have hx0 : x ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hx
    exact zero_ne_one hx
  have hle : adjoin Kc (insert θ S) ≤ (N⟮θ⟯).restrictScalars Kc := by
    rw [adjoin_le_iff]
    rintro w (rfl | hw)
    · exact mem_adjoin_simple_self N w
    · have hwN : w ∈ N := by rw [hN]; exact subset_adjoin Kc _ hw
      exact (N⟮θ⟯).algebraMap_mem ⟨w, hwN⟩
  have htopE : ∀ z : E, z ∈ N⟮θ⟯ := fun z ↦ hle (gen z)
  have htop : (⊥ : IntermediateField N E) ⊔ N⟮θ⟯ = ⊤ := by
    rw [bot_sup_eq, eq_top_iff]
    intro z _
    exact htopE z
  have hab : x ∈ (⊥ : IntermediateField N E) :=
    (⊥ : IntermediateField N E).algebraMap_mem ⟨x, hxN⟩
  have hel : IsElementaryExtension N E := by
    unfold IsElementaryExtension
    rw [← htop]
    exact IsElementaryTower.adjoin ⊥ θ IsElementaryTower.base
      (Or.inr (Or.inl ⟨x, hab, hx0, by rw [logDeriv, hθ, hx, one_div]⟩))
  exact hasElementaryIntegral_elementary_iff hel (e.ev (envEE ιN xN uN vN cs))

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace UE

/-- A rational function of `v` (the value of the node `nv`) over `ℚ(κ)`, `κ` the node `rκ`; no
`x` outside `nv`. -/
def ratKvN (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ nv : UE) :
    UE → Option (CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .x => none
  | .cst q => some ([((q : ℚ) : NFC.NF f)], [1])
  | .add a b =>
    (ratKvN f rκ nv a).bind fun p ↦ (ratKvN f rκ nv b).bind fun q ↦
      some (CPoly.add (CPoly.mul p.1 q.2) (CPoly.mul q.1 p.2), CPoly.mul p.2 q.2)
  | .mul a b =>
    (ratKvN f rκ nv a).bind fun p ↦ (ratKvN f rκ nv b).bind fun q ↦
      some (CPoly.mul p.1 q.1, CPoly.mul p.2 q.2)
  | .neg a => (ratKvN f rκ nv a).bind fun p ↦ some (CPoly.neg p.1, p.2)
  | .inv a => (ratKvN f rκ nv a).bind fun p ↦
      some (if isZero p.1 then ([], [1]) else (p.2, p.1))
  | .root n a => if UE.root n a = rκ then some ([NFC.mk f [0, 1]], [1]) else none
  | .exp a => if UE.exp a = nv then some ([0, 1], [1]) else none
  | .log _ => none
  | .atan _ => none

/-- A summand of `p x + R(v)`: a polynomial of degree at most one in `x` over `ℚ`, or a
rational function of `v` over `ℚ(κ)`. -/
def linLeaf (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ nv e : UE) :
    Option (ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f)) :=
  match polyOf e with
  | some p =>
    if (trim p).length ≤ 2 then
      some ((trim p).getD 1 0, [(((trim p).getD 0 0 : ℚ) : NFC.NF f)], [1])
    else none
  | none => (ratKvN f rκ nv e).map fun p ↦ (0, p.1, p.2)

/-- `p x + R(v)`: the coefficient `p` of `x` and the rational part, summand by summand. -/
def linXR (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ nv : UE) :
    UE → Option (ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .add a b =>
    (linXR f rκ nv a).bind fun r₁ ↦ (linXR f rκ nv b).map fun r₂ ↦
      (r₁.1 + r₂.1, CPoly.add (CPoly.mul r₁.2.1 r₂.2.2) (CPoly.mul r₂.2.1 r₁.2.2),
        CPoly.mul r₁.2.2 r₂.2.2)
  | e => linLeaf f rκ nv e

/-- The tree over the atoms `0 ↦ nv`, `1 ↦ θ = α x`, `2 ↦ n₁`, `3 ↦ κ`: `x` is `θ/α`, `α` given
as a tree `aT`. -/
def toMEθ (rκ nv n₁ : UE) (aT : ME) : UE → Option ME
  | .x => some (ME.mul (ME.inv aT) (ME.atom 1))
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEθ rκ nv n₁ aT a).bind fun a' ↦ (toMEθ rκ nv n₁ aT b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b =>
    (toMEθ rκ nv n₁ aT a).bind fun a' ↦ (toMEθ rκ nv n₁ aT b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEθ rκ nv n₁ aT a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEθ rκ nv n₁ aT a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 3) else none
  | .exp a =>
    if UE.exp a = nv then some (ME.atom 0)
    else if UE.exp a = n₁ then some (ME.atom 2) else none
  | .log _ => none
  | .atan _ => none

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (f : CPoly ℚ)
  [Fact (Irreducible (toPoly f))] (rκ nv : UE) (ι : NFC.NF f →+* E)

lemma tqIsZeroMul {R : Type*} [Field R] [DecidableEq R] (p q : CPoly R)
    (hp : isZero p = false) (hq : isZero q = false) : isZero (CPoly.mul p q) = false := by
  rw [Bool.eq_false_iff] at hp hq ⊢
  intro h
  rw [isZero_iff, toPoly_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact hp ((isZero_iff p).mpr h)
  · exact hq ((isZero_iff q).mpr h)

lemma tqIsZeroOne {R : Type*} [Field R] [DecidableEq R] : isZero ([1] : CPoly R) = false := by
  rw [Bool.eq_false_iff, Ne, isZero_iff]
  simp [CPoly.toPoly]

lemma ratKvN_val (hι : ι (NFC.mk f [0, 1]) = ρ rκ)
    (hP : ∀ q : CPoly (NFC.NF f), isZero q = false → eval₂ ι (ρ nv) (toPoly q) ≠ 0) :
    ∀ (a : UE) (p : CPoly (NFC.NF f) × CPoly (NFC.NF f)), ratKvN f rκ nv a = some p →
      isZero p.2 = false ∧
        val x ρ a = eval₂ ι (ρ nv) (toPoly p.1) / eval₂ ι (ρ nv) (toPoly p.2)
  | .x, p, h => by cases h
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    refine ⟨tqIsZeroOne, ?_⟩
    simp [val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvN_val hι hP a p₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ratKvN_val hι hP b p₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    have hd₁ := hP _ hz₁
    have hd₂ := hP _ hz₂
    rw [val, hv₁, hv₂]
    simp only [toPoly_add, toPoly_mul, eval₂_add, eval₂_mul]
    field_simp
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvN_val hι hP a p₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ratKvN_val hι hP b p₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    rw [val, hv₁, hv₂]
    simp only [toPoly_mul, eval₂_mul]
    rw [div_mul_div_comm]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvN_val hι hP a p₁ h₁
    refine ⟨hz₁, ?_⟩
    rw [val, hv₁]
    simp only [toPoly_neg, eval₂_neg, neg_div]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvN_val hι hP a p₁ h₁
    by_cases hz : isZero p₁.1 = true
    · rw [if_pos hz]
      refine ⟨tqIsZeroOne, ?_⟩
      rw [val, hv₁, (isZero_iff _).mp hz]
      simp [CPoly.toPoly]
    · rw [if_neg hz]
      refine ⟨Bool.eq_false_iff.mpr hz, ?_⟩
      rw [val, hv₁, inv_div]
  | .root n a, p, h => by
    by_cases hr : UE.root n a = rκ
    · rw [ratKvN, if_pos hr] at h
      obtain rfl := Option.some.inj h
      refine ⟨tqIsZeroOne, ?_⟩
      simp [val, CPoly.toPoly, hr, hι]
    · rw [ratKvN, if_neg hr] at h
      cases h
  | .exp a, p, h => by
    by_cases ha : UE.exp a = nv
    · rw [ratKvN, if_pos ha] at h
      obtain rfl := Option.some.inj h
      refine ⟨tqIsZeroOne, ?_⟩
      simp [val, CPoly.toPoly, ha]
    · rw [ratKvN, if_neg ha] at h
      cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

lemma linLeaf_val (hι : ι (NFC.mk f [0, 1]) = ρ rκ)
    (hP : ∀ q : CPoly (NFC.NF f), isZero q = false → eval₂ ι (ρ nv) (toPoly q) ≠ 0)
    (a : UE) (r : ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f)) (h : linLeaf f rκ nv a = some r) :
    isZero r.2.2 = false ∧ val x ρ a = (r.1 : E) * x +
      eval₂ ι (ρ nv) (toPoly r.2.1) / eval₂ ι (ρ nv) (toPoly r.2.2) := by
  unfold linLeaf at h
  rcases hp : polyOf a with _ | p
  · rw [hp] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hz, hv⟩ := ratKvN_val x ρ f rκ nv ι hι hP a q hq
    exact ⟨hz, by rw [hv]; simp⟩
  · rw [hp] at h
    dsimp only at h
    split_ifs at h with hl
    obtain rfl := Option.some.inj h
    refine ⟨tqIsZeroOne, ?_⟩
    rw [polyOf_val x ρ a p hp]
    have hP' : P x p = P x (trim p) := by simp only [P, toPoly_trim]
    rw [hP']
    have key : ∀ l : CPoly ℚ, l.length ≤ 2 → P x l = ((l.getD 1 0 : ℚ) : E) * x + (l.getD 0 0 : E) := by
      intro l hl'
      match l, hl' with
      | [], _ => simp [P, CPoly.toPoly]
      | [c], _ => simp [P, CPoly.toPoly]
      | [c, d], _ => simp [P, CPoly.toPoly]; ring
    rw [key _ hl]
    simp [CPoly.toPoly]

lemma linXR_val (hι : ι (NFC.mk f [0, 1]) = ρ rκ)
    (hP : ∀ q : CPoly (NFC.NF f), isZero q = false → eval₂ ι (ρ nv) (toPoly q) ≠ 0) :
    ∀ (a : UE) (r : ℚ × CPoly (NFC.NF f) × CPoly (NFC.NF f)), linXR f rκ nv a = some r →
      isZero r.2.2 = false ∧ val x ρ a = (r.1 : E) * x +
        eval₂ ι (ρ nv) (toPoly r.2.1) / eval₂ ι (ρ nv) (toPoly r.2.2) := by
  intro a
  induction a with
  | add a b iha ihb =>
    intro r h
    obtain ⟨r₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hz₁, hv₁⟩ := iha r₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ihb r₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    have hd₁ := hP _ hz₁
    have hd₂ := hP _ hz₂
    rw [val, hv₁, hv₂]
    simp only [toPoly_add, toPoly_mul, eval₂_add, eval₂_mul, Rat.cast_add]
    field_simp
    ring
  | x => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | cst q => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | mul a b _ _ => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | neg a _ => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | inv a _ => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | root k a _ => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | exp a _ => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | log a _ => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h
  | atan a _ => exact fun r h ↦ linLeaf_val x ρ f rκ nv ι hι hP _ r h

lemma toMEθ_val (rκ nv n₁ : UE) (aT : ME) (g : ℕ → E) (a : E) (ha : aT.ev g = a)
    (h0 : g 0 = ρ nv) (h1 : g 1 = a * x) (h2 : g 2 = ρ n₁) (h3 : g 3 = ρ rκ) (ha0 : a ≠ 0) :
    ∀ (e : UE) (t : ME), toMEθ rκ nv n₁ aT e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    rw [ME.ev, ME.ev, ME.ev, ha, h1, UE.val]
    field_simp
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθ_val rκ nv n₁ aT g a ha h0 h1 h2 h3 ha0 a' a'' h₁,
      toMEθ_val rκ nv n₁ aT g a ha h0 h1 h2 h3 ha0 b b' h₂]
  | .mul a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθ_val rκ nv n₁ aT g a ha h0 h1 h2 h3 ha0 a' a'' h₁,
      toMEθ_val rκ nv n₁ aT g a ha h0 h1 h2 h3 ha0 b b' h₂]
  | .neg a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθ_val rκ nv n₁ aT g a ha h0 h1 h2 h3 ha0 a' a'' h₁]
  | .inv a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθ_val rκ nv n₁ aT g a ha h0 h1 h2 h3 ha0 a' a'' h₁]
  | .root n a', t, h => by
    by_cases hr : UE.root n a' = rκ
    · rw [toMEθ, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h3]
    · rw [toMEθ, if_neg hr] at h
      cases h
  | .exp a', t, h => by
    by_cases hv : UE.exp a' = nv
    · rw [toMEθ, if_pos hv] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hv, h0]
    · rw [toMEθ, if_neg hv] at h
      by_cases h1' : UE.exp a' = n₁
      · rw [if_pos h1'] at h
        obtain rfl := Option.some.inj h
        rw [ME.ev, UE.val, h1', h2]
      · rw [if_neg h1'] at h
        cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h


/-- A rational function of `x` over `ℚ(κ)`, `κ` the node `rκ`. -/
def ratKx (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) :
    UE → Option (CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : NFC.NF f)], [1])
  | .add a b =>
    (ratKx f rκ a).bind fun p ↦ (ratKx f rκ b).bind fun q ↦
      some (CPoly.add (CPoly.mul p.1 q.2) (CPoly.mul q.1 p.2), CPoly.mul p.2 q.2)
  | .mul a b =>
    (ratKx f rκ a).bind fun p ↦ (ratKx f rκ b).bind fun q ↦
      some (CPoly.mul p.1 q.1, CPoly.mul p.2 q.2)
  | .neg a => (ratKx f rκ a).bind fun p ↦ some (CPoly.neg p.1, p.2)
  | .inv a => (ratKx f rκ a).bind fun p ↦
      some (if isZero p.1 then ([], [1]) else (p.2, p.1))
  | .root n a => if UE.root n a = rκ then some ([NFC.mk f [0, 1]], [1]) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma ratKx_val (hι : ι (NFC.mk f [0, 1]) = ρ rκ)
    (hP : ∀ q : CPoly (NFC.NF f), isZero q = false → eval₂ ι x (toPoly q) ≠ 0) :
    ∀ (a : UE) (p : CPoly (NFC.NF f) × CPoly (NFC.NF f)), ratKx f rκ a = some p →
      isZero p.2 = false ∧ val x ρ a = eval₂ ι x (toPoly p.1) / eval₂ ι x (toPoly p.2)
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    refine ⟨tqIsZeroOne, ?_⟩
    simp [val, CPoly.toPoly]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    refine ⟨tqIsZeroOne, ?_⟩
    simp [val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKx_val hι hP a p₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ratKx_val hι hP b p₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    have hd₁ := hP _ hz₁
    have hd₂ := hP _ hz₂
    rw [val, hv₁, hv₂]
    simp only [toPoly_add, toPoly_mul, eval₂_add, eval₂_mul]
    field_simp
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKx_val hι hP a p₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ratKx_val hι hP b p₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    rw [val, hv₁, hv₂]
    simp only [toPoly_mul, eval₂_mul]
    rw [div_mul_div_comm]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKx_val hι hP a p₁ h₁
    refine ⟨hz₁, ?_⟩
    rw [val, hv₁]
    simp only [toPoly_neg, eval₂_neg, neg_div]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKx_val hι hP a p₁ h₁
    by_cases hz : isZero p₁.1 = true
    · rw [if_pos hz]
      refine ⟨tqIsZeroOne, ?_⟩
      rw [val, hv₁, (isZero_iff _).mp hz]
      simp [CPoly.toPoly]
    · rw [if_neg hz]
      refine ⟨Bool.eq_false_iff.mpr hz, ?_⟩
      rw [val, hv₁, inv_div]
  | .root n a, p, h => by
    by_cases hr : UE.root n a = rκ
    · rw [ratKx, if_pos hr] at h
      obtain rfl := Option.some.inj h
      refine ⟨tqIsZeroOne, ?_⟩
      simp [val, CPoly.toPoly, hr, hι]
    · rw [ratKx, if_neg hr] at h
      cases h
  | .exp _, p, h => by cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h
end Val

end UE

/-! ### The data and the checks -/

/-- `α = c` (`false`) or `α = c κ` (`true`), `c` a non-zero rational. -/
def tqAlpha (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (α : NFC.NF f) : Option (Bool × ℚ) :=
  if α = (((α.1.getD 0 0 : ℚ)) : NFC.NF f) ∧ α.1.getD 0 0 ≠ 0 then some (false, α.1.getD 0 0)
  else if α = ((α.1.getD 1 0 : ℚ) : NFC.NF f) * NFC.mk f [0, 1] ∧ α.1.getD 1 0 ≠ 0 then
    some (true, α.1.getD 1 0)
  else none

lemma tqAlpha_spec (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (α : NFC.NF f) (k : Bool)
    (c : ℚ) (h : tqAlpha f α = some (k, c)) :
    c ≠ 0 ∧ ((k = false ∧ α = ((c : ℚ) : NFC.NF f)) ∨
      (k = true ∧ α = ((c : ℚ) : NFC.NF f) * NFC.mk f [0, 1])) := by
  unfold tqAlpha at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h1.2, Or.inl ⟨rfl, h1.1⟩⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h2.2, Or.inr ⟨rfl, h2.1⟩⟩

/-- `α` as a tree (`κ` the atom `3`). -/
def tqAT : Bool × ℚ → ME
  | (false, c) => ME.cst c
  | (true, c) => ME.mul (ME.cst c) (ME.atom 3)

/-- The numerator of `η = p/(α v) + (N/D)′`. -/
def tqEtaN {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (α : NFC.NF f) (p : ℚ)
    (N D : CPoly (NFC.NF f)) : CPoly (NFC.NF f) :=
  CPoly.add (CPoly.smul ((p : ℚ) : NFC.NF f) (CPoly.mul D D))
    (CPoly.mul [0, α] (CPoly.sub (CPoly.mul (CPoly.deriv N) D) (CPoly.mul N (CPoly.deriv D))))

/-- The denominator of `η`: `α v D²`. -/
def tqEtaD {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (α : NFC.NF f)
    (D : CPoly (NFC.NF f)) : CPoly (NFC.NF f) :=
  CPoly.mul [0, α] (CPoly.mul D D)

/-- The proposal: `η` in lowest terms (not verified; checked by `tqEtaChk`). -/
def tqRed {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (n d : CPoly (NFC.NF f)) :
    CPoly (NFC.NF f) × CPoly (NFC.NF f) :=
  let g := trim (egcd n d).1
  if trim g = [] then (n, d) else (trim (divMod n g).1, trim (divMod d g).1)

/-- `Gn/Gd = n/d`: `Gd ≠ 0` and `Gn d = Gd n`. -/
def tqEtaChk {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (Gn Gd n d : CPoly (NFC.NF f)) :
    Bool :=
  !isZero Gd && isZero (CPoly.sub (CPoly.mul Gn d) (CPoly.mul Gd n))

/-- The shape `hexpPrim` for `θ′ = 1/v` and `η = Gn/Gd`. -/
def tqSp1 {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (G : CPoly (NFC.NF f) × CPoly (NFC.NF f)) :
    Tower.Tower3Spec (NFC.NF f) :=
  .hexpPrim [1] [0, 1] (CPoly.integrateRational [1] [0, 1]) G.1 G.2
    (CPoly.findMu (CPoly.simplePart G.2) (CPoly.residuePolyW G.1 G.2))

/-- **The variable `v = exp av` (`av = β + α x`), `θ = α x`, one more exponential `exp b`,
`b = p x + R(v)`**: the nodes of `e` are `i`, `exp av`, `exp b`; the decision `Tower.decide3` of
the shape `hexpPrim` over `ℚ(i)(v)` for `φ e`, `φ = (α v)⁻¹`. -/
def tqFor1 (av b e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b).bind fun r ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
            if tqEtaChk (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).1
                (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).2
                (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2) &&
              (tqSp1 (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2))).certs then
              (toMEθ UT.kap (.exp av) (.exp b) (tqAT ak) e).map fun t ↦
                Tower.decide3 (tqSp1 (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)))
                  (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
            else none
        | _ => none
    else none
  else none

/-- **The variable `v = exp av`, two more exponentials `exp b₁`, `exp b₂`, `bⱼ = pⱼ x + Rⱼ(v)`,
`x` only inside the nodes**: the decision `Tower.decide3` of the shape `hexpHexp` over `ℚ(i)(v)`
for `φ e`, `φ = (α v)⁻¹`, under the logarithm `α x` of `v`. -/
def tqFor2 (av b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b₁, .exp b₂] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b₁).bind fun r₁ ↦
      (linXR fIae UT.kap (.exp av) b₂).bind fun r₂ ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
            let G₁ := tqRed (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2)
            let G₂ := tqRed (tqEtaN α r₂.1 r₂.2.1 r₂.2.2) (tqEtaD α r₂.2.2)
            let sp : Tower.Tower3Spec (NFC.NF fIae) := .hexpHexp G₁.1 G₁.2
              (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
              (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2))
            if tqEtaChk G₁.1 G₁.2 (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2) &&
                tqEtaChk G₂.1 G₂.2 (tqEtaN α r₂.1 r₂.2.1 r₂.2.2) (tqEtaD α r₂.2.2) &&
                sp.certs then
              (toMEvN UT.kap (.exp av) (.exp b₁) (.exp b₂) e).map fun t ↦
                Tower.decide3 sp (fun _ ↦ NFC.mk fIae [0, 1])
                  (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
            else none
        | _ => none
    else none
  else none

/-- `η = (N/D)′` for the variable `x`: the numerator. -/
def tqEtaN0 {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] (N D : CPoly (NFC.NF f)) :
    CPoly (NFC.NF f) :=
  CPoly.sub (CPoly.mul (CPoly.deriv N) D) (CPoly.mul N (CPoly.deriv D))

/-- **Two exponentials of rational functions of `x` over `ℚ(i)`** (`eˣ cos(x/(x + 1))`): the
nodes of `e` are `i`, `exp b₁`, `exp b₂`, `bⱼ ∈ ℚ(i)(x)`; the decision `Tower.decide3` of the
shape `hexpHexp` over `ℚ(i)(x)`. -/
def tqFor0 (b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp b₁, .exp b₂] then
      (ratKx fIae UT.kap b₁).bind fun r₁ ↦
      (ratKx fIae UT.kap b₂).bind fun r₂ ↦
        let G₁ := tqRed (tqEtaN0 r₁.1 r₁.2) (CPoly.mul r₁.2 r₁.2)
        let G₂ := tqRed (tqEtaN0 r₂.1 r₂.2) (CPoly.mul r₂.2 r₂.2)
        let sp : Tower.Tower3Spec (NFC.NF fIae) := .hexpHexp G₁.1 G₁.2
          (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
          (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2))
        if tqEtaChk G₁.1 G₁.2 (tqEtaN0 r₁.1 r₁.2) (CPoly.mul r₁.2 r₁.2) &&
            tqEtaChk G₂.1 G₂.2 (tqEtaN0 r₂.1 r₂.2) (CPoly.mul r₂.2 r₂.2) && sp.certs then
          (toMEk2 UT.kap (.exp b₁) (.exp b₂) e).map fun t ↦
            Tower.decide3 sp (fun _ ↦ NFC.mk fIae [0, 1]) t
        else none
    else none
  else none

/-! ### Semantics -/

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A non-zero polynomial over the number field does not vanish at a non-constant element**
(the constants of `E` come from `Kc`; the image of the number field consists of constants). -/
lemma nf_eval_ne_zero (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) {f : CPoly ℚ}
    [Fact (Irreducible (toPoly f))] (ι : NFC.NF f →+* E) (hι : ∀ r, (ι r)′ = 0) (V : E)
    (hV : V′ ≠ 0) (q : CPoly (NFC.NF f)) (hq : isZero q = false) :
    eval₂ ι V (toPoly q) ≠ 0 := by
  classical
  have htr : Transcendental Kc V := transcendental_of_deriv_ne_zero hC hV
  have hinj : Function.Injective (algebraMap Kc E) := (algebraMap Kc E).injective
  let ψf : NFC.NF f → Kc := fun r ↦ Classical.choose (hconst (ι r) (hι r))
  have hψ : ∀ r, algebraMap Kc E (ψf r) = ι r := fun r ↦ Classical.choose_spec (hconst (ι r) (hι r))
  let ψ : NFC.NF f →+* Kc :=
    { toFun := ψf
      map_one' := hinj (by rw [hψ, map_one, map_one])
      map_mul' := fun a b ↦ hinj (by rw [hψ, map_mul, map_mul, hψ, hψ])
      map_zero' := hinj (by rw [hψ, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [hψ, map_add, map_add, hψ, hψ]) }
  have hcomp : (algebraMap Kc E).comp ψ = ι := RingHom.ext fun r ↦ hψ r
  intro h0
  have h1 : aeval V ((toPoly q).map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have h2 := transcendental_iff_injective.mp htr (h1.trans (map_zero _).symm)
  have h3 : toPoly q = 0 :=
    Polynomial.map_injective ψ ψ.injective (by rw [h2, Polynomial.map_zero])
  rw [← isZero_iff] at h3
  rw [h3] at hq
  cases hq

set_option maxHeartbeats 1600000 in
-- the derivative of the exponent `p x + N/D` for the derivation `(α v)⁻¹ d/dx`
lemma tqEta_deriv [Fact (Irreducible (toPoly fIae))] {F : Type} [Field F] [CharZero F]
    (dF : Differential F)
    (ι : NFC.NF fIae →+* F) (V a φ x : F) (hφ : φ = (a * V)⁻¹) (ha0 : a ≠ 0) (hV0 : V ≠ 0)
    (hx : x′ = 1) (hu : (rescale dF φ).deriv V = 1)
    (hιc' : ∀ r, (rescale dF φ).deriv (ι r) = 0)
    (hP : ∀ q : CPoly (NFC.NF fIae), isZero q = false → eval₂ ι V (toPoly q) ≠ 0)
    (α : NFC.NF fIae) (hια : ι α = a) (r : ℚ × CPoly (NFC.NF fIae) × CPoly (NFC.NF fIae))
    (hD0 : isZero r.2.2 = false) (w : F)
    (hbv : w = (r.1 : F) * x + eval₂ ι V (toPoly r.2.1) / eval₂ ι V (toPoly r.2.2))
    (G : CPoly (NFC.NF fIae) × CPoly (NFC.NF fIae))
    (hη : tqEtaChk G.1 G.2 (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2) = true) :
    isZero G.2 = false ∧
      (rescale dF φ).deriv w = eval₂ ι V (toPoly G.1) / eval₂ ι V (toPoly G.2) := by
  have hd : ∀ z : F, (rescale dF φ).deriv z = φ * z′ := fun z ↦ rfl
  have hdP : ∀ P : (NFC.NF fIae)[X], (rescale dF φ).deriv (eval₂ ι V P) =
      eval₂ ι V (derivative P) := fun P ↦
    @deriv_eval₂_const _ F _ _ (rescale dF φ) ι hιc' V hu P
  simp only [tqEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
  obtain ⟨hGd, hcross⟩ := hη
  refine ⟨hGd, ?_⟩
  have hGd' := hP _ hGd
  have hDd := hP _ hD0
  have h0 := (isZero_iff _).mp hcross
  have hc : eval₂ ι V (toPoly G.1) * eval₂ ι V (toPoly (tqEtaD α r.2.2)) =
      eval₂ ι V (toPoly G.2) * eval₂ ι V (toPoly (tqEtaN α r.1 r.2.1 r.2.2)) := by
    have := congrArg (eval₂ ι V) h0
    simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
    exact sub_eq_zero.mp this
  simp only [tqEtaD, tqEtaN, toPoly_mul, toPoly_add, toPoly_smul, toPoly_sub, toPoly_deriv,
    eval₂_mul, eval₂_add, eval₂_sub, eval₂_C, map_ratCast] at hc
  have hlin : eval₂ ι V (toPoly ([0, α] : CPoly (NFC.NF fIae))) = a * V := by
    rw [toPoly_cons, toPoly_cons, toPoly_nil]
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_zero, mul_zero,
      add_zero, zero_add, hια]
    ring
  rw [hlin] at hc
  rw [hbv, map_add, Derivation.leibniz, Derivation.leibniz_div, hdP, hdP]
  have hcx : (rescale dF φ).deriv (((r.1 : ℚ) : F)) = 0 := by
    rw [hd, deriv_ratCast_L, mul_zero]
  rw [hcx, hd x, hx, hφ]
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
  field_simp
  linear_combination (-1 : F) * hc

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, the number field `ℚ(i)` as a field of constants
theorem tqFor1_spec (av b e : UE) (ans : Bool) (h : tqFor1 av b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tqFor1 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hη, hcert⟩ := hchk
    set G := tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2) with hGdef
    -- `i`
    have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) :=
      hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
    have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
    have hκ0 : ρ UT.kap ≠ 0 := by
      intro h0
      rw [h0] at hκn
      norm_num at hκn
    have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
      simp [fIae, CPoly.toPoly]
      push_cast at hκn
      linear_combination hκn
    obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
    have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
    have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
    -- `α`, as a tree
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    obtain ⟨k, c⟩ := ak
    obtain ⟨hc0, hk⟩ := tqAlpha_spec fIae α k c hak
    have haT : ∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT (k, c)).ev g = a := by
      intro g hg3
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        rfl
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        show ((c : ℚ) : E) * g 3 = _
        rw [hg3]
    have ha0 : a ≠ 0 := by
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        exact Rat.cast_ne_zero.mpr hc0
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) hκ0
    -- the variable
    have hV := hR.2.1 av (hmem _ (by simp))
    have hT := hR.2.1 b (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV
    have hvd : (UE.val x ρ av)′ = a := by
      rw [polyK_val x ρ fIae UT.kap ι hιg av pv hpv, deriv_eval₂_const ι hιc x hx,
        ← toPoly_trim pv, htrimv, hadef]
      simp [CPoly.toPoly]
    have hV1 : V′ = a * V := by rw [hV.1, hvd]
    have hV0 := hV.2
    have hVd0 : V′ ≠ 0 := by rw [hV1]; exact mul_ne_zero ha0 hV0
    have hP : ∀ q : CPoly (NFC.NF fIae), isZero q = false → eval₂ ι V (toPoly q) ≠ 0 :=
      fun q hq ↦ nf_eval_ne_zero hC hconst ι hιc V hVd0 q hq
    -- the exponent
    obtain ⟨hD0, hbv⟩ := linXR_val x ρ fIae UT.kap (.exp av) ι hιg (by rw [← hVdef]; exact hP) b r hr
    rw [← hVdef] at hbv
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    -- the derivation `(α v)⁻¹ d/dx`
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
      @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
        change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
        rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
          hC k, map_zero, mul_zero])
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = eval₂ ι V (toPoly ([1] : CPoly (NFC.NF fIae))) /
        eval₂ ι V (toPoly ([0, 1] : CPoly (NFC.NF fIae))) := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      simp [CPoly.toPoly]
      field_simp
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    have hθ0 : θ ≠ 0 := by rw [hθdef]; exact mul_ne_zero ha0 hx0
    -- `η`
    have hdP : ∀ P : (NFC.NF fIae)[X], (rescale dE φ).deriv (eval₂ ι V P) =
        eval₂ ι V (derivative P) := fun P ↦
      @deriv_eval₂_const _ E _ _ (rescale dE φ) ι hιc' V hu P
    have hDb : (rescale dE φ).deriv (UE.val x ρ b) = eval₂ ι V (toPoly G.1) /
        eval₂ ι V (toPoly G.2) := by
      simp only [tqEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
      obtain ⟨hGd, hcross⟩ := hη
      have hGd' := hP _ hGd
      have hDd := hP _ hD0
      have h0 := (isZero_iff _).mp hcross
      have hc : eval₂ ι V (toPoly G.1) * eval₂ ι V (toPoly (tqEtaD α r.2.2)) =
          eval₂ ι V (toPoly G.2) * eval₂ ι V (toPoly (tqEtaN α r.1 r.2.1 r.2.2)) := by
        have := congrArg (eval₂ ι V) h0
        simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
        exact sub_eq_zero.mp this
      simp only [tqEtaD, tqEtaN, toPoly_mul, toPoly_add, toPoly_smul, toPoly_sub, toPoly_deriv,
        eval₂_mul, eval₂_add, eval₂_sub, eval₂_C, map_ratCast] at hc
      have hlin : eval₂ ι V (toPoly ([0, α] : CPoly (NFC.NF fIae))) = a * V := by
        rw [toPoly_cons, toPoly_cons, toPoly_nil]
        simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, map_zero, mul_zero,
          add_zero, zero_add, hadef]
        ring
      rw [hlin] at hc
      rw [hbv, map_add, Derivation.leibniz, Derivation.leibniz_div, hdP, hdP]
      have hcx : (rescale dE φ).deriv (((r.1 : ℚ) : E)) = 0 := by
        rw [hd, deriv_ratCast_L, mul_zero]
      rw [hcx, hd x, hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
      linear_combination (-1 : E) * hc
    have hT1 : (rescale dE φ).deriv (ρ (.exp b)) =
        eval₂ ι V (toPoly G.1) / eval₂ ι V (toPoly G.2) * ρ (.exp b) := by
      rw [← hDb, hd, hd, hT.1]
      ring
    have gen : ∀ z : E, z ∈ @Subfield.closure E _ (({V, θ, ρ (.exp b)} : Set E) ∪
        {c : E | (rescale dE φ).deriv c = 0}) := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          insert x (ρ '' {s | s ∈ e.nodes})) := hG z
      refine Subfield.closure_le.mpr ?_ hz
      have hcst : ∀ k : Kc, algebraMap Kc E k ∈ @Subfield.closure E _ (({V, θ, ρ (.exp b)} : Set E) ∪
          {c : E | (rescale dE φ).deriv c = 0}) := fun k ↦ Subfield.subset_closure (Or.inr (by
        show (rescale dE φ).deriv (algebraMap Kc E k) = 0
        rw [hd, deriv_algebraMap, hC, map_zero, mul_zero]))
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · exact hcst k
      · have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (hcst k) (Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact hcst k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rw [← hVdef]
            exact Subfield.subset_closure (Or.inl (Or.inl rfl))
          · rw [List.mem_singleton.mp h3]
            exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
    letI : Differential (NFC.NF fIae) := ⟨0⟩
    have key := @Tower.decide3_hexpPrim_spec (NFC.NF fIae) _ _ _ _ _ _ E _ (rescale dE φ)
      (fun _ ↦ rfl) [1] [0, 1] (CPoly.integrateRational [1] [0, 1]) G.1 G.2
      (CPoly.findMu (CPoly.simplePart G.2) (CPoly.residuePolyW G.1 G.2)) hcert ι V θ
      (ρ (.exp b)) hιc' hu hθ hT1 hθ0 hT.2 gen (fun _ ↦ NFC.mk fIae [0, 1])
      (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) t)
    have htv := toMEθ_val x ρ UT.kap (.exp av) (.exp b) (tqAT (k, c))
      (Tower.envEE ι V θ (ρ (.exp b)) fun _ ↦ NFC.mk fIae [0, 1]) a
      (haT _ (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg)) hVdef hθdef rfl
      (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg) ha0 e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) t).ev
        (Tower.envEE ι V θ (ρ (.exp b)) fun _ ↦ NFC.mk fIae [0, 1]) = φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, htv, haT _ (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, the number field `ℚ(i)`, the logarithm of the variable
theorem tqFor2_spec (av b₁ b₂ e : UE) (ans : Bool) (h : tqFor2 av b₁ b₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tqFor2 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, hr₂, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hη₁, hη₂⟩, hcert⟩ := hchk
    set G₁ := tqRed (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2) with hG₁def
    set G₂ := tqRed (tqEtaN α r₂.1 r₂.2.1 r₂.2.2) (tqEtaD α r₂.2.2) with hG₂def
    -- `i`
    have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) :=
      hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
    have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
    have hκ0 : ρ UT.kap ≠ 0 := by
      intro h0
      rw [h0] at hκn
      norm_num at hκn
    have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
      simp [fIae, CPoly.toPoly]
      push_cast at hκn
      linear_combination hκn
    obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
    have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
    have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    obtain ⟨k, c⟩ := ak
    obtain ⟨hc0, hk⟩ := tqAlpha_spec fIae α k c hak
    have haT : ∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT (k, c)).ev g = a := by
      intro g hg3
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        rfl
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        show ((c : ℚ) : E) * g 3 = _
        rw [hg3]
    have ha0 : a ≠ 0 := by
      rcases hk with ⟨rfl, hα⟩ | ⟨rfl, hα⟩
      · rw [hadef, hα, map_ratCast]
        exact Rat.cast_ne_zero.mpr hc0
      · rw [hadef, hα, map_mul, map_ratCast, hιg]
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) hκ0
    -- the variable
    have hV := hR.2.1 av (hmem _ (by simp))
    have hT₁ := hR.2.1 b₁ (hmem _ (by simp))
    have hT₂ := hR.2.1 b₂ (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV
    have hvd : (UE.val x ρ av)′ = a := by
      rw [polyK_val x ρ fIae UT.kap ι hιg av pv hpv, deriv_eval₂_const ι hιc x hx,
        ← toPoly_trim pv, htrimv, hadef]
      simp [CPoly.toPoly]
    have hV1 : V′ = a * V := by rw [hV.1, hvd]
    have hV0 := hV.2
    have hVd0 : V′ ≠ 0 := by rw [hV1]; exact mul_ne_zero ha0 hV0
    have hP : ∀ q : CPoly (NFC.NF fIae), isZero q = false → eval₂ ι V (toPoly q) ≠ 0 :=
      fun q hq ↦ nf_eval_ne_zero hC hconst ι hιc V hVd0 q hq
    obtain ⟨hD₁, hbv₁⟩ := linXR_val x ρ fIae UT.kap (.exp av) ι hιg
      (by rw [← hVdef]; exact hP) b₁ r₁ hr₁
    obtain ⟨hD₂, hbv₂⟩ := linXR_val x ρ fIae UT.kap (.exp av) ι hιg
      (by rw [← hVdef]; exact hP) b₂ r₂ hr₂
    rw [← hVdef] at hbv₁ hbv₂
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
      @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
        change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
        rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
          hC k, map_zero, mul_zero])
    have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 →
        z ∈ Set.range (algebraMap Kc E) := fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = V⁻¹ := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
    obtain ⟨hG₁0, hDb₁⟩ := tqEta_deriv dE ι V a φ x hφdef ha0 hV0 hx hu hιc' hP α hadef.symm r₁ hD₁
      _ hbv₁ G₁ hη₁
    obtain ⟨hG₂0, hDb₂⟩ := tqEta_deriv dE ι V a φ x hφdef ha0 hV0 hx hu hιc' hP α hadef.symm r₂ hD₂
      _ hbv₂ G₂ hη₂
    have hT1 : (rescale dE φ).deriv (ρ (.exp b₁)) =
        eval₂ ι V (toPoly G₁.1) / eval₂ ι V (toPoly G₁.2) * ρ (.exp b₁) := by
      rw [← hDb₁, hd, hd, hT₁.1]
      ring
    have hT2 : (rescale dE φ).deriv (ρ (.exp b₂)) =
        eval₂ ι V (toPoly G₂.1) / eval₂ ι V (toPoly G₂.2) * ρ (.exp b₂) := by
      rw [← hDb₂, hd, hd, hT₂.1]
      ring
    have gen : ∀ z : E, z ∈ adjoin Kc
        (insert θ ({V, ρ (.exp b₁), ρ (.exp b₂)} : Set E)) := fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · have hθm : θ ∈ adjoin Kc (insert θ ({V, ρ (.exp b₁), ρ (.exp b₂)} : Set E)) :=
          subset_adjoin Kc _ (Or.inl rfl)
        have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (IntermediateField.algebraMap_mem _ k) hθm
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact IntermediateField.algebraMap_mem _ k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rw [← hVdef]
            exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
            · rw [List.mem_singleton.mp h4]
              exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr rfl)))
    letI : Differential (NFC.NF fIae) := ⟨0⟩
    have key := Tower.decide3_hexpHexp_log (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (dE := rescale dE φ) (hDA := hDA') (fun _ ↦ rfl) G₁.1 G₁.2
      (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
      (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2)) hcert
      hC hconst' ι V (ρ (.exp b₁)) (ρ (.exp b₂)) θ hιc' hu hT1 hT2 hT₁.2 hT₂.2 hθ gen
      (fun _ ↦ NFC.mk fIae [0, 1])
      (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) t)
    have htv := toMEvN_val x ρ UT.kap (.exp av) (.exp b₁) (.exp b₂)
      (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) fun _ ↦ NFC.mk fIae [0, 1])
      hVdef rfl rfl hιg e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) t).ev
        (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) fun _ ↦ NFC.mk fIae [0, 1]) =
        φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, htv, haT _ (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

set_option maxHeartbeats 3200000 in
-- the derivative of a rational exponent over `ℚ(i)`
lemma tqEta0_deriv [Fact (Irreducible (toPoly fIae))] {F : Type} [Field F] [CharZero F]
    [Differential F] (ι : NFC.NF fIae →+* F) (x : F) (hx : x′ = 1) (hιc : ∀ r, (ι r)′ = 0)
    (hP : ∀ q : CPoly (NFC.NF fIae), isZero q = false → eval₂ ι x (toPoly q) ≠ 0)
    (r : CPoly (NFC.NF fIae) × CPoly (NFC.NF fIae)) (hD0 : isZero r.2 = false) (w : F)
    (hbv : w = eval₂ ι x (toPoly r.1) / eval₂ ι x (toPoly r.2))
    (G : CPoly (NFC.NF fIae) × CPoly (NFC.NF fIae))
    (hη : tqEtaChk G.1 G.2 (tqEtaN0 r.1 r.2) (CPoly.mul r.2 r.2) = true) :
    isZero G.2 = false ∧ w′ = eval₂ ι x (toPoly G.1) / eval₂ ι x (toPoly G.2) := by
  simp only [tqEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
  obtain ⟨hGd, hcross⟩ := hη
  refine ⟨hGd, ?_⟩
  have hGd' := hP _ hGd
  have hDd := hP _ hD0
  have h0 := (isZero_iff _).mp hcross
  have hc : eval₂ ι x (toPoly G.1) * (eval₂ ι x (toPoly r.2) * eval₂ ι x (toPoly r.2)) =
      eval₂ ι x (toPoly G.2) * eval₂ ι x (toPoly (tqEtaN0 r.1 r.2)) := by
    have := congrArg (eval₂ ι x) h0
    simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
    exact sub_eq_zero.mp this
  simp only [tqEtaN0, toPoly_mul, toPoly_sub, toPoly_deriv, eval₂_mul, eval₂_sub] at hc
  rw [hbv, Derivation.leibniz_div, deriv_eval₂_const ι hιc x hx,
    deriv_eval₂_const ι hιc x hx]
  simp only [smul_eq_mul]
  field_simp
  linear_combination (-1 : F) * hc

set_option maxHeartbeats 3200000 in
-- the number field `ℚ(i)` as a field of constants
theorem tqFor0_spec (b₁ b₂ e : UE) (ans : Bool) (h : tqFor0 b₁ b₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tqFor0 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, hr₂, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hchk
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hη₁, hη₂⟩, hcert⟩ := hchk
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) :=
    hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  have hP : ∀ q : CPoly (NFC.NF fIae), isZero q = false → eval₂ ι x (toPoly q) ≠ 0 :=
    fun q hq ↦ nf_eval_ne_zero hC hconst ι hιc x (by rw [hx]; exact one_ne_zero) q hq
  have hT₁ := hR.2.1 b₁ (hmem _ (by simp))
  have hT₂ := hR.2.1 b₂ (hmem _ (by simp))
  obtain ⟨hD₁, hv₁⟩ := ratKx_val x ρ fIae UT.kap ι hιg hP b₁ r₁ hr₁
  obtain ⟨hD₂, hv₂⟩ := ratKx_val x ρ fIae UT.kap ι hιg hP b₂ r₂ hr₂
  obtain ⟨-, hd₁⟩ := tqEta0_deriv ι x hx hιc hP r₁ hD₁ _ hv₁ _ hη₁
  obtain ⟨-, hd₂⟩ := tqEta0_deriv ι x hx hιc hP r₂ hD₂ _ hv₂ _ hη₂
  set G₁ := tqRed (tqEtaN0 r₁.1 r₁.2) (CPoly.mul r₁.2 r₁.2)
  set G₂ := tqRed (tqEtaN0 r₂.1 r₂.2) (CPoly.mul r₂.2 r₂.2)
  have ht₁ : (ρ (.exp b₁))′ = eval₂ ι x (toPoly G₁.1) / eval₂ ι x (toPoly G₁.2) *
      ρ (.exp b₁) := by rw [hT₁.1, hd₁]
  have ht₂ : (ρ (.exp b₂))′ = eval₂ ι x (toPoly G₂.1) / eval₂ ι x (toPoly G₂.2) *
      ρ (.exp b₂) := by rw [hT₂.1, hd₂]
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (.exp b₁), ρ (.exp b₂)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
      · exact Subfield.subset_closure (Or.inr hκ')
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
        · rw [List.mem_singleton.mp h3]
          exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  have key := Tower.decide3_hexpHexp_nat (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl)
    G₁.1 G₁.2 (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2))
    G₂.1 G₂.2 (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2)) hcert
    ι x (ρ (.exp b₁)) (ρ (.exp b₂)) hιc hx ht₁ ht₂ hT₁.2 hT₂.2 gen
    (fun _ ↦ NFC.mk fIae [0, 1]) t
  have htv := toMEk2_val x ρ UT.kap (.exp b₁) (.exp b₂)
    (Tower.envEE ι x (ρ (.exp b₁)) (ρ (.exp b₂)) fun _ ↦ NFC.mk fIae [0, 1])
    rfl rfl rfl hιg e t ht
  rw [htv] at key
  exact key.symm

end Spec

/-- The orders `k` of the roots `root(x, k)` of the expression. -/
def tqRootKs (e : UE) : List ℕ :=
  (e.nodes.filterMap fun m ↦ match m with
    | .root k .x => some k
    | _ => none).eraseDups

lemma tqRtG_ok (D : UE → Option Bool) (hD : UOK D) (k : ℕ) : UOK (uDecideRtG D k) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  exact uDecideRtG_spec D (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    hD e₀ ans' h' _ _ hC' hc' x' ρ' hx' hR' hG') k e ans h hC hconst x ρ hx hR hG

/-! ### The decision and the readings -/

/-- **The exponential nodes as the variable, in turn**: one more exponential (`tqFor1`) or two
(`tqFor2`). -/
def tqDecide (e : UE) : Option Bool :=
  match expNodes e with
  | [.exp a, .exp b] => firstAns [tqFor1 a b e, tqFor1 b a e, tqFor0 a b e]
  | [.exp a, .exp b, .exp c] => firstAns [tqFor2 a b c e, tqFor2 b a c e, tqFor2 c a b e]
  | _ => none

theorem tqDecide_ok : UOK tqDecide := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tqDecide at h
  split at h
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1
    · exact tqFor1_spec _ _ e ans h1.symm hC hconst x ρ hx hR hG
    · exact tqFor1_spec _ _ e ans h1.symm hC hconst x ρ hx hR hG
    · exact tqFor0_spec _ _ e ans h1.symm hC hconst x ρ hx hR hG
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 <;> exact tqFor2_spec _ _ _ e ans h1.symm hC hconst x ρ hx hR hG
  · cases h

/-- **`tqDecide` after the readings**: as it is, in `u = log x` or `v = exp x` (`twBase`), and in
`w = root(x, k)` (`uDecideRtG`, then `twBase`). -/
def tqChain (e : UE) : Option Bool :=
  (((tqDecide e).orElse fun _ ↦ twBase tqDecide e).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG tqDecide k e) (tqRootKs e)).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG (twBase tqDecide) k e) (tqRootKs e)

theorem tqChain_ok : UOK tqChain := by
  have h0 := tqDecide_ok
  have h1 : UOK (twBase tqDecide) := twBase_ok _ h0
  have h2 : UOK (fun e ↦ twFirst (fun k ↦ uDecideRtG tqDecide k e) (tqRootKs e)) :=
    twFirst_ok (fun k ↦ uDecideRtG tqDecide k) (fun k ↦ tqRtG_ok _ h0 k) tqRootKs
  have h3 : UOK (fun e ↦ twFirst (fun k ↦ uDecideRtG (twBase tqDecide) k e) (tqRootKs e)) :=
    twFirst_ok (fun k ↦ uDecideRtG (twBase tqDecide) k) (fun k ↦ tqRtG_ok _ h1 k) tqRootKs
  exact ((h0.orElse h1).orElse h2).orElse h3

end Uni
