import RischTragerBronstein.Mixed.LaurentArgDecide
import RischTragerBronstein.Mixed.TrigNest
import RischTragerBronstein.Mixed.UnifiedTrigHexpMore

/-!
# Three nesting levels: an exponential of a Laurent polynomial in an exponential (a141)

`sin(sin(sin x))`, `exp(sin(sin x))`, `cos(sin(sin x)) cos(sin x) cos x`: read as in `TrigNest`
(`sin b = (τ − 1/τ)/(2i)`, `τ = exp(i b)`), the expression has the nodes `i`, `v = exp(α x + β)`,
`t₁ = exp b₁` with `b₁ = p x + R(v)` and `t₂ = exp b₂` with `b₂` a rational function of `v` and
`t₁` (over `ℚ(i)`) whose derivative, for `D = (α v)⁻¹ d/dx`, is a Laurent polynomial `G/t₁ᵏ`
in `t₁` (`k ≥ 1`, `t₁ ∤ G`, `deg G > k`; `sin(sin x)` gives `b₂ = (t₁ − 1/t₁)/2`). The tower
`ℚ(i)(v)(t₁)(t₂)` is decided by `Tower.decideEL` (`LaurentArgDecide`: Risch equations
`y′ + (j − s)(G/t₁ᵏ) y = Aⱼ/c` in `ℚ(i)(v)(t₁)`, for an integrand whose denominator is a monomial
in `t₂`), under the logarithm `θ = α x` of `v` (`decideEL_log`).

* `Tower.decideEL_log`: the decision in the subfield `N = Kc(x, t₁, t₂)`, `E = N(θ)`;
* `Uni.tlFor`, `Uni.tlFor_spec`; `Uni.tlDecide_ok : UOK tlDecide`, `Uni.tlChain_ok : UOK tlChain`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower

open CPoly GenAnti

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **The shape of `decideEL` under a logarithm of the variable.** -/
theorem decideEL_log {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [dE : Differential E] [hDA : DifferentialAlgebra Kc E] [CharZero Kc]
    [CharZero E]
    (h0 : ∀ r : R, r′ = 0) (Hn Hd μ : CPoly R) (hh : hexpCerts Hn Hd μ = true)
    (G : GPoly (GFrac R)) (k : ℕ) (hc : elCerts G k = true) (cs : ℕ → R) (tA : ME)
    (hA : elArgChk Hn Hd cs tA G k = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (ι : R →+* E) (x t₁ t₂ θ : E) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ * t₂) (h₂ : t₂ ≠ 0) (hθ : θ′ = x⁻¹)
    (gen : ∀ z : E, z ∈ adjoin Kc (insert θ ({x, t₁, t₂} : Set E)))
    (e : ME) (b : Bool) (hb : decideEL Hn Hd G k cs e = some b) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔ b = true := by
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
  have ht₁N : t₁′ ∈ N := by
    rw [ht₁]; exact mul_mem (div_mem (hevN _) (hevN _)) h1N
  have henvN : ∀ i, envA ι x t₁ cs i ∈ N ∧ (envA ι x t₁ cs i)′ ∈ N := by
    intro i
    match i with
    | 0 => exact ⟨hxN, by rw [show envA ι x t₁ cs 0 = x from rfl, hx]; exact one_mem N⟩
    | 1 => exact ⟨h1N, ht₁N⟩
    | 2 => exact ⟨h1N, ht₁N⟩
    | n + 3 =>
      refine ⟨hιN _, ?_⟩
      rw [show envA ι x t₁ cs (n + 3) = ι (cs n) from rfl, hι]
      exact zero_mem N
  have hAN := Uni.thm_me_ev_mem_deriv N (envA ι x t₁ cs) henvN tA
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with h | h | h
      · rw [show w = x from h, hx]
        exact one_mem _
      · rw [show w = t₁ from h]
        exact ht₁N
      · rw [show w = t₂ from h, ht₂]
        exact mul_mem hAN.2 h2N)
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
  have hvalA : ((tA.ev (envA ιN xN uN cs) : N) : E) = tA.ev (envA ι x t₁ cs) := by
    have h := ME.map_ev (algebraMap N E) (envA ιN xN uN cs) tA
    have henv : (fun i ↦ algebraMap N E (envA ιN xN uN cs i)) = envA ι x t₁ cs := by
      funext i
      match i with
      | 0 => exact hxNd
      | 1 => exact huN
      | 2 => exact huN
      | n + 3 => exact hιNd _
    rw [henv] at h
    exact h
  have key := decideEL_nat (L := N) h0 Hn Hd μ hh G k hc cs tA hA ιN xN uN vN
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
    (fun h ↦ h₁ (by rw [← huN, h]; rfl))
    (Subtype.ext (by
      show ((vN : N) : E)′ = ((tA.ev (envA ιN xN uN cs) : N) : E)′ * ((vN : N) : E)
      rw [hvalA, hvN]
      exact ht₂))
    (fun h ↦ h₂ (by rw [← hvN, h]; rfl))
    hgenN e b hb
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

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

/-- **The proposal `(G, k)`**: the derivative of the code of `tA` over `R(x)(t₁)`, its
denominator `c t₁ᵏ'`, the common powers of `t₁` removed (checked by `Tower.elArgChk`). -/
def tlArg {R : Type} [Field R] [DecidableEq R] [HasNatTest R] (Hn Hd : CPoly R) (cs : ℕ → R)
    (tA : ME) : Option (GPoly (GFrac R) × ℕ) :=
  let q := (ops₂h Hn Hd).deriv (tA.comp ((ops₁g R).monomial (hexpW Hn Hd)) (atom2 cs))
  let sd := GPoly.splitX (ops₁g R) q.2
  match GPoly.trim (ops₁g R) sd.2 with
  | [c] =>
    let sn := GPoly.splitX (ops₁g R) q.1
    if sn.1 < sd.1 then
      some (sn.2.map fun a ↦ (ops₁g R).mul a ((ops₁g R).inv c), sd.1 - sn.1)
    else none
  | _ => none

/-- **The variable `v = exp av`, `t₁ = exp b₁` (`b₁ = p x + R(v)`), `t₂ = exp b₂` with
`D b₂ = G/t₁ᵏ` Laurent in `t₁`, `x` only inside the nodes**: the decision `Tower.decideEL`
over `ℚ(i)(v)` for `φ e`, `φ = (α v)⁻¹`, under the logarithm `α x` of `v`. -/
def tlFor (av b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b₁, .exp b₂] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b₁).bind fun r₁ ↦
      (toMEvN UT.kap (.exp av) (.exp b₁) (.exp b₁) b₂).bind fun tA ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
            let G₁ := tqRed (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2)
            (tlArg G₁.1 G₁.2 (fun _ ↦ NFC.mk fIae [0, 1]) tA).bind fun gk ↦
            if tqEtaChk G₁.1 G₁.2 (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2) &&
                Tower.hexpCerts G₁.1 G₁.2
                  (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) &&
                Tower.elCerts gk.1 gk.2 &&
                Tower.elArgChk G₁.1 G₁.2 (fun _ ↦ NFC.mk fIae [0, 1]) tA gk.1 gk.2 then
              (toMEvN UT.kap (.exp av) (.exp b₁) (.exp b₂) e).bind fun t ↦
                Tower.decideEL G₁.1 G₁.2 gk.1 gk.2 (fun _ ↦ NFC.mk fIae [0, 1])
                  (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
            else none
        | _ => none
    else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, the number field `ℚ(i)`, the logarithm of the variable
theorem tlFor_spec (av b₁ b₂ e : UE) (ans : Bool) (h : tlFor av b₁ b₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tlFor at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tA, htA, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨gk, hgk, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hη₁, hcert⟩, hcEL⟩, hA⟩ := hchk
    set G₁ := tqRed (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2) with hG₁def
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
    rw [← hVdef] at hbv₁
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
    obtain ⟨hG₁0, hDb₁⟩ := tqEta_deriv dE ι V a φ x hφdef ha0 hV0 hx hu hιc' hP α hadef.symm r₁
      hD₁ _ hbv₁ G₁ hη₁
    have hT1 : (rescale dE φ).deriv (ρ (.exp b₁)) =
        eval₂ ι V (toPoly G₁.1) / eval₂ ι V (toPoly G₁.2) * ρ (.exp b₁) := by
      rw [← hDb₁, hd, hd, hT₁.1]
      ring
    -- the argument `b₂` as a tree over `v`, `t₁`, `i`
    have hvA : tA.ev (envA ι V (ρ (.exp b₁)) fun _ ↦ NFC.mk fIae [0, 1]) = UE.val x ρ b₂ :=
      toMEvN_val x ρ UT.kap (.exp av) (.exp b₁) (.exp b₁) _ hVdef rfl rfl
        (by show ι (NFC.mk fIae [0, 1]) = _; exact hιg) b₂ tA htA
    have hT2 : (rescale dE φ).deriv (ρ (.exp b₂)) =
        (rescale dE φ).deriv (tA.ev (envA ι V (ρ (.exp b₁)) fun _ ↦ NFC.mk fIae [0, 1])) *
          ρ (.exp b₂) := by
      rw [hvA, hd, hd, hT₂.1]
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
    have key := Tower.decideEL_log (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (dE := rescale dE φ) (hDA := hDA') (fun _ ↦ rfl) G₁.1 G₁.2
      (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) hcert
      gk.1 gk.2 hcEL (fun _ ↦ NFC.mk fIae [0, 1]) tA hA
      hC hconst' ι V (ρ (.exp b₁)) (ρ (.exp b₂)) θ hιc' hu hT1 hT₁.2 hT2 hT₂.2 hθ gen
      (ME.mul (ME.inv (ME.mul (tqAT (k, c)) (ME.atom 0))) t) ans h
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

end Spec

/-- **The three exponential nodes in every order** (variable, middle level, top level). -/
def tlDecide (e : UE) : Option Bool :=
  match expNodes e with
  | [.exp a, .exp b, .exp c] =>
    firstAns [tlFor a b c e, tlFor a c b e, tlFor b a c e, tlFor b c a e, tlFor c a b e,
      tlFor c b a e]
  | _ => none

theorem tlDecide_ok : UOK tlDecide := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tlDecide at h
  split at h
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;>
      exact tlFor_spec _ _ _ e ans h1.symm hC hconst x ρ hx hR hG
  · cases h

/-- **`tlDecide` after the readings**: as it is, and in `u = log x` or `v = exp x` (`twBase`). -/
def tlChain (e : UE) : Option Bool :=
  (tlDecide e).orElse fun _ ↦ twBase tlDecide e

theorem tlChain_ok : UOK tlChain :=
  tlDecide_ok.orElse (twBase_ok _ tlDecide_ok)

end Uni
