import RischTragerBronstein.Mixed.TrigMulti240
import RischTragerBronstein.Mixed.MTFinal
import RischTragerBronstein.Elementary.CommonExt

/-!
# Several trigonometric arguments over a tower: the decision is correct (a240)

`MTower.trigMulti_sound`: every answer of `trigMultiD` (`Mixed/TrigMulti240.lean`) is correct,
in every realization `T` of height `k + 1` and every field `L = F (k+1)(τ₁, …, τ_r)` with
`τ_s′ = κ u_s′ τ_s`, `κ² = −1`.

* `trigMulti_rde_of_elem` (necessity): an elementary integral of `c₀ + ∑ c_m τ^m` lives in an
  elementary extension `E` of `L`; Liouville's theorem (`liouville_strong`) puts its form in
  `F₁(τ₁, …, τ_r)`, `F₁` the tower realized over the constants of `E` (`exists_lift`);
  `RTB240.liouP` then solves every `y′ + κ (∑ m_s u_s)′ y = c_m` in `F₁`, and `rdeTopB`
  succeeds because it decides the equation in every realization (`rdeTopB_iff'`).
* sufficiency: the solutions `y_m ∈ F (k+1)` give the antiderivative `∑ y_m τ^m`; the term
  `c₀` is `elM`'s (`elM_sound`), `L` being elementary over `F (k+1)`
  (`RTB240.chain_isElementary`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}

lemma mtermsOK_spec {k : ℕ} {bns : List (GPoly (LC k))} {terms : List (MTerm k)}
    (h : mtermsOK Fc ks k bns terms = true) :
    (∀ p ∈ terms, p.1.length = bns.length ∧ (∃ j ∈ p.1, j ≠ 0) ∧
      degOK Fc ks k (combP Fc ks k bns p.1) = true ∧
      GPoly.isZero (MO Fc ks k).cplx p.2.2 = false) ∧ (terms.map Prod.fst).Nodup := by
  unfold mtermsOK at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨fun p hp ↦ ?_, h.2⟩
  have h1 := h.1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true'] at h1
  obtain ⟨⟨⟨a, j, hj, hj0⟩, c⟩, d⟩ := h1
  exact ⟨a, ⟨j, hj, hj0⟩, c, d⟩

lemma exists_antideriv_list {α K : Type*} [Field K] [Differential K] (F : α → K) :
    ∀ l : List α, (∀ p ∈ l, ∃ w : K, w′ = F p) → ∃ W : K, W′ = (l.map F).sum
  | [], _ => ⟨0, by simp⟩
  | p :: l, h => by
    obtain ⟨w, hw⟩ := h p List.mem_cons_self
    obtain ⟨W, hW⟩ := exists_antideriv_list F l fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨w + W, by rw [map_add, hw, hW, List.map_cons, List.sum_cons]⟩

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The pairs in an extension. -/
lemma pairs_map {E : Type u} [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
    [CharZero E] (TE : MTower Fc ks (constants E) E)
    (hev : ∀ m q, TE.ev m q = algebraMap L E (T.ev m q)) (κ : Cc) (κE : constants E)
    (hκE : algebraMap (constants E) E κE = algebraMap L E (algebraMap Cc L κ)) (k : ℕ) :
    ∀ (τs : List L) (bns : List (GPoly (LC k))),
      (T.pairs κ k τs bns).map (fun p ↦ (algebraMap L E p.1, algebraMap L E p.2)) =
        TE.pairs κE k (τs.map (algebraMap L E)) bns
  | [], _ => by simp [pairs]
  | _ :: _, [] => by simp [pairs]
  | τ :: l, bn :: bl => by
    rw [pairs, List.map_cons, List.map_cons, pairs, pairs_map TE hev κ κE hκE k l bl, hκE, hev,
      deriv_algebraMap, map_mul]

set_option maxHeartbeats 4000000 in
/-- **Necessity**: an elementary integral forces every equation of a monomial to be solvable,
i.e. `rdeTopB` to succeed on every term. -/
theorem trigMulti_rde_of_elem (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (k : ℕ) (hn : T.n = k + 1) (κ : Cc) (hκ : κ ^ 2 = -1) (bns : List (GPoly (LC k)))
    (hind : indepM Fc ks k bns = true) (hc : certC Fc ks lv (k + 1) = true)
    (c0 : LC (k + 1)) (terms : List (MTerm k)) (fast : Bool)
    (htok : mtermsOK Fc ks k bns terms = true)
    (τs : List L) (hlen : τs.length = bns.length)
    (hτs : ∀ p ∈ List.zip τs bns, p.1 ≠ 0 ∧
      p.1′ = algebraMap Cc L κ * (T.ev (k + 1) (bCode Fc ks k p.2))′ * p.1)
    (hgen : ∀ z : L, z ∈ RTB240.chain (T.F (k + 1)) (T.pairs κ k τs bns))
    (hel : HasElementaryIntegral (T.ev (k + 1) c0 +
      (terms.map fun p ↦ T.evPC κ k p.2.1 / T.evPC κ k p.2.2 *
        RTB240.mon (T.pairs κ k τs bns) p.1).sum)) :
    terms.all (fun p ↦ (rdeTopB Fc ks fast k (combP Fc ks k bns p.1) 1 p.2.1 p.2.2).isSome) = true := by
  classical
  have hcl : certLevel Fc ks lv k = true := by
    have hc' := hc
    rw [certX_succ, Bool.and_eq_true] at hc'; exact hc'.2
  have hck : ∀ a, ks k = .exp a →
      ∀ u ∈ mrel Fc ks k ((MO Fc ks k).deriv a :: gensDC Fc ks k), u.getD 0 0 = 0 :=
    fun a hka ↦ certLevel_exp hka hcl
  obtain ⟨hterm, hnd⟩ := mtermsOK_spec htok
  obtain ⟨E, _, _, _, _, hE, g, hg⟩ := hel
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  obtain ⟨TE, hTEn, hTEts, hTEev, hTEmem⟩ := T.exists_lift E
  set ψ := algebraMap L E with hψ
  have MSE := TE.mspecs hmon hdeg lv (k + 1) (by omega) hc
  have hME := MSE.hyp
  have hkE : TE.Tr k := hME.tr.of_succ
  have hψd : ∀ z : L, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
  have hκE0 : (ψ (algebraMap Cc L κ))′ = 0 := by
    rw [hψd, deriv_algebraMap, T.hC, map_zero, map_zero]
  obtain ⟨κE, hκEL⟩ : ∃ κE : constants E, algebraMap (constants E) E κE =
      ψ (algebraMap Cc L κ) := ⟨⟨ψ (algebraMap Cc L κ), hκE0⟩, rfl⟩
  have hκE : κE ^ 2 = -1 := by
    apply (algebraMap (constants E) E).injective
    rw [map_pow, hκEL, ← map_pow, ← map_pow, hκ]
    simp
  have hevPC : ∀ p : GPoly (LC k × LC k), TE.evPC κE k p = ψ (T.evPC κ k p) := fun p ↦ by
    induction p with
    | nil => simp [evPC]
    | cons c p ih =>
      simp only [evPC, List.foldr_cons] at ih ⊢
      rw [ih, hTEev, hTEev, hTEts, hκEL]
      simp only [map_add, map_mul]
  -- the exponentials in `E`
  set PE := TE.pairs κE k (τs.map ψ) bns with hPE
  have hPmap : (T.pairs κ k τs bns).map (fun p ↦ (ψ p.1, ψ p.2)) = PE :=
    T.pairs_map TE hTEev κ κE hκEL k τs bns
  have hlenE : (τs.map ψ).length = bns.length := by rw [List.length_map, hlen]
  have hPElen : PE.length = bns.length := TE.length_pairs κE k _ bns hlenE
  have hGE : RTB240.Good (TE.F (k + 1)) PE := TE.good_pairs κE k (τs.map ψ) bns (by
    intro p hp
    rw [List.zip_map_left] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h0, h1⟩ := hτs q hq
    refine ⟨(map_ne_zero ψ).mpr h0, ?_⟩
    change (ψ q.1)′ = algebraMap (constants E) E κE * (TE.ev (k + 1) (bCode Fc ks k q.2))′ * ψ q.1
    rw [hψd, h1, map_mul, map_mul, ← hψd, ← hTEev, ← hκEL])
  have hIE : RTB240.Indep (TE.F (k + 1)) PE :=
    TE.indep_pairs k hME κE hκE bns hind (τs.map ψ) hlenE
  have hFE : DerivClosed (TE.F (k + 1)) := TE.derivClosed (k + 1)
  have hconstE : ∀ z : E, z′ = 0 → z ∈ TE.F (k + 1) := fun z hz ↦
    (TE.F (k + 1)).algebraMap_mem (⟨z, hz⟩ : constants E)
  -- Liouville's theorem, and its data in the chain
  obtain ⟨ι, s, c, u, v, hdata, hv, heq⟩ := liouville_strong hE _ g hg
  have hLB : ∀ z : L, ψ z ∈ RTB240.chain (TE.F (k + 1)) PE := fun z ↦ by
    rw [← hPmap]
    exact RTB240.chain_map (algebraMap L E) (T.F (k + 1)) (TE.F (k + 1))
      (fun w hw ↦ hTEmem (k + 1) w hw)
      (fun c ↦ hconstE _ (by rw [deriv_algebraMap, deriv_algebraMap, T.hC, map_zero, map_zero]))
      _ z (hgen z)
  have hcf : ∀ z ∈ constField L E, z ∈ RTB240.chain (TE.F (k + 1)) PE := by
    let N : IntermediateField L E :=
      { (RTB240.chain (TE.F (k + 1)) PE).toSubfield with algebraMap_mem' := hLB }
    have hle : constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ RTB240.le_chain PE (hconstE z hz)
    exact fun z hz ↦ hle hz
  -- the integrand as a sum over the exponent vectors
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : List ℤ, m₀ = List.replicate PE.length 0 := ⟨_, rfl⟩
  obtain ⟨cf, hcfdef⟩ : ∃ cf : List ℤ → E, cf = fun m ↦
      if m = m₀ then ψ (T.ev (k + 1) c0) else
        (terms.map fun p ↦ if p.1 = m then ψ (T.evPC κ k p.2.1 / T.evPC κ k p.2.2) else 0).sum :=
    ⟨_, rfl⟩
  have hne₀ : ∀ p ∈ terms, p.1 ≠ m₀ := fun p hp h0 ↦ by
    obtain ⟨j, hj, hj0⟩ := (hterm p hp).2.1
    rw [h0, hm₀] at hj
    exact hj0 (List.eq_of_mem_replicate hj)
  have hcfp : ∀ p ∈ terms, cf p.1 = ψ (T.evPC κ k p.2.1 / T.evPC κ k p.2.2) := fun p hp ↦ by
    rw [hcfdef]
    simp only
    rw [if_neg (hne₀ p hp)]
    exact sum_ite_key (fun q : MTerm k ↦ q.1)
      (fun q ↦ ψ (T.evPC κ k q.2.1 / T.evPC κ k q.2.2)) terms hnd p hp
  have hm₀S : m₀ ∉ (terms.map Prod.fst).toFinset := fun h ↦ by
    rw [List.mem_toFinset] at h
    obtain ⟨p, hp, hp0⟩ := List.mem_map.mp h
    exact hne₀ p hp hp0
  have hsum : ∑ m ∈ insert m₀ (terms.map Prod.fst).toFinset, cf m * RTB240.mon PE m =
      ψ (T.ev (k + 1) c0 + (terms.map fun p ↦ T.evPC κ k p.2.1 / T.evPC κ k p.2.2 *
        RTB240.mon (T.pairs κ k τs bns) p.1).sum) := by
    rw [Finset.sum_insert hm₀S, List.sum_toFinset _ hnd, List.map_map, map_add, map_list_sum,
      List.map_map]
    congr 1
    · rw [hcfdef]
      simp only [if_true]
      rw [hm₀, RTB240.mon_zero, mul_one]
    · congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      simp only [Function.comp]
      rw [hcfp p hp, map_mul, MTower.map_mon ψ, hPmap]
  have hSlen : ∀ m ∈ insert m₀ (terms.map Prod.fst).toFinset, m.length = PE.length := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · rw [hm₀, List.length_replicate]
    · rw [List.mem_toFinset] at hm'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
      rw [hPElen]
      exact (hterm p hp).1
  have hcoefE : ∀ p : MTerm k, ψ (T.evPC κ k p.2.1 / T.evPC κ k p.2.2) ∈ TE.F (k + 1) :=
    fun p ↦ by
      rw [map_div₀, ← hevPC, ← hevPC]
      exact div_mem (TE.evPC_mem k hkE κE hκE _) (TE.evPC_mem k hkE κE hκE _)
  have hcfmem : ∀ m ∈ insert m₀ (terms.map Prod.fst).toFinset, cf m ∈ TE.F (k + 1) := by
    intro m _
    rw [hcfdef]
    simp only
    split_ifs
    · rw [← hTEev]
      exact TE.ev_mem (k + 1) c0
    · refine list_sum_mem fun x hx ↦ ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      split_ifs
      · exact hcoefE p
      · exact zero_mem _
  have key := RTB240.liouP hFE hconstE s c (fun i hi ↦ (hdata i hi).1) PE hGE hIE _ hSlen cf
    hcfmem u v (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩) (hcf _ hv)
    (hsum.trans heq)
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨hpl, hpnz, hpdeg, hpD⟩ := hterm p hp
  obtain ⟨y₀, hy₀, hyy⟩ := key p.1 (Finset.mem_insert_of_mem
    (List.mem_toFinset.mpr (List.mem_map_of_mem hp))) hpnz
  rw [hcfp p hp, TE.om_pairs κE k hkE (τs.map ψ) bns hlenE p.1, map_div₀, ← hevPC, ← hevPC] at hyy
  refine (TE.rdeTopB_iff' fast k hME hck κE hκE _ hpdeg 1 one_ne_zero p.2.1 p.2.2 hpD).mp
    ⟨y₀, hy₀, ?_⟩
  rw [← hyy]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
/-- **`c₀ + ∑ c_m e^{i (m · u)}` over a tower is decided**: every answer of `trigMultiD` is
correct, in every realization `T` of height `k + 1` and every field
`L = F (k+1)(τ₁, …, τ_r)`, `τ_s′ = κ u_s′ τ_s`, `κ² = −1`. -/
theorem trigMulti_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (k : ℕ) (hn : T.n = k + 1) (κ : Cc) (hκ : κ ^ 2 = -1) (bns : List (GPoly (LC k)))
    (c0 : LC (k + 1)) (terms : List (MTerm k)) (fast : Bool) (N : ℕ) (b : Bool)
    (hD : trigMultiD Fc ks lv k bns c0 terms fast N = some b)
    (τs : List L) (hlen : τs.length = bns.length)
    (hτs : ∀ p ∈ List.zip τs bns, p.1 ≠ 0 ∧
      p.1′ = algebraMap Cc L κ * (T.ev (k + 1) (bCode Fc ks k p.2))′ * p.1)
    (hgen : ∀ z : L, z ∈ RTB240.chain (T.F (k + 1)) (T.pairs κ k τs bns)) :
    HasElementaryIntegral (T.ev (k + 1) c0 +
      (terms.map fun p ↦ T.evPC κ k p.2.1 / T.evPC κ k p.2.2 *
        RTB240.mon (T.pairs κ k τs bns) p.1).sum) ↔ b = true := by
  classical
  unfold trigMultiD at hD
  by_cases hchk : (indepM Fc ks k bns && mtermsOK Fc ks k bns terms && curveShape Fc &&
      certC Fc ks lv (k + 1)) = true
  swap
  · rw [if_neg hchk] at hD; cases hD
  rw [if_pos hchk] at hD
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hind, htok⟩, hsh⟩, hc⟩ := hchk
  have hcl : certLevel Fc ks lv k = true := by
    have hc' := hc
    rw [certX_succ, Bool.and_eq_true] at hc'; exact hc'.2
  have MS := T.mspecs hmon hdeg lv (k + 1) (by omega) hc
  have hM := MS.hyp
  have hk : T.Tr k := hM.tr.of_succ
  have hck : ∀ a, ks k = .exp a →
      ∀ u ∈ mrel Fc ks k ((MO Fc ks k).deriv a :: gensDC Fc ks k), u.getD 0 0 = 0 :=
    fun a hka ↦ certLevel_exp hka hcl
  obtain ⟨hterm, hnd⟩ := mtermsOK_spec htok
  have hG : RTB240.Good (T.F (k + 1)) (T.pairs κ k τs bns) := T.good_pairs κ k τs bns hτs
  -- `L` is elementary over `F (k + 1)`
  have hEl : IsElementaryExtension (T.F (k + 1)) L := by
    obtain ⟨N', hN', hmem⟩ := RTB240.chain_isElementary (T.derivClosed (k + 1)) _ hG
    have htop : N' = ⊤ := eq_top_iff.mpr fun z _ ↦ hmem z (hgen z)
    unfold IsElementaryExtension
    rw [← htop]
    exact hN'
  -- the term without the exponentials
  obtain ⟨Tk, hTkn, hTkev, hTkgen, -⟩ := T.exists_sub (k + 1) (by omega)
  have hc0L : algebraMap (T.F (k + 1)) L (Tk.ev (k + 1) c0) = T.ev (k + 1) c0 :=
    hTkev (k + 1) le_rfl c0
  have hc0iff : ∀ b0, elM Fc ks lv (k + 1) c0 N = some b0 →
      (HasElementaryIntegral (T.ev (k + 1) c0) ↔ b0 = true) := fun b0 hb0 ↦ by
    obtain ⟨hiff, -⟩ := elM_sound hmon hdeg hsh Tk (k + 1) hTkn hc hTkgen c0 N b0 hb0
    rw [← hc0L, hasElementaryIntegral_elementary_iff hEl]
    exact hiff
  split_ifs at hD with hall
  · -- every equation is solvable: the terms have the antiderivative `∑ y_m τ^m`
    have hall' := List.all_eq_true.mp hall
    obtain ⟨W, hW⟩ := exists_antideriv_list (fun p : MTerm k ↦
      T.evPC κ k p.2.1 / T.evPC κ k p.2.2 * RTB240.mon (T.pairs κ k τs bns) p.1) terms
      (fun p hp ↦ by
        obtain ⟨hpl, hpnz, hpdeg, hpD⟩ := hterm p hp
        obtain ⟨y, -, hy⟩ := (T.rdeTopB_iff' fast k hM hck κ hκ _ hpdeg 1 one_ne_zero p.2.1 p.2.2
          hpD).mpr (hall' p hp)
        refine ⟨y * RTB240.mon (T.pairs κ k τs bns) p.1, ?_⟩
        rw [Derivation.leibniz, RTB240.mon_deriv _ hG, T.om_pairs κ k hk τs bns hlen p.1, ← hy]
        simp only [smul_eq_mul]
        push_cast
        ring)
    rw [← hW, ← hc0iff b hD]
    constructor
    · intro h
      have h1 := h.sub_in (hasElementaryIntegralIn_deriv W)
      rwa [add_sub_cancel_right] at h1
    · intro h
      exact h.add_in (hasElementaryIntegralIn_deriv W)
  · obtain rfl := Option.some.inj hD
    simp only [Bool.false_eq_true, iff_false]
    intro hel
    exact hall (T.trigMulti_rde_of_elem (lv := lv) hmon hdeg k hn κ hκ bns hind hc c0 terms fast htok
      τs hlen hτs hgen hel)

end MTower

end Curves.MT
