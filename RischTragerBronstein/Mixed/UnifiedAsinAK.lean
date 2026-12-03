import RischTragerBronstein.Mixed.AsinAKCore
import RischTragerBronstein.Mixed.UnifiedAsinQR

/-!
# The square root of the arctangent of an arcsine beside a third arcsine (#1316): the decider

`1/(2√(9 − x²) asin(x/5)² √(atan(asin(x/3))) + 2√(9 − x²) √(atan(asin(x/3))))`: after the real
branch of `√(9 − x²) = 3√(1 − x²/9)` (`brFind`) and the first conic read on a line (`asnDC`,
`RNG.rnRun`, `dzRun`), the integrand is `U + G/(z (t² + a))` over the curve `F = ℚ(w, y)`.

* **The reading** (`akFind`, untrusted): the nodes `y = √P`, `b = atan u_b`, `t = atan u_t`,
  `A = atan(s b)`, `z = √A`; an inverted subterm `D` (`QR.invCands`), `e = U + W D⁻¹` (`linZ`),
  `D = c₂ z (t² + a)` (`denRead`, from the terms of `D`), `W = G`, `c₂, G ∈ ℚ(w, y)`.
* **The checks** (`akCore`): the data of `tx2Core` for the curve and the two arcsines,
  `A = atan(s b)`, `z = √A`, `c₂`, `G` nonzero elements `r₀` or `r₁ y`, `a ≠ 0`, the two identities
  by zero tests, `U` free of `t`. **`akCore_spec`**: not elementary (`AKC.ak_not_elem`).
* `akD`, `akD₁ = asnDC (RNG.rnRun (dzRun akD))`, `akB` (the real branch of `brFind`), `akB_spec`;
  the gate `akGate`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace AK

open UE TP XP TX CPoly RS QR

/-! ### The data and the checks -/

/-- The nodes `√P`, `atan u_e`, `atan u_o`, `A = atan v` (`v = s · b`), `z = √A`; `θ_e′ = r_e/s_e`,
`η_o`; the reading `e = U + W D⁻¹`, `D = c₂ z (t² + a)`, `W = G`. -/
structure AKD where
  P : CPoly ℚ
  a : UE
  ue : UE
  uo : UE
  v : UE
  ev : Bool
  s : ℚ
  re : CPoly ℚ
  se : CPoly ℚ
  ηo : FE
  DEN : UE
  U : UE
  W : UE
  c2 : FE
  G : FE
  aT : ℚ

/-- `A = atan v` with `v = b` (`s = 1`) or `v = s · b` (`s ≠ 0`). -/
def vOK (v bN : UE) (s : ℚ) : Bool :=
  (decide (v = bN) && decide (s = 1)) || (decide (v = .mul (.cst s) bN) && decide (s ≠ 0))

/-- **The checks of the answer *not elementary*** (right-nested). -/
def akCore (d : AKD) (e : UE) : Bool :=
  let yN := UE.root 2 d.a
  let bN := if d.ev then UE.atan d.ue else UE.atan d.uo
  let tN := if d.ev then UE.atan d.uo else UE.atan d.ue
  let AN := UE.atan d.v
  let zN := UE.root 2 AN
  let od := oData d.ηo.2 d.P
  let fl := AX.fList e 2
  e.nodes.all (fun m ↦ decide (m = yN ∨ m = UE.atan d.ue ∨ m = UE.atan d.uo ∨ m = AN ∨ m = zN)) &&
  (decide (polyOf d.a = some d.P) &&
  (squarefreeCheck d.P &&
  (decide (1 < (trim d.P).length) &&
  (primChk true d.ue d.re d.se &&
  (squarefreeCheck d.se &&
  (!isZero d.re &&
  (decide ((trim d.re).length < (trim d.se).length) &&
  (decide (UE.atan d.ue ∈ e.nodes) &&
  (decide (UE.atan d.uo ∈ e.nodes) &&
  (decide (yN ∈ e.nodes) &&
  (decide (AN ∈ e.nodes) &&
  (decide (zN ∈ e.nodes) &&
  (vOK d.v bN d.s &&
  (decide (linZ (.inv d.DEN) e = some (d.U, d.W)) &&
  (c2NZ d.c2 &&
  (c2NZ d.G &&
  (decide (d.aT ≠ 0) &&
  (d.U.nodes.all (fun m ↦ decide (m = yN ∨ m = bN ∨ m = AN ∨ m = zN)) &&
  (!isZero od.1 &&
  (squarefreeCheck od.2.1 &&
  (decide (1 < (trim od.2.1).length) &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.2.2 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.1 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 d.P &&
  (!isZero od.2.2 &&
  (tpChkG fl e (.mul (rfUE (od.1, mul od.2.1 od.2.2)) (.inv yN)) (.atan d.uo) (.cst 0) &&
  (zeroTK 2 e (.add d.DEN (.neg (.mul (.mul (feUE yN d.c2) zN)
    (.add (.mul tN tN) (.cst d.aT))))) &&
  zeroTK 2 e (.add d.W (.neg (feUE yN d.G))))))))))))))))))))))))))))))

/-! ### The reading (untrusted) -/

/-- The exponent of a factor in a product. -/
def expOfF (fs : SPX.Fac) (r : UE) : Int :=
  (fs.filter fun f ↦ f.1 == r).foldl (fun s f ↦ s + f.2) 0

/-- `D = c₂ z (t² + a)`: `c₂` and `a` from the terms of `D`. -/
def denRead (P : CPoly ℚ) (yN tN zN DEN : UE) : Option (FE × ℚ) := do
  let ts := SPX.terms DEN
  let parts ← ts.mapM fun t ↦ do
    if expOfF t.2 zN ≠ 1 then none
    let k := expOfF t.2 tN
    if k ≠ 0 ∧ k ≠ 2 then none
    let rest := t.2.filter fun f ↦ f.1 != zN && f.1 != tN
    let c ← fev P yN (SPX.termUE (t.1, rest))
    pure (k, c)
  let c2 := (parts.filter (·.1 == 2)).foldl (fun acc p ↦ feAdd acc p.2) (feC 0)
  let c0 := (parts.filter (·.1 == 0)).foldl (fun acc p ↦ feAdd acc p.2) (feC 0)
  let ratio (x y : RF) : Option ℚ :=
    let r := rfMul x (rfInv y)
    if (trim r.2) = [1] ∧ (trim r.1).length ≤ 1 then some ((trim r.1).getD 0 0) else none
  let aT ← if !rfZ c2.1 then ratio c0.1 c2.1 else if !rfZ c2.2 then ratio c0.2 c2.2 else none
  pure (c2, aT)

/-- **The readings**: the nodes, the parity of the two arcsines, one inverted subterm. -/
def akFind (e : UE) : List AKD :=
  let ns := e.nodes.eraseDups
  if ns.length ≠ 5 then [] else
  match ns.findSome? (fun n ↦ match n with
    | .root k (.atan v) => if k = 2 then some v else none
    | _ => none) with
  | none => []
  | some v =>
    let AN := UE.atan v
    let bs : Option (UE × ℚ) := match v with
      | .atan ub => some (ub, 1)
      | .mul (.cst s) (.atan ub) => some (ub, s)
      | _ => none
    match bs with
    | none => []
    | some (ub, s) =>
      let bN := UE.atan ub
      let others := ns.filter fun n ↦ match n with
        | .atan _ => n != AN && n != bN
        | _ => false
      let ya := ns.findSome? fun n ↦ match n with
        | .root k a => if k = 2 && (polyOf a).isSome then some a else none
        | _ => none
      match others, ya with
      | [.atan ut], some a =>
        match polyOf a with
        | none => []
        | some P =>
          if pdeg P < 3 then [] else
          let yN := UE.root 2 a
          match atanEta P yN ub, atanEta P yN ut with
          | some ηb, some ηt =>
            let evo : Option Bool :=
              if rfZ ηb.2 && !rfZ ηb.1 && rfZ ηt.1 && !rfZ ηt.2 then some true
              else if rfZ ηt.2 && !rfZ ηt.1 && rfZ ηb.1 && !rfZ ηb.2 then some false else none
            match evo with
            | none => []
            | some ev =>
              let ue := if ev then ub else ut
              let uo := if ev then ut else ub
              let ηe := if ev then ηb else ηt
              let ηo := if ev then ηt else ηb
              let tN := UE.atan ut
              let zN := UE.root 2 AN
              (QR.invCands tN e).filterMap fun DEN ↦ do
                let UW ← linZ (.inv DEN) e
                let ca ← denRead P yN tN zN DEN
                let G ← fev P yN UW.2
                pure ⟨P, a, ue, uo, v, ev, s, ηe.1.1, ηe.1.2, ηo, DEN, UW.1, UW.2, ca.1, G, ca.2⟩
          | _, _ => []
      | _, _ => []

/-- **The decider**: the first reading whose checks pass answers *not elementary*. -/
def akD (e : UE) : Option Bool :=
  (akFind e).findSome? fun d ↦ if akCore d e then some false else none

/-! ### Correctness of the checks -/

set_option maxHeartbeats 8000000 in
/-- **The answer *not elementary* is correct**, by `AKC.ak_not_elem`. -/
theorem akCore_spec (d : AKD) (e : UE) (h : akCore d e = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ¬HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold akCore at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨hnodes, hPa, hPsq, hPlen, hpc, hsesq, hre0, hrese, hmemE, hmemO, hmemY, hmemA, hmemZ,
    hvok, hlin, hc2nz, hGnz, haT, hUn, hqn0, hmqsq, hmqlen, hc1, hc2, hc3, hMq0, hchkO, hz1,
    hz2⟩ := h
  set y := ρ (UE.root 2 d.a) with hydef
  set θe := ρ (UE.atan d.ue) with hθedef
  set θo := ρ (UE.atan d.uo) with hθodef
  set Av := ρ (UE.atan d.v) with hAvdef
  set zv := ρ (UE.root 2 (UE.atan d.v)) with hzvdef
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
  have hθe : θe′ = aeval x (toPoly d.re) / aeval x (toPoly d.se) :=
    prim_deriv true d.ue d.re d.se hpc hC x ρ hx e hR hmemE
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
  have hθo : θo′ = ((q⁻¹ : ℚ) : E) * (aeval x (toPoly qn) / aeval x (toPoly mq * toPoly Mq)) /
      y := by
    have hq' : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    rw [← hθodef, ← hydef] at hq
    rw [map_mul]
    calc θo′ = ((q : E))⁻¹ * ((q : E) * θo′) := by rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
      _ = ((q : E))⁻¹ * (aeval x (toPoly qn) / (aeval x (toPoly mq) * aeval x (toPoly Mq)) *
          y⁻¹) := by rw [← hq, map_mul]
      _ = _ := by rw [Rat.cast_inv]; ring
  -- the names of the nodes
  set yN := UE.root 2 d.a with hyN
  set bN := if d.ev then UE.atan d.ue else UE.atan d.uo with hbN
  set tN := if d.ev then UE.atan d.uo else UE.atan d.ue with htN
  set AN := UE.atan d.v with hAN
  set zN := UE.root 2 AN with hzN
  have hbρ : ρ bN = if d.ev then θe else θo := by rw [hbN]; cases d.ev <;> rfl
  have htρ : ρ tN = if d.ev then θo else θe := by rw [htN]; cases d.ev <;> rfl
  -- `A′ = κ b′/(b² + a_A)` with `κ = 1/s`, `a_A = 1/s²`
  have hbv : UE.val x ρ bN = ρ bN := by rw [hbN]; cases d.ev <;> rfl
  have htv : UE.val x ρ tN = ρ tN := by rw [htN]; cases d.ev <;> rfl
  have hzval : UE.val x ρ zN = zv := by rw [hzN]; rfl
  have hs : d.s ≠ 0 ∧ UE.val x ρ d.v = (d.s : E) * ρ bN := by
    unfold vOK at hvok
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvok
    rcases hvok with ⟨hv1, hs1⟩ | ⟨hv1, hs1⟩
    · refine ⟨by rw [hs1]; norm_num, ?_⟩
      rw [hv1, hs1, Rat.cast_one, one_mul, hbv]
    · refine ⟨hs1, ?_⟩
      rw [hv1]
      simp only [UE.val]
      rw [hbv]
  have hat := hR.2.2.2.1 d.v hmemA
  have hsE : (d.s : E) ≠ 0 := Rat.cast_ne_zero.mpr hs.1
  have hA : Av′ = (((d.s)⁻¹ : ℚ) : E) * (if d.ev then θe else θo)′ /
      ((if d.ev then θe else θo) ^ 2 + (((d.s ^ 2)⁻¹ : ℚ) : E)) := by
    have h1 := hat.1
    have h2 := hat.2
    rw [hs.2, hbρ] at h1 h2
    change Av′ = _ at h1
    rw [h1, Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
    push_cast
    have e1 : (if d.ev then θe else θo) ^ 2 + ((d.s : E) ^ 2)⁻¹ =
        (1 + ((d.s : E) * (if d.ev then θe else θo)) ^ 2) / (d.s : E) ^ 2 := by
      field_simp
      ring
    rw [e1]
    field_simp
  -- `z² = A`
  have hz : zv ^ 2 = Av := hR.1 2 AN hmemZ
  -- the field
  have hgen : ∀ v : E, v ∈ adjoin Kc ({x, y, θe, θo, Av, zv} : Set E) := fun v ↦ by
    refine adjoin_le_iff.mpr ?_ (hG v)
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes m hm with rfl | rfl | rfl | rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθedef])
      · exact subset_adjoin Kc _ (by simp [hθodef])
      · exact subset_adjoin Kc _ (by simp [hAvdef])
      · exact subset_adjoin Kc _ (by simp [hzvdef])
  have hUm : UE.val x ρ d.U ∈ adjoin Kc ({x, y, if d.ev then θe else θo, Av, zv} : Set E) := by
    refine UE.val_mem_of_nodes x ρ _ (subset_adjoin Kc _ (by simp)) _ fun m hm ↦ ?_
    rcases hUn m hm with rfl | rfl | rfl | rfl
    · exact subset_adjoin Kc _ (by simp [hydef])
    · rw [hbρ]
      exact subset_adjoin Kc _ (by simp)
    · exact subset_adjoin Kc _ (by simp [hAvdef])
    · exact subset_adjoin Kc _ (by simp [hzvdef])
  -- `c₂`, `G`
  have hfeNZ : ∀ c : FE, c2NZ c = true → UE.val x ρ (feUE yN c) ≠ 0 := by
    intro c hc
    rw [val_feUE]
    unfold c2NZ at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · rw [val_rfUE_of_zero x ρ h1, zero_mul, add_zero, val_rfUE]
      exact div_ne_zero (hnzE _ h2) (hnzE _ h3)
    · rw [val_rfUE_of_zero x ρ h1, zero_add, val_rfUE]
      exact mul_ne_zero (div_ne_zero (hnzE _ h2) (hnzE _ h3)) hy0
  have hfeM : ∀ c : FE, UE.val x ρ (feUE yN c) ∈ adjoin Kc ({x, y} : Set E) := by
    intro c
    rw [val_feUE, val_rfUE, val_rfUE]
    have hxm : x ∈ adjoin Kc ({x, y} : Set E) := subset_adjoin Kc _ (by simp)
    have hym : y ∈ adjoin Kc ({x, y} : Set E) := subset_adjoin Kc _ (by simp)
    have hpol : ∀ r : CPoly ℚ, aeval x (toPoly r) ∈ adjoin Kc ({x, y} : Set E) := fun r ↦ by
      have := TP.aeval_mem_adj (Kc := Kc) x (toPoly r)
      exact (adjoin.mono Kc _ _ (by simp)) this
    exact add_mem (div_mem (hpol _) (hpol _)) (mul_mem (div_mem (hpol _) (hpol _)) hym)
  set c2v := UE.val x ρ (feUE yN d.c2) with hc2v
  set Gv := UE.val x ρ (feUE yN d.G) with hGv
  have hc2v0 : c2v ≠ 0 := hfeNZ _ hc2nz
  have hGv0 : Gv ≠ 0 := hfeNZ _ hGnz
  -- the integrand
  have hv0 := linZ_val x ρ (.inv d.DEN) e d.U d.W hlin
  have hv1 := zeroTK_val x ρ 2 e _ hR hx hz1
  have hv2 := zeroTK_val x ρ 2 e _ hR hx hz2
  simp only [UE.val] at hv0 hv1 hv2
  rw [htv, hzval] at hv1
  have hval : UE.val x ρ e = UE.val x ρ d.U + Gv / c2v /
      (zv * ((if d.ev then θo else θe) ^ 2 + (d.aT : E))) := by
    have eD : UE.val x ρ d.DEN = c2v * zv * (ρ tN * ρ tN + (d.aT : E)) := by
      linear_combination hv1
    have eW : UE.val x ρ d.W = Gv := by linear_combination hv2
    rw [hv0, eD, eW, htρ, pow_two]
    field_simp
  rw [hval]
  exact AKC.ak_not_elem hC x y θe θo Av zv hx d.P hPsq hPlen hy (toPoly d.re) (toPoly d.se) hθe
    (squarefreeCheck_sound hsesq) (degree_lt_of_trim_length_lt hrese) (hnz0 d.re hre0)
    (toPoly qn) (toPoly mq) (toPoly Mq) q⁻¹ (inv_ne_zero hq0) hθo (hdeg0 mq hmqlen) hmqsq'
    (Tower.coprimeCheck_sound hc1) (Tower.coprimeCheck_sound hc2) (Tower.coprimeCheck_sound hc3)
    (hnz0 Mq hMq0) d.ev (d.s)⁻¹ ((d.s ^ 2)⁻¹) (inv_ne_zero hs.1) (inv_ne_zero (pow_ne_zero 2 hs.1))
    hA hz hgen (UE.val x ρ d.U) (Gv / c2v) hUm (div_mem (hfeM _) (hfeM _))
    (div_ne_zero hGv0 hc2v0) d.aT haT

lemma akD_ok : UOK akD := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold akD at h
  obtain ⟨d, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hc
  obtain rfl := (Option.some.inj h).symm
  simp only [Bool.false_eq_true, false_iff]
  exact akCore_spec d e hc hC x ρ hx hR hG

/-- `akD` after the first conic on a line and the radicals normalized. -/
def akD₁ (e : UE) : Option Bool := asnDC (RNG.rnRun (dzRun akD)) e

lemma akD₁_ok : UOK akD₁ := asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ akD_ok))

/-- **The route**: the real branch of `brFind`, then `akD₁`. -/
def akB (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun akD₁ pl e
  | none => akD₁ e

/-- **`akB` is correct**, under `RealBranch` for the plan of `brFind`. -/
theorem akB_spec (e : UE) (ans : Bool) (h : akB e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold akB at h
  split at h
  next pl hpl => exact brRun_spec _ akD₁_ok pl e ans h hC hconst x ρ hx hR hG (hB1 pl hpl)
  next => exact akD₁_ok e ans h K' F' hC hconst x ρ hx hR hG

/-- **When to try `akB`** (the tool's choice): the square root of the arctangent of an arcsine. -/
def akGate (e : UE) : Bool :=
  e.nodes.any fun n ↦ match n with
    | .root _ (.atan v) => match v with
      | .atan _ => true
      | .mul (.cst _) (.atan _) => true
      | _ => false
    | _ => false

end AK

end Uni
