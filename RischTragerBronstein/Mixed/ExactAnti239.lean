import RischTragerBronstein.Mixed.ExactNZ222
import RischTragerBronstein.Mixed.UnifiedAntiPrint

/-!
# (a239) The antiderivative of a proposal checked by `NZ222.epDecideG`

`Uni.NZ222.epDecideG` (a222) answers *elementary* when a proposal `F`, `Ls` passes
`rtCheckG` (`e − L = q F′` in normal forms, `L = ∑ c D′/D`, `q ∈ ℚ` the ratio of the cross
multiplication `propG`, the nonzero test `nzG`, the cancellation `cancD`), or `rtCheckH` (the
same identity with `q = 1` as a polynomial in the inverse of a sum). The check proves more than
the decision: **`q F + ∑ c log D` is an antiderivative** (as `RTX.rtQG_eq`, a146, for the check
`rtCheckE`).

* `axQ222`, **`axQ222_eq`**: the check `axCheckG … e F 0 0` returning the ratio `q` of `propG`
  (`RTX.propQ`); `e = (q F)′`. `axQ222_chk`: it is that check (`axCheckG = true`).
* `rtQ222`, **`rtQ222_eq`**: the check `rtCheckG hs k e F 0 0 Ls` returning `q`;
  `e = (q F)′ + ∑ c D′ D⁻¹`. `rtQ222_chk`: it is that check.
* **`axCheckH_eq`**, **`rtCheckH_eq`**: the identity that `axCheckH`, `rtCheckH` prove on the
  way to `rtCheckH_hei`: `e = F′ + R`, `e = F′ + R + ∑ c D′ D⁻¹`.
* `epCert p e`: the proposal `p` (no terms left over: `R = 0`) with its ratio when it passes
  the check of `chk1` on `e` itself (behind the same gates; not after the normalization of a
  radical); `epCert_dec`: then `epDecideG [p] e = some true`; **`epCert_anti`**: in every
  differential field of characteristic zero with `x′ = 1` and values realizing the nodes of
  `e`, `e = (q F)′ + ∑ c D′ D⁻¹`.

Nothing is differentiated and compared again: the identity is the one the decision checks.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace NZ222

open LD AX RTX

/-- **The check `axCheckG hs divs tbl k fl e F 0 0`, returning the ratio `q` of `propG`**
(`e = q F′` in normal forms). -/
def axQ222 (hs : Hints) (divs tbl : List Pol) (k : ℕ) (fl : List Bool) (e F : UE) : Option ℚ :=
  if F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) then
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
        (memoT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs) divs k)
          (mkT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs) divs k)
            tbl))
        (smE e (fun j ↦ fl.getD j false)) F with
    | none => none
    | some rs =>
      match nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
          (memoT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs) divs k)
            (mkT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs) divs k)
              tbl))
          (smE e (fun j ↦ fl.getD j false))
          (sInv (.add e (.neg (.add (.cst 0) (.cst 0))))) with
      | some r =>
        if propG (clE e) (cancD (clE e) divs r) (cancD (clE e) divs rs.2) then
          some (propQ (clE e) (cancD (clE e) divs r) (cancD (clE e) divs rs.2))
        else none
      | none => none
  else none

/-- `axQ222` is the check `axCheckG` with `R = T = 0`. -/
lemma axQ222_chk (hs : Hints) (divs tbl : List Pol) (k : ℕ) (fl : List Bool) (e F : UE) (q : ℚ)
    (h : axQ222 hs divs tbl k fl e F = some q) :
    axCheckG hs divs tbl k fl e F (.cst 0) (.cst 0) = true := by
  unfold axQ222 at h
  unfold axCheckG
  split_ifs at h with hF
  have hl : LD.ldSum (UE.x :: e.nodes) (.cst 0) = true := by
    simp [LD.ldSum, LD.ldTerm, termL, constX]
  have ht : atSum (.cst 0) = true := by simp [atSum]
  simp only [hF, UE.nodes, List.all_nil, hl, ht, Bool.and_true, Bool.true_and]
  split at h
  · simp at h
  · next rr hd =>
    rw [hd]
    simp only
    split at h
    · next r hr =>
      rw [hr]
      simp only
      split_ifs at h with hm
      exact hm
    · simp at h

/-- **The identity behind the check**: `e = (q F)′`. -/
theorem axQ222_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hs : Hints) (divs tbl : List Pol) (k : ℕ)
    (fl : List Bool) (e F : UE) (q : ℚ) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axQ222 hs divs tbl k fl e F = some q) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ := by
  unfold axQ222 at h
  split_ifs at h with hF
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, memoT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) (mkT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) tbl) P = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦
    nzG_ne x ρ e hR hx _ hfl _ divs k P (memoT_true _ tbl P hP)
  split at h
  · simp at h
  · next rr hd =>
    split at h
    · next r hr =>
      split_ifs at h with hm
      obtain rfl := Option.some.inj h
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, g₂, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨g₁, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨⟨n₁, q₁⟩, c₁⟩ := cancD_ok x ρ _ _ (clE e) hcl divs r g₁
      obtain ⟨⟨n₂, q₂⟩, c₂⟩ := cancD_ok x ρ _ _ (clE e) hcl divs rr.2 g₂
      rw [← c₁] at v₁
      rw [← c₂] at hdv
      have hq := propG_valQ (clE e) _ hcl _ _ hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have h1 : UE.val x ρ e + -(UE.val x ρ (.cst 0) + UE.val x ρ (.cst 0)) =
          (propQ (clE e) (cancD (clE e) divs r) (cancD (clE e) divs rr.2) : E) *
            (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this ⊢
        rw [this, hq, hdv]
        rfl
      simp only [UE.val, Rat.cast_zero, add_zero, neg_zero] at h1
      rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
      exact h1
    · simp at h

/-- **The check `rtCheckG hs k e F 0 0 Ls`, returning the ratio `q`.** -/
def rtQ222 (hs : Hints) (k : ℕ) (e F : UE) (Ls : List (ℚ × UE)) : Option ℚ :=
  if Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) then
    match lgUE Ls with
    | some L =>
      if L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) then
        axQ222 hs (divsOf (.add e (.neg L)))
          (invNums (.add e (.neg L))
            [F, sInv (.add (.add e (.neg L)) (.neg (.add (.cst 0) (.cst 0))))]) k
          (fListG (.add e (.neg L)) hs) (.add e (.neg L)) F
      else none
    | none => none
  else none

/-- `rtQ222` is the check `rtCheckG` with `R = T = 0`. -/
lemma rtQ222_chk (hs : Hints) (k : ℕ) (e F : UE) (Ls : List (ℚ × UE)) (q : ℚ)
    (h : rtQ222 hs k e F Ls = some q) : rtCheckG hs k e F (.cst 0) (.cst 0) Ls = true := by
  unfold rtQ222 at h
  unfold rtCheckG
  split_ifs at h with hn
  rw [hn, Bool.true_and]
  split at h
  · next L hL =>
    split_ifs at h with hLn
    simp only [hL, hLn, Bool.true_and]
    exact axQ222_chk _ _ _ _ _ _ _ q h
  · simp at h

/-- **The identity behind `rtQ222`**: `e = (q F)′ + ∑ c D′ D⁻¹`, i.e. `q F + ∑ c log D` is an
antiderivative of `e`. -/
theorem rtQ222_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hs : Hints) (k : ℕ) (e F : UE) (Ls : List (ℚ × UE)) (q : ℚ)
    (hR : Realizes x ρ e) (hx : x′ = 1) (h : rtQ222 hs k e F Ls = some q) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ +
      (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum := by
  unfold rtQ222 at h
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
    have h1 := axQ222_eq x ρ hs _ _ k _ _ F q hR' hx (fListG_ok x ρ _ hR' hx hs) h
    have h2 := lgUE_val x ρ e hR hx Ls L (fun p hp n hn' ↦ hn p hp n hn') hL
    simp only [UE.val] at h1
    rw [← h2]
    linear_combination h1
  · simp at h

/-- **The identity that `axCheckH` proves**: `e = F′ + R`. -/
theorem axCheckH_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (S : UE) (hs : Hints) (divs tbl : List Pol) (k : ℕ)
    (fl : List Bool) (e F R : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCheckH S hs divs tbl k fl e F R = true) :
    UE.val x ρ e = (UE.val x ρ F)′ + UE.val x ρ R := by
  classical
  unfold axCheckH at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hF, hRn⟩, hl⟩, -⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, memoT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) (mkT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) tbl) P = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦
    nzG_ne x ρ e hR hx _ hfl _ divs k P (memoT_true _ tbl P hP)
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at hm
  · simp at hm
  · next rr hd =>
    obtain ⟨-, g₂, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
    obtain ⟨⟨n₂, q₂⟩, c₂⟩ := cancD_ok x ρ _ _ (clE e) hcl divs rr.2 g₂
    rw [← c₂] at hdv
    simp only [List.all_eq_true, List.mem_range] at hm
    set u := sInv (.add e (.neg R)) with hu
    set d := hdeg S u with hdd
    -- the polynomial `hp u − F′` vanishes at `1, …, d + 1`
    have hroot : ∀ j, j < d + 1 →
        ((hp x ρ S u) - C ((UE.val x ρ F)′)).eval (((j + 1 : ℕ) : ℚ) : E) = 0 := by
      intro j hj
      have hmj := hm j hj
      split at hmj
      · next r hr =>
        obtain ⟨g₁, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
        obtain ⟨⟨n₁, q₁⟩, c₁⟩ := cancD_ok x ρ _ _ (clE e) hcl divs r g₁
        rw [← c₁] at v₁
        have he := eqG_val (clE e) _ hcl _ _ hmj (mev_ne_zero _ _ _ hfl n₁) q₁
          (mev_ne_zero _ _ _ hfl n₂) q₂
        rw [eval_sub, eval_C, hp_rep, v₁, hdv]
        simp only [AX.ev]
        rw [he, sub_self]
      · cases hmj
    have hdeg' : ((hp x ρ S u) - C ((UE.val x ρ F)′)).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le (hp_deg x ρ S u) (by simp))
    have hinj : Function.Injective fun j : ℕ ↦ (((j + 1 : ℕ) : ℚ) : E) := by
      intro a b hab
      simp only [Rat.cast_natCast] at hab
      exact Nat.succ_injective (Nat.cast_injective hab)
    have hzero : (hp x ρ S u) - C ((UE.val x ρ F)′) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        ((Finset.range (d + 1)).image fun j : ℕ ↦ (((j + 1 : ℕ) : ℚ) : E)) ?_ ?_
      · intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact hroot j (Finset.mem_range.mp hj)
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        omega
    have hv := congrArg (fun p : E[X] ↦ p.eval (UE.val x ρ S)⁻¹) hzero
    simp only [eval_sub, eval_C, eval_zero] at hv
    rw [hp_self, hu, val_sInv] at hv
    simp only [UE.val] at hv
    linear_combination hv

/-- **The identity that `rtCheckH` proves**: `e = F′ + R + ∑ c D′ D⁻¹`. -/
theorem rtCheckH_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (S : UE) (hs : Hints) (k : ℕ)
    (e F R : UE) (Ls : List (ℚ × UE)) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rtCheckH S hs k e F R Ls = true) :
    UE.val x ρ e = (UE.val x ρ F)′ + UE.val x ρ R +
      (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum := by
  unfold rtCheckH at h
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
    have h1 := axCheckH_eq x ρ S hs _ _ k _ _ F R hR' hx (fListG_ok x ρ _ hR' hx hs) hc
    have h2 := lgUE_val x ρ e hR hx Ls L (fun p hp n hn' ↦ hn p hp n hn') hL
    simp only [UE.val] at h1
    rw [← h2]
    linear_combination h1
  · simp at hm

/-! ### The certificate of a proposal -/

/-- **The antiderivative data of a proposal that passes the check of `chk1`** (no terms left
over, `R = 0`): `(q, F, Ls)`, `q` the ratio of `rtCheckG`, or `1` for `rtCheckH`. -/
def chk1A (p : Prop222) (e : UE) : Option (ℚ × UE × List (ℚ × UE)) :=
  if p.2.1 = .cst 0 then
    if (match lgUE p.2.2.1 with
      | some L => gate1 (.add e (.neg L))
      | none => false) then
      match rtQ222 p.2.2.2.1 2 e p.1 p.2.2.1 with
      | some q => some (q, p.1, p.2.2.1)
      | none =>
        if (p.2.2.2.2.take 3).any fun S ↦
            rtCheckH (sInv S) p.2.2.2.1 2 e p.1 (.cst 0) p.2.2.1 then
          some (1, p.1, p.2.2.1)
        else none
    else none
  else none

/-- `chk1A` is the check `chk1`. -/
lemma chk1A_dec (p : Prop222) (e : UE) (r : ℚ × UE × List (ℚ × UE))
    (h : chk1A p e = some r) : chk1 p e = some true := by
  unfold chk1A at h
  unfold chk1
  cases hL : lgUE p.2.2.1 with
  | none => simp [hL] at h
  | some L =>
    simp only [hL] at h ⊢
    split_ifs at h with h0 hg hH
    · have hg' : gate1 (.add e (.neg L)) = true := hg
      split at h
      · next q hq =>
        have hc := rtQ222_chk _ _ _ _ _ q hq
        split_ifs with c1 c2 c3
        · exfalso
          have c1' : (!gate1 (.add e (.neg L))) = true := c1
          exact absurd c1' (by simp [hg'])
        · rfl
        · rfl
        · rw [h0] at c2
          exact absurd hc c2
      · split_ifs with c1 c2 c3
        · exfalso
          have c1' : (!gate1 (.add e (.neg L))) = true := c1
          exact absurd c1' (by simp [hg'])
        · rfl
        · rfl
        · rw [h0] at c3
          exact absurd hH c3
    · have hg' : gate1 (.add e (.neg L)) = true := hg
      split at h
      · next q hq =>
        have hc := rtQ222_chk _ _ _ _ _ q hq
        split_ifs with c1 c2 c3
        · exfalso
          have c1' : (!gate1 (.add e (.neg L))) = true := c1
          exact absurd c1' (by simp [hg'])
        · rfl
        · rfl
        · rw [h0] at c2
          exact absurd hc c2
      · simp at h

/-- **The identity of `chk1A`**: `e = (q F)′ + ∑ c D′ D⁻¹`. -/
theorem chk1A_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (p : Prop222) (e : UE) (q : ℚ) (F : UE) (Ls : List (ℚ × UE))
    (hR : Realizes x ρ e) (hx : x′ = 1) (h : chk1A p e = some (q, F, Ls)) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ +
      (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum := by
  unfold chk1A at h
  split_ifs at h with h0 hg hH
  · split at h
    · next q' hq' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact rtQ222_eq x ρ _ 2 e _ _ _ hR hx hq'
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨S, -, hS⟩ := List.any_eq_true.mp hH
      have := rtCheckH_eq x ρ (sInv S) _ 2 e _ _ _ hR hx hS
      simp only [UE.val, Rat.cast_zero, add_zero] at this
      rw [Rat.cast_one, one_mul]
      exact this
  · split at h
    · next q' hq' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact rtQ222_eq x ρ _ 2 e _ _ _ hR hx hq'
    · simp at h

/-- **The certificate of an answer of `epDecideG`**: the proposal with its ratio when it passes
the check on `e` itself (the gate `gate1`; no normalization of a radical: `RNG.step e`,
`RNG.stepD e` are `none`). -/
def epCert (p : Prop222) (e : UE) : Option (ℚ × UE × List (ℚ × UE)) :=
  if gate1 e && (RNG.step e).isNone && (RNG.stepD e).isNone then chk1A p e else none

/-- A certificate is an answer *elementary* of `epDecideG` on that proposal. -/
theorem epCert_dec (p : Prop222) (e : UE) (r : ℚ × UE × List (ℚ × UE))
    (h : epCert p e = some r) : epDecideG [p] e = some true := by
  unfold epCert at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
  obtain ⟨⟨hg1, hs⟩, hsd⟩ := hg
  have hc := chk1A_dec p e r h
  simp only [epDecideG, List.take, List.findSome?, chkN, hg1, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, RNG.rnRun, hs, hsd, hc]

/-- **The proposal of a certificate is an antiderivative**: `e = (q F)′ + ∑ c D′ D⁻¹`
(`q F + ∑ c log D` is an antiderivative of `e`) in every differential field of characteristic
zero with `x′ = 1` and values realizing the nodes of `e`. -/
theorem epCert_anti (p : Prop222) (e : UE) (q : ℚ) (F : UE) (Ls : List (ℚ × UE))
    (h : epCert p e = some (q, F, Ls))
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ +
      (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum := by
  unfold epCert at h
  split_ifs at h with hg
  exact chk1A_eq x ρ p e q F Ls hR hx h

end NZ222

end Uni
