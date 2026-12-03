import RischTragerBronstein.Mixed.ConstTrace
import RischTragerBronstein.Mixed.QuartPoint

/-!
# A rational pole of a constant quartic, by a trace (a108): the check and soundness

The quartic `y² = q(v)` is read on a83's cubic model `W² = P(X)`; a pole `(a₀, ±β)` of the
quartic with `a₀ ∈ ℚ` gives the pair `(X₁, W₁)`, `(X₂, −W₂)` of poles of the model (a105), with
the residue `ρ = v₀ β` (`v₀ ∈ ℚ*`, checked in `ℚ(β)`). Every other pole of the model with a
nonzero residue goes back (`rev_point`) to a point `(α, β′)` of the quartic, `α ≠ a₀` a root of a
factor `S_k` of the poles of the quartic, and its residue there is `± V_k(α) β′`
(`oddOK`: an identity in `(ℚ[v]/(S_k))[y]/(y² − q)` through the forward map: the residue of the
model at the image of `(v, y)` is odd in `y`). With `q(α)/q₀` not a square in `ℚ(α)` (a prime
per factor), the trace functional `x ↦ Tr(x/β)` separates `ρ` from all of them
(`TC.indep_of_trace'`). Then a105's proof: Abel for that functional on the model, the divisor
`2 (X₁, W₁) + 2 (X₂, −W₂)` descended to `ℚ(β)`, the oracle.

* `QTD`, `oddOK`, **`oddOK_eval`**, `tgtTOK`, `supPtsQTC`;
* **`supPtsQTC_soundF`**: over any field containing the poles of the model, their ordinates and
  a root of `M₁`, a `true` means *not elementary* (the poles of the quartic are not needed).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

open QP

/-- **The data** (proposed): the residue numerator `L` of the model, the target `a₀` of the
quartic, `ℚ[θ]/(M₁)` with `β`, the other factors of the poles of the quartic with their
certificates and odd parts `V_k`, the scalings, `ρ = v₀ β`. -/
structure QTD where
  L : CPoly ℚ
  a0 : ℚ
  M1 : CPoly ℚ
  βr : CPoly ℚ
  qcs : List (TC.FC × CPoly ℚ)
  κF : ℚ
  gZ : List ℤ
  κg : ℚ
  t0 : ℚ
  v0 : ℚ

/-- The data of the other poles of the quartic, as for an odd curve. -/
def QTD.toTD (t : QTD) : TD := ⟨t.L, t.a0, t.M1, t.βr, t.qcs.map Prod.fst, t.κF, t.gZ, t.κg, t.t0⟩

/-- **The residue of the model is odd** above the roots of `S_k`: with `X = (X₀ + X₁ y)/X_d`,
`W = (W₀ + W₁ y)/W_d`, `L(X) W = S′(X) V_k(v) y` modulo `S_k`, homogenised. -/
def oddOK (q S L : CPoly ℚ) (d : QD) (Sk Vk : CPoly ℚ) : Bool :=
  let xn : LY := (d.X0, d.X1)
  let S' := CPoly.deriv S
  let Lx := lyHom q xn d.Xd (L.length - 1) L
  let Sx := lyHom q xn d.Xd (S'.length - 1) S'
  let lhs := lyMul q (lyMul q Lx (d.W0, d.W1)) (cpow d.Xd (S'.length - 1), [])
  let rhs := lyMul q (lyMul q Sx (lyMul q (cpow d.Xd (L.length - 1), []) (d.Wd, []))) ([], Vk)
  isZero (divMod (CPoly.sub lhs.1 rhs.1) Sk).2 && isZero (divMod (CPoly.sub lhs.2 rhs.2) Sk).2

section Odd

variable {F : Type*} [Field F] [CharZero F]

/-- **What `oddOK` says at a point** `(α, β)` over a root of `S_k`, sent to `(z, s)`. -/
theorem oddOK_eval {q S L : CPoly ℚ} {d : QD} {Sk Vk : CPoly ℚ} (h : oddOK q S L d Sk Vk = true)
    (α β z s : F) (hSk : aeval α (toPoly Sk) = 0) (hβ : β * β = aeval α (toPoly q))
    (hXd : aeval α (toPoly d.Xd) ≠ 0) (hWd : aeval α (toPoly d.Wd) ≠ 0)
    (hz : z * aeval α (toPoly d.Xd) = aeval α (toPoly d.X0) + aeval α (toPoly d.X1) * β)
    (hs : s * aeval α (toPoly d.Wd) = aeval α (toPoly d.W0) + aeval α (toPoly d.W1) * β) :
    aeval z (toPoly L) * s = aeval z (derivative (toPoly S)) * (aeval α (toPoly Vk) * β) := by
  unfold oddOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  set xn : LY := (d.X0, d.X1) with hxn
  set S' := CPoly.deriv S with hS'
  set Lx := lyHom q xn d.Xd (L.length - 1) L with hLx
  set Sx := lyHom q xn d.Xd (S'.length - 1) S' with hSx
  set lhs := lyMul q (lyMul q Lx (d.W0, d.W1)) (cpow d.Xd (S'.length - 1), []) with hlhs
  set rhs := lyMul q (lyMul q Sx (lyMul q (cpow d.Xd (L.length - 1), []) (d.Wd, [])))
    ([], Vk) with hrhs
  have hz0 : ∀ P : CPoly ℚ, isZero (divMod P Sk).2 = true → aeval α (toPoly P) = 0 := by
    intro P hP
    have e := divMod_spec P Sk
    rw [(isZero_iff _).mp hP, add_zero] at e
    rw [e, map_mul, hSk, mul_zero]
  have e1 := hz0 _ h1
  have e2 := hz0 _ h2
  rw [toPoly_sub, map_sub, sub_eq_zero] at e1 e2
  have hev : evLY α β lhs = evLY α β rhs := by simp only [evLY]; rw [e1, e2]
  have hzx : evLY α β xn / aeval α (toPoly d.Xd) = z := by
    rw [div_eq_iff hXd, hz]; simp [evLY, hxn]
  rw [hlhs, hrhs, evLY_mul hβ, evLY_mul hβ, evLY_mul hβ, evLY_mul hβ, evLY_mul hβ,
    evLY_hom hβ xn d.Xd hXd L _ (by omega), evLY_hom hβ xn d.Xd hXd S' _ (by omega), hzx,
    evLY_C, evLY_C, evLY_C, aeval_cpow, aeval_cpow] at hev
  have hW : evLY α β (d.W0, d.W1) = s * aeval α (toPoly d.Wd) := by rw [hs]; simp [evLY]
  have hV : evLY α β (([] : CPoly ℚ), Vk) = aeval α (toPoly Vk) * β := by simp [evLY]
  rw [hW, hV, hS', toPoly_deriv] at hev
  have hk1 : aeval α (toPoly d.Xd) ^ (L.length - 1) ≠ 0 := pow_ne_zero _ hXd
  have hk2 : aeval α (toPoly d.Xd) ^ ((CPoly.deriv S).length - 1) ≠ 0 := pow_ne_zero _ hXd
  have hk : aeval α (toPoly d.Xd) ^ (L.length - 1) *
      aeval α (toPoly d.Xd) ^ ((CPoly.deriv S).length - 1) * aeval α (toPoly d.Wd) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk1 hk2) hWd
  apply mul_left_cancel₀ hk
  linear_combination hev

end Odd

/-- The checks over `ℚ[θ]/(M₁)`: `β² = q(a₀)`, the images `(X₁, W₁)`, `(X₂, W₂)` of `(a₀, ±β)`
poles of the model, `c₁ W₁ + c₂ W₂ = 0`, `c₁ W₁ = v₀ β` with `v₀ ≠ 0`, the oracle on
`2 (X₁, W₁) + 2 (X₂, −W₂)`. -/
def tgtTOK (M1 : CPoly ℚ) [Fact (Irreducible (toPoly M1))] (f S : CPoly ℚ) (d : QD) (t : QTD)
    (B np maxOrd : ℕ) : Bool :=
  let α : NF M1 := (t.a0 : NF M1)
  let β : NF M1 := NFC.mk M1 t.βr
  let X₁ := qX d α β
  let X₂ := qX d α (-β)
  let W₁ := qW d α β
  let W₂ := qW d α (-β)
  decide (β * β = qEv d.q α) && decide (β ≠ 0) &&
    decide (qEv d.Xd α ≠ 0) && decide (qEv d.Wd α ≠ 0) &&
    decide (qEv S X₁ = 0) && decide (qEv S X₂ = 0) && decide (X₁ ≠ X₂) &&
    decide (W₁ * W₁ = qEv f X₁) && decide (W₂ * W₂ = qEv f X₂) &&
    decide (qEv t.L X₁ * W₁ * qEv (CPoly.deriv S) X₂ +
      qEv t.L X₂ * W₂ * qEv (CPoly.deriv S) X₁ = 0) &&
    decide (qEv t.L X₁ * W₁ = qEv (CPoly.deriv S) X₁ * ((t.v0 : NF M1) * β)) &&
    decide (t.v0 ≠ 0) &&
    pairNonTors M1 f X₁ W₁ X₂ (-W₂) B np maxOrd

/-- **The check with all the data given** (on the model `y² = f`, `deg f` odd). `true`: not
elementary. -/
def supPtsQTC (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (d : QD) (t : QTD)
    (B np maxOrd : ℕ) : Bool :=
  let S := nbPartK f D
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime 2 (f.length - 1)) && !isZero D && squarefreeCheck S &&
      decide (t.L.length < (trim S).length) && gcdOne S f && squarefreeCheck d.Sq &&
      othersOK d.q d.Sq t.toTD && t.qcs.all (fun c ↦ oddOK d.q S t.L d c.1.1 c.2) &&
      revOK f S t.L d then
    match hermQ f (A.getD 1 []) D with
    | some (_, T) =>
      if isZero (divMod (sub T (mul f t.L)) S).2 then
        if hM : Kron.irredQ t.M1 = true then
          haveI : Fact (Irreducible (toPoly t.M1)) := ⟨Kron.irredQ_sound t.M1 hM⟩
          tgtTOK t.M1 f S d t B np maxOrd
        else false
      else false
    | none => false
  else false

section FrontQT

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 16000000 in
/-- **The check is sound over any field containing the poles of the model, their ordinates and
a root of `M₁`.** -/
theorem supPtsQTC_soundF (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (d : QD) (t : QTD)
    (B np maxOrd : ℕ)
    {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly (nbPartK f D)).map (algebraMap ℚ F) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f))
    (hδ : ∃ δ : F, aeval δ (toPoly t.M1) = 0)
    (h : supPtsQTC f A D d t B np maxOrd = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  classical
  unfold supPtsQTC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hDz⟩, hsqS⟩, hLlen⟩, hcopS⟩, hsqq⟩, hoth⟩, hodd⟩,
    hrev⟩ := hchk
  split at h
  swap
  · cases h
  rename_i W T hWT
  split at h
  swap
  · cases h
  rename_i hLz
  split at h
  swap
  · cases h
  rename_i hM
  haveI : Fact (Irreducible (toPoly t.M1)) := ⟨Kron.irredQ_sound t.M1 hM⟩
  unfold tgtTOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hβf, hβ0⟩, hXdα⟩, hWdα⟩, hSX1⟩, hSX2⟩, hX12⟩, hW1⟩, hW2⟩, hrel⟩,
    hdec⟩, hv0⟩, hnt⟩ := h
  -- notation and facts over `ℚ`
  set S := nbPartK f D with hS_def
  set A1 := A.getD 1 [] with hA1
  set α₀ : NF t.M1 := (t.a0 : NF t.M1) with hα₀
  set β₀ : NF t.M1 := NFC.mk t.M1 t.βr with hβ₀
  set X₁ := qX d α₀ β₀ with hX₁
  set X₂ := qX d α₀ (-β₀) with hX₂
  set W₁ := qW d α₀ β₀ with hW₁
  set W₂ := qW d α₀ (-β₀) with hW₂
  have hφι : ∀ P : ℚ[X], (P.map (algebraMap ℚ F)).map ι = P.map (algebraMap ℚ Kc) := fun P ↦ by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  have hsqf : Squarefree (toPoly f) := squarefreeCheck_sound hsqc
  have hS0 : toPoly S ≠ 0 := (squarefreeCheck_sound hsqS).ne_zero
  have hD0 : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  -- the Hermite reduction over `ℚ`
  unfold hermQ at hWT
  simp only at hWT
  obtain ⟨cs, hcs, hWTe⟩ := Option.map_eq_some_iff.mp hWT
  simp only [Prod.mk.injEq] at hWTe
  obtain ⟨rfl, rfl⟩ := hWTe
  have hH := hermiteS_of_linSolve halfQ f (mul f A1) D S D.length _ cs hcs
  rw [toPoly_mul] at hH
  have hL1 := divMod_spec (sub (cs.drop D.length) (mul f t.L)) S
  rw [(isZero_iff _).mp hLz, add_zero, toPoly_sub, toPoly_mul] at hL1
  have hQ := divMod_spec (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 f
  set Q' := (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 with hQ'
  set Bq := (divMod Q' f).1 with hBq
  set B₁q := (divMod Q' f).2 with hB₁q
  set Wq := cs.take D.length with hWq
  set Tq := cs.drop D.length with hTq
  -- the poles over `F`
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [Polynomial.C_0, zero_mul, Polynomial.map_eq_zero_iff (algebraMap ℚ F).injective] at hSa
    exact hS0 hSa
  set Si : Fin m → F[X] := fun i ↦
    Polynomial.C κ * ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (a j)) with hSi
  have h2 : ∀ i, (toPoly S).map (algebraMap ℚ F) = (X - Polynomial.C (a i)) * Si i := fun i ↦ by
    rw [hSa, hSi, ← Finset.mul_prod_erase Finset.univ (fun j ↦ X - Polynomial.C (a j))
      (Finset.mem_univ i)]
    ring
  have hroot : ∀ i, aeval (a i) (toPoly S) = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, h2 i, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hSii : ∀ i, (Si i).eval (a i) ≠ 0 := by
    intro i
    rw [hSi, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  have hder : ∀ i, aeval (a i) (derivative (toPoly S)) = (Si i).eval (a i) := by
    intro i
    rw [aeval_def, ← eval_map, ← derivative_map, h2 i, derivative_mul]
    simp
  have hSmem : ∀ z : F, aeval z (toPoly S) = 0 → ∃ i, a i = z := by
    intro z hz
    have h0 : ((toPoly S).map (algebraMap ℚ F)).eval z = 0 := by
      rw [eval_map, ← aeval_def, hz]
    rw [hSa, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨i, -, hi⟩
    · exact absurd h0 hκ0
    · refine ⟨i, ?_⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact hi.symm
  -- the pair `(X₁, W₁)`, `(X₂, −W₂)` of `ℚ[θ]/(M₁)` among the poles
  obtain ⟨δ, hδ⟩ := hδ
  set e := embG t.M1 hδ with he
  have heα : e α₀ = (t.a0 : F) := by rw [hα₀, map_ratCast]
  obtain ⟨i₁, hi₁⟩ := hSmem (e X₁) (by rw [← map_qEv, hSX1, map_zero])
  obtain ⟨i₂, hi₂⟩ := hSmem (e X₂) (by rw [← map_qEv, hSX2, map_zero])
  have hi12 : i₁ ≠ i₂ := fun h0 ↦ hX12 (e.injective (by rw [← hi₁, ← hi₂, h0]))
  have hm : 0 < m := Fin.pos i₁
  -- `L` and the residues `cᵢ`
  have hLdeg : ((toPoly t.L).map (algebraMap ℚ F)).natDegree < m := by
    rw [natDegree_map]
    have hdegS : (toPoly S).natDegree = m := by
      rw [← natDegree_map (algebraMap ℚ F), hSa, natDegree_C_mul hκ0,
        natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
      simp
    have h1 : (toPoly t.L).natDegree ≤ t.L.length - 1 := natDegree_toPoly_le_length t.L
    have htr : trim S ≠ [] := fun h0 ↦ hS0 (by rw [← toPoly_trim, h0]; rfl)
    have h3 := length_trim htr
    omega
  set c : Fin m → F := fun i ↦ ((toPoly t.L).map (algebraMap ℚ F)).eval (a i) / (Si i).eval (a i)
    with hc
  have hcd : ∀ i, c i = aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) := by
    intro i
    rw [hder]
    simp only [hc, eval_map, aeval_def]
  have hLag : (toPoly t.L).map (algebraMap ℚ F) = ∑ i, Polynomial.C (c i) * Si i :=
    lagrange_split a ha κ hκ0 _ hLdeg
  -- the three identities of `component_identity` over `F`
  have h1 : (toPoly f).map (algebraMap ℚ F) * (toPoly A1).map (algebraMap ℚ F) *
      (toPoly D).map (algebraMap ℚ F) * (toPoly S).map (algebraMap ℚ F) =
      (toPoly S).map (algebraMap ℚ F) * LDS (((1 : ℕ) : F) / ((2 : ℕ) : F))
        ((toPoly f).map (algebraMap ℚ F)) ((toPoly D).map (algebraMap ℚ F))
        ((toPoly Wq).map (algebraMap ℚ F)) +
      ((toPoly D).map (algebraMap ℚ F)) ^ 2 * (toPoly Tq).map (algebraMap ℚ F) := by
    have e := congrArg (Polynomial.map (algebraMap ℚ F)) hH
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, LDS_map] at e
    rw [show (algebraMap ℚ F) halfQ = ((1 : ℕ) : F) / ((2 : ℕ) : F) by simp [halfQ]] at e
    exact e
  have h3 : (toPoly Tq).map (algebraMap ℚ F) = (toPoly f).map (algebraMap ℚ F) *
      ∑ i, Polynomial.C (c i) * Si i + (toPoly S).map (algebraMap ℚ F) *
        ((toPoly f).map (algebraMap ℚ F) * (toPoly Bq).map (algebraMap ℚ F) +
          (toPoly B₁q).map (algebraMap ℚ F)) := by
    rw [← hLag]
    have e1 := congrArg (Polynomial.map (algebraMap ℚ F)) hL1
    have e2 := congrArg (Polynomial.map (algebraMap ℚ F)) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add] at e1 e2
    linear_combination e1 + (toPoly S).map (algebraMap ℚ F) * e2
  -- transcendence of `x`
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hev0 : ∀ P : F[X], P ≠ 0 → aeval x (P.map ι) ≠ 0 := fun P hP h0 ↦
    htr ⟨_, (Polynomial.map_ne_zero_iff ι.injective).mpr hP, h0⟩
  have hmap0 : ∀ P : ℚ[X], P ≠ 0 → P.map (algebraMap ℚ F) ≠ 0 := fun P hP ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ F).injective).mpr hP
  have hyF : y ^ 2 = aeval x (((toPoly f).map (algebraMap ℚ F)).map ι) := by rw [hφι]; exact hy
  have hy0 : y ≠ 0 := by
    intro h0; apply hev0 _ (hmap0 _ hsqf.ne_zero)
    rw [← hyF, h0, zero_pow two_ne_zero]
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  have hk := component_identity hC x y hx ι ((toPoly f).map (algebraMap ℚ F)) (n := 2)
    (by norm_num) hy0 hyF 1 _ _ _ _ _ _ _ a c Si (hev0 _ (hmap0 _ hD0)) (hev0 _ (hmap0 _ hS0))
    (hev0 _ (hmap0 _ hsqf.ne_zero)) hxa h1 h2 h3
  simp only [hφι] at hk
  -- `f` does not vanish at the poles (`gcd(S, f) = 1`)
  have hfa0 : ∀ i, aeval (a i) (toPoly f) ≠ 0 := fun i ↦ gcdOne_root hcopS (a i) (hroot i)
  set b' : Fin m → F := Function.update (Function.update b i₁ (e W₁)) i₂ (-e W₂) with hb'
  have hb'1 : b' i₁ = e W₁ := by
    rw [hb', Function.update_of_ne hi12, Function.update_self]
  have hb'2 : b' i₂ = -e W₂ := by rw [hb', Function.update_self]
  have hb'o : ∀ i, i ≠ i₁ → i ≠ i₂ → b' i = b i := fun i h1 h2 ↦ by
    rw [hb', Function.update_of_ne h2, Function.update_of_ne h1]
  have hb'sq : ∀ i, b' i * b' i = aeval (a i) (toPoly f) := by
    intro i
    by_cases hi2 : i = i₂
    · rw [hi2, hb'2, neg_mul_neg, ← map_mul, hW2, map_qEv, hi₂]
    by_cases hi1 : i = i₁
    · rw [hi1, hb'1, ← map_mul, hW1, map_qEv, hi₁]
    rw [hb'o i hi1 hi2]; exact hb i
  have hb'0 : ∀ i, b' i ≠ 0 := fun i h0 ↦ hfa0 i (by rw [← hb'sq i, h0, mul_zero])
  -- the target and the denominators of the forward map
  have hSq0 : toPoly d.Sq ≠ 0 := (squarefreeCheck_sound hsqq).ne_zero
  have hrev' := hrev
  unfold revOK at hrev'
  simp only [Bool.and_eq_true] at hrev'
  obtain ⟨⟨-, gX⟩, gW⟩ := hrev'
  set q0 : ℚ := evalC d.q t.a0 with hq0
  have hβq : e β₀ * e β₀ = (q0 : F) := by
    rw [← map_mul, hβf, map_qEv, heα, aeval_ratF, hq0, evalC_eq]
  have hβe0 : e β₀ ≠ 0 := (map_ne_zero e).mpr hβ0
  -- the residue `ρ` of the pair
  have hS'1 : aeval (a i₁) (derivative (toPoly S)) ≠ 0 := by rw [hder]; exact hSii i₁
  have hS'2 : aeval (a i₂) (derivative (toPoly S)) ≠ 0 := by rw [hder]; exact hSii i₂
  have hd1 : e (qEv (CPoly.deriv S) X₁) = aeval (a i₁) (derivative (toPoly S)) := by
    rw [map_qEv, toPoly_deriv, hi₁]
  have hd2 : e (qEv (CPoly.deriv S) X₂) = aeval (a i₂) (derivative (toPoly S)) := by
    rw [map_qEv, toPoly_deriv, hi₂]
  have hS'X1 : qEv (CPoly.deriv S) X₁ ≠ 0 := fun h0 ↦ hS'1 (by rw [← hd1, h0, map_zero])
  have hS'X2 : qEv (CPoly.deriv S) X₂ ≠ 0 := fun h0 ↦ hS'2 (by rw [← hd2, h0, map_zero])
  have hc1 : c i₁ = e (qEv t.L X₁ / qEv (CPoly.deriv S) X₁) := by
    rw [hcd, map_div₀, map_qEv, hd1, hi₁]
  have hc2 : c i₂ = e (qEv t.L X₂ / qEv (CPoly.deriv S) X₂) := by
    rw [hcd, map_div₀, map_qEv, hd2, hi₂]
  have key1 : qEv t.L X₁ / qEv (CPoly.deriv S) X₁ * W₁ = (t.v0 : NF t.M1) * β₀ := by
    rw [div_mul_eq_mul_div, div_eq_iff hS'X1, hdec]; ring
  have key2 : qEv t.L X₂ / qEv (CPoly.deriv S) X₂ * (-W₂) =
      qEv t.L X₁ / qEv (CPoly.deriv S) X₁ * W₁ := by
    field_simp
    linear_combination -hrel
  have hρ1 : c i₁ * b' i₁ = (t.v0 : F) * e β₀ := by
    rw [hc1, hb'1, ← map_mul, key1, map_mul, map_ratCast]
  have hρ2 : c i₂ * b' i₂ = c i₁ * b' i₁ := by
    rw [hc1, hc2, hb'1, hb'2, ← map_neg, ← map_mul, ← map_mul, key2]
  set ρ := c i₁ * b' i₁ with hρ
  -- the other residues: zero, or `± V_k(α) β′` above a root `α ≠ a₀` of a factor `S_k`
  have hother : ∀ i : {i // i ≠ i₁ ∧ i ≠ i₂}, c i * b' i = 0 ∨
      ∃ (tt w : F) (Qp P1 P2 : ℚ[X]), IsIntegral ℚ tt ∧ w * w = aeval tt Qp ∧
        (∀ r : ℚ[X], aeval tt r * aeval tt r * (q0 : F) ≠ aeval tt Qp) ∧
        c i * b' i = aeval tt P1 / aeval tt P2 * w := by
    rintro ⟨i, hi1, hi2⟩
    simp only
    rw [hcd i, hb'o i hi1 hi2]
    by_cases hL0 : aeval (a i) (toPoly t.L) = 0
    · left; rw [hL0, zero_div, zero_mul]
    right
    obtain ⟨s, α', β', hs, hα', hβ', hX, hW⟩ := rev_point hrev (a i) (b i) (hb i) (hroot i) hL0
    have hXd' : aeval α' (toPoly d.Xd) ≠ 0 := gcdOne_root gX α' hα'
    have hWd' : aeval α' (toPoly d.Wd) ≠ 0 := gcdOne_root gW α' hα'
    -- `α' ≠ a₀`: otherwise `a i` is `X₁` or `X₂`
    have hne : α' ≠ (t.a0 : F) := by
      intro hα0
      have hββ : β' = e β₀ ∨ β' = -e β₀ := by
        rw [← mul_self_eq_mul_self_iff, hβ', hβq, hα0, aeval_ratF, hq0, evalC_eq]
      have hXa : a i = (aeval α' (toPoly d.X0) + aeval α' (toPoly d.X1) * β') /
          aeval α' (toPoly d.Xd) := by
        rw [eq_div_iff hXd']; exact hX
      rcases hββ with hb1 | hb1
      · apply hi1; apply ha
        rw [hi₁, hX₁, map_qX, hXa, heα, hα0, hb1]
      · apply hi2; apply ha
        rw [hi₂, hX₂, map_qX, hXa, heα, hα0, hb1, map_neg]
    -- the factor of `α'`
    have hoth' := hoth
    unfold othersOK at hoth'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hoth'
    obtain ⟨⟨⟨⟨hκF, hprod⟩, hgZ⟩, hκg⟩, hfacs⟩ := hoth'
    have hprod0 : aeval α' (toPoly (TC.prodL (t.toTD.cs.map fun c ↦ c.1))) = 0 := by
      have e1 : aeval α' (toPoly (trim (mul [-t.toTD.a0, 1]
          (TC.prodL (t.toTD.cs.map fun c ↦ c.1))))) =
          aeval α' (toPoly (trim (smul t.toTD.κF d.Sq))) := by rw [hprod]
      rw [toPoly_trim, toPoly_trim, toPoly_mul, toPoly_smul, map_mul, map_mul, aeval_C, hα',
        mul_zero] at e1
      have h3 : aeval α' (toPoly ([-t.toTD.a0, 1] : CPoly ℚ)) = α' - (t.a0 : F) := by
        simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, map_add, map_mul, aeval_C,
          aeval_X, eq_ratCast, map_one, mul_one, Rat.cast_neg, QTD.toTD]
        ring
      rw [h3] at e1
      exact (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hne)
    have hcs : t.toTD.cs = t.qcs.map Prod.fst := rfl
    rw [hcs, List.map_map] at hprod0
    obtain ⟨qc, hqc, hqc0⟩ := TC.facs_root (t.qcs.map fun c ↦ (c.1.1, c)) α' (by
      simpa [List.map_map, Function.comp_def] using hprod0)
    obtain ⟨qc', hqc', rfl⟩ := List.mem_map.mp hqc
    simp only at hqc0
    have hodd' := List.all_eq_true.mp hodd qc' hqc'
    have hkey := oddOK_eval hodd' α' β' (a i) s hqc0 hβ' hXd' hWd' hX hW
    have hns := TC.facsOK_mem t.gZ (t.qcs.map Prod.fst) hfacs qc'.1
      (List.mem_map_of_mem hqc') d.q t.κg q0 t.t0 hgZ hκg α' hqc0
    have hS'i : aeval (a i) (derivative (toPoly S)) ≠ 0 := by rw [hder]; exact hSii i
    have hα'i : IsIntegral ℚ α' := IsAlgebraic.isIntegral ⟨toPoly d.Sq, hSq0, hα'⟩
    rcases hs with hs | hs
    · refine ⟨α', β', toPoly d.q, toPoly qc'.2, 1, hα'i, hβ', hns, ?_⟩
      rw [map_one, div_one, div_mul_eq_mul_div, div_eq_iff hS'i, ← hs, hkey]; ring
    · refine ⟨α', β', toPoly d.q, -toPoly qc'.2, 1, hα'i, hβ', hns, ?_⟩
      rw [map_one, div_one, div_mul_eq_mul_div, div_eq_iff hS'i, map_neg,
        show b i = -s by rw [hs, neg_neg], mul_neg, hkey]; ring
  -- `ρ` outside the span of the other residues: the trace functional
  have hindep : ρ ∉ Submodule.span ℚ
      (Set.range fun i : {i // i ≠ i₁ ∧ i ≠ i₂} ↦ c i * b' i) := by
    rw [hρ1]
    exact TC.indep_of_trace' (e β₀) q0 hβq hβe0 t.v0 hv0 _ hother
  -- the functional
  obtain ⟨ℓ₀, hℓ₀x, hℓ₀p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hindep inferInstance
  set ℓ : F →ₗ[ℚ] ℚ := (ℓ₀ ρ)⁻¹ • ℓ₀ with hℓ
  have hℓx : ℓ ρ = 1 := by
    rw [hℓ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓ₀x]
  have hℓo : ∀ i, i ≠ i₁ → i ≠ i₂ → ℓ (c i * b' i) = 0 := by
    intro i h1 h2
    have hmem : c i * b' i ∈ Submodule.span ℚ
        (Set.range fun i : {i // i ≠ i₁ ∧ i ≠ i₂} ↦ c i * b' i) :=
      Submodule.subset_span ⟨⟨i, h1, h2⟩, rfl⟩
    have h6 := Submodule.mem_map_of_mem (f := ℓ₀) hmem
    rw [hℓ₀p, Submodule.mem_bot] at h6
    rw [hℓ, LinearMap.smul_apply, h6, smul_zero]
  have hℓc : ∀ i, ℓ (c i * b' i) = if i = i₁ ∨ i = i₂ then 1 else 0 := by
    intro i
    by_cases h1 : i = i₁
    · rw [h1, if_pos (Or.inl rfl)]; exact hℓx
    by_cases h2 : i = i₂
    · rw [h2, if_pos (Or.inr rfl), hρ2]; exact hℓx
    rw [if_neg (fun h ↦ h.elim h1 h2)]; exact hℓo i h1 h2
  -- the divisor `(X₁, W₁) − (X₁, −W₁) + (X₂, −W₂) − (X₂, W₂)` (on the model)
  set zz : Fin m → ℕ → ℤ := fun i k ↦
    if i = i₁ ∨ i = i₂ then (if k = 0 then 1 else -1) else 0 with hzz
  set G : Fin m → BPoly F := fun i ↦ [[], [c i]] with hG
  have hz : ∀ i k, k < 2 → ℓ (resK (-1 : F) a b' G i k) = zz i k := by
    intro i k hk
    rw [hG, resK_two]
    interval_cases k
    · rw [pow_zero, one_mul, hℓc i]
      by_cases hi : i = i₁ ∨ i = i₂
      · simp [hzz, hi]
      · simp [hzz, hi]
    · rw [show c i * ((-1 : F) ^ 1 * b' i) = -(c i * b' i) by ring, map_neg, hℓc i]
      by_cases hi : i = i₁ ∨ i = i₂
      · simp [hzz, hi]
      · simp [hzz, hi]
  -- the curve over `F`
  set fL := liftK (K := F) f with hfL
  have hfLp : toPoly fL = (toPoly f).map (algebraMap ℚ F) := toPoly_liftK f
  have hlenL : fL.length = f.length := by simp [hfL, liftK]
  -- no principal multiple: descend to `ℚ[θ]/(M₁)`, where the oracle answered
  have hnt' : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly fL) 2 (fL.length - 1) (ptA 2 a)
      (ptB 2 (-1) b') (mqZ 2 zz) N := by
    intro N hN hP
    set q₁ : Fin (m * 2) := finProdFinEquiv (i₁, 0) with hq₁
    set q₂ : Fin (m * 2) := finProdFinEquiv (i₂, 0) with hq₂
    have hq12 : q₁ ≠ q₂ := fun h0 ↦ hi12 (by
      have := finProdFinEquiv.injective h0
      exact (Prod.mk.inj this).1)
    have hmq : ∀ q, mqZ 2 zz q = (if q = q₁ then 2 else 0) + (if q = q₂ then 2 else 0) := by
      intro q
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [mqZ, negZ, fibI_equiv, fibK_equiv, Fin.sum_univ_two, hzz, hq₁, hq₂,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hi1 : i = i₁
      · rw [hi1]
        fin_cases k <;> simp [hi12]
      by_cases hi2 : i = i₂
      · rw [hi2]
        fin_cases k <;> simp [Ne.symm hi12]
      simp [hi1, hi2]
    have hsum : ∑ q, mqZ 2 zz q = 4 := by
      rw [Finset.sum_congr rfl fun q _ ↦ hmq q, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    have hP1 : PrincipalMulN (toPoly fL) 2 (fL.length - 1) ![a i₁, a i₂] ![b' i₁, b' i₂]
        (fun _ ↦ 2) N := by
      obtain ⟨W, hW0, hWs, hWv⟩ := hP
      refine ⟨W, hW0, fun j a' ha' ↦ ?_, fun k ↦ ?_⟩
      · have h8 := hWs j a' ha'
        rw [hsum] at h8
        simpa using h8
      · fin_cases k
        · have h8 := hWv q₁
          rw [hmq q₁, if_pos rfl, if_neg hq12] at h8
          simpa [ptA, ptB, hq₁] using h8
        · have h8 := hWv q₂
          rw [hmq q₂, if_neg hq12.symm, if_pos rfl] at h8
          simpa [ptA, ptB, hq₂] using h8
    set f1 := liftK (K := NF t.M1) f with hf1
    have hfe : (toPoly f1).map e = toPoly fL := embG_liftK t.M1 hδ f
    have hlen1 : fL.length = f1.length := by simp [hfL, hf1, liftK]
    set αv : Fin 2 → NF t.M1 := ![X₁, X₂] with hαv
    set βv : Fin 2 → NF t.M1 := ![W₁, -W₂] with hβv
    have hP2 : PrincipalMulN ((toPoly f1).map e) 2 (f1.length - 1) (fun k ↦ e (αv k))
        (fun k ↦ e (βv k)) (fun _ ↦ 2) N := by
      have hA : (fun k ↦ e (αv k)) = ![a i₁, a i₂] := by
        funext k; fin_cases k <;> simp [hαv, hi₁, hi₂]
      have hB : (fun k ↦ e (βv k)) = ![b' i₁, b' i₂] := by
        funext k; fin_cases k <;> simp [hβv, hb'1, hb'2]
      rw [hfe, ← hlen1, hA, hB]; exact hP1
    have hf1ev : ∀ z : NF t.M1, (toPoly f1).eval z = qEv f z := fun z ↦ by
      rw [qEv, evalC_eq]
    have hW10 : W₁ ≠ 0 := fun h0 ↦ hb'0 i₁ (by rw [hb'1, h0, map_zero])
    have hW20 : W₂ ≠ 0 := fun h0 ↦ hb'0 i₂ (by rw [hb'2, h0, map_zero, neg_zero])
    have hΓ : ∀ k, βv k ≠ 0 ∧ βv k ^ 2 = (toPoly f1).eval (αv k) := by
      intro k
      fin_cases k
      · exact ⟨hW10, by simp [hβv, hαv, hf1ev, sq, hW1]⟩
      · exact ⟨by simpa [hβv] using hW20, by simp [hβv, hαv, hf1ev, sq, hW2]⟩
    have hP3 := principalMulN_descend e (toPoly f1) (by norm_num : 0 < 2) (f1.length - 1)
      αv βv (fun _ ↦ 2)
      (fun k ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr two_ne_zero) (by simpa using (hΓ k).1),
        (hΓ k).2⟩) N hP2
    unfold pairNonTors at hnt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnt
    obtain ⟨⟨hsq1, hcop1⟩, hor⟩ := hnt
    split at hor
    · rename_i hin
      have hmZ : toPoly t.M1 = (toPoly (t.M1.map Rat.num)).map (Int.castRingHom ℚ) :=
        (Kron.polyZ_map t.M1 (int_of_irredQ hM)).symm
      have hT := torsOracleF_spec (nfRedAt (M := t.M1) (t.M1.map Rat.num)) (searchCert f1 2)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR)
        (ptHint t.M1 f B np maxOrd) (squarefreeCheck_sound hsq1) hcop1
      have hinj : Function.Injective fun k ↦ (αv k, βv k) := by
        intro k k' hkk
        fin_cases k <;> fin_cases k'
        · rfl
        · exact absurd (Prod.mk.inj hkk).1 (by simpa [hαv] using hX12)
        · exact absurd (Prod.mk.inj hkk).1 (by simpa [hαv] using fun h ↦ hX12 h.symm)
        · rfl
      have h9 := (hT 2 αv βv (fun _ ↦ 2) hΓ hinj).2
      have hgl : gammaL αv βv (fun _ : Fin 2 ↦ 2) 1 = [(X₁, W₁, 2), (X₂, -W₂, 2)] := by
        simp [gammaL, List.ofFn_succ, hαv, hβv]
      rw [hgl] at h9
      exact h9 hin N hN hP3
    · cases hor
  -- not elementary: the integrand of the logarithmic part
  have hsqL : Squarefree (toPoly fL) := by
    rw [hfLp]; exact ((PerfectField.separable_iff_squarefree.mpr hsqf).map).squarefree
  have hdegL : (toPoly fL).natDegree = fL.length - 1 := by
    rw [hfLp, natDegree_map, hlenL]; exact natDegree_of_last hlc
  have hyL : y ^ 2 = aeval x ((toPoly fL).map ι) := by rw [hfL, map_liftK_comp]; exact hy
  have hbf' : ∀ i, b' i ^ 2 = (toPoly fL).eval (a i) := fun i ↦ by
    rw [sq, hb'sq, hfLp, eval_map, aeval_def]
  have hlog := superLogP_sound hC x y hx ι fL (n := 2) (by norm_num) hsqL hdegL
    (by rw [hlenL]; exact hpd) (by rw [hlenL]; exact hcop) hyL hgen (ζ := (-1 : F))
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q]
    (by simp) (by simp) a b' G (fun i ↦ by simp [hG]) ha hb'0 hbf' ℓ zz hz hnt'
  -- the decomposition
  have hint : integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G =
      (aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
        aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
        ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y := by
    unfold integrandE exC
    simp only [evalE_two, hG, map_liftK_comp, hfL]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.map_C, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [add_mul, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  set v : E := aeval x ((toPoly Wq).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ 1 with hv
  set r : E := aeval x ((toPoly (A.getD 0 [])).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) with hr
  have hdecomp : (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) =
      integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G + (v′ + r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, ← hA1, hk, hint]
    simp only [pow_one]
    ring
  have hin : HasElementaryIntegralIn (v′ + r) := hasElementaryIntegralIn_ratKc hC x hx _ _
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD0) v
  rw [hdecomp]
  intro hh
  have h10 := hh.sub_in hin
  rw [add_sub_cancel_right] at h10
  exact hlog h10

end FrontQT

end Sup
