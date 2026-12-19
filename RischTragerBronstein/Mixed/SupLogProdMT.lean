import RischTragerBronstein.Algebraic.SupLogComplete

/-!
# The exactness test of the superelliptic logarithmic part, logarithms in product form (a186)

`logMT` (`Algebraic/SupLogAlgo.lean`) takes one logarithm `cⱼ log(Wⱼ/Dⱼ)` per residue component,
with `div Wⱼ = Nⱼ Γⱼ⁺`: the multiplier of the exactness test is `P ∏ⱼ Wⱼ`, of the degree of the
divisors `Nⱼ Γⱼ⁺`. When a component is a combination of small principal divisors, its logarithm is
a sum of logarithms of small functions. Here the test for any family of logarithms:

* `excB`: the products of all the factors but one (prefix and suffix products);
* `logMTG f n a G B B₁ c W e`: the multiplier `P ∏ₜ Wₜ` and the target of the test for the
  logarithms `cₜ log(Wₜ/∏ᵢ (x − aᵢ)^{eₜᵢ})`, `t < J`;
* **`logMTG_eval`**: the identity `T = M f (h − ∑ₜ cₜ (Wₜ/Dₜ)′/(Wₜ/Dₜ))` (as `logMT_eval`);
* **`superLog_soundG`**: a solution of the test gives an elementary integral (as
  `superLog_sound`).
-/

open Polynomial CPoly Differential IntermediateField

namespace Sup

section Exc

variable {F : Type*} [Field F] [DecidableEq F]

/-- The suffix products `[w₀ ⋯ w_{k-1}, w₁ ⋯ w_{k-1}, …, 1]`. -/
def sufB : List (BPoly F) → List (BPoly F)
  | [] => [[[1]]]
  | w :: ws => mulB w ((sufB ws).headD [[1]]) :: sufB ws

/-- `pre · ∏_{k ≠ t} wₖ` for every `t`, given the suffix products after each factor. -/
def excAux : BPoly F → List (BPoly F) → List (BPoly F) → List (BPoly F)
  | _, [], _ => []
  | pre, w :: ws, sufs => mulB pre (sufs.headD [[1]]) :: excAux (mulB pre w) ws sufs.tail

/-- The products of all the factors but one. -/
def excB (l : List (BPoly F)) : List (BPoly F) := excAux [[1]] l (sufB l).tail

variable {R : Type*} [CommRing R] (φ : BPoly F → R) (hφ : ∀ V W, φ (mulB V W) = φ V * φ W)
  (hφ1 : φ [[1]] = 1)

include hφ hφ1 in
lemma sufB_head (l : List (BPoly F)) : φ ((sufB l).headD [[1]]) = (l.map φ).prod := by
  induction l with
  | nil =>
    show φ [[1]] = _
    rw [hφ1]; rfl
  | cons w ws ih =>
    show φ (mulB w ((sufB ws).headD [[1]])) = _
    rw [hφ, ih, List.map_cons, List.prod_cons]

include hφ hφ1 in
lemma excAux_spec : ∀ (ws : List (BPoly F)) (pre : BPoly F) (t : ℕ) (ht : t < ws.length),
    φ (ws[t]) * φ ((excAux pre ws (sufB ws).tail).getD t [[1]]) = φ pre * (ws.map φ).prod
  | [], _, _, ht => by simp at ht
  | w :: ws, pre, 0, _ => by
    rw [List.map_cons, List.prod_cons]
    show φ w * φ (mulB pre ((sufB ws).headD [[1]])) = _
    rw [hφ, sufB_head φ hφ hφ1]
    ring
  | w :: ws, pre, t + 1, ht => by
    have ht' : t < ws.length := by simpa using ht
    have ih := excAux_spec ws (mulB pre w) t ht'
    rw [List.map_cons, List.prod_cons]
    show φ (ws[t]'ht') * φ ((excAux (mulB pre w) ws (sufB ws).tail).getD t [[1]]) = _
    rw [ih, hφ]
    ring

include hφ hφ1 in
/-- **`excB`**: the factor times the product of the others is the product of all. -/
lemma excB_spec (l : List (BPoly F)) (t : ℕ) (ht : t < l.length) :
    φ (l[t]) * φ ((excB l).getD t [[1]]) = (l.map φ).prod := by
  rw [excB, excAux_spec φ hφ hφ1 l [[1]] t ht, hφ1, one_mul]

end Exc

section MT

variable {F : Type*} [Field F] [DecidableEq F]

/-- **The multiplier and the target of the exactness test for the logarithms**
`cₜ log(Wₜ/∏ᵢ (x − aᵢ)^{eₜᵢ})`, `t < J`: `M = P ∏ₜ Wₜ` and
`T = U (f P (B + ∑ Gᵢ/(x − aᵢ) + ∑ₜ cₜ Dₜ′/Dₜ) + P B₁) − ∑ₜ cₜ P (f Wₜ′) ∏_{k ≠ t} W_k`. -/
def logMTG {m J : ℕ} (f : CPoly F) (n : ℕ) (a : Fin m → F) (G : Fin m → BPoly F)
    (B B₁ : BPoly F) (c : Fin J → F) (W : Fin J → BPoly F) (e : Fin J → Fin m → ℕ) :
    BPoly F × BPoly F :=
  let P : CPoly F := prodC ((List.finRange m).map fun i ↦ linC (a i))
  let Ws := (List.finRange J).map W
  let U : BPoly F := prodB Ws
  let Ex := excB Ws
  let hP : BPoly F := sumB (smulB P B :: (List.finRange m).map fun i ↦
    addB (smulB (prodExc a i) (G i)) [smul (((List.finRange J).map fun j ↦
      c j * ((e j i : ℕ) : F)).sum) (prodExc a i)])
  let S : BPoly F := sumB ((List.finRange J).map fun j ↦
    smulB (smul (c j) P) (mulB (derivB f n (W j)) (Ex.getD j [[1]])))
  (smulB P U, addB (mulB U (addB (smulB f hP) (smulB P B₁))) (smulB [-1] S))

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero E]

set_option maxHeartbeats 1000000 in
/-- **The identity behind the exactness test** (as `logMT_eval`). -/
theorem logMTG_eval (hC : ∀ c : Kc, c′ = 0) (ι : F →+* Kc) (x y : E) (hx : x′ = 1)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hy0 : y ≠ 0) (hy : y ^ n = aeval x ((toPoly f).map ι))
    {m J : ℕ} (a : Fin m → F) (G : Fin m → BPoly F) (B B₁ : BPoly F)
    (c : Fin J → F) (W : Fin J → BPoly F) (e : Fin J → Fin m → ℕ)
    (hu : ∀ j, evalE ι x y (toB (W j)) ≠ 0)
    (hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0) (hf : exC ι x f ≠ 0) :
    evalE ι x y (toB (logMTG f n a G B B₁ c W e).2) =
      evalE ι x y (toB (logMTG f n a G B B₁ c W e).1) * exC ι x f *
        (evalE ι x y (toB B) + evalE ι x y (toB B₁) / exC ι x f +
          ∑ i, evalE ι x y (toB (G i)) / (x - algebraMap Kc E (ι (a i))) -
          ∑ j, algebraMap Kc E (ι (c j)) *
            logDeriv (evalE ι x y (toB (W j)) /
              ∏ i, (x - algebraMap Kc E (ι (a i))) ^ (e j i))) := by
  set ι' : F → E := fun c ↦ algebraMap Kc E (ι c) with hι'
  set u : Fin J → E := fun j ↦ evalE ι x y (toB (W j)) with hu_def
  set Px : E := ∏ i, (x - ι' (a i)) with hPx
  set Pe : Fin m → E := fun i ↦ exC ι x (prodExc a i) with hPe_def
  set U : E := ∏ j, u j with hU_def
  set φ : BPoly F → E := fun V ↦ evalE ι x y (toB V) with hφ_def
  have hφm : ∀ V V', φ (mulB V V') = φ V * φ V' := fun V V' ↦ evalE_mulB ι x y V V'
  have hφ1 : φ [[1]] = 1 := by
    show evalE ι x y (toB [[1]]) = 1
    rw [evalE_single]; simp [exC, CPoly.toPoly]
  set Uj : Fin J → E := fun j ↦ φ ((excB ((List.finRange J).map W)).getD j [[1]]) with hUj_def
  set fx := exC ι x f with hfx
  have hPe : ∀ i, Px = (x - ι' (a i)) * Pe i := fun i ↦ exC_prodExc ι x a i
  have hUj : ∀ j, U = u j * Uj j := by
    intro j
    have h := excB_spec φ hφm hφ1 ((List.finRange J).map W) j (by simp)
    rw [List.map_map, prod_finRange] at h
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
    exact h.symm
  have hD0 : ∀ j, ∏ i, (x - ι' (a i)) ^ e j i ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hxa i)
  have hlog : ∀ j, logDeriv (u j / ∏ i, (x - ι' (a i)) ^ e j i) =
      (u j)′ / u j - ∑ i, (e j i : E) * (1 / (x - ι' (a i))) := by
    intro j
    rw [Differential.logDeriv_div _ _ (hu j) (hD0 j),
      Differential.logDeriv_prod _ _ _ fun i _ ↦ pow_ne_zero _ (hxa i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Differential.logDeriv_pow, logDeriv_x_sub hC x hx]
  have hM : evalE ι x y (toB (logMTG f n a G B B₁ c W e).1) = Px * U := by
    simp only [logMTG, evalE_smulB, evalE_prodB, List.map_map, prod_finRange, exC_prodP]
    rfl
  have hT : evalE ι x y (toB (logMTG f n a G B B₁ c W e).2) =
      U * (fx * (Px * evalE ι x y (toB B) + ∑ i, (Pe i * evalE ι x y (toB (G i)) +
        (∑ j, ι' (c j) * ((e j i : ℕ) : E)) * Pe i)) + Px * evalE ι x y (toB B₁)) +
      -1 * ∑ j, ι' (c j) * Px * (fx * (u j)′ * Uj j) := by
    simp only [logMTG, evalE_addB, evalE_mulB, evalE_smulB, evalE_sumB, evalE_prodB,
      List.map_cons, List.sum_cons, List.map_map, sum_finRange, prod_finRange, exC_prodP,
      evalE_single, exC_neg_one, exC_smul, Function.comp_def]
    simp only [map_sum, map_mul, map_natCast, evalE_derivB hC x y hx ι f hn hy0 hy]
    rfl
  rw [hT, hM, log_identity Px U fx _ _ (fun i ↦ evalE ι x y (toB (G i))) Pe
    (fun i ↦ x - ι' (a i)) (fun j ↦ ι' (c j)) u (fun j ↦ (u j)′) Uj e hPe hUj hxa hu hf]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  show ι' (c j) * _ = ι' (c j) * logDeriv (u j / ∏ i, (x - ι' (a i)) ^ e j i)
  rw [hlog j]

/-! ### The division form

The products above multiply the functions `Wₜ` together; their coefficients are large. But
`P f Wₜ′/Wₜ` (`P = ∏ (x − aᵢ)`) is a polynomial `Dₜ` in `x, y` (a logarithmic derivative has simple
poles, at the points over the `aᵢ` only), and a small one. Given `Dₜ` with `Wₜ Dₜ ≡ P f Wₜ′`
(checked: `divOK`), the exactness test is `P · f v′ = f hP + P B₁ − ∑ cₜ Dₜ`: no product. -/

/-- All the coefficients are zero. -/
def zeroB (W : BPoly F) : Bool := W.all isZero

lemma toB_of_zeroB : ∀ W : BPoly F, zeroB W = true → toB W = 0
  | [], _ => rfl
  | a :: W, h => by
    simp only [zeroB, List.all_cons, Bool.and_eq_true] at h
    rw [toB_cons, (isZero_iff a).mp h.1, toB_of_zeroB W h.2]
    simp

/-- **The check `W D ≡ P · f W′ (mod yⁿ − f)`.** -/
def divOK (f : CPoly F) (n : ℕ) (hn : 0 < n) (P : CPoly F) (W D : BPoly F) : Bool :=
  zeroB (reduceB f n hn (addB (mulB W D) (smulB [-1] (smulB P (derivB f n W)))))

/-- `W(x, z y)`, coefficient by coefficient. -/
def conjAux (z : F) : F → BPoly F → BPoly F
  | _, [] => []
  | p, c :: W => smul p c :: conjAux z (p * z) W

/-- **A proposal for `P f W′/W`** (untrusted; `divOK` checks it): multiply by the conjugates
`W(x, ζᵏ y)` and divide by the norm. -/
def dlogB (f : CPoly F) (n : ℕ) (hn : 0 < n) (ζ : F) (P : CPoly F) (W : BPoly F) : BPoly F :=
  let Wc := (List.range (n - 1)).foldl
    (fun acc k ↦ reduceB f n hn (mulB acc (conjAux (ζ ^ (k + 1)) 1 W))) [[1]]
  let Nm := trim ((reduceB f n hn (mulB W Wc)).headD [])
  let Num := reduceB f n hn (mulB (smulB P (derivB f n W)) Wc)
  Num.map fun c ↦ (divMod c Nm).1

/-- The multiplier `P` and the target `f hP + P B₁ − ∑ cₜ Dₜ` of the exactness test in division
form. -/
def logMTD {m J : ℕ} (f : CPoly F) (n : ℕ) (a : Fin m → F) (G : Fin m → BPoly F)
    (B B₁ : BPoly F) (c : Fin J → F) (Dv : Fin J → BPoly F) (e : Fin J → Fin m → ℕ) :
    BPoly F × BPoly F :=
  let P : CPoly F := prodC ((List.finRange m).map fun i ↦ linC (a i))
  let hP : BPoly F := sumB (smulB P B :: (List.finRange m).map fun i ↦
    addB (smulB (prodExc a i) (G i)) [smul (((List.finRange J).map fun j ↦
      c j * ((e j i : ℕ) : F)).sum) (prodExc a i)])
  let S : BPoly F := sumB ((List.finRange J).map fun j ↦ smulB (smul (c j) [1]) (Dv j))
  ([P], addB (addB (smulB f hP) (smulB P B₁)) (smulB [-1] S))

lemma exC_one' (ι : F →+* Kc) (x : E) : exC ι x ([1] : CPoly F) = 1 := by
  rw [exC, toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.map_C, aeval_C]
  simp

/-- What `divOK` proves. -/
lemma divOK_eval (hC : ∀ c : Kc, c′ = 0) (ι : F →+* Kc) (x y : E) (hx : x′ = 1)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hy0 : y ≠ 0) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (P : CPoly F) (W D : BPoly F) (h : divOK f n hn P W D = true) :
    evalE ι x y (toB W) * evalE ι x y (toB D) =
      exC ι x P * (exC ι x f * (evalE ι x y (toB W))′) := by
  have h0 := congrArg (evalE ι x y) (toB_of_zeroB _ h)
  rw [evalE_reduceB ι x y f hn hy, map_zero, evalE_addB, evalE_mulB, evalE_smulB, evalE_smulB,
    evalE_derivB hC x y hx ι f hn hy0 hy, exC_neg_one] at h0
  simp only [exC] at h0 ⊢
  linear_combination h0

set_option maxHeartbeats 1000000 in
/-- **The identity behind the exactness test in division form**: the right-hand side of
`logMTG_eval`. -/
theorem logMTD_eval (hC : ∀ c : Kc, c′ = 0) (ι : F →+* Kc) (x y : E) (hx : x′ = 1)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hy0 : y ≠ 0) (hy : y ^ n = aeval x ((toPoly f).map ι))
    {m J : ℕ} (a : Fin m → F) (G : Fin m → BPoly F) (B B₁ : BPoly F)
    (c : Fin J → F) (W Dv : Fin J → BPoly F) (e : Fin J → Fin m → ℕ)
    (hu : ∀ j, evalE ι x y (toB (W j)) ≠ 0)
    (hdiv : ∀ j, divOK f n hn (prodC ((List.finRange m).map fun i ↦ linC (a i))) (W j) (Dv j) =
      true)
    (hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0) (hf : exC ι x f ≠ 0) :
    evalE ι x y (toB (logMTD f n a G B B₁ c Dv e).2) =
      evalE ι x y (toB (logMTD f n a G B B₁ c Dv e).1) * exC ι x f *
        (evalE ι x y (toB B) + evalE ι x y (toB B₁) / exC ι x f +
          ∑ i, evalE ι x y (toB (G i)) / (x - algebraMap Kc E (ι (a i))) -
          ∑ j, algebraMap Kc E (ι (c j)) *
            logDeriv (evalE ι x y (toB (W j)) /
              ∏ i, (x - algebraMap Kc E (ι (a i))) ^ (e j i))) := by
  set ι' : F → E := fun c ↦ algebraMap Kc E (ι c) with hι'
  set u : Fin J → E := fun j ↦ evalE ι x y (toB (W j)) with hu_def
  set δ : Fin J → E := fun j ↦ evalE ι x y (toB (Dv j)) with hδ_def
  set Px : E := ∏ i, (x - ι' (a i)) with hPx
  set Pe : Fin m → E := fun i ↦ exC ι x (prodExc a i) with hPe_def
  set fx := exC ι x f with hfx
  have hPe : ∀ i, Px = (x - ι' (a i)) * Pe i := fun i ↦ exC_prodExc ι x a i
  have hD0 : ∀ j, ∏ i, (x - ι' (a i)) ^ e j i ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hxa i)
  have hlog : ∀ j, logDeriv (u j / ∏ i, (x - ι' (a i)) ^ e j i) =
      (u j)′ / u j - ∑ i, (e j i : E) * (1 / (x - ι' (a i))) := by
    intro j
    rw [Differential.logDeriv_div _ _ (hu j) (hD0 j),
      Differential.logDeriv_prod _ _ _ fun i _ ↦ pow_ne_zero _ (hxa i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Differential.logDeriv_pow, logDeriv_x_sub hC x hx]
  have hδ : ∀ j, δ j = Px * (fx * (u j)′ * (u j)⁻¹) := by
    intro j
    have h := divOK_eval hC ι x y hx f hn hy0 hy _ (W j) (Dv j) (hdiv j)
    rw [exC_prodP] at h
    have hj := hu j
    have h2 : δ j = (u j)⁻¹ * (u j * δ j) := by rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
    rw [h2, h]
    ring
  have hM : evalE ι x y (toB (logMTD f n a G B B₁ c Dv e).1) = Px := by
    simp only [logMTD, evalE_single, exC_prodP]
    rfl
  have hT : evalE ι x y (toB (logMTD f n a G B B₁ c Dv e).2) =
      (fx * (Px * evalE ι x y (toB B) + ∑ i, (Pe i * evalE ι x y (toB (G i)) +
        (∑ j, ι' (c j) * ((e j i : ℕ) : E)) * Pe i)) + Px * evalE ι x y (toB B₁)) +
      -1 * ∑ j, ι' (c j) * 1 * δ j := by
    simp only [logMTD, evalE_addB, evalE_smulB, evalE_sumB,
      List.map_cons, List.sum_cons, List.map_map, sum_finRange, exC_prodP,
      evalE_single, exC_neg_one, exC_smul, exC_one', Function.comp_def]
    simp only [map_sum, map_mul, map_natCast]
    rfl
  have hid := log_identity Px 1 fx (evalE ι x y (toB B)) (evalE ι x y (toB B₁))
    (fun i ↦ evalE ι x y (toB (G i))) Pe
    (fun i ↦ x - ι' (a i)) (fun j ↦ ι' (c j)) u (fun j ↦ (u j)′) (fun j ↦ (u j)⁻¹) e hPe
    (fun j ↦ (mul_inv_cancel₀ (hu j)).symm) hxa hu hf
  rw [one_mul, mul_one] at hid
  rw [hT, hM, show (∑ j, ι' (c j) * 1 * δ j) = ∑ j, ι' (c j) * Px * (fx * (u j)′ * (u j)⁻¹) from
    Finset.sum_congr rfl fun j _ ↦ by rw [hδ j]; ring, hid]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  show ι' (c j) * _ = ι' (c j) * logDeriv (u j / ∏ i, (x - ι' (a i)) ^ e j i)
  rw [hlog j]

variable [CharZero F] [EllQuad.QCoords F] [CharZero Kc]

/-- **Soundness**: a solution of the exactness test for the logarithms
`cₜ log(Wₜ/∏ᵢ (x − aᵢ)^{eₜᵢ})` gives an elementary integral (as `superLog_sound`). -/
theorem superLog_soundG (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hpd : 0 < (toPoly f).natDegree) (hy : y ^ n = aeval x ((toPoly f).map ι))
    {m J : ℕ} (a : Fin m → F) (G : Fin m → BPoly F) (B B₁ : BPoly F)
    (c : Fin J → F) (W : Fin J → BPoly F) (e : Fin J → Fin m → ℕ)
    (hW : ∀ j, toB (W j) ≠ 0 ∧ ∀ i, n ≤ i → (toB (W j)).coeff i = 0)
    (basis : List (ℕ × ℕ)) {cs : List F}
    (h : exactTest f n hn (logMTG f n a G B B₁ c W e).1 (logMTG f n a G B B₁ c W e).2 basis =
      some cs) :
    HasElementaryIntegral (integrandE ι x y f B B₁ a G) := by
  set SE := superE hC x y hx ι f n hn hsq hpd hy
  have hfx : exC ι x f ≠ 0 := exC_ne_zero hC x hx ι f hsq.ne_zero
  have hy0 : y ≠ 0 := by
    intro h0; apply hfx
    rw [exC, ← hy, h0, zero_pow hn.ne']
  have hu : ∀ j, evalE ι x y (toB (W j)) ≠ 0 := fun j ↦
    evalE_ne_zero SE ι _ (hW j).1 (hW j).2
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  have hsnd := exactTest_sound_E hC x y hx ι f hn hy0 hy _ _ basis h
  have hid := logMTG_eval hC ι x y hx f hn hy0 hy a G B B₁ c W e hu hxa hfx
  have hM0 : evalE ι x y (toB (logMTG f n a G B B₁ c W e).1) ≠ 0 := by
    show evalE ι x y (toB (smulB _ (prodB _))) ≠ 0
    rw [evalE_smulB, exC_prodP, evalE_prodB, List.map_map, prod_finRange]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hxa i)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hu j)
  rw [hid, ← mul_assoc] at hsnd
  have hv := mul_left_cancel₀ (mul_ne_zero hM0 hfx) hsnd
  set w : Fin J → E := fun j ↦ evalE ι x y (toB (W j)) /
    ∏ i, (x - algebraMap Kc E (ι (a i))) ^ (e j i)
  have hw0 : ∀ j, w j ≠ 0 := fun j ↦ div_ne_zero (hu j)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hxa i))
  set l : List (E × E) := (List.finRange J).map fun j ↦ (algebraMap Kc E (ι (c j)), w j)
  have heq : integrandE ι x y f B B₁ a G = (valB ι x y cs basis)′ +
      (l.map fun p ↦ p.1 * logDeriv p.2).sum := by
    rw [List.map_map, sum_finRange, hv, integrandE]
    simp only [Function.comp_apply, w]
    ring
  rw [heq]
  refine hasElementaryIntegral_of_liouville_form _ _ fun p hp ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨by rw [deriv_algebraMap, hC, map_zero], hw0 j⟩

/-- **Soundness**: a solution of the exactness test for the logarithms
`cₜ log(Wₜ/∏ᵢ (x − aᵢ)^{eₜᵢ})` gives an elementary integral (division form). -/
theorem superLog_soundD (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hpd : 0 < (toPoly f).natDegree) (hy : y ^ n = aeval x ((toPoly f).map ι))
    {m J : ℕ} (a : Fin m → F) (G : Fin m → BPoly F) (B B₁ : BPoly F)
    (c : Fin J → F) (W Dv : Fin J → BPoly F) (e : Fin J → Fin m → ℕ)
    (hdiv : ∀ j, divOK f n hn (prodC ((List.finRange m).map fun i ↦ linC (a i))) (W j) (Dv j) =
      true)
    (hW : ∀ j, toB (W j) ≠ 0 ∧ ∀ i, n ≤ i → (toB (W j)).coeff i = 0)
    (basis : List (ℕ × ℕ)) {cs : List F}
    (h : exactTest f n hn (logMTD f n a G B B₁ c Dv e).1 (logMTD f n a G B B₁ c Dv e).2 basis =
      some cs) :
    HasElementaryIntegral (integrandE ι x y f B B₁ a G) := by
  set SE := superE hC x y hx ι f n hn hsq hpd hy
  have hfx : exC ι x f ≠ 0 := exC_ne_zero hC x hx ι f hsq.ne_zero
  have hy0 : y ≠ 0 := by
    intro h0; apply hfx
    rw [exC, ← hy, h0, zero_pow hn.ne']
  have hu : ∀ j, evalE ι x y (toB (W j)) ≠ 0 := fun j ↦
    evalE_ne_zero SE ι _ (hW j).1 (hW j).2
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  have hsnd := exactTest_sound_E hC x y hx ι f hn hy0 hy _ _ basis h
  have hid := logMTD_eval hC ι x y hx f hn hy0 hy a G B B₁ c W Dv e hu hdiv hxa hfx
  have hM0 : evalE ι x y (toB (logMTD f n a G B B₁ c Dv e).1) ≠ 0 := by
    show evalE ι x y (toB [prodC ((List.finRange m).map fun i ↦ linC (a i))]) ≠ 0
    rw [evalE_single, exC_prodP]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hxa i
  rw [hid, ← mul_assoc] at hsnd
  have hv := mul_left_cancel₀ (mul_ne_zero hM0 hfx) hsnd
  set w : Fin J → E := fun j ↦ evalE ι x y (toB (W j)) /
    ∏ i, (x - algebraMap Kc E (ι (a i))) ^ (e j i)
  have hw0 : ∀ j, w j ≠ 0 := fun j ↦ div_ne_zero (hu j)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hxa i))
  set l : List (E × E) := (List.finRange J).map fun j ↦ (algebraMap Kc E (ι (c j)), w j)
  have heq : integrandE ι x y f B B₁ a G = (valB ι x y cs basis)′ +
      (l.map fun p ↦ p.1 * logDeriv p.2).sum := by
    rw [List.map_map, sum_finRange, hv, integrandE]
    simp only [Function.comp_apply, w]
    ring
  rw [heq]
  refine hasElementaryIntegral_of_liouville_form _ _ fun p hp ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨by rw [deriv_algebraMap, hC, map_zero], hw0 j⟩

end MT

end Sup
