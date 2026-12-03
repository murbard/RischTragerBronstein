import RischTragerBronstein.Mixed.TowerFieldProp

/-!
# Constant curves with poles over two fields: a quadratic extension of the field of one orbit

On `y² = f(x)` the poles of the integrand fall into orbits over `ℚ`. When the field of all the
poles and their ordinates has degree 16 (`√(e⁴ˣ + eˣ + 2)/(e²ˣ + 1)`: the orbit above `v = 0`
needs `√2`, the other one `ℚ(i, √(3 ± i))`), building it (a primitive element, its irreducibility,
the components over it) takes 12 s. Here the field is the tower
`QK M₂ d = (ℚ[θ]/(M₂))(√d)` (`QuadraticAlgebra`), with `M₂` the field of one orbit (degree at
most 8, built as before) and `√d` the field of the other orbit (points with coordinates in
`ℚ(√d)`). Nothing of degree 16 is built: the field structure needs only that `d` is not a
square in `ℚ[θ]/(M₂)`, certified at one prime (`nsqCert`), and the component of the residues
along `√d` lives on the points over `ℚ(√d)`, where the torsion oracle runs.

* `nsqCert`, **`nsqCert_sound`**: a prime `p` where `ℚ[θ]/(M₂)` embeds in `ℚ_p` (`nfRedAt`) and
  `d` is not a square modulo `p`: then `d` is not a square in `ℚ[θ]/(M₂)` (`¬ IsSquare`, the
  `Fact` behind the `Field` instance of `QK M₂ d`);
* `qkCoords`: the coordinates over `ℚ` of `QK M₂ d` (those of the real and imaginary parts);
* `embG`, `embG_apply`, `embG_liftK`: the embedding of `ℚ[δ]/(M₁)` given a root `δ` of `M₁` in
  any field;
* `torsSubG`, **`torsSubG_spec`**: a96's oracle over a subfield (`torsSubN`) for any field of
  characteristic zero, with the subfield proposed by a function.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

/-- **The tower** `(ℚ[θ]/(M₂))(√d)`. -/
abbrev QK (M2 : CPoly ℚ) [Fact (Irreducible (toPoly M2))] (d : ℚ) := QuadraticAlgebra (NF M2) ((d : ℚ) : NF M2) 0

section Cert

variable (M2 : CPoly ℚ) [Fact (Irreducible (toPoly M2))]

/-- **The certificate that `d` is not a square in `ℚ[θ]/(M₂)`**: an odd prime `p` not dividing
the numerator and the denominator of `d`, where `num(d) den(d)` is not a square modulo `p` and
`ℚ[θ]/(M₂)` has a certified reduction (`nfRedAt`: an embedding into `ℚ_p`). -/
def nsqCert (d : ℚ) (p : ℕ) : Bool :=
  decide p.Prime && p != 2 && decide ((d.num * d.den : ℤ) % p ≠ 0) &&
    (List.range p).all (fun x ↦ decide (((x : ℤ) * x - d.num * d.den) % p ≠ 0)) &&
    (if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      (nfRedAt (M := M2) (M2.map Rat.num) p).isSome
    else false)

lemma norm_int_eq_one {p : ℕ} [hp : Fact p.Prime] (z : ℤ) (hz : z % p ≠ 0) :
    ‖(z : ℚ_[p])‖ = 1 := by
  exact le_antisymm (Padic.norm_int_le_one z) (not_lt.mp fun h ↦
    hz (Int.emod_eq_zero_of_dvd (Padic.norm_intCast_lt_one_iff.mp h)))

/-- **`nsqCert` is sound.** -/
theorem nsqCert_sound (hM : Kron.irredQ M2 = true) (d : ℚ) (p : ℕ) (h : nsqCert M2 d p = true) :
    ¬ IsSquare ((d : ℚ) : NF M2) := by
  unfold nsqCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hp, -⟩, hnd⟩, hsq⟩, hred⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  rw [dif_pos hp] at hred
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hred
  have hmZ : toPoly M2 = (toPoly (M2.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M2 (int_of_irredQ hM)).symm
  obtain ⟨φ, -⟩ := nfRedAt_valid (M2.map Rat.num) hmZ p R hR
  rintro ⟨r, hr⟩
  have h1 : ((d : ℚ) : ℚ_[p]) = φ r * φ r := by
    rw [← map_mul, ← hr, map_ratCast]
  set N : ℤ := d.num * d.den with hN
  set w : ℚ_[p] := (d.den : ℚ_[p]) * φ r with hw
  have hw2 : w * w = (N : ℚ_[p]) := by
    have hd : (d : ℚ_[p]) * d.den = d.num := by
      have : (d : ℚ) * d.den = d.num := Rat.mul_den_eq_num d
      exact_mod_cast congrArg (fun t : ℚ ↦ (t : ℚ_[p])) this
    calc w * w = (d.den : ℚ_[p]) * ((φ r * φ r) * d.den) := by rw [hw]; ring
      _ = (d.den : ℚ_[p]) * d.num := by rw [← h1, hd]
      _ = (N : ℚ_[p]) := by rw [hN]; push_cast; ring
  have hN1 : ‖(N : ℚ_[p])‖ = 1 := norm_int_eq_one N hnd
  have hw1 : ‖w‖ = 1 := by
    have h2 : ‖w‖ * ‖w‖ = 1 := by rw [← norm_mul, hw2, hN1]
    have h0 : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖w‖ - 1), sq_nonneg (‖w‖ + 1)]
  set u : ℤ_[p] := ⟨w, hw1.le⟩
  have hu : u * u = (N : ℤ_[p]) := by
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_intCast]
    exact hw2
  have hz := congrArg PadicInt.toZMod hu
  rw [map_mul, map_intCast] at hz
  set x : ℕ := (PadicInt.toZMod u).val
  have hx : ((x : ℕ) : ZMod p) = PadicInt.toZMod u := ZMod.natCast_zmod_val _
  have hx' : (((x : ℤ) * x - N : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hx, hz, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx'
  exact hsq x (ZMod.val_lt _) (Int.emod_eq_zero_of_dvd this)

end Cert

section Coords

variable (M2 : CPoly ℚ) [Fact (Irreducible (toPoly M2))] (d : ℚ)
  [Fact (¬ IsSquare ((d : ℚ) : NF M2))]

/-- The real part, `ℚ`-linear. -/
def reQ : QK M2 d →ₗ[ℚ] NF M2 where
  toFun z := z.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The imaginary part, `ℚ`-linear. -/
def imQ : QK M2 d →ₗ[ℚ] NF M2 where
  toFun z := z.im
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma reQ_apply (z : QK M2 d) : reQ M2 d z = z.re := rfl
@[simp] lemma imQ_apply (z : QK M2 d) : imQ M2 d z = z.im := rfl
@[simp] lemma qk_ratCast_re (q : ℚ) : ((q : QK M2 d)).re = (q : NF M2) := rfl
@[simp] lemma qk_ratCast_im (q : ℚ) : ((q : QK M2 d)).im = 0 := rfl

lemma re_sumQ {ι : Type*} (s : Finset ι) (g : ι → QK M2 d) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := map_sum (reQ M2 d) g s

lemma im_sumQ {ι : Type*} (s : Finset ι) (g : ι → QK M2 d) :
    (∑ i ∈ s, g i).im = ∑ i ∈ s, (g i).im := map_sum (imQ M2 d) g s

/-- **The coordinates of the tower**: those of the real part, then those of the imaginary part
(the power basis of `ℚ[θ]/(M₂)`, `nfCoords`). -/
def qkCoords : QCoords (QK M2 d) where
  dim := Kron.degC M2 + Kron.degC M2
  coord i := Fin.addCases (fun k ↦ (coordNF M2 k).comp (reQ M2 d))
    (fun k ↦ (coordNF M2 k).comp (imQ M2 d)) i
  bvec i := Fin.addCases (fun k ↦ (⟨NFC.mk M2 (monomial k 1), 0⟩ : QK M2 d))
    (fun k ↦ (⟨0, NFC.mk M2 (monomial k 1)⟩ : QK M2 d)) i
  repr z := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply]
    have h1 := (nfCoords (f := M2)).repr z.re
    have h2 := (nfCoords (f := M2)).repr z.im
    ext
    · rw [QuadraticAlgebra.re_add, re_sumQ, re_sumQ]
      simp only [QuadraticAlgebra.re_mul, qk_ratCast_re, qk_ratCast_im, reQ_apply, imQ_apply,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
      exact h1
    · rw [QuadraticAlgebra.im_add, im_sumQ, im_sumQ]
      simp only [QuadraticAlgebra.im_mul, qk_ratCast_re, qk_ratCast_im, reQ_apply, imQ_apply,
        mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
      exact h2

end Coords

section Emb

variable {K' : Type*} [Field K'] [CharZero K'] [DecidableEq K'] (M1 : CPoly ℚ) [Fact (Irreducible (toPoly M1))]

/-- The embedding `ℚ[δ]/(M₁) → K'` at a root `δ` of `M₁`. -/
noncomputable def embG {δ : K'} (hδ : aeval δ (toPoly M1) = 0) : NF M1 →+* K' :=
  (AdjoinRoot.lift (algebraMap ℚ K') δ (by rwa [aeval_def] at hδ)).comp (toARHom M1)

lemma embG_apply {δ : K'} (hδ : aeval δ (toPoly M1) = 0) (c : NF M1) :
    embG M1 hδ c = evalQK c.1 δ := by
  simp only [embG, RingHom.comp_apply, toARHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    toAR, AdjoinRoot.lift_mk]
  rw [EllQuad.evalQK_eq, aeval_def]

lemma embG_liftK {δ : K'} (hδ : aeval δ (toPoly M1) = 0) (D : CPoly ℚ) :
    (toPoly (EllQuad.liftK (K := NF M1) D)).map (embG M1 hδ) =
      toPoly (EllQuad.liftK (K := K') D) := by
  rw [EllQuad.toPoly_liftK, EllQuad.toPoly_liftK, Polynomial.map_map]
  congr 1; exact RingHom.ext_rat _ _

end Emb

/-! ### The oracle over a subfield, in any field -/

section Sub

variable {K' : Type} [Field K'] [CharZero K'] [DecidableEq K']

/-- **a96's oracle over a subfield (`torsSubN`) in any field `K'`**: the points of positive
multiplicity read over `ℚ[δ]/(M₁)`, the subfield proposed by `prop` (checked: `δ` is a root of
`M₁` in `K'`, the images of the proposed points are the points, in order, and they are distinct),
then `torsOracleF` there with the primes of `PF.hintT`. Negative answers only. -/
def torsSubG (prop : List K' → Option (CPoly ℚ × K' × List (CPoly ℚ))) (f : CPoly ℚ)
    (n B np maxOrd : ℕ) (l : List (K' × K' × ℕ)) : Option (Option ℕ) :=
  let lf := l.filter fun q ↦ q.2.2 ≠ 0
  if lf.isEmpty then none else
  match prop (PF.coordsOfL l) with
  | none => none
  | some (M1, δ, co) =>
    if hM1 : Kron.irredQ M1 = true then
      haveI : Fact (Irreducible (toPoly M1)) := ⟨Kron.irredQ_sound M1 hM1⟩
      let l1 : List (NF M1 × NF M1 × ℕ) := (List.range lf.length).map fun i ↦
        (NFC.mk M1 (co.getD (2 * i) []), NFC.mk M1 (co.getD (2 * i + 1) []),
          (lf.getD i (0, 0, 0)).2.2)
      let f1 := liftK (K := NF M1) f
      if evalQK M1 δ = 0 ∧ lf = l1.map (fun q ↦ (evalQK q.1.1 δ, evalQK q.2.1.1 δ, q.2.2)) ∧
          (l1.map fun q ↦ (q.1, q.2.1)).Nodup ∧ squarefreeCheck f1 = true ∧
          Nat.Coprime n (f1.length - 1) then
        match torsOracleF (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n)
            (PF.hintT (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n) (primesBelow B)
              np maxOrd f1 n) f1 n l1 with
        | some none => some none
        | _ => none
      else none
    else none

set_option maxHeartbeats 1600000 in
/-- **The oracle over a subfield is correct** (its negative answers), whatever the proposal. -/
theorem torsSubG_spec (prop : List K' → Option (CPoly ℚ × K' × List (CPoly ℚ))) (f : CPoly ℚ)
    (n B np maxOrd : ℕ) (hn : 0 < n) :
    TorsNegSpec (liftK (K := K') f) n (torsSubG prop f n B np maxOrd) := by
  intro r α β mq hv hinj h N hN hP
  unfold torsSubG at h
  simp only at h
  split_ifs at h with hemp
  split at h
  · cases h
  rename_i M1 δ co _
  split_ifs at h with hM1 hc
  have : Fact (Irreducible (toPoly M1)) := ⟨Kron.irredQ_sound M1 hM1⟩
  obtain ⟨hδ, hleq, hnd, hsq1, hcop1⟩ := hc
  split at h
  swap
  · cases h
  rename_i hin
  set lf := (gammaL α β mq 1).filter fun q ↦ q.2.2 ≠ 0 with hlf
  set l1 : List (NF M1 × NF M1 × ℕ) := (List.range lf.length).map fun i ↦
    (NFC.mk M1 (co.getD (2 * i) []), NFC.mk M1 (co.getD (2 * i + 1) []),
      (lf.getD i (0, 0, 0)).2.2) with hl1
  set f1 := liftK (K := NF M1) f with hf1
  have hθ' : aeval δ (toPoly M1) = 0 := by rw [← evalQK_eq]; exact hδ
  set e := embG M1 hθ' with he
  have he_app : ∀ c : NF M1, e c = evalQK c.1 δ := fun c ↦ by rw [he, embG_apply]
  have hmap : lf = l1.map fun t ↦ (e t.1, e t.2.1, t.2.2) := by
    rw [hleq]
    congr 1
    funext t
    rw [he_app, he_app]
  have hfe : (toPoly f1).map e = toPoly (liftK (K := K') f) := embG_liftK M1 hθ' f
  have hlen : (liftK (K := K') f).length = f1.length := by simp [hf1, liftK]
  have P1 := plm_filter (plm_of_principal hP)
  rw [← hlf, hmap, ← hfe] at P1
  have hmem : ∀ t ∈ l1, ∃ q, e t.1 = α q ∧ e t.2.1 = β q := by
    intro t ht
    have h1 : (e t.1, e t.2.1, t.2.2) ∈ lf := by
      rw [hmap]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    have h2 := List.mem_of_mem_filter h1
    obtain ⟨q, hq⟩ := List.mem_ofFn.mp h2
    simp only [Prod.mk.injEq] at hq
    exact ⟨q, hq.1.symm, hq.2.1.symm⟩
  have hΓ0 : ∀ t ∈ l1, t.2.1 ≠ 0 ∧ t.2.1 ^ n = (toPoly f1).eval t.1 := by
    intro t ht
    obtain ⟨q, h1, h2⟩ := hmem t ht
    refine ⟨fun h0 ↦ (hv q).1 (by rw [← h2, h0, map_zero]), e.injective ?_⟩
    rw [map_pow, h2, (hv q).2, ← h1, ← hfe, eval_map, eval₂_hom]
  have hΓ : ∀ t ∈ l1, (n : NF M1) * t.2.1 ^ (n - 1) ≠ 0 ∧ t.2.1 ^ n = (toPoly f1).eval t.1 :=
    fun t ht ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (hΓ0 t ht).1),
      (hΓ0 t ht).2⟩
  rw [hlen] at P1
  have P2 := plm_descend e (toPoly f1) hn _ l1 hΓ N P1
  rw [plm_iff_get] at P2
  have hmZ : toPoly M1 = (toPoly (M1.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M1 (int_of_irredQ hM1)).symm
  have hT := torsOracleF_spec (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n)
    (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR)
    (PF.hintT (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n) (primesBelow B) np maxOrd
      f1 n) (squarefreeCheck_sound hsq1) hcop1
  have hv1 : ∀ i : Fin l1.length, (l1.get i).2.1 ≠ 0 ∧
      (l1.get i).2.1 ^ n = (toPoly f1).eval (l1.get i).1 := fun i ↦
    hΓ0 _ (List.get_mem l1 i)
  have hinj1 : Function.Injective fun i : Fin l1.length ↦ ((l1.get i).1, (l1.get i).2.1) := by
    intro i j hij
    have := (List.Nodup.get_inj_iff hnd (i := Fin.cast (by simp) i)
      (j := Fin.cast (by simp) j)).mp (by simpa using hij)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have h2 := (hT _ _ _ (fun i ↦ (l1.get i).2.2) hv1 hinj1).2
  rw [gammaL_get] at h2
  exact h2 hin N hN P2

end Sub

/-! ### The front end over the tower -/

section Front

variable (M2 : CPoly ℚ) [Fact (Irreducible (toPoly M2))] (d : ℚ)
  [Fact (¬ IsSquare ((d : ℚ) : NF M2))]

/-- The subfield `ℚ(√d)` proposed for the points of a component: a coordinate `⟨a, b⟩` read as
`a + b δ`, `δ = ⟨0, 1⟩`, `M₁ = X² − d` (checked by `torsSubG`). -/
def propQ (cs : List (QK M2 d)) : Option (CPoly ℚ × QK M2 d × List (CPoly ℚ)) :=
  some ([-d, 0, 1], ⟨0, 1⟩, cs.map fun z ↦ [z.re.1.getD 0 0, z.im.1.getD 0 0])

/-- An element of the tower from the representatives of its two parts. -/
def toQK (c : CPoly ℚ × CPoly ℚ) : QK M2 d := ⟨NFC.mk M2 c.1, NFC.mk M2 c.2⟩

end Front

/-- The proposed square root of `c` among `bs` (untrusted: the front end checks it). -/
def nthQ {K : Type*} [Field K] [DecidableEq K] (bs : List K) (c : K) : K :=
  (bs.find? fun b ↦ b * b == c).getD 0

/-- **The front end over the tower** `QK M₂ d`, `y² = f(x)`: `M₂` irreducible, `d` certified not
a square in `ℚ[θ]/(M₂)` at the prime `pc`; the roots and ordinates proposed (`rts`, `ods`, pairs
of representatives of the two parts); the component of the residues along `√d` (the constant
coordinate of the imaginary part) tested by `torsSubG` over `ℚ(√d)`. `true`: not elementary. -/
def supPtsQ (M2 : CPoly ℚ) (d : ℚ) (pc : ℕ) (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (rts ods : List (CPoly ℚ × CPoly ℚ)) (B np maxOrd : ℕ) : Bool :=
  if hM : Kron.irredQ M2 = true then
    haveI : Fact (Irreducible (toPoly M2)) := ⟨Kron.irredQ_sound M2 hM⟩
    if hc : nsqCert M2 d pc = true then
      haveI : Fact (¬ IsSquare ((d : ℚ) : NF M2)) := ⟨nsqCert_sound M2 hM d pc hc⟩
      letI : QCoords (QK M2 d) := qkCoords M2 d
      superFrontPtsN (liftK (K := QK M2 d) f) 2 (-1)
        (torsSubG (propQ M2 d) f 2 B np maxOrd)
        (fun _ ↦ rts.map (toQK M2 d)) (nthQ (ods.map (toQK M2 d)))
        (A.map (liftK (K := QK M2 d))) (liftK (K := QK M2 d) D) [Kron.degC M2]
    else false
  else false

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`supPtsQ` is sound**, over constants containing `ℚ[θ]/(M₂)` and a square root of `d`. -/
theorem supPtsQ_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M2 f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (d : ℚ) (pc : ℕ)
    (rts ods : List (CPoly ℚ × CPoly ℚ)) (B np maxOrd : ℕ)
    (ι2 : ∀ [Fact (Irreducible (toPoly M2))], NF M2 →+* Kc) (s : Kc) (hs : s * s = (d : Kc))
    (h : supPtsQ M2 d pc f A D rts ods B np maxOrd = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsQ at h
  split_ifs at h with hM hc
  have : Fact (Irreducible (toPoly M2)) := ⟨Kron.irredQ_sound M2 hM⟩
  have : Fact (¬ IsSquare ((d : ℚ) : NF M2)) := ⟨nsqCert_sound M2 hM d pc hc⟩
  letI : QCoords (QK M2 d) := qkCoords M2 d
  letI : Algebra (NF M2) Kc := (ι2).toAlgebra
  have hs' : s * s = ((d : ℚ) : NF M2) • (1 : Kc) + (0 : NF M2) • s := by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_ratCast, hs]
  let ι : QK M2 d →+* Kc := (QuadraticAlgebra.lift ⟨s, hs'⟩).toRingHom
  have hyK : y ^ 2 = aeval x ((toPoly (liftK (K := QK M2 d) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hspec := superFrontPtsN_sound hC x y hx ι (liftK (K := QK M2 d) f) (by norm_num) hyK hgen
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) _ (torsSubG_spec (propQ M2 d) f 2 B np maxOrd
      (by norm_num)) _ _ _ _ _ h
  have hA : ∀ j, (toPoly ((A.map (liftK (K := QK M2 d))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (QK M2 d)) = liftK (K := QK M2 d) [] from rfl, List.getD_map,
      map_liftK_comp]
  simpa only [hA, map_liftK_comp] using hspec


lemma map_aeval_rat {A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    (a : A) (q : ℚ[X]) : φ (aeval a q) = aeval (φ a) q := by
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_rat (φ.comp (algebraMap ℚ A)) (algebraMap ℚ B)]

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- **`kum_transfer` with two number fields**: a decision correct over constants containing
`ℚ[θ]/(M₂)` and a square root of `d` is correct for `⟦e⟧` in every realization (the constants
extended by a primitive element of the field of a root of `M₂` and `√d`, `NFC.exists_nf`). -/
theorem kum_transfer2 {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hd : kumData 2 p e = some (A, D)) (M2 : CPoly ℚ) (hM2 : Irreducible (toPoly M2)) (d : ℚ)
    (ans : Bool)
    (hspec : ∀ (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
      [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E],
      (∀ c : Kc, c′ = 0) → ∀ (x y : E), x′ = 1 →
      y ^ 2 = aeval x ((toPoly p).map (algebraMap ℚ Kc)) → (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) →
      (∀ [Fact (Irreducible (toPoly M2))], NF M2 →+* Kc) → ∀ s : Kc, s * s = (d : Kc) →
      (ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range 2,
        aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j)))
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  classical
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_aeval_eq_zero QB (toPoly M2)
    (degree_pos_of_irreducible hM2).ne'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self ((d : ℚ) : QB)
  obtain ⟨M, hM, θ, hθ, hrep⟩ := NFC.exists_nf ({γ, t} : Finset QB)
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨c2, hc2⟩ := hrep γ (by simp)
  obtain ⟨ct, hct⟩ := hrep t (by simp)
  have hc2M : aeval c2 (toPoly M2) = 0 := by
    apply rho_injective M hθ
    rw [map_zero, map_aeval_rat, hc2, hγ]
  have hctd : ct * ct = ((d : ℚ) : NF M) := by
    apply rho_injective M hθ
    rw [map_mul, hct, map_ratCast, ht]
  refine kum_transfer 2 p e A D hd M (Kron.irredQ_sound M hM) ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦ ?_) T hn hgen
  let φ : NF M →+* Kc := ι0
  have hδ : aeval (φ c2) (toPoly M2) = 0 := by rw [← map_aeval_rat, hc2M, map_zero]
  letI : DecidableEq Kc := Classical.decEq Kc
  have hs : φ ct * φ ct = (d : Kc) := by rw [← map_mul, hctd, map_ratCast]
  exact hspec Kc E hC x y hx hy hg (fun [_] ↦ embG M2 hδ) (φ ct) hs

/-- **On the curve `y² = p`, the tower front end**: the data proposed by `PQ.build` (the field
of one orbit of poles, `√d` for the others, the certificate prime), then `supPtsQ`; answers only
*not elementary*. -/
def kumSupPtsQ (p : CPoly ℚ) (e : EE) (B np maxOrd : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    match PQ.build p AD.2 with
    | some (M2, d, pc, rts, ods) =>
      if supPtsQ M2 d pc p AD.1 AD.2 rts ods B np maxOrd then some false else none
    | none => none

theorem kumSupPtsQ_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (B np maxOrd : ℕ) (ans : Bool)
    (h : kumSupPtsQ p e B np maxOrd = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split at hf
  swap
  · cases hf
  rename_i M2 d pc rts ods _
  split_ifs at hf with hs
  cases hf
  have hM : Irreducible (toPoly M2) := by
    unfold supPtsQ at hs
    split_ifs at hs with hM
    exact Kron.irredQ_sound M2 hM
  exact kum_transfer2 p e A D hd M2 hM d false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι2 s hs2 ↦
      iff_of_false (by simp) (supPtsQ_sound hC x y hx M2 p hy hg A D d pc rts ods B np maxOrd
        (@ι2) s hs2 hs)) T hn hgen

/-- **The raw run** on a square root of odd degree with constant coefficients, over the
tower. -/
def certRNPQ (B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsQ p t B np maxOrd
  else none

theorem rawSoundN_certPQ (B np maxOrd : ℕ) : RawSoundN.{u} (certRNPQ B np maxOrd) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNPQ at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩ := hok
  subst hn
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsQ_spec p t B np maxOrd d h T hn' hg') hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **One square root of odd degree with constant coefficients, poles over two fields** (the
tower front end: the primes below 400 of good reduction of `ℚ(√d)`, the first 12 with a reduced
order at most 400). -/
def uDecideSHNQ (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPQ 400 12 400) e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHNQ` is correct.** -/
theorem uDecideSHNQ_spec (e : UE) (ans : Bool) (h : uDecideSHNQ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHNQ at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPQ 400 12 400) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **A quartic with constant coefficients and poles over two fields**: the cubic model of a83
(`quartProp`, `biratRun`), then `uDecideSHNQ`. -/
def uDecideQ4NQ (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
        biratRun uDecideSHNQ (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- **`uDecideQ4NQ` is correct.** -/
theorem uDecideQ4NQ_spec (e : UE) (ans : Bool) (h : uDecideQ4NQ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4NQ at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec uDecideSHNQ
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHNQ_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- The quartic route, else the route of odd degree. -/
def uDecideCNQ0 (e : UE) : Option Bool := (uDecideQ4NQ e).orElse fun _ ↦ uDecideSHNQ e

/-- **`g(exp x)` on a constant curve with poles over two fields** (`g(v)/v`, `uDecideE0G`):
answers only *not elementary*. -/
def uDecideCNQ (e : UE) : Option Bool := uDecideE0G uDecideCNQ0 e

/-- **`uDecideCNQ` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCNQ_spec (e : UE) (ans : Bool) (h : uDecideCNQ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideCNQ0
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦ by
      rcases orElse_some_T h' with h1 | h1
      · exact uDecideQ4NQ_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG'
      · exact uDecideSHNQ_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
