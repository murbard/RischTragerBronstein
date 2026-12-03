import RischTragerBronstein.Mixed.QuartTrace
import RischTragerBronstein.Mixed.ConstTraceRoute
import RischTragerBronstein.Mixed.QuartPointRoute

/-!
# A rational pole of a constant quartic, by a trace (a108): the route

* `supPtsQT` (proposals, then `supPtsQTC`): every linear factor of the poles `S_q` of the quartic
  as the target `a₀`; the other factors (`ZFB.factorZB`), a certificate prime for each
  (`TP.certNS`), their odd parts `V_k` (a105's `QPP.utvt`), the field `ℚ(√q(a₀))`
  (`PP.orbitField`), `v₀`;
* `supPtsQTC_facts`, `supPtsQT_spec`;
* **`kum_transferQT`** (a104's transfer: only the poles of the model are needed),
  `kumSupPtsQT`, **`kumSupPtsQT_spec`**, `certRNQT`, **`rawSoundN_certQT`**, `Uni.uDecideSHQT`
  (on the model, for any data of the bridge), **`uDecideSHQT_spec`**, `Uni.uDecideQ4T` (a83's
  cubic model, `biratRun`), **`uDecideQ4T_spec`**, `Uni.uDecideCQT` (`g(exp x)` as `g(v)/v`),
  **`uDecideCQT_spec`**. Every answer is *not elementary*.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

open QP

/-- **The route** (proposals, then `supPtsQTC`). -/
def supPtsQT (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (d : QD) (PB B np maxOrd : ℕ) :
    Bool :=
  let S := trim (nbPartK f D)
  if S.length ≤ 1 then false else
  match hermQ f (A.getD 1 []) D with
  | none => false
  | some (_, T) =>
    let L := PP.invL f S T
    let Sq := trim d.Sq
    match ZFB.factorZB (toZP Sq) with
    | none => false
    | some facs =>
      let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ trim (Fz.map fun a : ℤ ↦ (a : ℚ))
      (List.range facsQ.length).any fun j ↦
        let Tl := facsQ.getD j []
        if Tl.length != 2 then false else
        let a0 : ℚ := -(Tl.getD 0 0) / Tl.getD 1 1
        let q0 := evalC d.q a0
        if q0 == 0 then false else
        let v0 : ℚ := evalC (QPP.utvt d S L Tl).2 a0
        if v0 == 0 then false else
        let others := facsQ.eraseIdx j
        let prod := trim (mul [-a0, 1] (TC.prodL others))
        let κF : ℚ := prod.getLastD 0 / Sq.getLastD 1
        let t0 : ℚ := ((denF d.q * (q0.den : ℚ)) : ℚ)
        let κg : ℚ := q0 * t0 * t0
        let gZ : List ℤ := d.q.map fun c ↦ (κg * c).num
        match others.mapM (fun Sk ↦
            let SkZ := toZP Sk
            (TP.certNS PB SkZ gZ).map fun pr ↦
              (((Sk, SkZ, (SkZ.getLastD 0 : ℚ) / Sk.getLastD 1, pr.1, pr.2) : TC.FC),
                (QPP.utvt d S L Sk).2)) with
        | none => false
        | some qcs =>
          match PP.orbitField 2 d.q [-a0, 1] with
          | none => false
          | some (M1, _, βr) =>
            supPtsQTC f A D d ⟨L, a0, M1, βr, qcs, κF, gZ, κg, t0, v0⟩ B np maxOrd

set_option maxHeartbeats 1000000 in
lemma supPtsQTC_facts {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {d : QD} {t : QTD}
    {B np maxOrd : ℕ} (h : supPtsQTC f A D d t B np maxOrd = true) :
    squarefreeCheck (nbPartK f D) = true ∧ Kron.irredQ t.M1 = true := by
  unfold supPtsQTC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hsqS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hchk
  refine ⟨hsqS, ?_⟩
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  assumption

lemma supPtsQT_spec {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {d : QD}
    {PB B np maxOrd : ℕ} (h : supPtsQT f A D d PB B np maxOrd = true) :
    ∃ t : QTD, supPtsQTC f A D d t B np maxOrd = true := by
  unfold supPtsQT at h
  simp only at h
  split_ifs at h with h0
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨j, -, hj⟩ := List.any_eq_true.mp h
  split_ifs at hj with h1 h2 h3
  split at hj
  · cases hj
  split at hj
  · cases hj
  exact ⟨_, hj⟩

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti Differential

universe u

set_option maxHeartbeats 4000000 in
/-- **The transfer**: a `true` of `supPtsQTC` on the data of `⟦e⟧` means *not elementary* in every
realization (the number field with the poles, their ordinates and a root of `M₁` exists in
`ℚ̄`; it is never computed). -/
theorem kum_transferQT {Cc L' : Type u} [Field Cc] [Field L'] [Algebra Cc L'] [Differential Cc]
    [Differential L'] [DifferentialAlgebra Cc L'] [CharZero Cc] [CharZero L']
    (p : CPoly ℚ) (e : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hd : kumData 2 p e = some (A, D)) (d : QD) (t : QTD) (B np maxOrd : ℕ)
    (h : supPtsQTC p A D d t B np maxOrd = true)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L') (hn : T.n = 0)
    (hgen : ∀ z : L', z ∈ T.F 0) :
    false = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  classical
  obtain ⟨hsqS, hM1q⟩ := supPtsQTC_facts h
  set S := nbPartK p D with hS_def
  have hSsq : Squarefree (toPoly S) := squarefreeCheck_sound hsqS
  have hM1 : Irreducible (toPoly t.M1) := Kron.irredQ_sound t.M1 hM1q
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_aeval_eq_zero QB (toPoly t.M1)
    (degree_pos_of_irreducible hM1).ne'
  set SQ : QB[X] := (toPoly S).map (algebraMap ℚ QB) with hSQ
  have hnd : SQ.roots.Nodup :=
    nodup_roots (PerfectField.separable_iff_squarefree.mpr hSsq).map
  set R : Finset QB := SQ.roots.toFinset with hR
  have ht : ∀ r : QB, ∃ t : QB, t * t = aeval r (toPoly p) := fun r ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (aeval r (toPoly p))
    exact ⟨z, hz.symm⟩
  choose tq htq using ht
  obtain ⟨M, hM, θ, hθ, hrep⟩ := NFC.exists_nf (insert γ (R ∪ R.image tq))
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set ρ : NF M →+* QB := rho M hθ with hρ
  have hρi : Function.Injective ρ := rho_injective M hθ
  set m := R.card with hm
  set rr : Fin m → QB := fun i ↦ (R.equivFin.symm i : QB) with hrr
  have hrrR : ∀ i, rr i ∈ R := fun i ↦ (R.equivFin.symm i).2
  have hrr_inj : Function.Injective rr := fun i j hij ↦
    R.equivFin.symm.injective (Subtype.ext hij)
  have hmemA : ∀ i, rr i ∈ insert γ (R ∪ R.image tq) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (hrrR i))
  have hmemB : ∀ i, tq (rr i) ∈ insert γ (R ∪ R.image tq) := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrrR i)))
  set a : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemA i)) with ha_def
  have ha : ∀ i, ρ (a i) = rr i := fun i ↦ Classical.choose_spec (hrep _ (hmemA i))
  set b : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemB i)) with hb_def
  have hb : ∀ i, ρ (b i) = tq (rr i) := fun i ↦ Classical.choose_spec (hrep _ (hmemB i))
  obtain ⟨δ, hδ⟩ := hrep γ (Finset.mem_insert_self _ _)
  have hainj : Function.Injective a := fun i j hij ↦ hrr_inj (by rw [← ha, ← ha, hij])
  have hρQ : ρ.comp (algebraMap ℚ (NF M)) = algebraMap ℚ QB := RingHom.ext_rat _ _
  set κ : NF M := algebraMap ℚ (NF M) (toPoly S).leadingCoeff with hκ
  have hSa : (toPoly S).map (algebraMap ℚ (NF M)) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)) := by
    apply Polynomial.map_injective ρ hρi
    rw [Polynomial.map_map, hρQ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ha]
    have hspl : SQ.Splits := IsAlgClosed.splits SQ
    conv_lhs => rw [show (toPoly S).map (algebraMap ℚ QB) = SQ from rfl, hspl.eq_prod_roots]
    have hlc : SQ.leadingCoeff = ρ κ := by
      rw [hSQ, leadingCoeff_map, hκ, ← RingHom.comp_apply, hρQ]
    rw [hlc]
    congr 1
    have h1 : (SQ.roots.map fun r ↦ X - Polynomial.C r).prod =
        ∏ r ∈ R, (X - Polynomial.C r) := by
      rw [Finset.prod_eq_multiset_prod, hR, Multiset.toFinset_val, hnd.dedup]
    rw [h1, ← Finset.prod_coe_sort R]
    exact (Equiv.prod_comp R.equivFin.symm (fun r : R ↦ X - Polynomial.C (r : QB))).symm
  have hbsq : ∀ i, b i * b i = aeval (a i) (toPoly p) := fun i ↦ by
    apply hρi
    rw [map_mul, hb, htq, map_aeval_rat, ha]
  have hδ0 : ∃ δ : NF M, aeval δ (toPoly t.M1) = 0 :=
    ⟨δ, hρi (by rw [map_aeval_rat, hδ, hγ, map_zero])⟩
  refine kum_transfer 2 p e A D hd M (Kron.irredQ_sound M hM) false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦ ?_) T hn hgen
  let ι : NF M →+* Kc := ι0
  exact iff_of_false (by simp) (supPtsQTC_soundF hC x y hx ι p hy hg A D d t B np maxOrd
    a hainj κ hSa b hbsq hδ0 h)

/-- **On the model `y² = p`, a rational pole of the quartic by a trace**: `supPtsQT`; answers
only *not elementary*. -/
def kumSupPtsQT (d : QD) (p : CPoly ℚ) (e : EE) (PB B np maxOrd : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    if supPtsQT p AD.1 AD.2 d PB B np maxOrd then some false else none

theorem kumSupPtsQT_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (d : QD) (p : CPoly ℚ) (e : EE) (PB B np maxOrd : ℕ) (ans : Bool)
    (h : kumSupPtsQT d p e PB B np maxOrd = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split_ifs at hf with hs
  cases hf
  obtain ⟨t, hpc⟩ := supPtsQT_spec hs
  exact kum_transferQT p e A D hd d t B np maxOrd hpc T hn hgen

/-- **The raw run** on the model (a square root of odd degree with constant coefficients). -/
def certRNQT (d : QD) (PB B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsQT d p t PB B np maxOrd
  else none

theorem rawSoundN_certQT (d : QD) (PB B np maxOrd : ℕ) :
    RawSoundN.{u} (certRNQT d PB B np maxOrd) := by
  intro n p t ans h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNQT at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩ := hok
  subst hn
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf ans
    (fun T hn' hg' ↦ kumSupPtsQT_spec d p t PB B np maxOrd ans h T hn' hg') hC hconst
    x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front Differential Sup

/-- **On the cubic model of a quartic, a rational pole of the quartic by a trace** (the data of
the bridge `d` given; any `d` is sound): certificate primes below 2000, the primes below 400 of
good reduction of `ℚ(√q(a₀))` (the first 4, then the first 12, with a reduced order at
most 400). -/
def uDecideSHQT (d : QD) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => ((Prep.rad n a).run (certRNQT d 2000 400 4 400) e).orElse fun _ ↦
    (Prep.rad n a).run (certRNQT d 2000 400 12 400) e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHQT` is correct**, whatever the data of the bridge. -/
theorem uDecideSHQT_spec (d : QD) (e : UE) (ans : Bool) (h : uDecideSHQT d e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHQT at h
  split at h
  · rcases orElse_some_T h with h | h
    · exact Prep.run_spec _ (rawSoundN_certQT d 2000 400 4 400) _ e ans h hC hconst x ρ hx hR hG
    · exact Prep.run_spec _ (rawSoundN_certQT d 2000 400 12 400) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **A quartic with constant coefficients, a rational pole by a trace**: a83's cubic model (the
Möbius centre off the poles, `QPP.quartPropP`), the data of the bridge (`QPP.qdOf`), then
`uDecideSHQT` on the model (`biratRun`). -/
def uDecideQ4T (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q0 ↦
      let q := CPoly.trim q0
      (toEE (.root 2 a) e).bind fun tq ↦ (kumData 2 q tq).bind fun AD ↦
        let Sq := CPoly.trim (nbPartK q AD.2)
        (QPP.quartPropP q Sq (.root 2 a)).bind fun md ↦
          (QPP.qdOf q Sq (.root 2 a) md).bind fun d ↦
            biratRun (uDecideSHQT d) (.root 2 a) md.1 md.2.1 md.2.2.1 md.2.2.2.1 md.2.2.2.2 e
  | _ => none

/-- **`uDecideQ4T` is correct.** -/
theorem uDecideQ4T_spec (e : UE) (ans : Bool) (h : uDecideQ4T e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4T at h
  split at h
  · obtain ⟨q0, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tq, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨AD, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨md, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec (uDecideSHQT d)
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHQT_spec d e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`g(exp x)` on a constant quartic curve, a rational pole by a trace** (`g(v)/v`,
`uDecideE0G`): answers only *not elementary*. -/
def uDecideCQT (e : UE) : Option Bool := uDecideE0G uDecideQ4T e

/-- **`uDecideCQT` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCQT_spec (e : UE) (ans : Bool) (h : uDecideCQT e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideQ4T
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideQ4T_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
