import RischTragerBronstein.Mixed.ConstMob
import RischTragerBronstein.Mixed.MobProp
import RischTragerBronstein.Mixed.ConstMumRoute
import RischTragerBronstein.Mixed.TraceProp

/-!
# Sextics without a rational root: the route (a118)

* `MobR.proposeMob` (untrusted): for one `q₀` (a109's candidates), the support (the factors of the
  poles where `f/q₀` is a square: a109's `compFor`), a certificate prime for each other factor
  (`TP.certNS`), the factor `g` of `f` of smallest degree and the certificate that `lc/q₀` is not
  a square at a root of `g`, the oracle certificate on the model (`MobP.propose`); `supPtsMob`
  runs `supPtsMobC` on it;
* `supPtsMobC_facts`, `supPtsMob_spec`;
* **`kum_transferMob`** (the number field of the poles, their ordinates, a root of `g` and
  `√lc`, never computed), `kumSupPtsMob`, **`kumSupPtsMob_spec`**, `certRNPMob`,
  **`rawSoundN_certPMob`**, `Uni.uDecideSHMob`, **`uDecideSHMob_spec`**, `Uni.uDecideCMob`
  (`g(exp x)` as `g(v)/v`), **`uDecideCMob_spec`**. Every answer is *not elementary*.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

namespace MobR

/-- **The proposal** for one `q₀` (untrusted). -/
def proposeMob (f L S : CPoly ℚ) (facs : List (List ℤ)) (gZ : List ℤ) (q0 : ℚ) (ps : List ℕ)
    (PB np : ℕ) : Option MobD := do
  let comps := facs.map fun Fz ↦
    let Fq : CPoly ℚ := Fz.map fun a : ℤ ↦ (a : ℚ)
    (Fz, Fq, MPR.compFor f L S q0 Fq)
  let sup := comps.filter fun c ↦ c.2.2.isSome
  let oth := comps.filter fun c ↦ c.2.2.isNone
  guard (!sup.isEmpty = true)
  let ws := sup.map fun c ↦ c.2.2.getD ([], [], 0)
  let (N0, we) := MPR.scaleComps ws
  guard (!(we.all fun x ↦ x.2.2 == 0) = true)
  -- (a122) as in `MPR.proposeQ`, a bound on the multiplicities (here 64: answers with
  -- multiplicities above 16 were seen on sextics)
  guard (!(we.any fun x ↦ 64 < x.2.2) = true)
  let cs : List MO.MComp := (List.zip (sup.map (·.1)) we).map fun x ↦ (x.1, x.2.1, x.2.2.2)
  let gs : List (CPoly ℚ) := we.map (·.2.1)
  let t0 : ℚ := denF f * (q0.den : ℚ)
  let κg : ℚ := q0 * t0 * t0
  let fZ : List ℤ := f.map fun c ↦ (κg * c).num
  let ns ← oth.mapM fun c ↦
    let SkZ := toZP c.2.1
    (TP.certNS PB SkZ fZ).map fun pr ↦
      ((c.2.1, SkZ, (SkZ.getLastD 0 : ℚ) / c.2.1.getLastD 1, pr.1, pr.2) : TC.FC)
  let lc : ℚ := f.getD 6 0
  let tl : ℚ := ((lc.den * q0.den : ℕ) : ℚ)
  let κl : ℚ := q0 * tl * tl
  let lZ : List ℤ := [(κl * lc).num]
  let gQ : CPoly ℚ := gZ.map fun a : ℤ ↦ (a : ℚ)
  let pr ← TP.certNS PB gZ lZ
  let inf : TC.FC := (gQ, gZ, 1, pr.1, pr.2)
  let prod := trim (TC.prodL ((List.range cs.length).map (mcompQ cs) ++ ns.map (·.1)))
  let κF : ℚ := prod.getLastD 0 / (trim S).getLastD 1
  let mc ← MobP.propose (CPoly.smul q0⁻¹ f) gZ cs ps np
  some ⟨L, q0, N0, cs, gs, ns, fZ, κg, t0, κF, gZ, inf, lZ, κl, tl, mc⟩

end MobR

/-- **The route** (proposals, then `supPtsMobC`). -/
def supPtsMob (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (PB np : ℕ) : Bool :=
  let S := trim (nbPartK f D)
  if S.length ≤ 1 || f.length != 7 then false else
  match hermQ f (A.getD 1 []) D with
  | none => false
  | some (_, T) =>
    let L := PP.invL f S T
    match ZFB.factorZB (toZP S), ZFB.factorZB (toZP f) with
    | some facs, some ffacs =>
      let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ Fz.map fun a : ℤ ↦ (a : ℚ)
      let gZ : List ℤ := (ffacs.filter fun g ↦ g.length > 2).foldl
        (fun b g ↦ if b.length == 0 || g.length < b.length then g else b) []
      if gZ.length ≤ 2 then false else
      let ps := (List.range PB).filter Nat.Prime
      (MPR.q0Cands f facsQ).any fun q0 ↦
        match MobR.proposeMob f L S facs gZ q0 ps PB np with
        | some t => supPtsMobC f A D t
        | none => false
    | _, _ => false

lemma supPtsMobC_facts {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {t : MobD}
    (h : supPtsMobC f A D t = true) : squarefreeCheck (nbPartK f D) = true ∧
      Kron.irredQ (t.gZ.map fun z : ℤ ↦ (z : ℚ)) = true := by
  unfold supPtsMobC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true] at hchk
  refine ⟨hchk.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, ?_⟩
  have hmc := hchk.2
  unfold MO.mobCheckC at hmc
  simp only [Bool.and_eq_true] at hmc
  exact hmc.1.1.1.1.1.1.2

lemma supPtsMob_spec {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {PB np : ℕ}
    (h : supPtsMob f A D PB np = true) : ∃ t : MobD, supPtsMobC f A D t = true := by
  unfold supPtsMob at h
  simp only at h
  split_ifs at h with h0
  split at h
  · cases h
  split at h
  · split_ifs at h with h1
    obtain ⟨q0, -, hq⟩ := List.any_eq_true.mp h
    split at hq
    · exact ⟨_, hq⟩
    · cases hq
  · cases h

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti Differential

universe u

set_option maxHeartbeats 4000000 in
/-- **The transfer**: a `true` of `supPtsMobC` on the data of `⟦e⟧` means *not elementary* in
every realization (the number field with the poles and their ordinates exists in `ℚ̄`; it is
never computed). -/
theorem kum_transferMob {Cc L' : Type u} [Field Cc] [Field L'] [Algebra Cc L'] [Differential Cc]
    [Differential L'] [DifferentialAlgebra Cc L'] [CharZero Cc] [CharZero L']
    (p : CPoly ℚ) (e : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hd : kumData 2 p e = some (A, D)) (t : MobD)
    (h : supPtsMobC p A D t = true)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L') (hn : T.n = 0)
    (hgen : ∀ z : L', z ∈ T.F 0) :
    false = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  classical
  obtain ⟨hsqS, hirrg⟩ := supPtsMobC_facts h
  set S := nbPartK p D with hS_def
  have hSsq : Squarefree (toPoly S) := squarefreeCheck_sound hsqS
  set SQ : QB[X] := (toPoly S).map (algebraMap ℚ QB) with hSQ
  have hnd : SQ.roots.Nodup :=
    nodup_roots (PerfectField.separable_iff_squarefree.mpr hSsq).map
  set R : Finset QB := SQ.roots.toFinset with hR
  have ht : ∀ r : QB, ∃ t : QB, t * t = aeval r (toPoly p) := fun r ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (aeval r (toPoly p))
    exact ⟨z, hz.symm⟩
  choose tq htq using ht
  -- a root of `g` and a square root of `lc f` in `ℚ̄`
  set gQ : ℚ[X] := toPoly (t.gZ.map fun z : ℤ ↦ (z : ℚ)) with hgQ
  have hgirr : Irreducible gQ := Kron.irredQ_sound _ hirrg
  obtain ⟨θ', hθ'⟩ := IsAlgClosed.exists_aeval_eq_zero QB gQ
    (by rw [degree_eq_natDegree hgirr.ne_zero]; exact_mod_cast hgirr.natDegree_pos.ne')
  obtain ⟨βi', hβi'⟩ := IsAlgClosed.exists_eq_mul_self (((p.getD 6 0 : ℚ)) : QB)
  obtain ⟨M, hM, θ, hθ, hrep⟩ := NFC.exists_nf (R ∪ R.image tq ∪ {θ', βi'})
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set ρ : NF M →+* QB := rho M hθ with hρ
  have hρi : Function.Injective ρ := rho_injective M hθ
  set m := R.card with hm
  set rr : Fin m → QB := fun i ↦ (R.equivFin.symm i : QB) with hrr
  have hrrR : ∀ i, rr i ∈ R := fun i ↦ (R.equivFin.symm i).2
  have hrr_inj : Function.Injective rr := fun i j hij ↦
    R.equivFin.symm.injective (Subtype.ext hij)
  have hmemA : ∀ i, rr i ∈ R ∪ R.image tq ∪ {θ', βi'} := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (hrrR i))
  have hmemB : ∀ i, tq (rr i) ∈ R ∪ R.image tq ∪ {θ', βi'} := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrrR i)))
  have hmemT : θ' ∈ R ∪ R.image tq ∪ {θ', βi'} := Finset.mem_union_right _ (by simp)
  have hmemβ : βi' ∈ R ∪ R.image tq ∪ {θ', βi'} := Finset.mem_union_right _ (by simp)
  obtain ⟨θN, hθN⟩ := hrep _ hmemT
  obtain ⟨βN, hβN⟩ := hrep _ hmemβ
  set a : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemA i)) with ha_def
  have ha : ∀ i, ρ (a i) = rr i := fun i ↦ Classical.choose_spec (hrep _ (hmemA i))
  set b : Fin m → NF M := fun i ↦ Classical.choose (hrep _ (hmemB i)) with hb_def
  have hb : ∀ i, ρ (b i) = tq (rr i) := fun i ↦ Classical.choose_spec (hrep _ (hmemB i))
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
  have hθg : aeval θN gQ = 0 := by
    apply hρi
    rw [map_aeval_rat, hθN, hθ', map_zero]
  have hβsq : βN * βN = ((p.getD 6 0 : ℚ) : NF M) := by
    apply hρi
    rw [map_mul, hβN, map_ratCast, hβi']
  refine kum_transfer 2 p e A D hd M (Kron.irredQ_sound M hM) false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦ ?_) T hn hgen
  let ι : NF M →+* Kc := ι0
  exact iff_of_false (by simp) (supPtsMobC_soundF hC x y hx ι p hy hg A D t
    a hainj κ hSa b hbsq θN hθg βN hβsq h)

/-- **On the curve `y² = p`, `deg p = 6`, no rational root**: `supPtsMob`; answers only
*not elementary*. -/
def kumSupPtsMob (p : CPoly ℚ) (e : EE) (PB np : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    if supPtsMob p AD.1 AD.2 PB np then some false else none

theorem kumSupPtsMob_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (PB np : ℕ) (ans : Bool)
    (h : kumSupPtsMob p e PB np = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split_ifs at hf with hs
  cases hf
  obtain ⟨t, hpc⟩ := supPtsMob_spec hs
  exact kum_transferMob p e A D hd t hpc T hn hgen

/-- **The raw run** on a square root of a sextic with constant coefficients. -/
def certRNPMob (PB np : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length = 7) then
    kumSupPtsMob p t PB np
  else none

theorem rawSoundN_certPMob (PB np : ℕ) :
    RawSoundN.{u} (certRNPMob PB np) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNPMob at h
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
    (fun T hn' hg' ↦ kumSupPtsMob_spec p t PB np d h T hn' hg') hC hconst x y hx hy
    hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front Differential Sup

/-- **One square root of a sextic with constant coefficients and no rational root**: the primes
below 2000, the first 10 candidates of the oracle on the model. -/
def uDecideSHMob (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPMob 2000 10) e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHMob` is correct.** -/
theorem uDecideSHMob_spec (e : UE) (ans : Bool) (h : uDecideSHMob e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHMob at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPMob 2000 10) _ e ans h hC hconst x ρ hx hR hG
  · cases h


/-- **`g(exp x)` on a constant sextic curve without a rational root** (`g(v)/v`, `uDecideE0G`):
answers only *not elementary*. -/
def uDecideCMob (e : UE) : Option Bool := uDecideE0G uDecideSHMob e

/-- **`uDecideCMob` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCMob_spec (e : UE) (ans : Bool) (h : uDecideCMob e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideSHMob
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideSHMob_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
