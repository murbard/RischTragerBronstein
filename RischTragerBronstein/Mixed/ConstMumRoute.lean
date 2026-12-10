import RischTragerBronstein.Mixed.ConstMum
import RischTragerBronstein.Mixed.MumProp
import RischTragerBronstein.Mixed.MumChainProp
import RischTragerBronstein.Mixed.QuartTraceRoute
import RischTragerBronstein.Mixed.RelMum

/-!
# Residues in `γ ℚ(α)`, a divisor given by Mumford pairs over `ℚ` (a109): the route

* `supPtsMu` (untrusted proposals, then `supPtsMuC`): the factors `Uₖ` of `S` (`ZFB.factorZB`);
  candidates for `q₀`: the norms `N(f(α))` over the factors of odd degree (`resC`; when the
  residues are on one line `ℚ γ`, `γ² = q₀`, then `f(α)/q₀` is a square in `ℚ(α)` and, the degree
  being odd, `q₀ ≡ N(f(α))` modulo squares); for each factor `wₖ` with `f ≡ q₀ wₖ²` modulo `Uₖ`
  (`RelPM.sqrtMod`), the residue polynomial `gₖ` with `S′ gₖ ≡ L wₖ` modulo `Uₖ` (`PP.invL`), the
  value `ρₖ = Tr(gₖ(α))/deg Uₖ` of the trace functional (`trC`); `N₀ = lcm(den ρₖ)/gcd(num ρₖ)`,
  `eₖ = |N₀ ρₖ|`, the sign put in `wₖ` and `gₖ`; the two primes and the Cantor chains
  (`MCP.propose`, a111; a109's `MP.propose` before) on the twist `y² = f/q₀`;
* `supPtsMuC_facts`, `supPtsMu_spec`;
* **`kum_transferMu`** (a104's transfer, no field but that of the poles and ordinates),
  `kumSupPtsMu`, **`kumSupPtsMu_spec`**, `certRNPMu`, **`rawSoundN_certPMu`**, `Uni.uDecideSHMu`,
  **`uDecideSHMu_spec`**, `Uni.uDecideQ4Mu` (a quartic on a83's cubic model, `biratRun`: the
  residues are those of the quartic, on one line again), **`uDecideQ4Mu_spec`**, `Uni.uDecideCMu`
  (`g(exp x)` as `g(v)/v`, odd degree or the quartic's model), **`uDecideCMu_spec`**. Every
  answer is *not elementary*.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

namespace MPR

/-- The ordinate `w`, the residue polynomial `g` (`S′ g ≡ L w` modulo `Uₖ`) and the value
`Tr(g(α))/deg Uₖ` of one factor (untrusted). -/
def compFor (f L S : CPoly ℚ) (q0 : ℚ) (Sk : CPoly ℚ) : Option (CPoly ℚ × CPoly ℚ × ℚ) := do
  let s ← Uni.RelPM.sqrtMod Sk (CPoly.smul q0⁻¹ f)
  let g := trim (PP.invL (CPoly.deriv S) Sk (CPoly.mul L s))
  pure (s, g, trC Sk g / ((Sk.length - 1 : ℕ) : ℚ))

/-- `N₀` and the multiplicities `|N₀ ρₖ|`, the signs put in the ordinates and in the `gₖ`. -/
def scaleComps (ws : List (CPoly ℚ × CPoly ℚ × ℚ)) : ℚ × List (CPoly ℚ × CPoly ℚ × ℕ) :=
  let den : ℕ := ws.foldl (fun l x ↦ Nat.lcm l x.2.2.den) 1
  let num : ℕ := ws.foldl (fun g x ↦ Nat.gcd g x.2.2.num.natAbs) 0
  let N0 : ℚ := (den : ℚ) / (if num = 0 then 1 else (num : ℚ))
  (N0, ws.map fun x ↦
    let e := N0 * x.2.2
    if e < 0 then (CPoly.smul (-1) x.1, CPoly.smul (-1) x.2.1, e.num.natAbs)
    else (x.1, x.2.1, e.num.natAbs))

/-- The squarefree integer in the square class of `q` (the square factors below 1000 removed). -/
def sqClass (q : ℚ) : ℚ :=
  let n : ℤ := q.num * q.den
  let m := (List.range 1000).drop 2 |>.foldl (fun (m : ℕ) (k : ℕ) ↦
    (List.range 40).foldl (fun (m : ℕ) _ ↦ if m % (k * k) == 0 then m / (k * k) else m) m)
    n.natAbs
  ((if n < 0 then -(m : ℤ) else (m : ℤ)) : ℚ)

/-- The candidates for `q₀`: the norms of `f` over the factors of odd degree; then `1` and the
discriminants of the factors of even degree (the square classes of `ℚ` that become squares in a
field of even degree are among those of its quadratic subfields), each reduced to its squarefree
representative (`sqClass`). -/
def q0Cands (f : CPoly ℚ) (facsQ : List (CPoly ℚ)) : List ℚ :=
  let d := (trim f).length - 1
  let odd := (facsQ.filter fun Sk ↦ (Sk.length - 1) % 2 == 1).map fun Sk ↦
    CPoly.resC Sk f / (Sk.getLastD 1) ^ d
  let even := (facsQ.filter fun Sk ↦ (Sk.length - 1) % 2 == 0).flatMap fun Sk ↦
    let r := CPoly.resC Sk (CPoly.deriv Sk)
    [r, -r]
  ((odd ++ [1] ++ even).filter (· != 0)).map sqClass |>.eraseDups

/-- **The proposal** (untrusted): the data `MuD` for one `q₀`. -/
def proposeQ (f L S : CPoly ℚ) (facs : List (List ℤ)) (q0 : ℚ) (ps : List ℕ)
    (np maxOrd tMax : ℕ) : Option MuD := do
  let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ Fz.map fun a : ℤ ↦ (a : ℚ)
  let ws ← facsQ.mapM (compFor f L S q0)
  let (N0, we) := scaleComps ws
  if we.all (·.2.2 == 0) then none else
  -- (a122) multiplicities above 16 make the base pair of degree in the hundreds and the chains
  -- run without end (`√(e⁴ˣ − 3e³ˣ + 3e²ˣ + eˣ − 2)(e²ˣ + 2eˣ)/(e²ˣ − eˣ − 2)`: 16, 64, 64, 21,
  -- 16 on the cubic model); every answer seen had multiplicities at most 4
  if we.any (16 < ·.2.2) then none else
  let cs : List MO.MComp := (List.zip facs we).map fun x ↦ (x.1, x.2.1, x.2.2.2)
  let gs : List (CPoly ℚ) := we.map (·.2.1)
  let prod := trim (TC.prodL facsQ)
  let κF : ℚ := prod.getLastD 0 / (trim S).getLastD 1
  let mc ← MCP.propose (CPoly.smul q0⁻¹ f) cs ps np
  pure ⟨L, q0, N0, cs, gs, κF, mc⟩

end MPR

/-- **The route** (proposals, then `supPtsMuC`). -/
def supPtsMu (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (PB np maxOrd tMax : ℕ) : Bool :=
  let S := trim (nbPartK f D)
  if S.length ≤ 1 then false else
  match hermQ f (A.getD 1 []) D with
  | none => false
  | some (_, T) =>
    let L := PP.invL f S T
    match ZFB.factorZB (toZP S) with
    | none => false
    | some facs =>
      let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ Fz.map fun a : ℤ ↦ (a : ℚ)
      let ps := (List.range PB).filter Nat.Prime
      (MPR.q0Cands f facsQ).any fun q0 ↦
        match MPR.proposeQ f L S facs q0 ps np maxOrd tMax with
        | some t => supPtsMuC f A D t
        | none => false

lemma supPtsMuC_facts {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {t : MuD}
    (h : supPtsMuC f A D t = true) : squarefreeCheck (nbPartK f D) = true := by
  unfold supPtsMuC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true] at hchk
  exact hchk.1.1.1.1.1.1.1.1.1.2

lemma supPtsMu_spec {f : CPoly ℚ} {A : List (CPoly ℚ)} {D : CPoly ℚ} {PB np maxOrd tMax : ℕ}
    (h : supPtsMu f A D PB np maxOrd tMax = true) : ∃ t : MuD, supPtsMuC f A D t = true := by
  unfold supPtsMu at h
  simp only at h
  split_ifs at h with h0
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨q0, -, hq⟩ := List.any_eq_true.mp h
  split at hq
  · exact ⟨_, hq⟩
  · cases hq

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti Differential

universe u

set_option maxHeartbeats 4000000 in
/-- **The transfer**: a `true` of `supPtsMuC` on the data of `⟦e⟧` means *not elementary* in
every realization (the number field with the poles and their ordinates exists in `ℚ̄`; it is
never computed). -/
theorem kum_transferMu {Cc L' : Type u} [Field Cc] [Field L'] [Algebra Cc L'] [Differential Cc]
    [Differential L'] [DifferentialAlgebra Cc L'] [CharZero Cc] [CharZero L']
    (p : CPoly ℚ) (e : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hd : kumData 2 p e = some (A, D)) (t : MuD)
    (h : supPtsMuC p A D t = true)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L') (hn : T.n = 0)
    (hgen : ∀ z : L', z ∈ T.F 0) :
    false = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  classical
  have hsqS := supPtsMuC_facts h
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
  obtain ⟨M, hM, θ, hθ, hrep⟩ := NFC.exists_nf (R ∪ R.image tq)
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set ρ : NF M →+* QB := rho M hθ with hρ
  have hρi : Function.Injective ρ := rho_injective M hθ
  set m := R.card with hm
  set rr : Fin m → QB := fun i ↦ (R.equivFin.symm i : QB) with hrr
  have hrrR : ∀ i, rr i ∈ R := fun i ↦ (R.equivFin.symm i).2
  have hrr_inj : Function.Injective rr := fun i j hij ↦
    R.equivFin.symm.injective (Subtype.ext hij)
  have hmemA : ∀ i, rr i ∈ R ∪ R.image tq := fun i ↦ Finset.mem_union_left _ (hrrR i)
  have hmemB : ∀ i, tq (rr i) ∈ R ∪ R.image tq := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrrR i))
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
  refine kum_transfer 2 p e A D hd M (Kron.irredQ_sound M hM) false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦ ?_) T hn hgen
  let ι : NF M →+* Kc := ι0
  exact iff_of_false (by simp) (supPtsMuC_soundF hC x y hx ι p hy hg A D t
    a hainj κ hSa b hbsq h)

/-- **On the curve `y² = p`, residues on one line, Mumford pairs over `ℚ`**: `supPtsMu`;
answers only *not elementary*. -/
def kumSupPtsMu (p : CPoly ℚ) (e : EE) (PB np maxOrd tMax : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    if supPtsMu p AD.1 AD.2 PB np maxOrd tMax then some false else none

theorem kumSupPtsMu_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (PB np maxOrd tMax : ℕ) (ans : Bool)
    (h : kumSupPtsMu p e PB np maxOrd tMax = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split_ifs at hf with hs
  cases hf
  obtain ⟨t, hpc⟩ := supPtsMu_spec hs
  exact kum_transferMu p e A D hd t hpc T hn hgen

/-- **The raw run** on a square root of odd degree with constant coefficients, residues on one
line. -/
def certRNPMu (PB np maxOrd tMax : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsMu p t PB np maxOrd tMax
  else none

theorem rawSoundN_certPMu (PB np maxOrd tMax : ℕ) :
    RawSoundN.{u} (certRNPMu PB np maxOrd tMax) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNPMu at h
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
    (fun T hn' hg' ↦ kumSupPtsMu_spec p t PB np maxOrd tMax d h T hn' hg') hC hconst x y hx hy
    hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front Differential Sup

/-- **One square root of odd degree with constant coefficients, residues on one line**: the
primes below 1000, the first 8 candidates, exact orders and Cantor chains (a111; a109 used the
primes below 400; the last two parameters were a109's bounds on the orders and on the negative
test, now unused). -/
def uDecideSHMu (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNPMu 1000 8 400 60) e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHMu` is correct.** -/
theorem uDecideSHMu_spec (e : UE) (ans : Bool) (h : uDecideSHMu e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHMu at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certPMu 1000 8 400 60) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **A quartic with constant coefficients, residues on one line**: a83's cubic model (the Möbius
centre off the poles, `QPP.quartPropP`), then `uDecideSHMu` on the model (`biratRun`). -/
def uDecideQ4Mu (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q0 ↦
      let q := CPoly.trim q0
      (toEE (.root 2 a) e).bind fun tq ↦ (kumData 2 q tq).bind fun AD ↦
        let Sq := CPoly.trim (nbPartK q AD.2)
        (QPP.quartPropP q Sq (.root 2 a)).bind fun md ↦
          biratRun uDecideSHMu (.root 2 a) md.1 md.2.1 md.2.2.1 md.2.2.2.1 md.2.2.2.2 e
  | _ => none

/-- **`uDecideQ4Mu` is correct.** -/
theorem uDecideQ4Mu_spec (e : UE) (ans : Bool) (h : uDecideQ4Mu e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4Mu at h
  split at h
  · obtain ⟨q0, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tq, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨AD, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨md, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec uDecideSHMu
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHMu_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- The decider on `g(v)/v`: odd degree, else a quartic through its model. -/
def uDecideSQMu (e : UE) : Option Bool := (uDecideSHMu e).orElse fun _ ↦ uDecideQ4Mu e

theorem uDecideSQMu_spec (e : UE) (ans : Bool) (h : uDecideSQMu e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSQMu at h
  rcases orElse_some_T h with h | h
  · exact uDecideSHMu_spec e ans h hC hconst x ρ hx hR hG
  · exact uDecideQ4Mu_spec e ans h hC hconst x ρ hx hR hG

/-- **`g(exp x)` on a constant curve, residues on one line** (`g(v)/v`, `uDecideE0G`; odd degree,
or a quartic through its cubic model): answers only *not elementary*. -/
def uDecideCMu (e : UE) : Option Bool := uDecideE0G uDecideSQMu e

/-- **`uDecideCMu` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCMu_spec (e : UE) (ans : Bool) (h : uDecideCMu e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideSQMu
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideSQMu_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
