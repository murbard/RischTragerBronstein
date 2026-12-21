import RischTragerBronstein.Mixed.SupLogProdComplete
import RischTragerBronstein.Mixed.SupPrinCongr

/-!
# The logarithmic part as a sum of logarithms of small functions (a186)

`superLogDecideK` (`Mixed/SupWitFast.lean`) asks, for each residue component `Γⱼ`, the torsion
oracle for the order `Nⱼ`, computes a function `Wⱼ` of divisor `Nⱼ Γⱼ − (deg)∞` and tests
exactness after subtracting `∑ cⱼ log(Wⱼ/∏(x − aᵢ)^{…})`. The functions `Wⱼ` have the degree of
`Nⱼ Γⱼ`, which is large as soon as the residues have large coordinates.

Here the decider is given (untrusted) principal divisors `λₖ` of small degree on the same points,
each with a relation that is checked (`relWit`: the function `Wₖ`), and for each component a
decomposition `Γⱼ = Rⱼ + ∑ₖ eⱼₖ λₖ` that is checked (`cmpChk`). Then

* the torsion oracle is asked about `Rⱼ` (the classes of `Γⱼ` and `Rⱼ` differ by principal
  divisors: `PrincipalMulN.congrSum`), so "not torsion" is still a proof that the integral is not
  elementary (Abel's direction, `abel_component`);
* the logarithmic part is `∑ⱼ cⱼ log(Vⱼ/∏(x − aᵢ)^{Nⱼ negⱼᵢ}) + ∑ₖ dₖ log Wₖ` with `Vⱼ` of divisor
  `Nⱼ Rⱼ`, `dₖ = ∑ⱼ cⱼ Nⱼ eⱼₖ`: it has the residues of the integrand, so the exactness test
  `logMTD` (division form: `Dₜ = P f Wₜ′/Wₜ` proposed by `dlogB` and checked by `divOK`, no
  product of the functions) is complete (`exact_completeG`) and sound (`superLog_soundD`).

* `superLogDecideC`: the decider on checked data; **`superLogDecideC_spec`**.
* `superLogDecideP`: the decider on a proposal; **`superLogDecideP_spec`**: the statement of
  `superLogDecideK_spec`, for every proposal.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac Differential IntermediateField

universe u

namespace Sup

section RelWit

variable {F : Type*} [Field F] [DecidableEq F]

/-- **A checked relation**: the divisor `λ` (a list of multiplicities on the points) with the
function `lsumB cs (basisN n d (deg λ))`, when `cs` is a relation of the columns. -/
def relWit (f : CPoly F) (n d : ℕ) {r : ℕ} (α β : Fin r → F) (lc : List ℕ × List F) :
    Option (List ℕ × BPoly F) :=
  let lam : Fin r → ℕ := fun q ↦ lc.1.getD q.1 0
  let M := 1 * ∑ q, lam q
  let cols := colsNH f n d (gammaL α β lam 1) M
  if relOK cols lc.2 then some (lc.1, lsumB lc.2 (basisN n d M)) else none

/-- What a checked relation proves: the shape of `PrincipalMulN … λ 1`. -/
def RelSpec (f : CPoly F) (n d : ℕ) {r : ℕ} (α β : Fin r → F) (lw : List ℕ × BPoly F) : Prop :=
  toB lw.2 ≠ 0 ∧
    (∀ i a, ((toB lw.2).coeff i).coeff a ≠ 0 →
      i < n ∧ n * a + d * i ≤ 1 * ∑ q : Fin r, lw.1.getD q.1 0) ∧
    ∀ q : Fin r, VanishAtN (toPoly f) n (toB lw.2) (α q) (β q) (1 * lw.1.getD q.1 0)

theorem relWit_spec (f : CPoly F) (n : ℕ) (hn : 0 < n) (d : ℕ) {r : ℕ} (α β : Fin r → F)
    (hΓ : ∀ q, (n : F) * β q ^ (n - 1) ≠ 0 ∧ β q ^ n = (toPoly f).eval (α q))
    {lc : List ℕ × List F} {lw : List ℕ × BPoly F} (h : relWit f n d α β lc = some lw) :
    RelSpec f n d α β lw := by
  unfold relWit at h
  dsimp only at h
  split_ifs at h with hrel
  simp only [Option.some.injEq] at h
  subst h
  have hΓ' : ∀ q ∈ gammaL α β (fun q ↦ lc.1.getD q.1 0) 1, (n : F) * q.2.1 ^ (n - 1) ≠ 0 ∧
      q.2.1 ^ n = (toPoly f).eval q.1 := by
    intro q hq
    obtain ⟨i, rfl⟩ := (mem_gammaL α β _ 1 q).mp hq
    exact hΓ i
  obtain ⟨hlen, h0, hs', hv⟩ := relOK_sound_W f n hn d _ _ hΓ' hrel
  refine ⟨?_, ?_, ?_⟩
  · show toB (lsumB _ _) ≠ 0
    rw [toB_lsumB _ _ hlen]; exact h0
  · show ∀ i a, ((toB (lsumB _ _)).coeff i).coeff a ≠ 0 → _
    rw [toB_lsumB _ _ hlen]; exact hs'
  · intro q
    show VanishAtN _ _ (toB (lsumB _ _)) _ _ _
    rw [toB_lsumB _ _ hlen]
    exact hv _ ((mem_gammaL α β _ 1 _).mpr ⟨q, rfl⟩)

/-- The multiplicities of the `k`-th relation. -/
def rlam (R : List (List ℕ × BPoly F)) (k : Fin R.length) (q : ℕ) : ℕ := (R.get k).1.getD q 0

/-- The reduced divisor and the coefficients of component `j`. -/
def cdR (cd : List (List ℕ × List ℤ)) (j q : ℕ) : ℕ := (cd.getD j ([], [])).1.getD q 0
def cdE (cd : List (List ℕ × List ℤ)) (j k : ℕ) : ℤ := (cd.getD j ([], [])).2.getD k 0

/-- **A checked decomposition** `Γ = R + ∑ₖ eₖ λₖ` on the first `len` points; when the check
fails, `(Γ, 0)`. -/
def cmpChk (R : List (List ℕ × BPoly F)) (len : ℕ) (mq : List ℕ) (pc : List ℕ × List ℤ) :
    List ℕ × List ℤ :=
  if (List.range len).all fun q ↦ decide (((mq.getD q 0 : ℕ) : ℤ) =
      ((pc.1.getD q 0 : ℕ) : ℤ) + ∑ k : Fin R.length, pc.2.getD k.1 0 * ((rlam R k q : ℕ) : ℤ))
  then pc else (mq, [])

lemma cmpChk_spec (R : List (List ℕ × BPoly F)) (len : ℕ) (mq : List ℕ) (pc : List ℕ × List ℤ)
    (q : ℕ) (hq : q < len) :
    ((mq.getD q 0 : ℕ) : ℤ) = (((cmpChk R len mq pc).1.getD q 0 : ℕ) : ℤ) +
      ∑ k : Fin R.length, (cmpChk R len mq pc).2.getD k.1 0 * ((rlam R k q : ℕ) : ℤ) := by
  unfold cmpChk
  split_ifs with h
  · have := List.all_eq_true.mp h q (List.mem_range.mpr hq)
    simpa using this
  · simp

/-- The oracle on a reduced divisor: the divisor `0` has order `1`. -/
def torsZ (tors : List (F × F × ℕ) → Option (Option ℕ)) {r : ℕ} (α β : Fin r → F)
    (mR : Fin r → ℕ) : Option (Option ℕ) :=
  if (List.finRange r).all (fun q ↦ mR q == 0) then some (some 1) else tors (gammaL α β mR 1)

/-- The function of `N R`. -/
def witJ (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n d : ℕ) {r : ℕ}
    (α β : Fin r → F) (mR : Fin r → ℕ) (t : Option (Option ℕ)) : Option (ℕ × BPoly F) :=
  match t with
  | some (some N) => (witWK ker f n d α β mR N).map fun W ↦ (N, W)
  | _ => none

lemma witJ_spec (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n d : ℕ) {r : ℕ}
    (α β : Fin r → F) (mR : Fin r → ℕ) (t : Option (Option ℕ)) {NW : ℕ × BPoly F}
    (h : witJ ker f n d α β mR t = some NW) :
    t = some (some NW.1) ∧ witWK ker f n d α β mR NW.1 = some NW.2 := by
  unfold witJ at h
  split at h
  · rename_i N
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, hW⟩
  · cases h

/-- The constants of the logarithms: `cⱼ` for the components, `dₖ = ∑ⱼ cⱼ Nⱼ eⱼₖ` for the
relations. -/
def pfC {D K : ℕ} (cA : Fin D → F) (N : Fin D → ℕ) (ez : Fin D → Fin K → ℤ) : Fin (D + K) → F :=
  Fin.addCases cA fun k ↦ ∑ j : Fin D, cA j * ((N j : F) * ((ez j k : ℤ) : F))

end RelWit

section DecideP

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

open EllQuad.QCoords

private lemma getD_map_finRangeP {α : Type*} {d : ℕ} (g : Fin d → α) (z : α) (j : Fin d) :
    ((List.finRange d).map g).getD j z = g j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **The decider on checked relations `R` and decompositions `cd`.** -/
def superLogDecideC (ker : List (CPoly F) → Option (List F)) {m : ℕ} (f : CPoly F) (n : ℕ)
    (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) (R : List (List ℕ × BPoly F)) (cd : List (List ℕ × List ℤ)) :
    Option Bool :=
  if hn : 0 < n then
    let Ls : List ℕ := (List.finRange (dim F)).map fun j : Fin (dim F) ↦ denJ n ζ a b G j
    let ts : List (Option (Option ℕ)) := (List.finRange (dim F)).map fun j : Fin (dim F) ↦
      torsZ tors (ptA n a) (ptB n ζ b) (fun q ↦ cdR cd j q)
    let tj : Fin (dim F) → Option (Option ℕ) := fun j ↦ ts.getD j none
    -- (a192) one component that is not torsion decides, whatever the oracle says of the others
    if (List.finRange (dim F)).any fun j ↦ tj j == some none then some false
    else if (List.finRange (dim F)).any fun j ↦ (tj j).isNone then none
    else
      let ls : List (Option (ℕ × BPoly F)) :=
        (List.finRange (dim F)).map fun j : Fin (dim F) ↦
        witJ ker f n (f.length - 1) (ptA n a) (ptB n ζ b) (fun q ↦ cdR cd j q) (tj j)
      if (List.finRange (dim F)).all fun j ↦ (ls.getD j none).isSome then
        let NW : Fin (dim F) → ℕ × BPoly F := fun j ↦ (ls.getD j none).getD (1, [[1]])
        let cF := pfC (fun j ↦ bvec j / (((NW j).1 : F) * ((Ls.getD j 1 : ℕ) : F)))
          (fun j ↦ (NW j).1) (fun j (k : Fin R.length) ↦ cdE cd j k)
        let WF : Fin (dim F + R.length) → BPoly F :=
          Fin.addCases (fun j ↦ (NW j).2) fun k : Fin R.length ↦ (R.get k).2
        let P : CPoly F := prodC ((List.finRange m).map fun i ↦ linC (a i))
        let Ds : List (BPoly F) := (List.finRange (dim F + R.length)).map
          fun t : Fin (dim F + R.length) ↦ dlogB f n hn ζ P (WF t)
        if (List.finRange (dim F + R.length)).all fun t ↦ divOK f n hn P (WF t) (Ds.getD t [])
        then
          let MT := logMTD f n a G B B₁ cF (fun t ↦ Ds.getD t [])
            (Fin.addCases (fun j i ↦ (NW j).1 * negJL n ζ a b G j (Ls.getD j 1) i) fun _ _ ↦ 0)
          some (exactTestK ker f n hn MT.1 MT.2
            (basisN n (f.length - 1) (boundH f n B B₁ G + n)))
        else none
      else none
  else none

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4000000 in
/-- **Correctness of `superLogDecideC`**: the statement of `superLogDecideK_spec`, for all
relations that are checked and all decompositions that hold. -/
theorem superLogDecideC_spec (ker : List (CPoly F) → Option (List F))
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hdeg : (toPoly f).natDegree = f.length - 1) (hpd : 0 < f.length - 1)
    (hcop : Nat.Coprime n (f.length - 1)) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (htors : TorsSpecN f n tors)
    (B B₁ : BPoly F) (hBn : B.length ≤ n) (hB₁n : B₁.length ≤ n) (hB₁0 : (toB B₁).coeff 0 = 0)
    {m : ℕ} (a b : Fin m → F) (G : Fin m → BPoly F) (hGn : ∀ i, (G i).length ≤ n)
    (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0) (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i))
    (R : List (List ℕ × BPoly F)) (cd : List (List ℕ × List ℤ))
    (hR : ∀ lw ∈ R, RelSpec f n (f.length - 1) (ptA n a) (ptB n ζ b) lw)
    (hcd : ∀ (j : Fin (dim F)) (q : Fin (m * n)), ((mqJ n ζ a b G j q : ℕ) : ℤ) =
      ((cdR cd j q : ℕ) : ℤ) + ∑ k : Fin R.length, cdE cd j k * ((rlam R k q : ℕ) : ℤ))
    (ans : Bool) (h : superLogDecideC ker f n ζ tors B B₁ a b G R cd = some ans) :
    ans = true ↔ HasElementaryIntegral (integrandE ι x y f B B₁ a G) := by
  have hpd' : 0 < (toPoly f).natDegree := hdeg ▸ hpd
  have hsqK : Squarefree ((toPoly f).map ι) :=
    ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  have hpK : 0 < ((toPoly f).map ι).natDegree := by
    rw [natDegree_map_eq_of_injective ι.injective]; exact hpd'
  have hvalidF : ∀ q, ptB n ζ b q ≠ 0 ∧ ptB n ζ b q ^ n = (toPoly f).eval (ptA n a q) :=
    fun q ↦ ⟨pt_ne_zero hn hζ b hb q, pt_valid _ hζ a b hbf q⟩
  have hinjF := pt_injective hζ a b ha hb
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hΓ : ∀ q, (n : F) * ptB n ζ b q ^ (n - 1) ≠ 0 ∧
      ptB n ζ b q ^ n = (toPoly f).eval (ptA n a q) :=
    fun q ↦ ⟨mul_ne_zero hnF (pow_ne_zero _ (hvalidF q).1), (hvalidF q).2⟩
  set mR : Fin (dim F) → Fin (m * n) → ℕ := fun j q ↦ cdR cd j q with hmR
  set lamR : Fin R.length → Fin (m * n) → ℕ := fun k q ↦ rlam R k q with hlamR
  have hlam : ∀ k, PrincipalMulN (toPoly f) n (f.length - 1) (ptA n a) (ptB n ζ b) (lamR k) 1 :=
    fun k ↦ ⟨toB (R.get k).2, hR _ (List.get_mem R k)⟩
  unfold superLogDecideC at h
  rw [dif_pos hn] at h
  simp only [getD_map_finRangeP, exactTestK_eq] at h
  split_ifs at h with hB hA hAll hDiv
  · simp only [Option.some.injEq] at h; subst h
    simp only [Bool.false_eq_true, false_iff]
    intro hel
    obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hB
    have hj' : torsZ tors (ptA n a) (ptB n ζ b) (mR j) = some none := by simpa using hj
    have hj'' : tors (gammaL (ptA n a) (ptB n ζ b) (mR j) 1) = some none := by
      unfold torsZ at hj'
      split_ifs at hj' with h0
      · cases hj'
      · exact hj'
    refine super_lift hC x y hx n hn ((toPoly f).map ι) hsqK hpK hy hgen _ hel ?_
    intro Cc L _ _ _ _ _ _ _ _ φ jE SL hCc hxL hconst hSx hSy hSn hSp hjd hjc hEs v hv ιI sI d w
      hd hw heqL
    set ψ : F →+* Cc := φ.comp ι
    have hSp' : SL.p = (toPoly f).map ψ := by rw [hSp, Polynomial.map_map]
    classical
    set c : ιI → Cc := fun i ↦ if hi : (d i)′ = 0 then Classical.choose (hconst _ hi) else 0
      with hc_def
    have hc : ∀ i ∈ sI, algebraMap Cc L (c i) = d i := by
      intro i hi
      simp only [hc_def, dif_pos (hd i hi)]
      exact Classical.choose_spec (hconst _ (hd i hi))
    set u' : ιI → L := fun i ↦ if i ∈ sI then w i else 1 with hu'_def
    have hu : ∀ i, u' i ∈ Cc⟮SL.x⟯⟮SL.y⟯ := by
      intro i; simp only [hu'_def]; split_ifs with hi
      · exact (hw i hi).2
      · exact one_mem _
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i; simp only [hu'_def]; split_ifs with hi
      · exact (hw i hi).1
      · exact one_ne_zero
    have heqA : ((SL.hInt (mapB ψ B) (mapB ψ B₁) (fun i ↦ ψ (a i)) fun i ↦ mapB ψ (G i) :
        Cc⟮SL.x⟯⟮SL.y⟯) : L) = v′ + ∑ i ∈ sI, algebraMap Cc L (c i) * ((u' i)′ / u' i) := by
      rw [hInt_coe SL ψ f hSn hSp' a B B₁ G hBn hB₁n hGn, hSx, hSy, ← integrandE_hom ι φ jE hjc,
        heqL]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [hu'_def, if_pos hi, hc i hi]
      rfl
    obtain ⟨N, hN1, hP⟩ := abel_component SL hCc hxL ψ f hSn hSp' hdeg hcop hζ a b ha hb hbf B
      B₁ G hGn sI c u' hu hu0 v hv heqA j
    have hP' := PrincipalMulN.congrSum (toPoly f) hn hsq hpd' (by rw [hdeg]; exact hcop) hnF
      (ptA n a) (ptB n ζ b) hinjF (fun q ↦ (hvalidF q).1) (fun q ↦ (hvalidF q).2) lamR
      (fun k ↦ -cdE cd j k) (mqJ n ζ a b G j) (mR j) (fun k ↦ by rw [hdeg]; exact hlam k)
      (fun q ↦ by
        rw [hcd j q]
        simp only [neg_mul, Finset.sum_neg_distrib, hmR, hlamR]
        ring) (N := N) (by rw [hdeg]; exact hP)
    rw [hdeg] at hP'
    exact (htors _ _ _ _ hvalidF hinjF).2 hj'' N hN1 hP'
  · have hsome : ∀ j, (witJ ker f n (f.length - 1) (ptA n a) (ptB n ζ b) (mR j)
        (torsZ tors (ptA n a) (ptB n ζ b) (mR j))).isSome := fun j ↦ by
      simpa using List.all_eq_true.mp hAll j (List.mem_finRange j)
    set NW : Fin (dim F) → ℕ × BPoly F := fun j ↦ (witJ ker f n (f.length - 1) (ptA n a)
      (ptB n ζ b) (mR j) (torsZ tors (ptA n a) (ptB n ζ b) (mR j))).getD (1, [[1]]) with hNW_def
    have hNWs : ∀ j, witJ ker f n (f.length - 1) (ptA n a) (ptB n ζ b) (mR j)
        (torsZ tors (ptA n a) (ptB n ζ b) (mR j)) = some (NW j) := fun j ↦ by
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hsome j)
      simp only [hNW_def, ht, Option.getD_some]
    have hNW : ∀ j, 1 ≤ (NW j).1 ∧ toB (NW j).2 ≠ 0 ∧
        (∀ i c, ((toB (NW j).2).coeff i).coeff c ≠ 0 →
          i < n ∧ n * c + (f.length - 1) * i ≤ (NW j).1 * ∑ q, mR j q) ∧
        ∀ q, VanishAtN (toPoly f) n (toB (NW j).2) (ptA n a q) (ptB n ζ b q)
          ((NW j).1 * mR j q) := by
      intro j
      obtain ⟨ht, hw⟩ := witJ_spec ker f n _ _ _ _ _ (hNWs j)
      have hN1 : 1 ≤ (NW j).1 := by
        unfold torsZ at ht
        split_ifs at ht with h0
        · simp only [Option.some.injEq] at ht
          omega
        · exact ((htors _ _ _ _ hvalidF hinjF).1 _ ht).1
      obtain ⟨h0, hs, hv⟩ := witWK_spec ker f n hn (f.length - 1) (ptA n a) (ptB n ζ b)
        (mR j) (NW j).1 hΓ hw
      exact ⟨hN1, h0, hs, hv⟩
    -- the family of logarithms
    set cA : Fin (dim F) → F :=
      fun j ↦ bvec j / (((NW j).1 : F) * ((denJ n ζ a b G j : ℕ) : F)) with hcA
    set cF : Fin (dim F + R.length) → F := pfC cA (fun j ↦ (NW j).1)
      (fun j (k : Fin R.length) ↦ cdE cd j k) with hcF
    set WF : Fin (dim F + R.length) → BPoly F :=
      Fin.addCases (fun j ↦ (NW j).2) fun k : Fin R.length ↦ (R.get k).2 with hWF
    set eF : Fin (dim F + R.length) → Fin m → ℕ :=
      Fin.addCases (fun j i ↦ (NW j).1 * negJL n ζ a b G j (denJ n ζ a b G j) i) fun _ _ ↦ 0
      with heF
    set lamF : Fin (dim F + R.length) → Fin (m * n) → ℕ :=
      Fin.addCases (fun j q ↦ (NW j).1 * mR j q) (fun k q ↦ lamR k q) with hlamF
    have hWall : ∀ t, toB (WF t) ≠ 0 ∧
        (∀ i c, ((toB (WF t)).coeff i).coeff c ≠ 0 →
          i < n ∧ n * c + (f.length - 1) * i ≤ ∑ q, lamF t q) ∧
        ∀ q, VanishAtN (toPoly f) n (toB (WF t)) (ptA n a q) (ptB n ζ b q) (lamF t q) := by
      intro t
      refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) t
      · simp only [hWF, hlamF, Fin.addCases_left]
        obtain ⟨-, h0, hs, hv⟩ := hNW j
        exact ⟨h0, fun i c hc ↦ by rw [← Finset.mul_sum]; exact hs i c hc, hv⟩
      · simp only [hWF, hlamF, Fin.addCases_right]
        obtain ⟨h0, hs, hv⟩ := hR _ (List.get_mem R k)
        refine ⟨h0, fun i c hc ↦ ?_, fun q ↦ ?_⟩
        · have := hs i c hc
          rwa [one_mul] at this
        · have := hv q
          rwa [one_mul] at this
    have hdegW : ∀ t, toB (WF t) ≠ 0 ∧ ∀ i, n ≤ i → (toB (WF t)).coeff i = 0 := by
      intro t
      refine ⟨(hWall t).1, fun i hi ↦ ?_⟩
      by_contra h0
      obtain ⟨c, hc⟩ : ∃ c, ((toB (WF t)).coeff i).coeff c ≠ 0 := by
        by_contra h1; push_neg at h1; exact h0 (Polynomial.ext h1)
      have := ((hWall t).2.1 i c hc).1
      omega
    have hresF : ∀ q : Fin (m * n), resK ζ a b G (fibI q) (fibK q) =
        ∑ t, cF t * (((lamF t q : ℤ) - (eF t (fibI q) : ℤ) : ℤ) : F) := by
      intro q
      rw [resK_repr n ζ a b G (fun j ↦ (NW j).1) (fun j ↦ by have := (hNW j).1; omega) (fibI q)
        (fibK q), Fin.sum_univ_add]
      simp only [hcF, pfC, hlamF, heF, Fin.addCases_left, Fin.addCases_right]
      have key : ∀ j, cJ n ζ a b G j (NW j).1 *
          (((NW j).1 : F) * (zJ n ζ a b G j (fibI q) (fibK q) : F)) =
          cA j * ((((((NW j).1 * mR j q : ℕ) : ℤ) -
            (((NW j).1 * negJL n ζ a b G j (denJ n ζ a b G j) (fibI q) : ℕ) : ℤ) : ℤ)) : F) +
          ∑ k : Fin R.length, cA j * (((NW j).1 : F) * ((cdE cd j k : ℤ) : F)) *
            (((lamR k q : ℕ) : ℤ) : F) := by
        intro j
        have hz := mqJ_sub_negJ n ζ a b G j q
        have hc := hcd j q
        have hzz : zJ n ζ a b G j (fibI q) (fibK q) = ((mR j q : ℕ) : ℤ) +
            ∑ k : Fin R.length, cdE cd j k * ((lamR k q : ℕ) : ℤ) -
              (negJL n ζ a b G j (denJ n ζ a b G j) (fibI q) : ℤ) := by
          rw [← hz, hc]; rfl
        rw [hzz, show cJ n ζ a b G j (NW j).1 = cA j from rfl,
          show (∑ k : Fin R.length, cA j * (((NW j).1 : F) * ((cdE cd j k : ℤ) : F)) *
            (((lamR k q : ℕ) : ℤ) : F)) = cA j * ((NW j).1 : F) *
              ∑ k : Fin R.length, ((cdE cd j k : ℤ) : F) * (((lamR k q : ℕ) : ℤ) : F) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    set DF : Fin (dim F + R.length) → BPoly F := fun t ↦ dlogB f n hn ζ
      (prodC ((List.finRange m).map fun i ↦ linC (a i))) (WF t) with hDF
    have hdivF : ∀ t, divOK f n hn (prodC ((List.finRange m).map fun i ↦ linC (a i))) (WF t)
        (DF t) = true := fun t ↦ List.all_eq_true.mp hDiv t (List.mem_finRange t)
    simp only [Option.some.injEq] at h
    subst h
    constructor
    · intro hs
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hs
      exact superLog_soundD hC x y hx ι f hn hsq hpd' hy a G B B₁ cF WF DF eF hdivF hdegW _ hcs
    · intro hel
      by_contra hns
      have hnone : exactTest f n hn (logMTD f n a G B B₁ cF DF eF).1
          (logMTD f n a G B B₁ cF DF eF).2
          (basisN n (f.length - 1) (boundH f n B B₁ G + n)) = none := by
        simpa using hns
      refine super_lift hC x y hx n hn ((toPoly f).map ι) hsqK hpK hy hgen _ hel ?_
      intro Cc L _ _ _ _ _ _ _ _ φ jE SL hCc hxL hconst hSx hSy hSn hSp hjd hjc hEs v hv ιI sI d w
        hd hw heqL
      set ψ : F →+* Cc := φ.comp ι
      have hSp' : SL.p = (toPoly f).map ψ := by rw [hSp, Polynomial.map_map]
      have heqC : ((SL.hInt (mapB ψ B) (mapB ψ B₁) (fun i ↦ ψ (a i)) fun i ↦ mapB ψ (G i) :
          Cc⟮SL.x⟯⟮SL.y⟯) : L) = v′ + ∑ i ∈ sI, d i * logDeriv (w i) := by
        rw [hInt_coe SL ψ f hSn hSp' a B B₁ G hBn hB₁n hGn, hSx, hSy,
          ← integrandE_hom ι φ jE hjc, heqL]
      exact exact_completeG SL hCc hxL hconst ψ f hn hSn hSp' hdeg hcop hζ a b ha hb hbf B B₁ G
        hBn hB₁n hB₁0 hGn cF WF DF eF lamF hWall hdivF hresF v hv sI d w hd hw heqC hnone

/-- **The decider on a proposal** `prop f n points divisors = (relations, decompositions)`:
the relations are checked (`relWit`), the decompositions are checked (`cmpChk`). -/
def superLogDecideP (ker : List (CPoly F) → Option (List F))
    (prop : CPoly F → ℕ → List (F × F) → List (List ℕ) →
      List (List ℕ × List F) × List (List ℕ × List ℤ)) {m : ℕ} (f : CPoly F) (n : ℕ)
    (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) : Option Bool :=
  let mqs : List (List ℕ) := (List.finRange (dim F)).map fun j : Fin (dim F) ↦
    let L := denJ n ζ a b G j
    List.ofFn (mqJL n ζ a b G j L)
  let pr := prop f n (List.ofFn fun q ↦ (ptA n a q, ptB n ζ b q)) mqs
  let R := pr.1.filterMap (relWit f n (f.length - 1) (ptA n a) (ptB n ζ b))
  let cd := (List.finRange (dim F)).map fun j : Fin (dim F) ↦
    cmpChk R (m * n) (mqs.getD j.1 []) (pr.2.getD j.1 ([], []))
  superLogDecideC ker f n ζ tors B B₁ a b G R cd

/-- **Correctness of `superLogDecideP`**: the statement of `superLogDecideK_spec`, for every
proposal. -/
theorem superLogDecideP_spec (ker : List (CPoly F) → Option (List F))
    (prop : CPoly F → ℕ → List (F × F) → List (List ℕ) →
      List (List ℕ × List F) × List (List ℕ × List ℤ))
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hdeg : (toPoly f).natDegree = f.length - 1) (hpd : 0 < f.length - 1)
    (hcop : Nat.Coprime n (f.length - 1)) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (htors : TorsSpecN f n tors)
    (B B₁ : BPoly F) (hBn : B.length ≤ n) (hB₁n : B₁.length ≤ n) (hB₁0 : (toB B₁).coeff 0 = 0)
    {m : ℕ} (a b : Fin m → F) (G : Fin m → BPoly F) (hGn : ∀ i, (G i).length ≤ n)
    (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0) (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i))
    (ans : Bool) (h : superLogDecideP ker prop f n ζ tors B B₁ a b G = some ans) :
    ans = true ↔ HasElementaryIntegral (integrandE ι x y f B B₁ a G) := by
  have hvalidF : ∀ q, ptB n ζ b q ≠ 0 ∧ ptB n ζ b q ^ n = (toPoly f).eval (ptA n a q) :=
    fun q ↦ ⟨pt_ne_zero hn hζ b hb q, pt_valid _ hζ a b hbf q⟩
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold superLogDecideP at h
  refine superLogDecideC_spec ker hC x y hx ι f hn hsq hdeg hpd hcop hy hgen hζ tors htors B B₁
    hBn hB₁n hB₁0 a b G hGn ha hb hbf _ _ (fun lw hlw ↦ ?_) (fun j q ↦ ?_) ans h
  · obtain ⟨lc, -, hlc⟩ := List.mem_filterMap.mp hlw
    exact relWit_spec f n hn _ _ _
      (fun q ↦ ⟨mul_ne_zero hnF (pow_ne_zero _ (hvalidF q).1), (hvalidF q).2⟩) hlc
  · have := cmpChk_spec (List.filterMap (relWit f n (f.length - 1) (ptA n a) (ptB n ζ b))
        (prop f n (List.ofFn fun q ↦ (ptA n a q, ptB n ζ b q))
          ((List.finRange (dim F)).map fun j ↦ List.ofFn
            (mqJL n ζ a b G j (denJ n ζ a b G j)))).1) (m * n)
      (List.ofFn (mqJ n ζ a b G j)) ((prop f n (List.ofFn fun q ↦ (ptA n a q, ptB n ζ b q))
          ((List.finRange (dim F)).map fun j ↦ List.ofFn
            (mqJL n ζ a b G j (denJ n ζ a b G j)))).2.getD j ([], [])) q q.2
    have hq : (List.ofFn (mqJ n ζ a b G j)).getD (q : ℕ) 0 = mqJ n ζ a b G j q := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [hq] at this
    simp only [cdR, cdE, getD_map_finRangeP]
    exact this

end DecideP

/-- **The source of the proposals** of `superLogDecideR` and of the Hermite systems
(`Mixed/SupFrontK2.lean`): untrusted (`superLogDecideP_spec` holds for every proposal,
`compDataK_spec` for every kernel). The default proposes nothing. -/
class RelProposer (F : Type*) where
  /-- `prop f n points divisors = (relations, decompositions)` -/
  prop : CPoly F → ℕ → List (F × F) → List (List ℕ) →
    List (List ℕ × List F) × List (List ℕ × List ℤ)
  /-- a second kernel proposal, asked when the first gives none -/
  kerW : List (CPoly F) → Option (List F)

instance (priority := low) relProposerNone (F : Type*) : RelProposer F :=
  ⟨fun _ _ _ mqs ↦ ([], mqs.map fun v ↦ (v, [])), fun _ ↦ none⟩

/-- The kernel proposal `ker`, then the second proposal of the field. -/
def kerW {F : Type*} [RelProposer F] (ker : List (CPoly F) → Option (List F)) :
    List (CPoly F) → Option (List F) := fun cols ↦
  match ker cols with
  | some r => some r
  | none => RelProposer.kerW cols

end Sup
