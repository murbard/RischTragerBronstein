import RischTragerBronstein.Algebraic.SupDecideAll
import RischTragerBronstein.Algebraic.SupTorsRedO
import RischTragerBronstein.Mixed.SupExactFast

/-!
# Fast logarithmic witness reconstruction and single-evaluation superelliptic front ends

When `torsJ` finds a principal order `N` for a residue component over a number field `NF M` of
degree `6`–`8`, `witW` (`Algebraic/SupLogAlgo.lean`) calls `supPrincipalC`, running exact Gaussian
elimination (`nullSearch`) over `NF M` on `108`–`380` columns to build the `BPoly` witness `W`;
moreover `superLogDecide` evaluates `torsJ` three times per component and re-evaluates `logJ` at
every projection of `NW` inside `logMT`.

Here:

* `witWK ker`: forms `cols := colsNH f n d (gammaL α β mq N) (N * ∑ q, mq q)`, checks a proposed
  kernel relation `ker cols` over the field via `relOK cols cs`, reconstructs
  `lsumB cs (basisN n d (N * ∑ q, mq q))`, and falls back to `witW` only if the proposal fails.
  **`witWK_spec`** proves the exact same conclusion as `witW_spec`, and **`witWK_isSome`** shows
  `(witWK ker …).isSome = (witW …).isSome`.
* `superLogDecideK ker`: evaluates `torsJ` once per component and memoizes the witness list `ls`
  once per component before `logMT` and `exactTest`; (a175) the exactness system by
  `exactTestK ker` (`Mixed/SupExactFast.lean`: a proposed solution checked first,
  `exactTestK_eq`); **`superLogDecideK_spec`**.
* `superFrontFK`, `superFrontPtsK` (**`superFrontPtsK_spec`**), and `superFrontMobFK`
  (**`superFrontMobFK_spec`**): the single-evaluation front ends using `superLogDecideK`.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac Differential IntermediateField

namespace Sup

section Wit

variable {F : Type*} [Field F] [DecidableEq F]

/-- Soundness of a checked relation `relOK (colsNH f n d Γ M) cs = true`: `lsumW cs (basisN n d M)`
is nonzero, satisfies the degree bounds, and vanishes to the required orders along `Γ`. -/
theorem relOK_sound_W (f : CPoly F) (n : ℕ) (hn : 0 < n) (d : ℕ) (Γ : List (F × F × ℕ))
    (M : ℕ) (hΓ : ∀ q ∈ Γ, (n : F) * q.2.1 ^ (n - 1) ≠ 0 ∧ q.2.1 ^ n = (toPoly f).eval q.1)
    {cs : List F} (h : relOK (colsNH f n d Γ M) cs = true) :
    cs.length = (basisN n d M).length ∧
      lsumW cs (basisN n d M) ≠ 0 ∧
      (∀ i a, ((lsumW cs (basisN n d M)).coeff i).coeff a ≠ 0 →
        i < n ∧ n * a + d * i ≤ M) ∧
      ∀ q ∈ Γ, VanishAtN (toPoly f) n (lsumW cs (basisN n d M)) q.1 q.2.1 q.2.2 := by
  classical
  rw [colsNH_eq] at h
  simp only [relOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hl, hnz⟩, h0⟩ := h
  set B := basisN n d M
  have hlenB : cs.length = B.length := by rw [hl]; simp [colsN, B]
  have h0' : lcombS (RingHom.id F) cs (colsN f n d Γ M) = 0 := by
    have e : lcombS (RingHom.id F) cs (colsN f n d Γ M) = lcomb cs (colsN f n d Γ M) := by
      simp [lcombS, lcomb]
    rw [e, ← toPoly_lcombK]
    exact (isZero_iff _).mp h0
  rw [lcombS_colsN (RingHom.id F) f n d Γ M cs hlenB] at h0'
  simp only [Polynomial.map_id, List.map_id', RingHom.id_apply] at h0'
  have hmapid : (Polynomial.map (RingHom.id F) : F[X] → F[X]) = id :=
    funext fun P ↦ Polynomial.map_id
  rw [hmapid, List.map_id] at h0'
  set W := lsumW cs B
  refine ⟨hlenB, ?_, ?_, ?_⟩
  · intro hW
    obtain ⟨c, hc, hc0⟩ := List.any_eq_true.mp hnz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hjB : j < B.length := hlenB ▸ hj
    have hmem : B[j] ∈ B := List.getElem_mem hjB
    have hcf := coeff_lsumW cs B (nodup_basisN n d M) B[j].1 B[j].2
    rw [if_pos (by simpa using hmem), show ((B[j].1, B[j].2) : ℕ × ℕ) = B[j] from rfl,
      show List.idxOf B[j] B = j by simp [nodup_basisN, B], List.getD_eq_getElem _ _ hj] at hcf
    have hW' : lsumW cs B = 0 := hW
    rw [hW'] at hcf
    simp at hcf
    exact (bne_iff_ne.mp hc0) hcf.symm
  · intro i a hia
    have hcf := coeff_lsumW cs B (nodup_basisN n d M) a i
    split_ifs at hcf with hmem
    · exact (mem_basisN n d M a i hn).mp hmem
    · exact absurd hcf hia
  · intro q hq
    obtain ⟨k, rfl⟩ := List.get_of_mem hq
    have hz := (colSemN_zero_iff Γ ((branchesN f n Γ).map toPoly) W
      (by simp [branchesN])).mp h0' ⟨k, by simpa using k.2⟩
    obtain ⟨hu, hy⟩ := hΓ _ (List.get_mem _ _)
    refine ⟨_, (branchCN_spec f n hn _ _ hu hy _).mono (Nat.le_succ _), ?_⟩
    simpa [branchesN] using hz

/-- **The witness of `N Γ` from a checked proposed relation**, falling back to `witW`. -/
def witWK (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n d : ℕ) {r : ℕ}
    (α β : Fin r → F) (mq : Fin r → ℕ) (N : ℕ) : Option (BPoly F) :=
  let Γ := gammaL α β mq N
  let M := N * ∑ q, mq q
  let cols := colsNH f n d Γ M
  match ker cols with
  | some cs =>
    if relOK cols cs then some (lsumB cs (basisN n d M))
    else witW f n d α β mq N
  | none => witW f n d α β mq N

/-- **`witWK` satisfies the specification of `witW`.** -/
theorem witWK_spec (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (hn : 0 < n)
    (d : ℕ) {r : ℕ} (α β : Fin r → F) (mq : Fin r → ℕ) (N : ℕ)
    (hΓ : ∀ q, (n : F) * β q ^ (n - 1) ≠ 0 ∧ β q ^ n = (toPoly f).eval (α q))
    {Wb : BPoly F} (h : witWK ker f n d α β mq N = some Wb) :
    toB Wb ≠ 0 ∧
      (∀ i a, ((toB Wb).coeff i).coeff a ≠ 0 → i < n ∧ n * a + d * i ≤ N * ∑ q, mq q) ∧
      ∀ q, VanishAtN (toPoly f) n (toB Wb) (α q) (β q) (N * mq q) := by
  unfold witWK at h
  dsimp only at h
  split at h
  · rename_i cs hker
    split_ifs at h with hrel
    · simp only [Option.some.injEq] at h
      subst h
      have hΓ' : ∀ q ∈ gammaL α β mq N, (n : F) * q.2.1 ^ (n - 1) ≠ 0 ∧
          q.2.1 ^ n = (toPoly f).eval q.1 := by
        intro q hq
        obtain ⟨i, rfl⟩ := (mem_gammaL α β mq N q).mp hq
        exact hΓ i
      obtain ⟨hlen, h0, hs', hv⟩ := relOK_sound_W f n hn d _ _ hΓ' hrel
      rw [toB_lsumB _ _ hlen]
      exact ⟨h0, hs', fun q ↦ hv _ ((mem_gammaL α β mq N _).mpr ⟨q, rfl⟩)⟩
    · exact witW_spec f n hn d α β mq N hΓ h
  · exact witW_spec f n hn d α β mq N hΓ h

/-- `witWK` succeeds on the exact same inputs as `witW`. -/
theorem witWK_isSome (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n d : ℕ) {r : ℕ}
    (α β : Fin r → F) (mq : Fin r → ℕ) (N : ℕ) :
    (witWK ker f n d α β mq N).isSome = (witW f n d α β mq N).isSome := by
  unfold witWK
  dsimp only
  split
  · rename_i cs hker
    split_ifs with hrel
    · rw [Option.isSome_some]
      have hs : (nullSearch (colsN f n d (gammaL α β mq N) (N * ∑ q, mq q))).isSome = true := by
        rw [← colsNH_eq]
        exact nullSearch_isSome_of_relOK _ _ hrel
      unfold witW supPrincipalC
      obtain ⟨⟨jj, cs'⟩, hjc⟩ := Option.isSome_iff_exists.mp hs
      rw [hjc]
      rfl
    · rfl
  · rfl

end Wit

section DecideK

universe u

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

open EllQuad.QCoords

/-- `logJ` from a pre-evaluated torsion answer `t`, using `witWK ker`. -/
def logJTK (ker : List (CPoly F) → Option (List F)) {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (a b : Fin m → F) (G : Fin m → BPoly F) (t : Option (Option ℕ)) (j : Fin (dim F)) :
    Option (ℕ × BPoly F) :=
  match t with
  | some (some N) =>
    (witWK ker f n (f.length - 1) (ptA n a) (ptB n ζ b) (mqJ n ζ a b G j) N).map fun W ↦ (N, W)
  | _ => none

lemma logJTK_spec (ker : List (CPoly F) → Option (List F)) {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (a b : Fin m → F) (G : Fin m → BPoly F) (t : Option (Option ℕ)) (j : Fin (dim F))
    {NW : ℕ × BPoly F} (h : logJTK ker f n ζ a b G t j = some NW) :
    t = some (some NW.1) ∧
      witWK ker f n (f.length - 1) (ptA n a) (ptB n ζ b) (mqJ n ζ a b G j) NW.1 = some NW.2 := by
  unfold logJTK at h
  split at h
  · obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, hW⟩
  · cases h

/-! (a175) `mqJ` recomputes the common denominator `denJ` (the coordinates of all the residues)
at every point and every root of unity; `mqJL` takes it as an argument, and `torsJL`, `logJTKL`
compute it once per component. -/

/-- `zJ` with the common denominator given. -/
def zJL {m : ℕ} (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F) (j : Fin (dim F)) (L : ℕ)
    (i : Fin m) (k : ℕ) : ℤ :=
  (coord j (resK ζ a b G i k) * L).num

/-- `negJ` with the common denominator given. -/
def negJL {m : ℕ} (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F) (j : Fin (dim F))
    (L : ℕ) (i : Fin m) : ℕ :=
  ∑ k : Fin n, (-(zJL ζ a b G j L i k)).toNat

/-- `mqJ` with the common denominator given. -/
def mqJL {m : ℕ} (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F) (j : Fin (dim F))
    (L : ℕ) (q : Fin (m * n)) : ℕ :=
  (zJL ζ a b G j L (fibI q) (fibK q) + negJL n ζ a b G j L (fibI q)).toNat

lemma mqJL_denJ {m : ℕ} (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F)
    (j : Fin (dim F)) : mqJL n ζ a b G j (denJ n ζ a b G j) = mqJ n ζ a b G j := rfl

/-- `torsJ` with the common denominator computed once. -/
def torsJL {m : ℕ} (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (j : Fin (dim F)) : Option (Option ℕ) :=
  let L := denJ n ζ a b G j
  tors (gammaL (ptA n a) (ptB n ζ b) (mqJL n ζ a b G j L) 1)

lemma torsJL_eq {m : ℕ} (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (j : Fin (dim F)) :
    torsJL n ζ a b G tors j = torsJ n ζ a b G tors j := rfl

/-- `logJTK` with the common denominator computed once. -/
def logJTKL (ker : List (CPoly F) → Option (List F)) {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (a b : Fin m → F) (G : Fin m → BPoly F) (t : Option (Option ℕ)) (j : Fin (dim F)) :
    Option (ℕ × BPoly F) :=
  match t with
  | some (some N) =>
    let L := denJ n ζ a b G j
    (witWK ker f n (f.length - 1) (ptA n a) (ptB n ζ b) (mqJL n ζ a b G j L) N).map
      fun W ↦ (N, W)
  | _ => none

lemma logJTKL_eq (ker : List (CPoly F) → Option (List F)) {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (a b : Fin m → F) (G : Fin m → BPoly F) (t : Option (Option ℕ)) (j : Fin (dim F)) :
    logJTKL ker f n ζ a b G t j = logJTK ker f n ζ a b G t j := by
  unfold logJTKL logJTK
  split <;> rfl

private lemma getD_map_finRangeK {α : Type*} {d : ℕ} (g : Fin d → α) (z : α) (j : Fin d) :
    ((List.finRange d).map g).getD j z = g j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **`superLogDecide` with `torsJ` and `witWK` each evaluated at most once per component.** -/
def superLogDecideK (ker : List (CPoly F) → Option (List F)) {m : ℕ} (f : CPoly F) (n : ℕ)
    (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) : Option Bool :=
  if hn : 0 < n then
    let ts : List (Option (Option ℕ)) :=
      (List.finRange (dim F)).map fun j ↦ torsJL n ζ a b G tors j
    let tj : Fin (dim F) → Option (Option ℕ) := fun j ↦ ts.getD j none
    if (List.finRange (dim F)).any fun j ↦ (tj j).isNone then none
    else if (List.finRange (dim F)).any fun j ↦ tj j == some none then some false
    else
      let ls : List (Option (ℕ × BPoly F)) :=
        (List.finRange (dim F)).map fun j ↦ logJTKL ker f n ζ a b G (tj j) j
      if (List.finRange (dim F)).all fun j ↦ (ls.getD j none).isSome then
        let NW : Fin (dim F) → ℕ × BPoly F := fun j ↦ (ls.getD j none).getD (1, [[1]])
        let MT := logMT f n ζ a b G B B₁ NW
        -- (a175) a proposed solution of the exactness system checked first (`exactTestK_eq`)
        some (exactTestK ker f n hn MT.1 MT.2 (basisN n (f.length - 1) (boundH f n B B₁ G + n)))
      else none
  else none

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4000000 in
/-- **Correctness of `superLogDecideK`**: same statement as `superLogDecide_spec`. -/
theorem superLogDecideK_spec (ker : List (CPoly F) → Option (List F))
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hdeg : (toPoly f).natDegree = f.length - 1) (hpd : 0 < f.length - 1)
    (hcop : Nat.Coprime n (f.length - 1)) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (htors : TorsSpecN f n tors)
    (B B₁ : BPoly F) (hBn : B.length ≤ n) (hB₁n : B₁.length ≤ n) (hB₁0 : (toB B₁).coeff 0 = 0)
    {m : ℕ} (a b : Fin m → F) (G : Fin m → BPoly F) (hGn : ∀ i, (G i).length ≤ n)
    (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0) (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i))
    (ans : Bool) (h : superLogDecideK ker f n ζ tors B B₁ a b G = some ans) :
    ans = true ↔ HasElementaryIntegral (integrandE ι x y f B B₁ a G) := by
  have hpd' : 0 < (toPoly f).natDegree := hdeg ▸ hpd
  have hsqK : Squarefree ((toPoly f).map ι) :=
    ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  have hpK : 0 < ((toPoly f).map ι).natDegree := by
    rw [natDegree_map_eq_of_injective ι.injective]; exact hpd'
  have hvalidF : ∀ q, ptB n ζ b q ≠ 0 ∧ ptB n ζ b q ^ n = (toPoly f).eval (ptA n a q) :=
    fun q ↦ ⟨pt_ne_zero hn hζ b hb q, pt_valid _ hζ a b hbf q⟩
  have hinjF := pt_injective hζ a b ha hb
  unfold superLogDecideK at h
  rw [dif_pos hn] at h
  simp only [torsJL_eq, logJTKL_eq, getD_map_finRangeK, exactTestK_eq] at h
  split_ifs at h with hA hB hAll
  · simp only [Option.some.injEq] at h; subst h
    simp only [Bool.false_eq_true, false_iff]
    intro hel
    obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hB
    have hj' : torsJ n ζ a b G tors j = some none := by simpa using hj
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
    exact (htors _ _ _ _ hvalidF hinjF).2 hj' N hN1 hP
  · have hsome : ∀ j, (logJTK ker f n ζ a b G (torsJ n ζ a b G tors j) j).isSome := fun j ↦ by
      simpa using List.all_eq_true.mp hAll j (List.mem_finRange j)
    set NW : Fin (dim F) → ℕ × BPoly F :=
      fun j ↦ (logJTK ker f n ζ a b G (torsJ n ζ a b G tors j) j).getD (1, [[1]]) with hNW_def
    have hNWs : ∀ j, logJTK ker f n ζ a b G (torsJ n ζ a b G tors j) j = some (NW j) := fun j ↦ by
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hsome j)
      simp only [hNW_def, ht, Option.getD_some]
    have hNW : ∀ j, 1 ≤ (NW j).1 ∧ toB (NW j).2 ≠ 0 ∧
        (∀ i c, ((toB (NW j).2).coeff i).coeff c ≠ 0 →
          i < n ∧ n * c + (f.length - 1) * i ≤ (NW j).1 * ∑ q, mqJ n ζ a b G j q) ∧
        ∀ q, VanishAtN (toPoly f) n (toB (NW j).2) (ptA n a q) (ptB n ζ b q)
          ((NW j).1 * mqJ n ζ a b G j q) := by
      intro j
      obtain ⟨ht, hw⟩ := logJTK_spec ker f n ζ a b G _ j (hNWs j)
      obtain ⟨hN1, -⟩ := (htors _ _ _ _ hvalidF hinjF).1 _ ht
      obtain ⟨h0, hs, hv⟩ := witWK_spec ker f n hn (f.length - 1) (ptA n a) (ptB n ζ b)
        (mqJ n ζ a b G j) (NW j).1 (fun q ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
          (pow_ne_zero _ (hvalidF q).1), (hvalidF q).2⟩) hw
      exact ⟨hN1, h0, hs, hv⟩
    have hdegW : ∀ j, toB (NW j).2 ≠ 0 ∧ ∀ i, n ≤ i → (toB (NW j).2).coeff i = 0 := by
      intro j
      refine ⟨(hNW j).2.1, fun i hi ↦ ?_⟩
      by_contra h0
      obtain ⟨c, hc⟩ : ∃ c, ((toB (NW j).2).coeff i).coeff c ≠ 0 := by
        by_contra h1; push_neg at h1; exact h0 (Polynomial.ext h1)
      have := ((hNW j).2.2.1 i c hc).1
      omega
    simp only [Option.some.injEq] at h
    subst h
    constructor
    · intro hs
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hs
      exact superLog_sound hC x y hx ι f hn hsq hpd' hy ζ a b G B B₁ NW hdegW _ hcs
    · intro hel
      by_contra hns
      have hnone : exactTest f n hn (logMT f n ζ a b G B B₁ NW).1 (logMT f n ζ a b G B B₁ NW).2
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
      exact exact_complete SL hCc hxL hconst ψ f hn hSn hSp' hdeg hcop hζ a b ha hb hbf B B₁ G
        hBn hB₁n hB₁0 hGn NW hNW v hv sI d w hd hw heqC hnone

/-- `superFront` with `superLogDecideK`. -/
def superFrontK (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (A : List (CPoly F)) (D : CPoly F) {m : ℕ}
    (a b : Fin m → F) : Option Bool :=
  if (List.range (n - 1)).all fun k ↦
      (compData f D (nbPartK f D) n (k + 1) (A.getD (k + 1) []) a).isSome then
    let dat := frontDat f n A D a
    let B : BPoly F := [] :: (List.range (n - 1)).map fun k ↦ (dat k).2.2.1
    let B₁ : BPoly F := [] :: (List.range (n - 1)).map fun k ↦ (dat k).2.2.2
    let G : Fin m → BPoly F := fun i ↦
      [] :: (List.range (n - 1)).map fun k ↦ [(dat k).2.1.getD i 0]
    superLogDecideK ker f n ζ tors B B₁ a b G
  else none

/-- `superFrontF` (component Hermite data computed once) with `superLogDecideK`. -/
def superFrontFK (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (A : List (CPoly F)) (D : CPoly F) {m : ℕ}
    (a b : Fin m → F) : Option Bool :=
  let cd := (List.range (n - 1)).map fun k ↦
    compData f D (nbPartK f D) n (k + 1) (A.getD (k + 1) []) a
  if cd.all Option.isSome then
    let dat := cd.map fun o ↦ o.getD ([], [], [], [])
    let B : BPoly F := [] :: dat.map fun d ↦ d.2.2.1
    let B₁ : BPoly F := [] :: dat.map fun d ↦ d.2.2.2
    let G : Fin m → BPoly F := fun i ↦ [] :: dat.map fun d ↦ [d.2.1.getD i 0]
    superLogDecideK ker f n ζ tors B B₁ a b G
  else none

theorem superFrontFK_eq (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (A : List (CPoly F)) (D : CPoly F) {m : ℕ}
    (a b : Fin m → F) :
    superFrontFK ker f n ζ tors A D a b = superFrontK ker f n ζ tors A D a b := by
  unfold superFrontFK superFrontK frontDat
  simp only [List.all_map, List.map_map, Function.comp_def]

set_option maxHeartbeats 4000000 in
/-- **Correctness of `superFrontK`**: same statement as `superFront_spec`. -/
theorem superFrontK_spec (ker : List (CPoly F) → Option (List F))
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hdeg : (toPoly f).natDegree = f.length - 1) (hpd : 0 < f.length - 1)
    (hcop : Nat.Coprime n (f.length - 1)) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (htors : TorsSpecN f n tors)
    (A : List (CPoly F)) (D : CPoly F) (hD : toPoly D ≠ 0) {m : ℕ} (a b : Fin m → F)
    (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0) (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i))
    (ans : Bool) (h : superFrontK ker f n ζ tors A D a b = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) := by
  unfold superFrontK at h
  split_ifs at h with hall
  set dat := frontDat f n A D a with hdat
  set S := nbPartK f D with hS
  set B : BPoly F := [] :: (List.range (n - 1)).map fun k ↦ (dat k).2.2.1 with hB
  set B₁ : BPoly F := [] :: (List.range (n - 1)).map fun k ↦ (dat k).2.2.2 with hB₁
  set G : Fin m → BPoly F := fun i ↦
    [] :: (List.range (n - 1)).map fun k ↦ [(dat k).2.1.getD i 0] with hG
  have hlenB : B.length = n := by simp [hB]; omega
  have hlenB₁ : B₁.length = n := by simp [hB₁]; omega
  have hlenG : ∀ i, (G i).length = n := fun i ↦ by simp [hG]; omega
  have hspec := superLogDecideK_spec ker hC x y hx ι f hn hsq hdeg hpd hcop hy hgen hζ tors htors B
    B₁ hlenB.le hlenB₁.le (by simp [hB₁]) a b G (fun i ↦ (hlenG i).le) ha hb hbf ans h
  rw [hspec]
  have hcomp : ∀ k, k < n - 1 →
      compData f D S n (k + 1) (A.getD (k + 1) []) a = some (dat k) := by
    intro k hk
    have := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp this
    simp only [hdat, frontDat, ← hS, hd, Option.getD_some]
  have htr : Transcendental Kc x := transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hev0 : ∀ P : F[X], P ≠ 0 → aeval x (P.map ι) ≠ 0 := fun P hP h0 ↦
    htr ⟨_, (Polynomial.map_ne_zero_iff ι.injective).mpr hP, h0⟩
  have hDx := hev0 _ hD
  have hSx := hev0 _ (nbPartK_ne_zero f D hD)
  have hfx := hev0 _ hsq.ne_zero
  have hy0 : y ≠ 0 := by
    intro h0; apply hfx; rw [← hy, h0, zero_pow hn.ne']
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  have hk : ∀ k ∈ Finset.range (n - 1),
      aeval x ((toPoly (A.getD (k + 1) [])).map ι) / aeval x ((toPoly D).map ι) * y ^ (k + 1) =
        (aeval x ((toPoly (dat k).1).map ι) / aeval x ((toPoly D).map ι) * y ^ (k + 1))′ +
          (aeval x ((toPoly (dat k).2.2.1).map ι) + aeval x ((toPoly (dat k).2.2.2).map ι) /
            aeval x ((toPoly f).map ι) + ∑ i : Fin m, algebraMap Kc E (ι ((dat k).2.1.getD i 0)) /
              (x - algebraMap Kc E (ι (a i)))) * y ^ (k + 1) := by
    intro k hkr
    obtain ⟨T, h1, Si, h2, h3⟩ := compData_spec f D S n (k + 1) _ a (hcomp k (Finset.mem_range.mp hkr))
    rw [toPoly_mul] at h1
    exact component_identity hC x y hx ι (toPoly f) hn hy0 hy (k + 1) _ _ _ _ _ _ _ a
      (fun i ↦ (dat k).2.1.getD i 0) Si hDx hSx hfx hxa h1 h2 h3
  have hget : ∀ {β : Type _} (g : ℕ → β) (d : β) (k : ℕ), k < n - 1 →
      ((List.range (n - 1)).map g).getD k d = g k := fun g d k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have hsum1 : ∀ (g : ℕ → CPoly F), evalE ι x y (toB ([] :: (List.range (n - 1)).map g)) =
      ∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (g k)).map ι) * y ^ (k + 1) := by
    intro g
    rw [evalE_toB_sum, List.length_cons, List.length_map, List.length_range,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [show toPoly ([] : CPoly F) = 0 from rfl, Polynomial.map_zero, map_zero, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hget g [] k (Finset.mem_range.mp hk)]
  have hEG : ∀ i : Fin m, evalE ι x y (toB (G i)) =
      ∑ k ∈ Finset.range (n - 1), algebraMap Kc E (ι ((dat k).2.1.getD i 0)) * y ^ (k + 1) := by
    intro i
    rw [hG, hsum1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [CPoly.toPoly]
  set v : E := ∑ k ∈ Finset.range (n - 1),
    aeval x ((toPoly (dat k).1).map ι) / aeval x ((toPoly D).map ι) * y ^ (k + 1) with hv
  set r : E := aeval x ((toPoly (A.getD 0 [])).map ι) / aeval x ((toPoly D).map ι) with hr
  have hdecomp : (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) =
      integrandE ι x y f B B₁ a G + (v′ + r) := by
    have e0 : (∑ j ∈ Finset.range n,
        aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) =
        (∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (A.getD (k + 1) [])).map ι) /
          aeval x ((toPoly D).map ι) * y ^ (k + 1)) + r := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.add_sub_cancel]
    rw [e0, Finset.sum_congr rfl hk, integrandE, hB, hB₁, hsum1, hsum1]
    simp only [hEG, hv, map_sum, Finset.sum_add_distrib]
    have e1 : (∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (dat k).2.2.2).map ι) * y ^ (k + 1)) /
        exC ι x f = ∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (dat k).2.2.2).map ι) /
          aeval x ((toPoly f).map ι) * y ^ (k + 1) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [exC]; ring
    have e2 : (∑ i : Fin m, (∑ k ∈ Finset.range (n - 1),
        algebraMap Kc E (ι ((dat k).2.1.getD i 0)) * y ^ (k + 1)) /
          (x - algebraMap Kc E (ι (a i)))) = ∑ k ∈ Finset.range (n - 1),
        (∑ i : Fin m, algebraMap Kc E (ι ((dat k).2.1.getD i 0)) /
          (x - algebraMap Kc E (ι (a i)))) * y ^ (k + 1) := by
      simp only [Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hin : HasElementaryIntegralIn (v′ + r) := hasElementaryIntegralIn_ratKc hC x hx _ _
    ((Polynomial.map_ne_zero_iff ι.injective).mpr hD) v
  rw [hdecomp]
  constructor
  · intro hg; exact hg.add_in hin
  · intro hh
    have := hh.sub_in hin
    rwa [add_sub_cancel_right] at this

/-- **`superFrontPts` with `superFrontFK`.** -/
def superFrontPtsK (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (rootsF : CPoly F → List F) (nthF : F → F)
    (A : List (CPoly F)) (D : CPoly F) : Option Bool :=
  let as := (rootsF (nbPartK f D)).dedup
  let a : Fin as.length → F := fun i ↦ as.get i
  let bs := as.map fun α ↦ nthF (evalC f α)
  let b : Fin as.length → F := fun i ↦ bs.getD i 0
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime n (f.length - 1)) && !isZero D &&
      (List.finRange as.length).all (fun i ↦ decide (b i ≠ 0 ∧ b i ^ n = evalC f (a i))) then
    superFrontFK ker f n ζ tors A D a b
  else none

/-- **Correctness of `superFrontPtsK`**: same statement as `superFrontPts_spec`. -/
theorem superFrontPtsK_spec (ker : List (CPoly F) → Option (List F))
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ))
    (htors : Squarefree (toPoly f) → Nat.Coprime n (f.length - 1) → TorsSpecN f n tors)
    (rootsF : CPoly F → List F) (nthF : F → F) (A : List (CPoly F)) (D : CPoly F)
    (ans : Bool) (h : superFrontPtsK ker f n ζ tors rootsF nthF A D = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) := by
  unfold superFrontPtsK at h
  simp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hDz⟩, hab⟩ := hchk
  rw [superFrontFK_eq] at h
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  set as := (rootsF (nbPartK f D)).dedup
  have hinj : Function.Injective fun i : Fin as.length ↦ as.get i :=
    fun i j hij ↦ (List.Nodup.get_inj_iff (List.nodup_dedup _)).mp hij
  exact superFrontK_spec ker hC x y hx ι f hn (squarefreeCheck_sound hsqc) (natDegree_of_last hlc)
    hpd hcop hy hgen hζ tors (htors (squarefreeCheck_sound hsqc) hcop) A D hD (fun i ↦ as.get i)
    (fun i ↦ (as.map fun α ↦ nthF (evalC f α)).getD i 0) hinj
    (fun i ↦ (hab i).1) (fun i ↦ by rw [← evalC_eq]; exact (hab i).2) ans h

/-- **`superFrontMobF` with `superFrontFK`.** -/
def superFrontMobFK (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (ζ : F)
    (torsF : CPoly F → List (F × F × ℕ) → Option (Option ℕ)) (rootsF : CPoly F → List F)
    (nthF : F → F) (e : F) (A : List (CPoly F)) (D : CPoly F) : Option Bool :=
  match mobData f n e A D with
  | none => none
  | some (P, A', D') =>
    let as := (rootsF (nbPartK P D')).dedup
    let a : Fin as.length → F := fun i ↦ as.get i
    let bs := as.map fun α ↦ nthF (evalC P α)
    let b : Fin as.length → F := fun i ↦ bs.getD i 0
    if squarefreeCheck P && decide (P.getD (P.length - 1) 0 ≠ 0) && decide (0 < P.length - 1) &&
        decide (Nat.Coprime n (P.length - 1)) &&
        (List.finRange as.length).all (fun i ↦ decide (b i ≠ 0 ∧ b i ^ n = evalC P (a i))) then
      superFrontFK ker P n ζ (torsF P) A' D' a b
    else none

set_option maxHeartbeats 3200000 in
/-- **Correctness of `superFrontMobFK`**: same statement as `superFrontMob_spec`. -/
theorem superFrontMobFK_spec (ker : List (CPoly F) → Option (List F))
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (torsF : CPoly F → List (F × F × ℕ) → Option (Option ℕ))
    (htors : ∀ P : CPoly F, Squarefree (toPoly P) → Nat.Coprime n (P.length - 1) →
      TorsSpecN P n (torsF P))
    (rootsF : CPoly F → List F) (nthF : F → F) (e : F) (A : List (CPoly F)) (D : CPoly F)
    (ans : Bool) (h : superFrontMobFK ker f n ζ torsF rootsF nthF e A D = some ans) :
    ans = true ↔ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) := by
  unfold superFrontMobFK at h
  split at h
  · cases h
  rename_i P A' D' hmob
  simp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at hchk
  obtain ⟨⟨⟨⟨hPsq, hPlc⟩, hPpd⟩, hPcop⟩, hab⟩ := hchk
  rw [superFrontFK_eq] at h
  unfold mobData at hmob
  simp only at hmob
  split_ifs at hmob with hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at hmob
  obtain ⟨hs0, hRlen, hDne⟩ := hcond
  obtain ⟨rfl, rfl, rfl⟩ := hmob
  set s := trim (shiftPoly f e)
  set R := s.drop 1
  set m := R.length / n
  set sD := trim (shiftPoly D e)
  set N := mobNeed e A m - (sD.length - 1)
  set ce : E := algebraMap Kc E (ι e) with hce
  have hconstE : ∀ r : Kc, (algebraMap Kc E r)′ = 0 := fun r ↦ by
    rw [deriv_algebraMap, hC, map_zero]
  have hxe : x - ce ≠ 0 := x_sub_const_ne hC x hx (ι e)
  set t : E := 1 / (x - ce) with ht
  have ht0 : t ≠ 0 := one_div_ne_zero hxe
  have hxt : x = 1 / t + ce := by rw [ht]; field_simp; ring
  set w : E := y * t ^ m with hw
  have hRne : R ≠ [] := by
    intro h0; rw [h0] at hPpd; simp at hPpd
  have hsplit : s = 0 :: R := by
    have hne : s ≠ [] := fun h0 ↦ hRne (by simp only [R, h0, List.drop_nil])
    obtain ⟨c, L, hcL⟩ := List.exists_cons_of_ne_nil hne
    have hR : R = L := by simp only [R, hcL, List.drop_one, List.tail_cons]
    rw [hcL] at hs0
    simp only [List.getD_cons_zero] at hs0
    rw [hcL, hs0, hR]
  have hwP : w ^ n = aeval t ((toPoly R.reverse).map ι) := by
    have h1 : evF ι x f = evF ι (1 / t) s := by rw [evF_shift_trim, ← hxt]
    have h2 : evF ι (1 / t) s = 1 / t * evF ι (1 / t) R := by
      conv_lhs => rw [hsplit]
      rw [evF_cons, map_zero, map_zero, zero_add]
    have h3 := evF_reverse ι t ht0 R hRne
    change w ^ n = evF ι t R.reverse
    have hy' : y ^ n = evF ι x f := hy
    have hRl : R.length - 1 + 1 = n * m := by
      have : 0 < R.length := List.length_pos_of_ne_nil hRne
      omega
    rw [hw, mul_pow, hy', h1, h2, h3, ← pow_mul, mul_comm m n, ← hRl]
    field_simp
    ring
  have ht' : t′ = -t ^ 2 := by
    rw [ht, Derivation.leibniz_div, map_sub, hx, hce, hconstE]
    simp only [Derivation.map_one_eq_zero, smul_eq_mul, mul_zero, sub_zero, mul_one, zero_sub]
    field_simp
  set τ : E := -t ^ 2 with hτ
  have hτ0 : τ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ ht0)
  let d0 : Derivation ℤ E E := Differential.deriv
  have hd0 : ∀ z : E, d0 z = z′ := fun _ ↦ rfl
  have hconst : ∀ r : Kc, d0 (algebraMap Kc E r) = 0 := fun r ↦ hconstE r
  let D' : Differential E := rescale ⟨d0⟩ (1 / τ)
  have hT' : D'.deriv t = 1 := by
    show 1 / τ * d0 t = 1
    rw [hd0, ht']; exact one_div_mul_cancel hτ0
  have hDA' : @DifferentialAlgebra Kc E _ _ _ _ D' :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ D' (fun r ↦ by
      show 1 / τ * d0 (algebraMap Kc E r) = algebraMap Kc E r′
      rw [hconst, hC, map_zero, mul_zero])
  have hgen' : ∀ z : E, z ∈ Kc⟮t⟯⟮w⟯ := by
    intro z
    have hz := hgen z
    rw [← IntermediateField.mem_restrictScalars Kc, adjoin_simple_adjoin_simple] at hz ⊢
    refine (adjoin_le_iff.mpr ?_) hz
    have htm : t ∈ Kc⟮t, w⟯ := subset_adjoin _ _ (by simp)
    have hwm : w ∈ Kc⟮t, w⟯ := subset_adjoin _ _ (by simp)
    intro v hv
    rcases hv with hv | hv
    · rw [hv, hxt]
      exact add_mem (div_mem (one_mem _) htm) (IntermediateField.algebraMap_mem _ _)
    · rw [Set.mem_singleton_iff] at hv
      have : y = w / t ^ m := by rw [hw]; field_simp
      rw [hv, this]
      exact div_mem hwm (pow_mem htm _)
  have hsqP : Squarefree (toPoly R.reverse) := squarefreeCheck_sound hPsq
  have hdegP : (toPoly R.reverse).natDegree = R.reverse.length - 1 := natDegree_of_last hPlc
  have hDne' : toPoly (mul sD.reverse (monomial N (1 : F))) ≠ 0 := by
    rw [toPoly_mul, toPoly_monomial, mul_ne_zero_iff]
    refine ⟨?_, by simp⟩
    rw [toPoly_reverseK]
    intro h0
    rw [reflect_eq_zero_iff, toPoly_trim] at h0
    exact hDne ((trim_eq_nil_iff _).mpr h0)
  set as := (rootsF (nbPartK R.reverse (mul sD.reverse (monomial N 1)))).dedup
  have hinj : Function.Injective fun i : Fin as.length ↦ as.get i :=
    fun i j hij ↦ (List.Nodup.get_inj_iff (List.nodup_dedup _)).mp hij
  have hspec := @superFrontK_spec F _ _ _ _ Kc E _ _ _ _ D' hDA' _ _ ker hC t w hT' ι R.reverse n
    hn hsqP hdegP hPpd hPcop hwP hgen' ζ hζ (torsF R.reverse) (htors _ hsqP hPcop) _ _ hDne'
    as.length (fun i ↦ as.get i) (fun i ↦ (as.map fun α ↦ nthF (evalC R.reverse α)).getD i 0) hinj
    (fun i ↦ (hab i).1) (fun i ↦ by rw [← evalC_eq]; exact (hab i).2) ans h
  rw [hspec]
  have hD := evF_reverse ι t ht0 sD hDne
  rw [evF_shift_trim, ← hxt] at hD
  have hml : ∀ L L' : CPoly F, evF ι t (mul L L') = evF ι t L * evF ι t L' :=
    fun L L' ↦ by simp [evF, toPoly_mul]
  have hmo : ∀ k : ℕ, evF ι t (monomial k (1 : F)) = t ^ k := fun k ↦ by
    simp [evF, toPoly_monomial]
  have hsm : ∀ (c : F) (L : CPoly F), evF ι t (smul c L) = algebraMap Kc E (ι c) * evF ι t L :=
    fun c L ↦ by simp [evF, toPoly_smul]
  have hterm : ∀ j ∈ Finset.range n,
      evF ι t (((List.range n).map (mobNum e A sD m N)).getD j []) /
          evF ι t (mul sD.reverse (monomial N 1)) * w ^ j =
        1 / τ * (evF ι x (A.getD j []) / evF ι x D * y ^ j) := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simpa using hjn), List.getElem_map, List.getElem_range]
    unfold mobNum
    simp only
    set sA := trim (shiftPoly (A.getD j []) e) with hsA
    have hAx : evF ι (1 / t) sA = evF ι x (A.getD j []) := by rw [hsA, evF_shift_trim, ← hxt]
    split_ifs with hA0
    · have : evF ι x (A.getD j []) = 0 := by rw [← hAx, hA0]; simp [evF]
      rw [this]; simp [evF]
    · have hjA : j < A.length := by
        by_contra hc
        apply hA0
        rw [hsA, List.getD_eq_default _ _ (by omega)]
        rfl
      have hle := le_mobNeed e A m hjA
      rw [mobExp, if_neg (show ¬ trim (shiftPoly (A.getD j []) e) = [] by rw [← hsA]; exact hA0),
        ← hsA] at hle
      set k := sD.length - 1 + N - (sA.length - 1) - 2 - m * j
      have hA := evF_reverse ι t ht0 sA hA0
      rw [hsm, hml, hml, hmo, hmo, hA, hD, hAx, hw, hτ]
      have hk : sD.length - 1 + N = k + (sA.length - 1) + m * j + 2 := by omega
      have e1 : t ^ (sD.length - 1) * t ^ N =
          t ^ k * t ^ (sA.length - 1) * (t ^ m) ^ j * t ^ 2 := by
        rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, hk]
      by_cases hDx : evF ι x D = 0
      · rw [hDx]; simp
      simp only [map_neg, map_one]
      rw [show t ^ (sD.length - 1) * evF ι x D * t ^ N =
        evF ι x D * (t ^ (sD.length - 1) * t ^ N) by ring, e1, mul_pow]
      field_simp
  have hsum : (∑ j ∈ Finset.range n, evF ι t (((List.range n).map (mobNum e A sD m N)).getD j []) /
        evF ι t (mul sD.reverse (monomial N 1)) * w ^ j) =
      1 / τ * ∑ j ∈ Finset.range n, evF ι x (A.getD j []) / evF ι x D * y ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  change HasElementaryIntegral (∑ j ∈ Finset.range n,
      evF ι t (((List.range n).map (mobNum e A sD m N)).getD j []) /
        evF ι t (mul sD.reverse (monomial N 1)) * w ^ j) ↔ _
  rw [hsum]
  exact hasElementaryIntegral_rescale_iff ⟨d0⟩ (1 / τ) _ (one_div_ne_zero hτ0)

end DecideK

end Sup
