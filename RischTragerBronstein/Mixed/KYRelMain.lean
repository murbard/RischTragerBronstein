import RischTragerBronstein.Mixed.KYRelWit

/-!
# Radicals with poles over an exponential: the relation branch is correct

`ky_forward_rel`: `ky_forward_pos` with arbitrary witnesses of the components, whose orders over
`x = 0` are free (`ky_liouville` needs no condition there). `ky_fwd_rel`: when `Ψ` is not torsion
(`W₀ = 1`, `four_dl_nontors`), a Liouville form makes the parametric equation with the columns
of the relation witnesses solvable. `kyDecideRC_correct`: every answer of the decision with
relations is correct (`kyDecide_correct` for the first stage; `ky_backward` and `ky_fwd_rel` for
the relation branch).
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Forward with arbitrary component witnesses**: witnesses `W_t` with divisor `N_t L_f D_f`
at the places over `x ≠ 0` (any orders over `x = 0`), with the `j`-th coordinates of their
logarithmic derivatives read through columns `colss t`; then a Liouville form makes the parametric
equation solvable with a non-zero coefficient of the integrand. -/
theorem ky_forward_rel (m : ℕ) (hTr : T.Tr (m + 1)) (A : GPoly (LC m))
    (hsq : Squarefree (GPoly.toPoly (T.MP m hTr.of_succ) A))
    (hdegA : 0 < (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (n : ℕ) (hn : 0 < n) (hcopA : Nat.Coprime n (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (θ : L) (hθ : θ ^ n = T.evP m A) (hM : T.MixHyp (m + 1)) (hmn : m < T.n)
    {g : LC m} (hk : ks m = .exp g) (j : ℕ) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]
    (ρ : T.F m) (hρ : aeval ρ (toPoly M) = 0) (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (hζ : IsPrimitiveRoot (aeval ρ (toPoly zN)) n)
    (hok : kxOK Fc ks m A B kt l cs = true) (hc : kyConst Fc ks m n j g A B kt l cs = true)
    (hF : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (hspec : RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hTr)
      ((T.MP (m + 1) hTr).sem (fCode (MO Fc ks (m + 1)) (kpFr Fc ks m j n A)))
      (prdeC Fc ks lv (m + 1) (kpFr Fc ks m j n A)))
    (W₀ : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯)
    (hZ : ∀ U : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯,
      U ≠ 0 → (T.krS m hTr A hsq hdegA n hn θ hθ).Supp (K := AlgebraicClosure (T.F m)) U →
      ∃ e : T.F m, e′ = 0 ∧
        (T.krS m hTr A hsq hdegA n hn θ hθ).four (aeval ρ (toPoly zN)) hζ ⟨j, hjn⟩
          ((T.krS m hTr A hsq hdegA n hn θ hθ).dl (Polynomial.C (T.val m g)′ * X)
            (T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk) U) =
        (T.krS m hTr A hsq hdegA n hn θ hθ).cst e *
          (T.krS m hTr A hsq hdegA n hn θ hθ).four (aeval ρ (toPoly zN)) hζ ⟨j, hjn⟩
          ((T.krS m hTr A hsq hdegA n hn θ hθ).dl (Polynomial.C (T.val m g)′ * X)
            (T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk) W₀))
    (E0 : Fin n → (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯)
    (hE0 : (T.krS m hTr A hsq hdegA n hn θ hθ).dl (Polynomial.C (T.val m g)′ * X)
        (T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk) W₀ =
      ∑ i, algebraMap (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯ (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯ (E0 i) *
          AdjoinSimple.gen (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯ (T.krS m hTr A hsq hdegA n hn θ hθ).y ^ (i : ℕ))
    (extra : List (LC (m + 1))) (wx : List L) (hwx : wx.length = extra.length)
    (hwxc : ∀ w ∈ wx, w′ = 0)
    (hE0j : ((E0 ⟨j, hjn⟩ : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯) : L) =
      (List.zipWith (fun w c ↦ w * T.ev (m + 1) c) wx extra).sum)
    {ι : Type*} (sI : Finset ι) (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i))
    (Ns : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → ℕ) (hNs : ∀ t, 1 ≤ Ns t)
    (Wt : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯) (hWt0 : ∀ t, Wt t ≠ 0)
    (hWo : ∀ t : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length, ∀ q < cs.length, ∀ k < n, ((T.krS m hTr A hsq hdegA n hn θ hθ).ordAt (AlgebraicClosure (T.F m))
        (Wt t) (algebraMap (T.F m) _ ((T.MP m hTr.of_succ).sem (kqC Fc ks m cs q)))
        (algebraMap (T.F m) _ (aeval ρ (toPoly zN) ^ k *
          T.psiNFM m hTr.of_succ M ρ hρ (kyBeta Fc ks m n j M g A B kt l cs gs q))) : ℚ) =
          Ns t * kyDen n j M zN gs cs.length ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] *
            kyR n j M zN gs ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] (q * n + k))
    (hWz : ∀ t (a b : AlgebraicClosure (T.F m)), b ^ n =
        ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) _)).eval a → a ≠ 0 →
        (∀ q < cs.length, a ≠ algebraMap (T.F m) _ ((T.MP m hTr.of_succ).sem (kqC Fc ks m cs q))) →
        (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt (AlgebraicClosure (T.F m)) (Wt t) a b = 0)
    (colss : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → List (LC (m + 1)))
    (hcl : ∀ t, (colss t).length = M.length - 1)
    (EWc : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → Fin n → (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯)
    (hEWc : ∀ t, (T.krS m hTr A hsq hdegA n hn θ hθ).dl (Polynomial.C (T.val m g)′ * X)
        (T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk) (Wt t) =
      ∑ i, algebraMap (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯ (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯ (EWc t i) *
        AdjoinSimple.gen (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯ (T.krS m hTr A hsq hdegA n hn θ hθ).y ^ (i : ℕ))
    (hEWj : ∀ t, ((EWc t ⟨j, hjn⟩ : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯) : L) = ∑ f ∈ Finset.range (M.length - 1),
      T.ev (m + 1) ((colss t).getD f (MO Fc ks (m + 1)).zero) * ((ρ : T.F m) : L) ^ f) :
    (prdeC Fc ks lv (m + 1) (kpFr Fc ks m j n A)
        (((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) :: (extra ++ (List.ofFn colss).flatten))).any
          (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true := by
  classical
  have hTm : T.Tr m := hTr.of_succ
  set K := AlgebraicClosure (T.F m)
  obtain ⟨htrim, hlen, -, -, -, -⟩ := kyFieldOK_spec hF
  have hmin : ∀ P : ℚ[X], P ≠ 0 → P.degree < (toPoly M).degree → aeval ρ P ≠ 0 :=
    hmin_of_irr M ρ hρ (K := KF Fc m) (by rw [← toPoly_liftQ]; exact Fact.out)
  have hok' := T.kxOK_spec m hTm A B kt l cs hok
  have hD0 : ∀ q < cs.length, (T.MP m hTm).sem (kxD Fc ks m g cs q) ≠ 0 := fun q hq ↦
    T.kxD_ne m hM hk cs q (hok'.2 q hq).1
  obtain ⟨-, hβf, hresf⟩ := T.ky_points m hTm n j hn hjc g A B kt l cs M ρ hρ zN gs hok hc hF hmin hD0
  set ψ := T.psiNFM m hTm M ρ hρ with hψ
  -- the data of `ky_liouville`
  have hx := T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk
  obtain ⟨hb, hbm, hDR, hDoff, hbP⟩ := T.ky_data m hTr A hsq hdegA n hn θ hθ B kt l cs j
  set cq : Fin cs.length → T.F m := fun q ↦ (T.MP m hTm).sem (kqC Fc ks m cs q) with hcq
  set βq : Fin cs.length → T.F m := fun q ↦ ψ (kyBeta Fc ks m n j M g A B kt l cs gs q) with hβq
  set ν : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → T.F m := fun t ↦ ρ ^ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] with hν
  set rr : Fin cs.length → ℕ → Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → ℚ := fun q kk t ↦
    kyR n j M zN gs ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] (q * n + kk % n) with hrr
  have hc0 : ∀ q : Fin cs.length, cq q ≠ 0 := fun q ↦ (hok'.2 q q.2).1
  have hRne : ∀ q : Fin cs.length, (X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
      (cq q) ≠ 0 := fun q ↦ T.kx_Rne m hTm A B kt l cs hok q
  have hβq' : ∀ q : Fin cs.length, βq q ≠ 0 ∧ βq q ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = (T.krS m hTr A hsq hdegA n hn θ hθ).p.eval (cq q) := fun q ↦ hβf q q.2
  have hres : ∀ (q : Fin cs.length) (kk : ℕ), (GPoly.toPoly (T.MP m hTm) B).eval (cq q) *
      (aeval ρ (toPoly zN) ^ kk * βq q) ^ j =
      (∑ t, (rr q kk t : T.F m) * ν t) * (((T.val m g)′ * cq q - (cq q)′) *
        (X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q)) * (T.krS m hTr A hsq hdegA n hn θ hθ).p ^ l).eval (cq q)) := by
    intro q kk
    have h1 := hresf q q.2 kk
    have hi : (q : ℕ) * n + kk % n < cs.length * n := by
      have := Nat.mod_lt kk hn
      nlinarith [q.2]
    have hMne : M ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
    have hMdeg : (toPoly M).natDegree = M.length - 1 := by
      have := CPoly.length_trim (p := M) (by rw [htrim]; exact hMne)
      rw [htrim] at this; omega
    rw [hMdeg, ky_res_comps n j M zN gs cs.length (fun f ↦ (ρ : T.F m) ^ f) _ hi] at h1
    rw [h1, T.sem_kxD m hTm, T.sem_kxR m hTm, T.sem_eq_val m hTm g]
    simp only [hrr, hν, hcq]
    congr 1
    have hSp : (T.krS m hTr A hsq hdegA n hn θ hθ).p = GPoly.toPoly (T.MP m hTm) A := rfl
    rw [hSp]
    simp only [eval_mul, eval_pow, eval_X]
    ring
  have hme : ∀ t : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length, 0 < Ns t * kyDen n j M zN gs cs.length ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] := by
    intro t
    refine Nat.mul_pos (hNs t) ?_
    exact lcmL_pos fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact Rat.den_pos _
  have hWo' : ∀ t (q : Fin cs.length) (kk : Fin (T.krS m hTr A hsq hdegA n hn θ hθ).n), ((T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K (Wt t)
      (Differential.SuperData.pq (K := K) (aeval ρ (toPoly zN)) cq βq q kk).1
      (Differential.SuperData.pq (K := K) (aeval ρ (toPoly zN)) cq βq q kk).2 : ℚ) =
      ((Ns t * kyDen n j M zN gs cs.length ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] : ℕ) : ℚ) * rr q kk t := by
    intro t q kk
    have := hWo t q q.2 kk kk.2
    simp only [Differential.SuperData.pq, hrr]
    rw [this, show (kk : ℕ) % n = kk from Nat.mod_eq_of_lt kk.2]; push_cast; ring
  have hWz' : ∀ t (a b : K), b ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) K)).eval a → a ≠ 0 →
      (∀ q : Fin cs.length, a ≠ algebraMap (T.F m) K (cq q)) → (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K (Wt t) a b = 0 :=
    fun t a b hv ha hq ↦ hWz t a b hv ha (fun q hq' ↦ hq ⟨q, hq'⟩)
  have hu' : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯ := fun i hi ↦
    ⟨(hu i hi).1, T.krS_mem m hTr A hsq hdegA n hn θ hθ _ (hu i hi).2⟩
  obtain ⟨a, ha, ee, e0, hee, he0, hae⟩ := (T.krS m hTr A hsq hdegA n hn θ hθ).ky_liouville (K := K) _ hx (aeval ρ (toPoly zN)) hζ
    ⟨j, hjn⟩ (fun c ↦ deriv_algebraMap c) (T.keS_good m hM hk) (T.keS_constC m) cq hc0
    (GPoly.toPoly (T.MP m hTm) B) l _ hb _ _ hDR hRne hDoff hbP βq hβq' ν rr hres hj0 hbm sI c u hcd
    hu' v (T.krS_mem m hTr A hsq hdegA n hn θ hθ _ hv) heq Wt hWt0 _ hme hWo' hWz' W₀ hZ EWc hEWc E0 hE0
  -- the parametric equation
  have hA0 : T.evP m A ≠ 0 := by
    rw [← T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm)]
    exact fun h0 ↦ (T.krS m hTr A hsq hdegA n hn θ hθ).htr ⟨_, hsq.ne_zero, h0⟩
  have hMne : M ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
  have hM0 : toPoly M ≠ 0 := fun h ↦ hMne (by
    have := (CPoly.trim_eq_nil_iff M).mpr h; rwa [htrim] at this)
  have hρL : aeval ((ρ : T.F m) : L) (toPoly M) = 0 := by
    rw [show ((ρ : T.F m) : L) = algebraMap (T.F m) L ρ from rfl, aeval_algebraMap_apply, hρ,
      map_zero]
  have hρd : ((ρ : T.F m) : L)′ = 0 := MTower.deriv_root_rat _ _ hM0 hρL
  set wsc : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → List L := fun t ↦
    (List.range (M.length - 1)).map fun f ↦ algebraMap (T.F m) L (ee t) * ((ρ : T.F m) : L) ^ f with hwsc
  have hflat : (List.ofFn wsc).flatten.length = (List.ofFn colss).flatten.length := by
    simp only [List.length_flatten, List.map_ofFn]
    congr 1
    apply List.ext_getElem
    · simp <;> rfl
    · intro i h1 h2; simp [hwsc, hcl]
  refine T.prde_forward_listN (lv := lv) m n j hn hTr A hA0 θ hθ hspec _
    (extra ++ (List.ofFn colss).flatten) a ((T.mem_F_succ).mpr ha)
    ((wx.map fun w ↦ algebraMap (T.F m) L e0 * w) ++ (List.ofFn wsc).flatten)
    (by simp only [List.length_append, List.length_map, hwx, hflat]) ?_ ?_
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      rw [Derivation.leibniz, hwxc w' hw', deriv_algebraMap, he0]; simp
    · obtain ⟨lst, hl, hwl⟩ := List.mem_flatten.mp hw
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hwl
      rw [Derivation.leibniz, Derivation.leibniz_pow, hρd, deriv_algebraMap, hee t]; simp
  · have hy : (T.krS m hTr A hsq hdegA n hn θ hθ).y = θ := rfl
    rw [hy] at hae
    rw [hae, List.zipWith_append (by simp [hwx]), List.sum_append,
      zipWith_flatten_sum _ _ _ (by simp <;> rfl) (fun i h1 h2 ↦ by simp [hwsc, hcl])]
    have hx1 : (List.zipWith (fun w c ↦ w * T.ev (m + 1) c * θ ^ j)
        (wx.map fun w ↦ algebraMap (T.F m) L e0 * w) extra).sum =
        algebraMap (T.F m) L e0 * (((E0 ⟨j, hjn⟩ : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯) : L) *
          θ ^ j) := by
      rw [hE0j, List.zipWith_map_left, zipWith_sum_fin _ _ _ hwx, zipWith_sum_fin _ _ _ hwx,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hx2 : (List.zipWith (fun w c ↦ (List.zipWith (fun w c ↦ w * T.ev (m + 1) c * θ ^ j) w c).sum)
        (List.ofFn wsc) (List.ofFn colss)).sum = ∑ t, algebraMap (T.F m) L (ee t) *
          (((EWc t ⟨j, hjn⟩ : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯) : L) * θ ^ j) := by
      rw [zipWith_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [zipWith_range_sum _ _ _ _ _ (MO Fc ks (m + 1)).zero (hcl t), hEWj t, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      ring
    rw [hx1, hx2]
    ring_nf
    rfl

end MTower

end Curves.MT
