import RischTragerBronstein.Mixed.KXForwardPellD
import RischTragerBronstein.Mixed.KXPellDDecide

/-!
# Square roots over an exponential level with poles, a branch point above `t = 0`

`θ² = A(t)`, `t` an exponential level, `A ∈ Fₘ[t]` squarefree of odd degree with `A(0) = 0`
(`√(e³ˣ + x e²ˣ − x eˣ)/(eˣ − 2)`), the integrand `B θ/(tᵏ ∏ (t − c_q) Aˡ)` with simple poles
at the `c_q ≠ 0`. The solvers with poles (`kxe_norel`, `hnorel_multi`, `kxOK`) are written for
`A(0) ≠ 0`: two points `P±` above `t = 0`, the divisor `δ₀ = P₊ − P₋`, and relations
`N Δ + μ δ₀ ~ 0`. Here there is one point `P₀ = (0, 0)` above `t = 0`, and `t` has order 2 at
it.

* **`kxe_norel_br`**: `KXNoRel.kxe_norel` at a branch point. The core `kxm_core` (the residues
  at the poles, the bad set `t = 0`) asks nothing of `A(0)`; for each logarithm `w`,
  `w² t^{−ord_{P₀} w}` has the divisor `2 ∑ λ_k Δ_k` exactly, so the hypothesis is: no function
  has the divisor `N Δ_{k₀}`, `N > 0` — no term at `0`.
* **`hnorel_br`**: that hypothesis from a Manin certificate `CertD A g cs c_{q₀}` for the poles
  **alone** (`no_div_multi`).
* `kxOKq` (`kxOK` without `A(0) ≠ 0`), and `kx_cinjQ`, `kxK_neQ`, `kx_RneQ`, `kxm_poleQ`,
  `kxm_absQ`: the lemmas of `KXData.lean` with `kxOKq`, the same proofs (they use the facts at
  the poles only; the text is theirs).
* `kx_forward_constQ`: a Liouville form forces constant squared residues (`kx_forward_const`
  with `kxOKq`).
* `kx_forward_pellB`, `kx_not_elementary_pellB`; `kxPellBOK` (with its search `pellDFind`),
  `kxDecideBrD`, **`kxDecideBrD_correct`**: *not elementary* when a squared residue is not
  constant, or when the residues are constant and the certificate passes; no answer
  otherwise.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open HahnSeries LaurentSeries Classical

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

section BranchMain

variable (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X))
  (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
  (hgood : ∀ α : K, ¬ α = 0 → α′ ≠ ((Polynomial.C η * X).map (algebraMap C K)).eval α)
  (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
  {r nk : ℕ} (c β : Fin r → C) (hc : Function.Injective c) (hc0 : ∀ q, c q ≠ 0)
  (hβ : ∀ q, β q ≠ 0 ∧ β q ^ S.n = S.p.eval (c q)) (m : Fin r → ℕ) (cl : Fin r → Fin nk)
  (ρ : Fin nk → C)
  (P : C[X]) (l : ℕ) (b : L) (hb : b ∈ C⟮S.x⟯)
  (D : C[X]) (R : Fin r → C[X]) (hDR : ∀ q, D = (X - Polynomial.C (c q)) * R q)
  (hRne : ∀ q, (R q).eval (c q) ≠ 0)
  (hDoff : ∀ α : K, ¬ α = 0 → (∀ q, α ≠ algebraMap C K (c q)) → (D.map (algebraMap C K)).eval α ≠ 0)
  (hbP : b * aeval S.x (D * S.p ^ l) = aeval S.x P)
  (hres : ∀ q, P.eval (c q) * β q = m q * ρ (cl q) * ((Polynomial.C η * X).eval (c q) - (c q)′) *
    (R q * S.p ^ l).eval (c q))
  (hn2 : S.n = 2) (hp0 : S.p.eval 0 = 0)

include hx hK hgood hconstC hc hc0 hβ hb hDR hRne hDoff hbP hres hn2 hp0 in
/-- **No relation `N Δ_{k₀} ~ 0` ⇒ no Liouville form**, at a branch point above `x = 0`. -/
theorem kxe_norel_br (k0 : Fin nk) (hk0 : ∃ q, cl q = k0 ∧ m q ≠ 0)
    (hρ : ∀ e : Fin nk → ℚ, ∑ kk, (e kk : C) * ρ kk = 0 → ∀ kk, e kk = 0)
    (hnorel : ∀ f : C⟮S.x⟯⟮S.y⟯, f ≠ 0 → ∀ N : ℕ, 0 < N →
      ¬ ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        (S.ordAt K f α β' : ℚ) = N * dK c β m cl k0 (α, β'))
    (hbm : b * S.y ∈ C⟮S.x⟯⟮S.y⟯)
    {ι : Type*} (s : Finset ι) (cs u : ι → L) (hcs : ∀ i ∈ s, (cs i)′ = 0)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : b * S.y = v′ + ∑ i ∈ s, cs i * logDeriv (u i)) : False := by
  classical
  obtain ⟨k, d, w, hw, -, -, -, lam, hord, hsum⟩ :=
    S.kxm_core (K := K) (Polynomial.C η * X) hx hK (fun α ↦ α = 0) hgood hconstC c β hc
      (hbadc_of c hc0) hβ m cl ρ P l b hb D R hDR hRne hDoff hbP hres hn2 hbm s cs u hcs hu v hv heq
  set wj : Fin k → C⟮S.x⟯⟮S.y⟯ := fun j ↦ ⟨w j, (hw j j.2).1⟩ with hwj
  have hwj0 : ∀ j, wj j ≠ 0 := fun j h ↦ (hw j j.2).2 (congrArg Subtype.val h)
  -- the logarithms normalized at the point above `0`
  have hg : ∀ j : Fin k, ∃ g : C⟮S.x⟯⟮S.y⟯, g ≠ 0 ∧
      ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        (S.ordAt K g α β' : ℚ) = ∑ kk, (2 * lam kk j) * dK c β m cl kk (α, β') := fun j ↦ by
    have hxp : S.xE ^ (-(S.ordAt K (wj j) 0 0)) ≠ 0 := zpow_ne_zero _ S.xE_ne
    refine ⟨wj j ^ 2 * S.xE ^ (-(S.ordAt K (wj j) 0 0)),
      mul_ne_zero (pow_ne_zero _ (hwj0 j)) hxp, fun α β' hv ↦ ?_⟩
    rw [S.ordAt_mul hv (pow_ne_zero _ (hwj0 j)) hxp, S.ordAt_pow hv, S.ordAt_zpow hv,
      S.ordAt_xE α β' hv]
    by_cases hα : α = 0
    · subst hα
      have hβ' : β' = 0 := by
        rw [eval_zero_map, hp0, map_zero] at hv
        exact (pow_eq_zero_iff S.hn.ne').mp hv
      subst hβ'
      simp only [if_true, dK_zero c β hc0 m cl, mul_zero, Finset.sum_const_zero]
      rw [hn2]; push_cast; ring
    · have h1 : (S.ordAt K (wj j) α β' : ℚ) = ∑ kk, lam kk j * dK c β m cl kk (α, β') :=
        hord j j.2 α β' hv hα
      simp only [if_neg hα, mul_zero, add_zero]
      push_cast
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  choose g hg0 hgo using hg
  set M : Fin k → ℕ := fun _ ↦ 1 with hMdef
  have hM : ∀ j, 0 < M j := fun _ ↦ Nat.one_pos
  obtain ⟨φ, hφ⟩ := _root_.exists_sep_functional (ρ := ρ) hρ
  set t : Fin k → ℚ := fun j ↦ φ (d j) k0 with ht
  obtain ⟨Dn, hD0, A, hA⟩ := exists_int_mul (fun j ↦ t j / (2 * M j))
  set z := ∏ j, g j ^ A j with hz
  have hz0 : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hg0 j)
  have hcoef : ∀ kk, (∃ q, cl q = kk ∧ m q ≠ 0) →
      ∑ j : Fin k, (A j : ℚ) * (M j * (2 * lam kk j)) = if kk = k0 then (Dn : ℚ) else 0 := by
    intro kk hkk
    have hs := hsum kk hkk
    have hφs := congrArg (fun x ↦ φ x k0) hs
    simp only [map_sum, hφ kk] at hφs
    have e1 : ∑ j ∈ Finset.range k, (φ ((lam kk j : C) * d j)) k0 =
        ∑ j : Fin k, lam kk j * t j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (φ ((lam kk j : C) * d j)) k0)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Rat.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_apply, e1] at hφs
    simp only [Pi.single_apply] at hφs
    have e2 : ∀ j : Fin k, (A j : ℚ) * (M j * (2 * lam kk j)) = Dn * (lam kk j * t j) := fun j ↦ by
      have hMj : (M j : ℚ) ≠ 0 := by exact_mod_cast (hM j).ne'
      rw [hA j]; field_simp
    rw [Finset.sum_congr rfl fun j _ ↦ e2 j, ← Finset.mul_sum, hφs]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  have hordz : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      (S.ordAt K z α β' : ℚ) = Dn * dK c β m cl k0 (α, β') := by
    intro α β' hv
    rw [hz, S.ordAt_prod hv _ _ (fun j _ ↦ zpow_ne_zero _ (hg0 j))]
    push_cast
    simp only [S.ordAt_zpow hv, Int.cast_mul]
    have e2 : ∀ j : Fin k, (S.ordAt K (g j) α β' : ℚ) =
        ∑ kk, (M j * (2 * lam kk j)) * dK c β m cl kk (α, β') := fun j ↦ by
      rw [hgo j α β' hv]; simp [hMdef]
    simp only [e2, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single k0]
    · have := hcoef k0 hk0
      rw [if_pos rfl] at this
      rw [← this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · intro kk _ hkk
      by_cases hkk' : ∃ q, cl q = kk ∧ m q ≠ 0
      · have := hcoef kk hkk'
        rw [if_neg hkk] at this
        rw [show ∑ j : Fin k, (A j : ℚ) * ((M j * (2 * lam kk j)) * dK c β m cl kk (α, β')) =
          (∑ j : Fin k, (A j : ℚ) * (M j * (2 * lam kk j))) * dK c β m cl kk (α, β') by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring, this, zero_mul]
      · push Not at hkk'
        have hd0 : dK (K := K) c β m cl kk (α, β') = 0 := Finset.sum_eq_zero fun q _ ↦ by
          by_cases hq : cl q = kk
          · simp [mK, hq, hkk' q hq]
          · simp [mK, hq]
        simp [hd0]
    · simp
  exact hnorel z hz0 Dn hD0 hordz

end BranchMain

/-- **The hypothesis of `kxe_norel_br` from the Manin certificate for the poles alone.** -/
theorem hnorel_br (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree)
    {r nk : ℕ} (c β : Fin r → C) (hc : Function.Injective c)
    (hβ : ∀ q, β q ≠ 0 ∧ β q ^ S.n = S.p.eval (c q)) (m : Fin r → ℕ) (cl : Fin r → Fin nk)
    (k0 : Fin nk) (q0 : Fin r) (hq0 : cl q0 = k0) (hm0 : m q0 ≠ 0)
    (hcert : PellManin.CertD S.p g (List.ofFn c) (c q0)) :
    ∀ f : C⟮S.x⟯⟮S.y⟯, f ≠ 0 → ∀ N : ℕ, 0 < N →
      ¬ ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        (S.ordAt K f α β' : ℚ) = N * dK c β m cl k0 (α, β') := by
  intro f hf N hN hord
  refine S.no_div_multi (K := K) hK hn2 g hg hcop c (fun q ↦ algebraMap C K (β q)) hc
    (fun q ↦ ⟨(_root_.map_ne_zero _).mpr (hβ q).1, by
      rw [eval_map, eval₂_at_apply, ← (hβ q).2, map_pow, hn2]⟩)
    (fun q ↦ N * mK m cl k0 q) q0 ?_ hcert f hf (fun α β' hv ↦ ?_)
  · simp only [mK, hq0, ite_true]
    exact Nat.mul_pos hN (Nat.pos_of_ne_zero hm0)
  · apply Int.cast_injective (α := ℚ)
    rw [hord α β' hv]
    push_cast
    rw [dK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The checks of `kxOK` at the poles, without `A(0) ≠ 0`: the `c_q`, `R_q`, `A(c_q)`,
`B(c_q)` are non-zero. -/
def kxOKq (m : ℕ) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) : Bool :=
  (List.range cs.length).all fun q ↦
    !(MO Fc ks m).isZero (kqC Fc ks m cs q) &&
    !(MO Fc ks m).isZero (kxR Fc ks m A kt l cs q) &&
    !(MO Fc ks m).isZero (evalGC Fc ks m A (kqC Fc ks m cs q)) &&
    !(MO Fc ks m).isZero (evalGC Fc ks m B (kqC Fc ks m cs q))

/-- The abscissae of the certificate at a branch point: the poles alone. -/
def kxPellTsB (m : ℕ) (cs : List (LC m)) : List (LC m) :=
  List.ofFn fun q : Fin cs.length ↦ kqC Fc ks m cs q

/-- The certificate reading the pole `q₁`, with its search `pellDFind`. -/
def kxPellB1 (m : ℕ) (A : GPoly (LC m)) (cs : List (LC m)) (q1 : ℕ) : Bool :=
  match pellDFind Fc ks m A (degG (MO Fc ks m) A / 2)
      (kxPellTsB Fc ks m cs) (kqC Fc ks m cs q1) with
  | none => false
  | some p => pellDChk (MO Fc ks m) A (degG (MO Fc ks m) A / 2) (kxPellTsB Fc ks m cs)
      (kqC Fc ks m cs q1) p.1 p.2

/-- **The conditions of the Manin certificate at a branch point above `t = 0`**: `A(0) = 0`,
the checks at the poles, constant squared residues, and the certificate for the poles alone. -/
def kxPellBOK (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) : Bool :=
  (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) &&
  kxOKq Fc ks m A B kt l cs && kxConst Fc ks m g A B kt l cs &&
  kxRepOK Fc ks m g A B kt l cs &&
  degG (MO Fc ks m) A == 2 * (degG (MO Fc ks m) A / 2) + 1 &&
  (List.finRange cs.length).any fun q1 ↦
    kxMNm Fc ks m g A B kt l cs q1 != 0 && kxPellB1 Fc ks m A cs q1

/-- **The decider with poles at a branch point**: *not elementary* when a squared residue is
not constant (`kx_forward_constQ`, which asks nothing of `A(0)`) or when `kxPellBOK` passes, no
answer otherwise. -/
def kxDecideBrD (m : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) :
    Option Bool :=
  if kxOKq Fc ks m A B kt l cs && !kxConst Fc ks m g A B kt l cs then some false
  else if kxPellBOK Fc ks m g A B kt l cs then some false else none

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

section QFacts

variable [Fact (Irreducible (toPoly (fKc Fc)))]

lemma kxOKq_spec (m : ℕ) (hm : T.Tr m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hok : kxOKq Fc ks m A B kt l cs = true) :
    ∀ q < cs.length,
    (T.MP m hm).sem (kqC Fc ks m cs q) ≠ 0 ∧
    (T.MP m hm).sem (kxR Fc ks m A kt l cs q) ≠ 0 ∧
      (GPoly.toPoly (T.MP m hm) A).eval ((T.MP m hm).sem (kqC Fc ks m cs q)) ≠ 0 ∧
      (GPoly.toPoly (T.MP m hm) B).eval ((T.MP m hm).sem (kqC Fc ks m cs q)) ≠ 0 := by
  have ne : ∀ z : LC m, (MO Fc ks m).isZero z = false → (T.MP m hm).sem z ≠ 0 := fun z hz h0 ↦ by
    rw [← (T.MP m hm).isZero_iff] at h0; rw [h0] at hz; exact Bool.noConfusion hz
  intro q hq
  have h := List.all_eq_true.mp hok q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨ne _ h0, ne _ h1, ?_, ?_⟩
  · rw [← T.sem_evalGC m hm]; exact ne _ h2
  · rw [← T.sem_evalGC m hm]; exact ne _ h3

lemma kx_cinjQ (m : ℕ) (hTm : T.Tr m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hok : kxOKq Fc ks m A B kt l cs = true) :
    Function.Injective fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q) := by
  intro q q' hqq
  by_contra hne
  have h1 := ((T.kxOKq_spec m hTm A B kt l cs hok) q q.2).2.1
  rw [T.sem_kxR m hTm] at h1
  have hR : (T.MP m hTm).sem (evalGC Fc ks m (prodLinG Fc ks m (cs.eraseIdx q)) (kqC Fc ks m cs q))
      ≠ 0 := by
    rw [T.sem_evalGC m hTm]; exact left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have hz : (MO Fc ks m).isZero (evalGC Fc ks m (prodLinG Fc ks m (cs.eraseIdx q))
      (kqC Fc ks m cs q)) = false := by
    cases h : (MO Fc ks m).isZero (evalGC Fc ks m (prodLinG Fc ks m (cs.eraseIdx q))
      (kqC Fc ks m cs q))
    · rfl
    · exact absurd (((T.MP m hTm).isZero_iff _).mp h) hR
  have := T.eval_prodLin_erase_ne m hTm cs q q.2 hz q' q'.2 (fun h ↦ hne (Fin.ext h).symm)
  apply this
  simp only [kqC, List.getD_eq_getElem _ _ q'.2] at hqq ⊢
  rw [← hqq]

lemma kxK_neQ (m : ℕ) (hM : T.MixHyp (m + 1)) {g : LC m}
    (hk : ks m = .exp g) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hok : kxOKq Fc ks m A B kt l cs = true) (hcst : kxConst Fc ks m g A B kt l cs = true) (q : ℕ)
    (hq : q < cs.length) : kxK Fc ks m g A B kt l cs q ≠ 0 := by
  have hTm : T.Tr m := hM.tr.of_succ
  have hok' := (T.kxOKq_spec m hTm A B kt l cs hok) q hq
  have hQ := T.kxConst_spec m hTm g A B kt l cs hcst q hq
  rw [T.sem_kxQ m hTm] at hQ
  intro h0
  rw [h0, Rat.cast_zero, div_eq_zero_iff] at hQ
  have hd0 := T.kxD_ne m hM hk cs q hok'.1
  rcases hQ with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hok'.2.2.2 (pow_eq_zero_iff two_ne_zero |>.mp h2)
    · exact hok'.2.2.1 h2
  · exact mul_ne_zero hd0 hok'.2.1 (pow_eq_zero_iff two_ne_zero |>.mp h1)

/-- `R_q(c_q) ≠ 0` for the polynomial `R_q = xᵏ ∏_{q' ≠ q} (x − c_{q'})`. -/
lemma kx_RneQ (m : ℕ) (hTm : T.Tr m) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hok : kxOKq Fc ks m A B kt l cs = true) (q : Fin cs.length) :
    (X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
      ((T.MP m hTm).sem (kqC Fc ks m cs q)) ≠ 0 := fun h0 ↦ by
  have := ((T.kxOKq_spec m hTm A B kt l cs hok) q q.2).2.1
  rw [T.sem_kxR m hTm] at this
  rw [eval_mul, eval_pow, eval_X] at h0
  apply this
  rw [show (GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
      ((T.MP m hTm).sem (kqC Fc ks m cs q)) * (T.MP m hTm).sem (kqC Fc ks m cs q) ^ kt =
    (T.MP m hTm).sem (kqC Fc ks m cs q) ^ kt * (GPoly.toPoly (T.MP m hTm)
      (prodLinG Fc ks m (cs.eraseIdx q))).eval ((T.MP m hTm).sem (kqC Fc ks m cs q)) by ring, h0,
    zero_mul]

open Classical in
/-- **Forward, the squared residues are constant.** -/
theorem kx_forward_constQ (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOKq Fc ks m A B kt l cs = true)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) {ι : Type} (sI : Finset ι)
    (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i)) :
    kxConst Fc ks m g A B kt l cs = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  obtain ⟨hb, hby, hbm, hDR, hDoff, hbP⟩ :=
    T.kx_data m hTr A hsq hdegA θ hθ (by omega) B kt l cs hA0
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  refine T.kxConst_of m hTm g A B kt l cs fun q hq ↦ ?_
  have hok' := (T.kxOKq_spec m hTm A B kt l cs hok)
  have hp : S.p = Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hTm) A := rfl
  have hpc : ∀ q' : Fin cs.length, S.p.eval ((T.MP m hTm).sem (kqC Fc ks m cs q')) ≠ 0 := fun q' ↦ by
    rw [hp, eval_mul, eval_C, one_pow, one_mul]; exact (hok' q' q'.2).2.2.1
  have hbadc : ∀ q' : Fin cs.length,
      ¬ algebraMap (T.F m) (AlgebraicClosure (T.F m)) ((T.MP m hTm).sem (kqC Fc ks m cs q')) = 0 :=
    fun q' h0 ↦ (hok' q' q'.2).1 ((map_eq_zero_iff _ (algebraMap (T.F m) _).injective).mp h0)
  obtain ⟨ζ, hζ, hζe⟩ := S.kx_resid_const (K := AlgebraicClosure (T.F m))
    (Polynomial.C (T.val m g)′ * X)
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk) (fun c ↦ deriv_algebraMap c)
    (fun α ↦ α = 0) (T.kxS_good m MS.hyp hk) (T.keS_constC m)
    (fun q' : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q')) hbadc
    (Polynomial.C ((1 : T.F m) ^ (2 * l) / 1) * GPoly.toPoly (T.MP m hTm) B) l _ hb
    _ (fun q' ↦ X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q'))) hDR
    (T.kx_RneQ m hTm A B kt l cs hok) hDoff hbP hpc
    rfl hbm sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ hv) (by rw [hby]; exact heq) ⟨q, hq⟩
  have hQ : (T.MP m hTm).sem (kxQ Fc ks m g A B kt l cs q) = ζ := by
    rw [T.sem_kxQ m hTm, T.sem_kxD m hTm, T.sem_kxR m hTm, T.sem_eq_val m hTm g]
    simp only [hp, eval_mul, eval_C, one_pow, div_one, one_mul, eval_pow, eval_X] at hζe
    have hne : ((T.val m g)′ * (T.MP m hTm).sem (kqC Fc ks m cs q) -
        ((T.MP m hTm).sem (kqC Fc ks m cs q))′) *
        ((GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q))).eval
          ((T.MP m hTm).sem (kqC Fc ks m cs q)) * (T.MP m hTm).sem (kqC Fc ks m cs q) ^ kt *
        (GPoly.toPoly (T.MP m hTm) A).eval ((T.MP m hTm).sem (kqC Fc ks m cs q)) ^ l) ≠ 0 := by
      have h1 := (hok' q hq).2.1
      rw [T.sem_kxR m hTm] at h1
      have h2 := T.kxD_ne m MS.hyp hk cs q (hok' q hq).1
      rw [T.sem_kxD m hTm, T.sem_eq_val m hTm g] at h2
      exact mul_ne_zero h2 h1
    rw [div_eq_iff (pow_ne_zero 2 hne)]
    rw [hζe]
    ring
  rw [hQ, hζ]

end QFacts

section QPoles

variable [Fact (Irreducible (toPoly (fKc Fc)))]

open Classical in
/-- **The poles on `y² = A`**: `β_q = c_q μ_{T_q} (η c_q − c_q′) R_q / B(c_q)` with
`μ_T = ∏_{i ∈ T} √gᵢ` is a point over `c_q` where the residue is `m_q μ_{T_q} / M`. -/
theorem kxm_poleQ (m : ℕ) (hM : T.MixHyp (m + 1)) {g : LC m} (hk : ks m = .exp g)
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hok : kxOKq Fc ks m A B kt l cs = true) (hcst : kxConst Fc ks m g A B kt l cs = true)
    (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (rts : List (T.F m)) (hrl : rts.length = (kxGens Fc ks m g A B kt l cs).length)
    (hrs : ∀ i (hi : i < rts.length) (hi' : i < (kxGens Fc ks m g A B kt l cs).length),
      rts[i] ^ 2 = ((kxGens Fc ks m g A B kt l cs)[i] : T.F m)) (q : ℕ) (hq : q < cs.length) :
    let hm : T.Tr m := hM.tr.of_succ
    let μ := SqrtIndep.prodRoots rts (kxRep Fc ks m g A B kt l cs q).1
    let bq := ((kxRep Fc ks m g A B kt l cs q).2 : T.F m) * μ *
      ((T.MP m hm).sem (kxD Fc ks m g cs q) * (T.MP m hm).sem (kxR Fc ks m A kt l cs q) /
        (GPoly.toPoly (T.MP m hm) B).eval ((T.MP m hm).sem (kqC Fc ks m cs q)))
    μ ^ 2 = ((kxS Fc ks m g A B kt l cs (kxRep Fc ks m g A B kt l cs q).1 : ℚ) : T.F m) ∧ μ ≠ 0 ∧
      bq ≠ 0 ∧ bq ^ 2 = (GPoly.toPoly (T.MP m hm) A).eval ((T.MP m hm).sem (kqC Fc ks m cs q)) ∧
      (T.MP m hm).sem (kxBm Fc ks m g A B kt l cs q) = μ * bq ∧
      (GPoly.toPoly (T.MP m hm) B).eval ((T.MP m hm).sem (kqC Fc ks m cs q)) * bq =
        (kxMNm Fc ks m g A B kt l cs q : T.F m) * (μ / (kxDenM Fc ks m g A B kt l cs : T.F m)) *
          ((T.val m g)′ * (T.MP m hm).sem (kqC Fc ks m cs q) - ((T.MP m hm).sem (kqC Fc ks m cs q))′) *
          (T.MP m hm).sem (kxR Fc ks m A kt l cs q) := by
  intro hm μ bq
  obtain ⟨hTl, hκ, hc0⟩ := kxRep_spec m g A B kt l cs hrep q hq
  obtain ⟨hmi, hg0⟩ := kxGens_spec (Fc := Fc) (ks := ks) m g A B kt l cs
  have hok' := (T.kxOKq_spec m hm A B kt l cs hok) q hq
  have hQ := T.kxConst_spec m hm g A B kt l cs hcst q hq
  rw [T.sem_kxQ m hm] at hQ
  have hκ0 := T.kxK_neQ m hM hk A B kt l cs hok hcst q hq
  have hμ2 : μ ^ 2 = ((kxS Fc ks m g A B kt l cs (kxRep Fc ks m g A B kt l cs q).1 : ℚ) : T.F m) :=
    SqrtIndep.prodRoots_sq _ rts hrl hrs _
  have hS0 : kxS Fc ks m g A B kt l cs (kxRep Fc ks m g A B kt l cs q).1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hκ; exact hκ0 hκ
  have hμ0 : μ ≠ 0 := fun h0 ↦ hS0 (by
    have := hμ2; rw [h0, zero_pow two_ne_zero] at this; exact_mod_cast this.symm)
  have hcq0 : (kxRep Fc ks m g A B kt l cs q).2 ≠ 0 := by
    intro h0; rw [h0] at hκ; simp at hκ; exact hκ0 hκ
  have hd0 : (T.MP m hm).sem (kxD Fc ks m g cs q) ≠ 0 := T.kxD_ne m hM hk cs q hok'.1
  have hB0 := hok'.2.2.2
  have hR0 := hok'.2.1
  refine ⟨hμ2, hμ0, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hcq0) hμ0)
      (div_ne_zero (mul_ne_zero hd0 hR0) hB0)
  · have hκF : ((kxK Fc ks m g A B kt l cs q : ℚ) : T.F m) =
        ((kxRep Fc ks m g A B kt l cs q).2 : T.F m) ^ 2 * μ ^ 2 := by
      rw [hμ2, hκ]; push_cast; ring
    rw [hκF] at hQ
    simp only [bq]
    rw [show (((kxRep Fc ks m g A B kt l cs q).2 : T.F m) * μ * ((T.MP m hm).sem (kxD Fc ks m g cs q) *
      (T.MP m hm).sem (kxR Fc ks m A kt l cs q) / (GPoly.toPoly (T.MP m hm) B).eval
        ((T.MP m hm).sem (kqC Fc ks m cs q)))) ^ 2 = (((kxRep Fc ks m g A B kt l cs q).2 : T.F m) ^ 2 *
          μ ^ 2) * ((T.MP m hm).sem (kxD Fc ks m g cs q) * (T.MP m hm).sem (kxR Fc ks m A kt l cs q)) ^ 2 /
          (GPoly.toPoly (T.MP m hm) B).eval ((T.MP m hm).sem (kqC Fc ks m cs q)) ^ 2 by ring, ← hQ]
    field_simp
  · rw [T.sem_kxBm m hm]
    push_cast
    rw [← hμ2]
    simp only [bq]
    ring
  · have hDen : (kxDenM Fc ks m g A B kt l cs : T.F m) ≠ 0 := by
      exact_mod_cast (kxDenM_pos (Fc := Fc) (ks := ks) m g A B kt l cs).ne'
    rw [show (kxMNm Fc ks m g A B kt l cs q : T.F m) = ((kxMNm Fc ks m g A B kt l cs q : ℚ) : T.F m) by
      push_cast; rfl, kxMNm_eq m g A B kt l cs q hq hc0, ← T.sem_eq_val m hm g, ← T.sem_kxD m hm]
    simp only [bq]
    push_cast
    field_simp

end QPoles

section QAbs

variable [Fact (Irreducible (toPoly (fKc Fc)))]

open Classical in
/-- **The hypotheses of the multi-class Liouville theorems** on `y² = A`, `y = θ`. -/
theorem kxm_absQ (m : ℕ) (hM : T.MixHyp (m + 1)) {g : LC m} (hk : ks m = .exp g)
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hok : kxOKq Fc ks m A B kt l cs = true) (hcst : kxConst Fc ks m g A B kt l cs = true)
    (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (rts : List (T.F m)) (hrl : rts.length = (kxGens Fc ks m g A B kt l cs).length)
    (hrs : ∀ i (hi : i < rts.length) (hi' : i < (kxGens Fc ks m g A B kt l cs).length),
      rts[i] ^ 2 = ((kxGens Fc ks m g A B kt l cs)[i] : T.F m)) :
    let hm : T.Tr m := hM.tr.of_succ
    let β : Fin cs.length → T.F m := fun q ↦ ((kxRep Fc ks m g A B kt l cs q).2 : T.F m) *
      SqrtIndep.prodRoots rts (kxRep Fc ks m g A B kt l cs q).1 *
      ((T.MP m hm).sem (kxD Fc ks m g cs q) * (T.MP m hm).sem (kxR Fc ks m A kt l cs q) /
        (GPoly.toPoly (T.MP m hm) B).eval ((T.MP m hm).sem (kqC Fc ks m cs q)))
    let ρ : Fin (kxCls Fc ks m g A B kt l cs).length → T.F m := fun k ↦
      SqrtIndep.prodRoots rts (kxCls Fc ks m g A B kt l cs)[(k : ℕ)] / (kxDenM Fc ks m g A B kt l cs : T.F m)
    let p := Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hm) A
    (∀ q : Fin cs.length, β q ≠ 0 ∧ β q ^ 2 = p.eval ((T.MP m hm).sem (kqC Fc ks m cs q))) ∧
      (∀ q : Fin cs.length, (Polynomial.C ((1 : T.F m) ^ (2 * l) / 1) * GPoly.toPoly (T.MP m hm) B).eval
          ((T.MP m hm).sem (kqC Fc ks m cs q)) * β q =
        (kxMNm Fc ks m g A B kt l cs q : T.F m) * ρ (kxCl m g A B kt l cs q) *
          ((Polynomial.C (T.val m g)′ * X).eval ((T.MP m hm).sem (kqC Fc ks m cs q)) -
            ((T.MP m hm).sem (kqC Fc ks m cs q))′) *
          (X ^ kt * GPoly.toPoly (T.MP m hm) (prodLinG Fc ks m (cs.eraseIdx q)) * p ^ l).eval
            ((T.MP m hm).sem (kqC Fc ks m cs q))) ∧
      (∀ e : Fin (kxCls Fc ks m g A B kt l cs).length → ℚ, ∑ kk, (e kk : T.F m) * ρ kk = 0 →
        ∀ kk, e kk = 0) := by
  intro hm β ρ p
  have hp : ∀ z, p.eval z = (GPoly.toPoly (T.MP m hm) A).eval z := fun z ↦ by
    simp [p]
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun e he ↦ ?_⟩
  · have hP := T.kxm_poleQ m hM hk A B kt l cs hok hcst hrep rts hrl hrs q q.2
    exact ⟨hP.2.2.1, by rw [hp]; exact hP.2.2.2.1⟩
  · have hP := T.kxm_poleQ m hM hk A B kt l cs hok hcst hrep rts hrl hrs q q.2
    have hρq : ρ (kxCl m g A B kt l cs q) = SqrtIndep.prodRoots rts (kxRep Fc ks m g A B kt l cs q).1 /
        (kxDenM Fc ks m g A B kt l cs : T.F m) := by
      simp only [ρ]; rw [kxCls_get_kxCl]
    have h5 := hP.2.2.2.2.2
    have hR : (X ^ kt * GPoly.toPoly (T.MP m hm) (prodLinG Fc ks m (cs.eraseIdx q)) * p ^ l).eval
        ((T.MP m hm).sem (kqC Fc ks m cs q)) = (T.MP m hm).sem (kxR Fc ks m A kt l cs q) := by
      simp only [eval_mul, eval_pow, eval_X, hp]
      rw [T.sem_kxR m hm]; ring
    rw [hρq, hR]
    simp only [eval_mul, eval_C, eval_X, one_pow, div_one, one_mul]
    exact h5
  · have hDen : (kxDenM Fc ks m g A B kt l cs : T.F m) ≠ 0 := by
      exact_mod_cast (kxDenM_pos (Fc := Fc) (ks := ks) m g A B kt l cs).ne'
    have he' : ∑ kk, (e kk : T.F m) * SqrtIndep.prodRoots rts (kxCls Fc ks m g A B kt l cs)[(kk : ℕ)] = 0 := by
      have : ∑ kk, (e kk : T.F m) * ρ kk =
          (∑ kk, (e kk : T.F m) * SqrtIndep.prodRoots rts (kxCls Fc ks m g A B kt l cs)[(kk : ℕ)]) /
            (kxDenM Fc ks m g A B kt l cs : T.F m) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun kk _ ↦ by simp only [ρ]; ring
      rw [this, div_eq_zero_iff] at he
      exact he.resolve_right hDen
    obtain ⟨hmi, hg0⟩ := kxGens_spec (Fc := Fc) (ks := ks) m g A B kt l cs
    refine SqrtIndep.prodRoots_indep _ rts hrl hrs hmi (fun kk ↦ (kxCls Fc ks m g A B kt l cs)[(kk : ℕ)])
      (fun kk ↦ ?_) (fun i j hij ↦ Fin.ext ((kxCls_nodup m g A B kt l cs).getElem_inj_iff.mp hij)) e he'
    obtain ⟨q, hq, hqT⟩ := kxCls_mem_rep (Fc := Fc) (ks := ks) m g A B kt l cs _ (List.getElem_mem _)
    rw [← hqT, hrl]
    exact (kxRep_spec (Fc := Fc) (ks := ks) m g A B kt l cs hrep q hq).1

end QAbs

variable [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 2000000 in
-- the set-up of `kx_forward_pellD`
open Classical in
/-- **Forward at a branch point, by the Manin certificate for the poles**: no Liouville form
when `A(0) = 0`. -/
theorem kx_forward_pellB (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOKq Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A = 2 * gg + 1) (hTm : T.Tr m)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (hcert : PellManin.CertD (GPoly.toPoly (T.MP m hTm) A) gg
      (List.ofFn fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q))
      ((T.MP m hTm).sem (kqC Fc ks m cs q1)))
    (θ : L) (hθ : θ ^ 2 = T.evP m A) {ι : Type} (sI : Finset ι)
    (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i))
    (rts : List L) (hrl : rts.length = (kxGens Fc ks m g A B kt l cs).length)
    (hrts : ∀ i (hi : i < rts.length) (hi' : i < (kxGens Fc ks m g A B kt l cs).length),
      rts[i] ^ 2 = ((kxGens Fc ks m g A B kt l cs)[i] : L) ∧ rts[i]′ = 0) : False := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hcopA : Nat.Coprime 2 (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hcop
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  obtain ⟨rtsF, hFl, hFv⟩ := T.roots_F m rts (fun i hi ↦ (hrts i hi (by omega)).2)
  have hrlF : rtsF.length = (kxGens Fc ks m g A B kt l cs).length := by rw [hFl, hrl]
  have hrsF : ∀ i (hi : i < rtsF.length) (hi' : i < (kxGens Fc ks m g A B kt l cs).length),
      rtsF[i] ^ 2 = ((kxGens Fc ks m g A B kt l cs)[i] : T.F m) := fun i hi hi' ↦ Subtype.ext (by
    rw [IntermediateField.coe_pow, hFv i hi (by omega), (hrts i (by omega) hi').1]; simp)
  obtain ⟨hb, hby, hbm, hDR, hDoff, hbP⟩ :=
    T.kx_data m hTr A hsq hdegA θ hθ (by omega) B kt l cs hA0
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  have hok0 := T.kxOKq_spec m hTm A B kt l cs hok
  have hc0 : ∀ q : Fin cs.length, (T.MP m hTm).sem (kqC Fc ks m cs q) ≠ 0 := fun q ↦
    (hok0 q q.2).1
  have hRne := T.kx_RneQ m hTm A B kt l cs hok
  have hcinj := T.kx_cinjQ m hTm A B kt l cs hok
  have hcopS := T.keS_cop m hTr A hsq hdegA θ hθ 1 one_ne_zero hcopA
  obtain ⟨hβ, hres, hρ⟩ := T.kxm_absQ m MS.hyp hk A B kt l cs hok hcst hrep rtsF hrlF hrsF
  set k : Fin (kxCls Fc ks m g A B kt l cs).length := kxCl m g A B kt l cs q1 with hkdef
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := by
    change Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m hTm) A = _
    rw [one_pow, map_one, one_mul]
  have hp0 : S.p.eval 0 = 0 := by
    rw [hSp, T.toPoly_eval_zero m hTm]
    exact ((T.MP m hTm).isZero_iff _).mp ha0
  have hgS : S.p.natDegree = 2 * gg + 1 := by rw [hSp, hdeg1, hgg]
  have hnorel := S.hnorel_br (K := AlgebraicClosure (T.F m)) (fun c ↦ deriv_algebraMap c) rfl gg
    hgS hcopS (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs)
    k q1 rfl hmq1 (by rw [hSp]; exact hcert)
  exact S.kxe_norel_br (K := (AlgebraicClosure (T.F m))) (T.val m g)′
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk) (fun c ↦ deriv_algebraMap c)
    (T.kxS_good m MS.hyp hk) (T.keS_constC m)
    (fun q : Fin cs.length ↦ (T.MP m hTm).sem (kqC Fc ks m cs q)) _ hcinj hc0
    (fun q ↦ ⟨(hβ q).1, (hβ q).2⟩) (fun q ↦ kxMNm Fc ks m g A B kt l cs q) (kxCl m g A B kt l cs) _
    (Polynomial.C ((1 : T.F m) ^ (2 * l) / 1) * GPoly.toPoly (T.MP m hTm) B) l _ hb
    _ (fun q' ↦ X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q'))) hDR hRne
    hDoff hbP hres rfl hp0 k ⟨q1, rfl, hmq1⟩ hρ hnorel hbm sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m hTr A hsq hdegA θ hθ 1 one_ne_zero _ hv) (by rw [hby]; exact heq)

open Classical in
/-- **Not elementary at a branch point, by the Manin certificate for the poles**, when the
certificate holds in every realization of the tower. -/
theorem kx_not_elementary_pellB (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (hok : kxOKq Fc ks m A B kt l cs = true)
    (hcst : kxConst Fc ks m g A B kt l cs = true) (hrep : kxRepOK Fc ks m g A B kt l cs = true)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A = 2 * gg + 1)
    (q1 : Fin cs.length) (hmq1 : kxMNm Fc ks m g A B kt l cs q1 ≠ 0)
    (HP : ∀ (E : Type u) [Field E] [Differential E] [CharZero E]
      (TE : MTower Fc ks (constants E) E) (_ : TE.n = m + 1) (hTm : TE.Tr m),
      PellManin.CertD (GPoly.toPoly (TE.MP m hTm) A) gg
        (List.ofFn fun q : Fin cs.length ↦ (TE.MP m hTm).sem (kqC Fc ks m cs q))
        ((TE.MP m hTm).sem (kqC Fc ks m cs q1))) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  have hg0 := (kxGens_spec (Fc := Fc) (ks := ks) m g A B kt l cs).2
  intro hf
  obtain ⟨E, _, _, _, TE, θE, rts, ι, sI, c, u, v, hTEn, hθE, hrl, hrts, hcd, hu, hv, heq⟩ :=
    T.kqm_lift m hn A θ hθ hgen _ hf _ hg0
  have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTmE : TE.Tr m := MSE.hyp.tr.of_succ
  exact TE.kx_forward_pellB hmon hdeg m hTEn hc hk A hsqc hdegpos hcop ha0 B kt l cs hok hcst
    hrep gg hgg hTmE q1 hmq1 (HP E TE hTEn hTmE) θE hθE sI c u hcd hu v hv heq rts hrl hrts

/-- **A passed `kxPellBOK` proves non-elementarity.** -/
theorem kxPellBOK_not_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (h : kxPellBOK Fc ks m g A B kt l cs = true) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) := by
  simp only [kxPellBOK, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨ha0, hokx⟩, hcst⟩, hrep⟩, hgg⟩, q1, -, hm1, hpell⟩ := h
  unfold kxPellB1 at hpell
  split at hpell
  · cases hpell
  rename_i p hp
  refine T.kx_not_elementary_pellB hmon hdeg m hn hc hk A hsqc hdegpos hcop ha0 θ hθ hgen B kt l
    cs hokx hcst hrep _ hgg q1 hm1 (fun E _ _ _ TE _ hTm ↦ ?_)
  have := pellDChk_sound (TE.MP m hTm) A _ _ _ p.1 p.2 hpell
  rw [kxPellTsB, List.map_ofFn] at this
  exact this

/-- **Every answer of `kxDecideBrD` is correct.** -/
theorem kxDecideBrD_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m}
    (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime 2 (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (b : Bool)
    (hdec : kxDecideBrD Fc ks m g A B kt l cs = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ) ↔
      b = true := by
  unfold kxDecideBrD at hdec
  split_ifs at hdec with h1 hok
  · cases hdec
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    refine iff_of_false (fun hf ↦ ?_) (by decide)
    obtain ⟨E, _, _, _, TE, θE, rts, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.kqm_lift m hn A θ hθ hgen _ hf [] (by simp)
    have := TE.kx_forward_constQ hmon hdeg m hTEn hc hk A hsqc hdegpos hcop B kt l cs h1.1 θE
      hθE sI c u hcd hu v hv heq
    rw [h1.2] at this
    cases this
  · cases hdec
    exact iff_of_false (T.kxPellBOK_not_elementary hmon hdeg m hn hc hk A hsqc hdegpos hcop θ hθ
      hgen B kt l cs hok) (by decide)

end MTower

end Curves.MT
