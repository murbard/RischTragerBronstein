import RischTragerBronstein.Rational.LogToReal
import RischTragerBronstein.Rational.PartialFractions

/-!
# LogToReal without `i` in the field, and the logarithmic part of the rational integrator

* `rd_of_rootSum`: `logToReal_spec` needs a square root `I` of `−1` in the field (to speak of the
  roots).  A differential field `E` of characteristic zero has a finite differential extension
  with such an element (`E[X]/(X² + 1)`'s splitting field, Mathlib's
  `differentialFiniteDimensional`), and the formal derivative `rd` of the real form is the image
  of an element of `E`.  Hence: an element `y ∈ E` that equals the sum over the roots in every
  differential extension of `E` with a square root of `−1` is `rd ι x L`.  This is the lemma a
  Rothstein–Trager / Lazard–Rioboo–Trager certificate plugs into.

* `pole_logToReal`: for the form of the library's rational integrator
  (`CPoly.integrateRational`: `∑_{s(α) = 0} r(α)/s′(α) · log(x − α)`, `s` squarefree,
  `deg r < deg s`; the term `poleTerm r s`), no certificate is needed: by partial fractions
  (`partial_fractions_logDeriv_explicit`), `r(x)/s(x) = rd ι x L`, in `E`, for `L` the real form
  computed by `logToReal` from a factorization `FacOK s lc as uvs` of `s` over `K`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace CPoly

namespace LTA

universe u v

variable {K : Type v} [Field K] [DecidableEq K]

section Map

variable {E : Type*} [Field E] [Differential E] {E' : Type*} [Field E'] [Differential E']
  [Algebra E E'] [DifferentialAlgebra E E'] (ι : K →+* E) (x : E)

lemma ev_map (p : CPoly K) :
    ev (evx ((algebraMap E E').comp ι) (algebraMap E E' x)) p =
      algebraMap E E' (ev (evx ι x) p) := by
  simp only [ev, Polynomial.coe_eval₂RingHom]
  exact (Polynomial.hom_eval₂ _ _ _ _).symm

lemma atanDeriv_map (ws : List (CPoly K)) :
    atanDeriv (evx ((algebraMap E E').comp ι) (algebraMap E E' x)) ws =
      algebraMap E E' (atanDeriv (evx ι x) ws) := by
  unfold atanDeriv
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp, ev_map, deriv_algebraMap, map_div₀, map_mul, map_add, map_pow,
    map_one, map_ofNat]

lemma rdPair_map (p : RealPair K) :
    rdPair ((algebraMap E E').comp ι) (algebraMap E E' x) p =
      algebraMap E E' (rdPair ι x p) := by
  simp only [rdPair, ev_map, atanDeriv_map, deriv_algebraMap, map_div₀, map_mul, map_add,
    RingHom.comp_apply]

lemma rd_map (L : RealLog K) :
    rd ((algebraMap E E').comp ι) (algebraMap E E' x) L = algebraMap E E' (rd ι x L) := by
  simp only [rd, map_add, map_list_sum, List.map_map]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro l _
    simp only [Function.comp, ev_map, deriv_algebraMap, map_div₀, map_mul, RingHom.comp_apply]
  · congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, rdPair_map]

lemma PairsOK_map {L : RealLog K} (h : PairsOK ι x L) :
    PairsOK ((algebraMap E E').comp ι) (algebraMap E E' x) L := by
  intro p hp
  obtain ⟨h1, h2⟩ := h p hp
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [ev_map]
    exact (_root_.map_ne_zero _).mpr h1
  · rw [ev_map]
    have := (_root_.map_ne_zero (algebraMap E E')).mpr (h2 w hw)
    simpa only [map_add, map_one, map_pow] using this

end Map

/-- **Descent**: two elements of a differential field `E` of characteristic zero that are equal
in every differential extension of `E` with a square root of `−1` are equal. -/
theorem eq_of_forall_ext {E : Type u} [Field E] [CharZero E] [Differential E] (y z : E)
    (h : ∀ (E' : Type u) [Field E'] [CharZero E'] [Differential E'] [Algebra E E']
      [DifferentialAlgebra E E'] (I : E'), I * I = -1 →
      algebraMap E E' y = algebraMap E E' z) : y = z := by
  let p : E[X] := X ^ 2 + C 1
  let E' := p.SplittingField
  let _ : Differential E' := differentialFiniteDimensional E E'
  have : DifferentialAlgebra E E' := differentialAlgebraFiniteDimensional
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨I, hI⟩ := Splits.exists_eval_eq_zero (SplittingField.splits p) (by
    rw [degree_map, degree_X_pow_add_C (by norm_num)]
    norm_num)
  have hI2 : I * I = -1 := by
    simp only [p, eval_map, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, map_one] at hI
    linear_combination hI
  exact (algebraMap E E').injective (h E' I hI2)

/-- **The real form in a field without `i`.**  If `y ∈ E` is the sum over the roots of `Q` of
`c(α) S(α, x)′/S(α, x)` in every differential extension of `E` that has a square root of `−1`,
then `y` is the formal derivative of the real form. -/
theorem rd_of_rootSum {E : Type u} [Field E] [CharZero E] [Differential E] (ι : K →+* E) (x : E)
    (T : LogTerm K) (as : List K) (uvs : List (K × K)) (L : RealLog K)
    (h : logToReal T as uvs = some L) (lc : K) (hfac : FacOK T.Q lc as uvs)
    (hok : PairsOK ι x L) (y : E)
    (hy : ∀ (E' : Type u) [Field E'] [CharZero E'] [Differential E'] [Algebra E E']
      [DifferentialAlgebra E E'] (I : E'), I * I = -1 →
      rootSum ((algebraMap E E').comp ι) (algebraMap E E' x) T = algebraMap E E' y) :
    y = rd ι x L := by
  refine eq_of_forall_ext _ _ fun E' _ _ _ _ _ I hI ↦ ?_
  rw [← hy E' I hI, logToReal_spec _ _ T as uvs L h lc hfac I hI (PairsOK_map ι x hok), rd_map]

/-- A term of a logarithmic part with the roots of its polynomial `Q`. -/
structure RTItem (K : Type*) where
  /-- the term `∑_{Q(α) = 0} c(α) log S(α, x)` -/
  T : LogTerm K
  /-- the leading coefficient of `Q` -/
  lc : K
  /-- the roots of `Q` in `K` -/
  as : List K
  /-- the pairs `(u, v)`: the factors `(z − u)² + v²` of `Q` -/
  uvs : List (K × K)
deriving Repr

/-- The real forms of a list of terms. -/
def logToRealList : List (RTItem K) → Option (List (RealLog K))
  | [] => some []
  | it :: l => (logToReal it.T it.as it.uvs).bind fun L ↦ (logToRealList l).map fun Ls ↦ L :: Ls

lemma logToRealList_spec {F : Type*} [Field F] [CharZero F] [Differential F] (ι : K →+* F)
    (x : F) (I : F) (hI : I * I = -1) :
    ∀ (items : List (RTItem K)) (Ls : List (RealLog K)), logToRealList items = some Ls →
      (∀ it ∈ items, FacOK it.T.Q it.lc it.as it.uvs) → (∀ L ∈ Ls, PairsOK ι x L) →
      (items.map fun it ↦ rootSum ι x it.T).sum = (Ls.map (rd ι x)).sum
  | [], Ls, h, _, _ => by
    obtain rfl := Option.some.inj h
    simp
  | it :: l, Ls, h, hfac, hok => by
    rw [logToRealList] at h
    obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Ls', hLs', rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := logToReal_spec ι x it.T it.as it.uvs L hL it.lc (hfac it List.mem_cons_self) I hI
      (hok L List.mem_cons_self)
    have h2 := logToRealList_spec ι x I hI l Ls' hLs'
      (fun j hj ↦ hfac j (List.mem_cons_of_mem _ hj)) (fun M hM ↦ hok M (List.mem_cons_of_mem _ hM))
    simp only [List.map_cons, List.sum_cons, h1, h2]

/-- **The real form of a whole logarithmic part, in a field without `i`**: the statement a
Rothstein–Trager / Lazard–Rioboo–Trager certificate `(Qᵢ, Sᵢ)` plugs into. -/
theorem rd_of_rootSum_list {E : Type u} [Field E] [CharZero E] [Differential E] (ι : K →+* E)
    (x : E) (items : List (RTItem K)) (Ls : List (RealLog K))
    (h : logToRealList items = some Ls)
    (hfac : ∀ it ∈ items, FacOK it.T.Q it.lc it.as it.uvs) (hok : ∀ L ∈ Ls, PairsOK ι x L)
    (y : E)
    (hy : ∀ (E' : Type u) [Field E'] [CharZero E'] [Differential E'] [Algebra E E']
      [DifferentialAlgebra E E'] (I : E'), I * I = -1 →
      (items.map fun it ↦ rootSum ((algebraMap E E').comp ι) (algebraMap E E' x) it.T).sum =
        algebraMap E E' y) :
    y = (Ls.map (rd ι x)).sum := by
  refine eq_of_forall_ext _ _ fun E' _ _ _ _ _ I hI ↦ ?_
  rw [← hy E' I hI, logToRealList_spec _ _ I hI items Ls h hfac
    (fun L hL ↦ PairsOK_map ι x (hok L hL)), map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro L _
  simp only [Function.comp, rd_map]

/-- The term `∑_{s(α) = 0} r(α)/s′(α) · log(x − α)` of the rational integrator. -/
def poleTerm (r s : CPoly K) : LogTerm K := ⟨s, r, deriv s, [[0, -1], [1]]⟩

/-- **Partial fractions**: in a field where `s` has the roots of `FacOK`, the sum over the roots
of `poleTerm r s` is `r(x)/s(x)`. -/
theorem pole_rootSum [CharZero K] {E' : Type*} [Field E'] [CharZero E'] [Differential E']
    (ι : K →+* E') (hι : ∀ k, (ι k)′ = 0) (x : E') (hx : x′ = 1) (r s : CPoly K)
    (hsq : Squarefree (toPoly s)) (hdeg : (toPoly r).degree < (toPoly s).degree)
    (lc : K) (as : List K) (uvs : List (K × K)) (hfac : FacOK s lc as uvs)
    (I : E') (hI : I * I = -1) :
    rootSum ι x (poleTerm r s) = eval₂ ι x (toPoly r) / eval₂ ι x (toPoly s) := by
  classical
  let _ : Algebra K E' := ι.toAlgebra
  have hF : ∀ a : K, algebraMap K E' a ∈ constants E' := fun a ↦ by
    rw [mem_constants]
    exact hι a
  have hsplit : ((toPoly s).map (algebraMap K E')).Splits := by
    change ((toPoly s).map ι).Splits
    rw [fac_map ι hfac I hI]
    refine Splits.mul (Splits.C _) (Splits.listProd fun f hf ↦ ?_)
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hf
    exact Splits.X_sub_C a
  have hsep : (toPoly s).Separable := PerfectField.separable_iff_squarefree.mpr hsq
  obtain ⟨-, hpf⟩ := partial_fractions_logDeriv_explicit hF x hx (toPoly r) (toPoly s) hsep
    hsplit hdeg
  have hnodup : ((toPoly s).map ι).roots.Nodup := nodup_roots hsep.map
  rw [rootSum]
  change _ = aeval x (toPoly r) / aeval x (toPoly s)
  rw [hpf, Finset.sum_eq_multiset_sum, Multiset.toFinset_val]
  change _ = (Multiset.map _ ((toPoly s).map ι).roots.dedup).sum
  rw [hnodup.dedup]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  have hS : SAt ι x α ([[0, -1], [1]] : List (CPoly K)) = x - α := by
    simp [SAt, toPoly]
    ring
  simp only [termAt, poleTerm, hS, toPoly_deriv, logDeriv]
  rfl

/-- **The logarithmic part of the rational integrator in real form**: `r(x)/s(x)` is the formal
derivative of `logToReal (poleTerm r s) as uvs`, in every differential field `E` of
characteristic zero (with or without `i`) with `x′ = 1` over the constants `ι K`. -/
theorem pole_logToReal [CharZero K] {E : Type u} [Field E] [CharZero E] [Differential E]
    (ι : K →+* E) (hι : ∀ k, (ι k)′ = 0) (x : E) (hx : x′ = 1) (r s : CPoly K)
    (hsq : Squarefree (toPoly s)) (hdeg : (toPoly r).degree < (toPoly s).degree)
    (lc : K) (as : List K) (uvs : List (K × K)) (hfac : FacOK s lc as uvs) (L : RealLog K)
    (h : logToReal (poleTerm r s) as uvs = some L) (hok : PairsOK ι x L) :
    ev (evx ι x) r / ev (evx ι x) s = rd ι x L := by
  refine rd_of_rootSum ι x (poleTerm r s) as uvs L h lc hfac hok _ ?_
  intro E' _ _ _ _ _ I hI
  rw [pole_rootSum ((algebraMap E E').comp ι) (fun k ↦ by
      rw [RingHom.comp_apply, deriv_algebraMap, hι, map_zero]) (algebraMap E E' x)
    (by rw [deriv_algebraMap, hx, map_one]) r s hsq hdeg lc as uvs hfac I hI, map_div₀]
  simp only [ev, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]

end LTA

end CPoly
