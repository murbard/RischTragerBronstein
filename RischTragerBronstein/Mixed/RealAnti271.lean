import RischTragerBronstein.Mixed.Unified
import RischTragerBronstein.Computable.RationalComplete
import RischTragerBronstein.Rational.LogToRealDescent

/-!
# Real antiderivatives of rational functions: logarithms and arctangents (a271, G9)

`integrateRationalReal κ A D lc as uvs` is an antiderivative of `A/D ∈ ℚ(x)` as an expression
`UE` with `log` and `atan` nodes and no `i`:

  `gn/gd + Q + ∑_a c_a · log(x − a) + ∑_{(u,v)} (U · log(A² + B²) + V · ∑_w 2·atan(w))`.

The data: Hermite reduction and the polynomial part by the library's `CPoly.integrateRational`
(`A/D = (gn/gd + Q)′ + r/s`, `s` squarefree, a theorem), then `LTA.logToReal` on the term
`∑_{s(α)=0} r(α)/s′(α) log(x − α)`, given the roots of `s`: a field of constants `K ⊇ ℚ`
(computable, with a writing `κ : K → UE` of its elements as expressions), the roots `a ∈ as` of
`s` in `K` and the pairs `(u, v) ∈ uvs` with `s = lc ∏ (x − a) ∏ ((x − u)² + v²)`.  This
factorization is checked (`LTA.facCheck`); nothing else is: there is no differentiation of the
answer.

`integrateRationalReal_spec`: in every differential field `E` of characteristic zero with
`x′ = 1`, values `ρ` realizing the nodes of the answer `F` (`UE.Realizes`: the logarithms and
arctangents have their derivatives, their arguments are admissible) and a homomorphism
`ι : K → E` into the constants that gives the values of the expressions `κ k`,

  `(UE.val x ρ F)′ = A(x)/D(x)`.

`integrateRealQ` is the case `K = ℚ` (no hypothesis on `κ`, `ι`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Uni

namespace RA271

open CPoly CPoly.LTA UE

/-- A sum of expressions. -/
def sumUE : List UE → UE
  | [] => .cst 0
  | a :: l => .add a (sumUE l)

section Defs

variable {K : Type*} (κ : K → UE)

/-- A polynomial over `K` as an expression (Horner). -/
def polyUE : CPoly K → UE
  | [] => .cst 0
  | c :: p => .add (κ c) (.mul .x (polyUE p))

/-- `c · log S`. -/
def logTermUE (l : K × CPoly K) : UE := .mul (κ l.1) (.log (polyUE κ l.2))

/-- `2 · atan w`. -/
def atanTermUE (w : CPoly K) : UE := .mul (.cst 2) (.atan (polyUE κ w))

/-- `U · log N + V · ∑ 2·atan(w)`. -/
def pairUE (p : RealPair K) : UE :=
  .add (.mul (κ p.U) (.log (polyUE κ p.N))) (.mul (κ p.V) (sumUE (p.ws.map (atanTermUE κ))))

/-- A real logarithmic part as an expression. -/
def logUE (L : RealLog K) : UE :=
  .add (sumUE (L.logs.map (logTermUE κ))) (sumUE (L.pairs.map (pairUE κ)))

end Defs

/-- The rational part `gn/gd + Q`. -/
def ratUE (I : RationalIntegral ℚ) : UE :=
  .add (.mul (polyUE UE.cst I.gn) (.inv (polyUE UE.cst I.gd))) (polyUE UE.cst I.Q)

/-- A polynomial over `ℚ` read over `K`. -/
def castK {K : Type*} [RatCast K] (p : CPoly ℚ) : CPoly K := List.map (fun q : ℚ ↦ (q : K)) p

/-- **The real antiderivative of `A/D`**, given the roots of the squarefree denominator `s` of
the logarithmic part: `s = lc ∏_{a ∈ as} (x − a) ∏_{(u,v) ∈ uvs} ((x − u)² + v²)` over `K`. -/
def integrateRationalReal {K : Type*} [Field K] [DecidableEq K] (κ : K → UE) (A D : CPoly ℚ)
    (lc : K) (as : List K) (uvs : List (K × K)) : Option UE :=
  if isZero D = false ∧ facCheck (castK (integrateRational A D).s) lc as uvs = true then
    (logToReal (poleTerm (castK (integrateRational A D).r) (castK (integrateRational A D).s))
      as uvs).map fun L ↦ .add (ratUE (integrateRational A D)) (logUE κ L)
  else none

/-- The same, with the real logarithmic part as data (for printing). -/
def integrateRationalRealData {K : Type*} [Field K] [DecidableEq K] (A D : CPoly ℚ)
    (lc : K) (as : List K) (uvs : List (K × K)) : Option (RationalIntegral ℚ × RealLog K) :=
  if isZero D = false ∧ facCheck (castK (integrateRational A D).s) lc as uvs = true then
    (logToReal (poleTerm (castK (integrateRational A D).r) (castK (integrateRational A D).s))
      as uvs).map fun L ↦ (integrateRational A D, L)
  else none

section Sem

universe u

variable {E : Type u} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

/-- The logarithms and arctangents of a list of nodes have their derivatives. -/
def LA (ns : List UE) : Prop :=
  (∀ a, UE.log a ∈ ns → (ρ (.log a))′ = (val x ρ a)′ / val x ρ a ∧ val x ρ a ≠ 0) ∧
  (∀ a, UE.atan a ∈ ns →
    (ρ (.atan a))′ = (val x ρ a)′ / (1 + val x ρ a ^ 2) ∧ 1 + val x ρ a ^ 2 ≠ 0)

lemma LA.mono {ns ns' : List UE} (h : LA x ρ ns) (hs : ∀ t ∈ ns', t ∈ ns) : LA x ρ ns' :=
  ⟨fun a ha ↦ h.1 a (hs _ ha), fun a ha ↦ h.2 a (hs _ ha)⟩

lemma LA_of_realizes {e : UE} (h : Realizes x ρ e) : LA x ρ e.nodes := ⟨h.2.2.1, h.2.2.2.1⟩

lemma nodes_sumUE {ts : List UE} {t : UE} (ht : t ∈ ts) :
    ∀ n ∈ t.nodes, n ∈ (sumUE ts).nodes := by
  induction ts with
  | nil => cases ht
  | cons a l ih =>
    intro n hn
    simp only [sumUE, nodes, List.mem_append]
    rcases List.mem_cons.mp ht with rfl | h
    · exact Or.inl hn
    · exact Or.inr (ih h n hn)

lemma deriv_sumUE (ts : List UE) :
    (val x ρ (sumUE ts))′ = (ts.map fun t ↦ (val x ρ t)′).sum := by
  induction ts with
  | nil => simp [sumUE, val]
  | cons a l ih => simp [sumUE, val, ih]

variable {K : Type*} [Field K] [DecidableEq K] (κ : K → UE) (ι : K →+* E)

lemma val_polyUE (hκ : ∀ k, val x ρ (κ k) = ι k) (p : CPoly K) :
    val x ρ (polyUE κ p) = LTA.ev (evx ι x) p := by
  induction p with
  | nil => simp [polyUE, val, LTA.ev]
  | cons c p ih =>
    simp only [polyUE, val, ih, hκ, LTA.ev, toPoly_cons, Polynomial.coe_eval₂RingHom, eval₂_add,
      eval₂_mul, eval₂_C, eval₂_X]

lemma logTerm_deriv (hκ : ∀ k, val x ρ (κ k) = ι k) (hι : ∀ k, (ι k)′ = 0) (l : K × CPoly K)
    (hLA : LA x ρ (logTermUE κ l).nodes) :
    (val x ρ (logTermUE κ l))′ = ι l.1 * ((LTA.ev (evx ι x) l.2)′ / LTA.ev (evx ι x) l.2) := by
  have h := (hLA.1 (polyUE κ l.2) (by simp [logTermUE, nodes])).1
  rw [val_polyUE x ρ κ ι hκ] at h
  simp only [logTermUE, val, hκ, Derivation.leibniz, smul_eq_mul, hι, mul_zero, add_zero, h]

lemma atanTerm_deriv (hκ : ∀ k, val x ρ (κ k) = ι k) (w : CPoly K)
    (hLA : LA x ρ (atanTermUE κ w).nodes) :
    (val x ρ (atanTermUE κ w))′ = 2 * (LTA.ev (evx ι x) w)′ / (1 + LTA.ev (evx ι x) w ^ 2) ∧
      1 + LTA.ev (evx ι x) w ^ 2 ≠ 0 := by
  have h := hLA.2 (polyUE κ w) (by simp [atanTermUE, nodes])
  rw [val_polyUE x ρ κ ι hκ] at h
  refine ⟨?_, h.2⟩
  simp only [atanTermUE, val, Derivation.leibniz, smul_eq_mul, deriv_ratCast_L, mul_zero,
    add_zero, h.1]
  push_cast
  ring

lemma pair_deriv (hκ : ∀ k, val x ρ (κ k) = ι k) (hι : ∀ k, (ι k)′ = 0) (p : RealPair K)
    (hLA : LA x ρ (pairUE κ p).nodes) :
    (LTA.ev (evx ι x) p.N ≠ 0 ∧ ∀ w ∈ p.ws, 1 + LTA.ev (evx ι x) w ^ 2 ≠ 0) ∧
      (val x ρ (pairUE κ p))′ = rdPair ι x p := by
  have hN := hLA.1 (polyUE κ p.N) (by simp [pairUE, nodes])
  rw [val_polyUE x ρ κ ι hκ] at hN
  have hw : ∀ w ∈ p.ws, LA x ρ (atanTermUE κ w).nodes := fun w hw ↦ by
    refine hLA.mono x ρ fun t ht ↦ ?_
    have := nodes_sumUE (List.mem_map_of_mem (f := atanTermUE κ) hw) t ht
    simp only [pairUE, nodes, List.mem_append]
    exact Or.inr (Or.inr this)
  refine ⟨⟨hN.2, fun w hw' ↦ (atanTerm_deriv x ρ κ ι hκ w (hw w hw')).2⟩, ?_⟩
  simp only [pairUE, val, hκ, map_add, Derivation.leibniz, smul_eq_mul, hι, mul_zero, add_zero,
    hN.1, deriv_sumUE, rdPair, atanDeriv, List.map_map]
  congr 3
  apply List.map_congr_left
  intro w hw'
  exact (atanTerm_deriv x ρ κ ι hκ w (hw w hw')).1

/-- **The derivative of the real logarithmic part** is its formal derivative, and the conditions
of `logToReal_spec` hold. -/
lemma logUE_deriv (hκ : ∀ k, val x ρ (κ k) = ι k) (hι : ∀ k, (ι k)′ = 0) (L : RealLog K)
    (hLA : LA x ρ (logUE κ L).nodes) :
    PairsOK ι x L ∧ (val x ρ (logUE κ L))′ = rd ι x L := by
  have h1 : ∀ l ∈ L.logs, LA x ρ (logTermUE κ l).nodes := fun l hl ↦ by
    refine hLA.mono x ρ fun t ht ↦ ?_
    have := nodes_sumUE (List.mem_map_of_mem (f := logTermUE κ) hl) t ht
    simp only [logUE, nodes, List.mem_append]
    exact Or.inl this
  have h2 : ∀ p ∈ L.pairs, LA x ρ (pairUE κ p).nodes := fun p hp ↦ by
    refine hLA.mono x ρ fun t ht ↦ ?_
    have := nodes_sumUE (List.mem_map_of_mem (f := pairUE κ) hp) t ht
    simp only [logUE, nodes, List.mem_append]
    exact Or.inr this
  refine ⟨fun p hp ↦ (pair_deriv x ρ κ ι hκ hι p (h2 p hp)).1, ?_⟩
  simp only [logUE, val, map_add, deriv_sumUE, rd, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro l hl
    exact logTerm_deriv x ρ κ ι hκ hι l (h1 l hl)
  · apply List.map_congr_left
    intro p hp
    exact (pair_deriv x ρ κ ι hκ hι p (h2 p hp)).2

lemma toPoly_castK [CharZero K] (p : CPoly ℚ) :
    toPoly (castK p : CPoly K) = (toPoly p).map (algebraMap ℚ K) := by
  induction p with
  | nil => simp [castK]
  | cons c p ih =>
    have : toPoly (castK (c :: p) : CPoly K) = C (c : K) + X * toPoly (castK p : CPoly K) := rfl
    rw [this, ih]
    simp

lemma ev_castK [CharZero K] (p : CPoly ℚ) :
    LTA.ev (evx ι x) (castK p : CPoly K) = aeval x (toPoly p) := by
  rw [LTA.ev, toPoly_castK, Polynomial.coe_eval₂RingHom, eval₂_map, aeval_def]
  congr 1
  exact Subsingleton.elim _ _

/-- A nonzero polynomial over `ℚ` does not vanish at `x`. -/
lemma aeval_ne_zero (hx : x′ = 1) (p : ℚ[X]) (hp : p ≠ 0) : aeval x p ≠ 0 := by
  let _ : Differential ℚ := ⟨0⟩
  have : DifferentialAlgebra ℚ E := ⟨fun q ↦ by
    rw [show (q′ : ℚ) = 0 from rfl, map_zero]
    simpa using deriv_ratCast_L (L := E) q⟩
  have htr : Transcendental ℚ x :=
    transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
  exact fun h0 ↦ htr ⟨p, hp, h0⟩

/-- **The rational part**: `(gn/gd + Q)′ + r(x)/s(x) = A(x)/D(x)` for the output of the
library's rational integrator (its theorem `rationalCheck_integrateRational`, read at `x`), with
`s` squarefree and `deg r < deg s`. -/
lemma ratUE_deriv (hx : x′ = 1) (A D : CPoly ℚ) (hD : toPoly D ≠ 0) :
    (val x ρ (ratUE (integrateRational A D)))′ +
        aeval x (toPoly (integrateRational A D).r) / aeval x (toPoly (integrateRational A D).s) =
      aeval x (toPoly A) / aeval x (toPoly D) ∧
    Squarefree (toPoly (integrateRational A D).s) ∧
    (toPoly (integrateRational A D).r).degree < (toPoly (integrateRational A D).s).degree := by
  have hrc := rationalCheck_integrateRational A D hD
  set J := integrateRational A D with hJ
  obtain ⟨hsq, hdeg⟩ : Squarefree (toPoly J.s) ∧ (toPoly J.r).degree < (toPoly J.s).degree := by
    let _ : Differential ℚ := ⟨0⟩
    obtain ⟨-, hsq, hdeg, -⟩ := rationalCheck_sound (fun _ ↦ rfl) A D J hrc
    exact ⟨hsq, hdeg⟩
  refine ⟨?_, hsq, hdeg⟩
  rw [rationalCheck, Bool.and_eq_true] at hrc
  obtain ⟨-, hgd, hs0, hid, -⟩ := (hermiteCheck_iff _ _ _).mp hrc.1
  dsimp only at hgd hs0 hid
  have hidE := congrArg (aeval x) hid
  simp only [map_mul, map_add, map_sub, toPoly_add, toPoly_mul, toPoly_deriv] at hidE
  have hDx := aeval_ne_zero x hx _ hD
  have hgdx := aeval_ne_zero x hx _ hgd
  have hsx := aeval_ne_zero x hx _ hs0
  have hκ0 : ∀ q : ℚ, val x ρ (UE.cst q) = algebraMap ℚ E q := fun q ↦ by simp [val]
  have hv : ∀ p : CPoly ℚ, val x ρ (polyUE UE.cst p) = aeval x (toPoly p) := fun p ↦ by
    rw [val_polyUE x ρ UE.cst (algebraMap ℚ E) hκ0, LTA.ev, Polynomial.coe_eval₂RingHom, aeval_def]
  have hrat : (val x ρ (ratUE J))′ =
      (aeval x (toPoly J.gd) * aeval x (derivative (toPoly J.gn)) -
        aeval x (toPoly J.gn) * aeval x (derivative (toPoly J.gd))) / aeval x (toPoly J.gd) ^ 2 +
      aeval x (derivative (toPoly J.Q)) := by
    simp only [ratUE, val, hv, ← div_eq_mul_inv, map_add, Derivation.leibniz_div, smul_eq_mul,
      deriv_aeval_rat x hx]
    ring
  rw [hrat]
  field_simp
  linear_combination -hidE

lemma toPoly_ne_zero_of_isZero {D : CPoly ℚ} (hD0 : isZero D = false) : toPoly D ≠ 0 := by
  intro h0
  rw [← isZero_iff] at h0
  rw [h0] at hD0
  cases hD0

/-- **The real antiderivative is an antiderivative**, under the part of `Realizes` that is
used: the logarithms and arctangents among the nodes of `F` have their derivatives (`LA`). -/
theorem integrateRationalReal_specLA [CharZero K] {A D : CPoly ℚ} {lc : K} {as : List K}
    {uvs : List (K × K)} {F : UE} (h : integrateRationalReal κ A D lc as uvs = some F)
    (hx : x′ = 1) (hLA0 : LA x ρ F.nodes) (hκ : ∀ k, val x ρ (κ k) = ι k)
    (hι : ∀ k, (ι k)′ = 0) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) := by
  unfold integrateRationalReal at h
  split_ifs at h with hc
  obtain ⟨hD0, hfc⟩ := hc
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hrat, hsq, hdeg⟩ := ratUE_deriv x ρ hx A D (toPoly_ne_zero_of_isZero hD0)
  set J := integrateRational A D with hJ
  have hLA : LA x ρ (logUE κ L).nodes := hLA0.mono x ρ fun t ht ↦ by
    simp only [nodes, List.mem_append]
    exact Or.inr ht
  obtain ⟨hok, hlog⟩ := logUE_deriv x ρ κ ι hκ hι L hLA
  have hsqK : Squarefree (toPoly (castK J.s : CPoly K)) := by
    rw [toPoly_castK]
    exact ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  have hdegK : (toPoly (castK J.r : CPoly K)).degree < (toPoly (castK J.s : CPoly K)).degree := by
    rw [toPoly_castK, toPoly_castK, degree_map, degree_map]
    exact hdeg
  have hpole := pole_logToReal ι hι x hx (castK J.r) (castK J.s) hsqK hdegK lc as uvs
    (facCheck_sound hfc) L hL hok
  rw [ev_castK, ev_castK] at hpole
  simp only [val] at hlog ⊢
  rw [map_add, hlog, ← hpole]
  exact hrat

/-- **The real antiderivative is an antiderivative**: `(val F)′ = A(x)/D(x)` in every
differential field of characteristic zero with `x′ = 1`, values realizing the nodes of `F`, and
constants `ι k` that are the values of the expressions `κ k`. -/
theorem integrateRationalReal_spec [CharZero K] {A D : CPoly ℚ} {lc : K} {as : List K}
    {uvs : List (K × K)} {F : UE} (h : integrateRationalReal κ A D lc as uvs = some F)
    (hx : x′ = 1) (hR : Realizes x ρ F) (hκ : ∀ k, val x ρ (κ k) = ι k)
    (hι : ∀ k, (ι k)′ = 0) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) :=
  integrateRationalReal_specLA x ρ κ ι h hx (LA_of_realizes x ρ hR) hκ hι

/-- **The real answer from a logarithmic part given as terms `(Qᵢ, cᵢ, Sᵢ)` with the roots of
the `Qᵢ`** (the Rothstein–Trager / Lazard–Rioboo–Trager form): the rational part of the
library's integrator, then `logToReal` on each term.  The factorizations are checked. -/
def realOfCert {K : Type*} [Field K] [DecidableEq K] (κ : K → UE) (A D : CPoly ℚ)
    (items : List (RTItem K)) : Option UE :=
  if isZero D = false ∧ (items.all fun it ↦ facCheck it.T.Q it.lc it.as it.uvs) = true then
    (logToRealList items).map fun Ls ↦
      .add (ratUE (integrateRational A D)) (sumUE (Ls.map (logUE κ)))
  else none

/-- **The real answer of a certified logarithmic part is an antiderivative.**  The hypothesis
`hcert` is the soundness statement of the certificate: in every differential extension of `E`
with a square root of `−1`, the sum over the roots of the `Qᵢ` of the logarithmic derivatives is
`r(x)/s(x)`, the logarithmic part of `CPoly.integrateRational A D`.  It is not proved here. -/
theorem realOfCert_spec {A D : CPoly ℚ} {items : List (RTItem K)} {F : UE}
    (h : realOfCert κ A D items = some F)
    (hx : x′ = 1) (hR : Realizes x ρ F) (hκ : ∀ k, val x ρ (κ k) = ι k)
    (hι : ∀ k, (ι k)′ = 0)
    (hcert : ∀ (E' : Type u) [Field E'] [CharZero E'] [Differential E'] [Algebra E E']
      [DifferentialAlgebra E E'] (I : E'), I * I = -1 →
      (items.map fun it ↦ rootSum ((algebraMap E E').comp ι) (algebraMap E E' x) it.T).sum =
        algebraMap E E' (aeval x (toPoly (integrateRational A D).r) /
          aeval x (toPoly (integrateRational A D).s))) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) := by
  unfold realOfCert at h
  split_ifs at h with hc
  obtain ⟨hD0, hfc⟩ := hc
  obtain ⟨Ls, hLs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hrat, -, -⟩ := ratUE_deriv x ρ hx A D (toPoly_ne_zero_of_isZero hD0)
  have hLA : ∀ L ∈ Ls, LA x ρ (logUE κ L).nodes := fun L hL ↦
    (LA_of_realizes x ρ hR).mono x ρ fun t ht ↦ by
      have := nodes_sumUE (List.mem_map_of_mem (f := logUE κ) hL) t ht
      simp only [nodes, List.mem_append]
      exact Or.inr this
  have hfac : ∀ it ∈ items, FacOK it.T.Q it.lc it.as it.uvs := fun it hit ↦
    facCheck_sound (List.all_eq_true.mp hfc it hit)
  have hsum := rd_of_rootSum_list ι x items Ls hLs hfac
    (fun L hL ↦ (logUE_deriv x ρ κ ι hκ hι L (hLA L hL)).1) _ hcert
  simp only [val, map_add, deriv_sumUE, List.map_map]
  rw [← hrat, hsum]
  congr 2
  apply List.map_congr_left
  intro L hL
  exact (logUE_deriv x ρ κ ι hκ hι L (hLA L hL)).2

end Sem

/-- **The case of rational roots and rational pairs** (`K = ℚ`). -/
def integrateRealQ (A D : CPoly ℚ) (lc : ℚ) (as : List ℚ) (uvs : List (ℚ × ℚ)) : Option UE :=
  integrateRationalReal UE.cst A D lc as uvs

/-- The value of a polynomial over `ℚ` written as an expression. -/
lemma val_polyQ {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (p : CPoly ℚ) :
    val x ρ (polyUE UE.cst p) = aeval x (toPoly p) := by
  induction p with
  | nil => simp [polyUE, val]
  | cons c p ih => simp [polyUE, val, ih]

/-- The same under `LA` only. -/
theorem integrateRealQ_specLA {A D : CPoly ℚ} {lc : ℚ} {as : List ℚ} {uvs : List (ℚ × ℚ)}
    {F : UE} (h : integrateRealQ A D lc as uvs = some F)
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hLA : LA x ρ F.nodes) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) :=
  integrateRationalReal_specLA x ρ UE.cst (algebraMap ℚ E) h hx hLA (fun q ↦ by simp [val])
    (fun q ↦ by simpa using deriv_ratCast_L (L := E) q)

/-- **The real antiderivative over `ℚ` is an antiderivative.** -/
theorem integrateRealQ_spec {A D : CPoly ℚ} {lc : ℚ} {as : List ℚ} {uvs : List (ℚ × ℚ)} {F : UE}
    (h : integrateRealQ A D lc as uvs = some F)
    {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ F) :
    (val x ρ F)′ = aeval x (toPoly A) / aeval x (toPoly D) :=
  integrateRationalReal_spec x ρ UE.cst (algebraMap ℚ E) h hx hR (fun q ↦ by simp [val])
    (fun q ↦ by simpa using deriv_ratCast_L (L := E) q)

end RA271

end Uni

#eval Uni.RA271.integrateRationalRealData ([1] : CPoly ℚ) [1, 0, 1] (1 : ℚ) [] [(0, 1)]
