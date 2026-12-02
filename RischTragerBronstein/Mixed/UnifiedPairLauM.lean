import RischTragerBronstein.Mixed.UnifiedPairLau

/-!
# The Laurent recursion over `C(x)(v)`, `v = exp p(x)`, with several constants

`lauCons` (`UnifiedPairLau.lean`) carries the right-hand side `a_s + K a_t` as affine forms in
one constant. Here the right-hand side is `∑_j K_j B_j` (`K₀ = 1` for the pivot) and the
coefficients of the solution are linear forms in `(K₀, …, K_m)` (`AFM`: one rational function
per constant). The equations of the degrees `k < d` are then identities
`∑_j K_j U_{k,j} = 0` between polynomials over `ℚ(i)`, i.e. a linear system in the constants,
one row per degree `k` and power of `x` (`lauRowsM`, **`Uni.lauRowsM_spec`**: every solution
satisfies every row).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Uni

open CPoly

section RF

variable {R : Type*} [Field R] [DecidableEq R]

/-- A linear form `∑_j K_j a_j` in the constants `K₀, …, K_m`. -/
abbrev AFM (R : Type*) := List (RF R)

def afZM (n : ℕ) : AFM R := List.replicate n rfZ
def afAddM (a b : AFM R) : AFM R := List.zipWith rfAdd a b
def afSubM (a b : AFM R) : AFM R := List.zipWith rfSub a b
def afMulM (P : CPoly R) (a : AFM R) : AFM R := a.map (rfMul P)
def afDivM (P : CPoly R) (a : AFM R) : AFM R := a.map (rfDiv P)
def afDerM (a : AFM R) : AFM R := a.map rfDer

/-- `∑_{j < n} g j` (`n0` constants). -/
def afSumNM (n0 : ℕ) (g : ℕ → AFM R) : ℕ → AFM R
  | 0 => afZM n0
  | n + 1 => afAddM (afSumNM n0 g n) (g n)

/-- The right-hand side at the degree `k`: `∑_j K_j N_{j,k}/δ_j`. -/
def bAtM (cols : List (List (CPoly R) × CPoly R)) (k : ℕ) : AFM R :=
  cols.map fun c ↦ (c.1.getD k [], c.2)

/-- The coefficient `z_i` from the equation of the degree `i + d`. -/
def lauStepM (p' : CPoly R) (S : List (CPoly R)) (cols : List (List (CPoly R) × CPoly R))
    (d : ℕ) (Zf : ℕ → AFM R) (i : ℕ) : AFM R :=
  afDivM (S.getD d [])
    (afSubM (afSubM (afSubM (bAtM cols (i + d)) (afDerM (Zf (i + d))))
      (afMulM (CPoly.smul ((i + d : ℕ) : R) p') (Zf (i + d))))
      (afSumNM cols.length (fun j ↦ afMulM (S.getD j []) (Zf (i + d - j))) d))

/-- The coefficient `z_i` read from the list of the computed coefficients, `0` from `c` on. -/
def zAtM (n0 : ℕ) (L : List (AFM R)) (c i : ℕ) : AFM R :=
  if i < c then L.getD (c - 1 - i) (afZM n0) else afZM n0

/-- The coefficients `z_{c−1}, …, z_{c−m}`. -/
def lauLM (p' : CPoly R) (S : List (CPoly R)) (cols : List (List (CPoly R) × CPoly R))
    (d c : ℕ) : ℕ → List (AFM R)
  | 0 => []
  | m + 1 => lauLM p' S cols d c m ++
      [lauStepM p' S cols d (zAtM cols.length (lauLM p' S cols d c m) c) (c - 1 - m)]

/-- The equation of the degree `k`, minus its right-hand side. -/
def lauRM (p' : CPoly R) (S : List (CPoly R)) (cols : List (List (CPoly R) × CPoly R)) (d : ℕ)
    (Zf : ℕ → AFM R) (k : ℕ) : AFM R :=
  afSubM (afAddM (afAddM (afDerM (Zf k)) (afMulM (CPoly.smul (k : R) p') (Zf k)))
    (afSumNM cols.length (fun j ↦ if j ≤ k then afMulM (S.getD j []) (Zf (k - j))
      else afZM cols.length) (d + 1)))
    (bAtM cols k)

/-- The rational functions of a list over one denominator. -/
def rfCommon : List (RF R) → List (CPoly R) × CPoly R
  | [] => ([], [1])
  | a :: l => (CPoly.mul a.1 (rfCommon l).2 :: (rfCommon l).1.map fun P ↦ CPoly.mul P a.2,
      CPoly.mul a.2 (rfCommon l).2)

/-- The number of coefficients of the solution. -/
def lauC (S : List (CPoly R)) (cols : List (List (CPoly R) × CPoly R)) : ℕ :=
  cols.foldr (fun w m ↦ max w.1.length m) 0 - (S.length - 1)

/-- **The rows**: for every degree `k < d` and every power of `x`, the coefficients of the
identity `∑_j K_j U_{k,j} = 0`. -/
def lauRowsM (p' : CPoly R) (S : List (CPoly R)) (cols : List (List (CPoly R) × CPoly R)) :
    List (List R) :=
  (List.range (S.length - 1)).flatMap fun k ↦
    (List.range ((rfCommon (lauRM p' S cols (S.length - 1)
        (zAtM cols.length (lauLM p' S cols (S.length - 1) (lauC S cols) (lauC S cols))
          (lauC S cols)) k)).1.foldr (fun P m ↦ max P.length m) 0)).map fun i ↦
      (rfCommon (lauRM p' S cols (S.length - 1)
        (zAtM cols.length (lauLM p' S cols (S.length - 1) (lauC S cols) (lauC S cols))
          (lauC S cols)) k)).1.map fun P ↦ P.getD i 0

lemma lauLM_length (p' : CPoly R) (S : List (CPoly R)) (cols : List (List (CPoly R) × CPoly R))
    (d c : ℕ) : ∀ m, (lauLM p' S cols d c m).length = m
  | 0 => rfl
  | m + 1 => by rw [lauLM, List.length_append, lauLM_length p' S cols d c m]; rfl

end RF

section Val

variable {R : Type*} [Field R] [DecidableEq R] {E : Type*} [Field E] [Differential E]
variable (ι : R →+* E) (x : E)

/-- The value of a linear form for the constants `ks`. -/
noncomputable def evM (ks : List E) (a : AFM R) : E :=
  ((ks.zip a).map fun p ↦ p.1 * evRF ι x p.2).sum

/-- The length is the number of constants and every denominator is nonzero. -/
def dnM (n : ℕ) (a : AFM R) : Prop := a.length = n ∧ ∀ r ∈ a, dnRF ι x r

lemma afZM_dn (n : ℕ) : dnM ι x n (afZM n : AFM R) :=
  ⟨by simp [afZM], fun r hr ↦ by
    rw [afZM, List.mem_replicate] at hr
    rw [hr.2]
    exact rfZ_dn ι x⟩

lemma afZM_val (ks : List E) (n : ℕ) : evM ι x ks (afZM n : AFM R) = 0 := by
  unfold evM afZM
  induction ks generalizing n with
  | nil => simp
  | cons k ks ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.replicate_succ, List.zip_cons_cons, List.map_cons, List.sum_cons, ih n, rfZ_val]
      simp

lemma afZip_val (f : RF R → RF R → RF R) (g : E → E → E)
    (hf : ∀ a b, dnRF ι x a → dnRF ι x b → dnRF ι x (f a b) ∧
      evRF ι x (f a b) = g (evRF ι x a) (evRF ι x b))
    (hg : ∀ k u w : E, k * g u w = g (k * u) (k * w)) (hg0 : ∀ a b c d : E,
      g (a + b) (c + d) = g a c + g b d) (hgz : g 0 0 = 0) :
    ∀ (ks : List E) (a b : AFM R), dnM ι x ks.length a → dnM ι x ks.length b →
      dnM ι x ks.length (List.zipWith f a b) ∧
        evM ι x ks (List.zipWith f a b) = g (evM ι x ks a) (evM ι x ks b)
  | [], a, b, ha, hb => by
    obtain ⟨h1, -⟩ := ha
    obtain ⟨h2, -⟩ := hb
    rw [List.length_nil, List.length_eq_zero_iff] at h1 h2
    subst h1 h2
    simp [dnM, evM, hgz]
  | k :: ks, ra :: a, rb :: b, ha, hb => by
    obtain ⟨h1, h1'⟩ := ha
    obtain ⟨h2, h2'⟩ := hb
    have ih := afZip_val f g hf hg hg0 hgz ks a b
      ⟨by simpa using h1, fun r hr ↦ h1' r (List.mem_cons_of_mem _ hr)⟩
      ⟨by simpa using h2, fun r hr ↦ h2' r (List.mem_cons_of_mem _ hr)⟩
    obtain ⟨d1, e1⟩ := hf ra rb (h1' ra (List.mem_cons_self ..)) (h2' rb (List.mem_cons_self ..))
    refine ⟨⟨by simpa using ih.1.1, fun r hr ↦ ?_⟩, ?_⟩
    · rw [List.zipWith_cons_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact d1
      · exact ih.1.2 r hr
    · unfold evM at ih ⊢
      rw [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih.2, e1,
        List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_cons_cons, List.map_cons,
        List.sum_cons, hg, hg0]
  | k :: ks, [], b, ha, _ => by simp [dnM] at ha
  | k :: ks, _ :: _, [], _, hb => by simp [dnM] at hb

lemma afAddM_val (ks : List E) (a b : AFM R) (ha : dnM ι x ks.length a)
    (hb : dnM ι x ks.length b) :
    dnM ι x ks.length (afAddM a b) ∧ evM ι x ks (afAddM a b) = evM ι x ks a + evM ι x ks b :=
  afZip_val ι x rfAdd (· + ·) (rfAdd_val ι x) (fun _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (by ring) ks a b ha hb

lemma afSubM_val (ks : List E) (a b : AFM R) (ha : dnM ι x ks.length a)
    (hb : dnM ι x ks.length b) :
    dnM ι x ks.length (afSubM a b) ∧ evM ι x ks (afSubM a b) = evM ι x ks a - evM ι x ks b :=
  afZip_val ι x rfSub (· - ·) (rfSub_val ι x) (fun _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (by ring) ks a b ha hb

lemma afMap_val (f : RF R → RF R) (c : E) (hf : ∀ a, dnRF ι x a → dnRF ι x (f a) ∧
      evRF ι x (f a) = c * evRF ι x a) :
    ∀ (ks : List E) (a : AFM R), dnM ι x ks.length a →
      dnM ι x ks.length (a.map f) ∧ evM ι x ks (a.map f) = c * evM ι x ks a
  | [], a, ha => by
    obtain ⟨h1, -⟩ := ha
    rw [List.length_nil, List.length_eq_zero_iff] at h1
    subst h1
    simp [dnM, evM]
  | k :: ks, r :: a, ha => by
    obtain ⟨h1, h1'⟩ := ha
    have ih := afMap_val f c hf ks a
      ⟨by simpa using h1, fun r hr ↦ h1' r (List.mem_cons_of_mem _ hr)⟩
    obtain ⟨d1, e1⟩ := hf r (h1' r (List.mem_cons_self ..))
    refine ⟨⟨by simpa using ih.1.1, fun r' hr' ↦ ?_⟩, ?_⟩
    · rw [List.map_cons, List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · exact d1
      · exact ih.1.2 r' hr'
    · unfold evM at ih ⊢
      rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih.2, e1,
        List.zip_cons_cons, List.map_cons, List.sum_cons]
      ring
  | k :: ks, [], ha => by simp [dnM] at ha

lemma afMulM_val (ks : List E) (P : CPoly R) (a : AFM R) (ha : dnM ι x ks.length a) :
    dnM ι x ks.length (afMulM P a) ∧ evM ι x ks (afMulM P a) = evP ι x P * evM ι x ks a :=
  afMap_val ι x (rfMul P) (evP ι x P) (rfMul_val ι x P) ks a ha

lemma afDivM_val (ks : List E) (P : CPoly R) (hP : evP ι x P ≠ 0) (a : AFM R)
    (ha : dnM ι x ks.length a) :
    dnM ι x ks.length (afDivM P a) ∧ evM ι x ks (afDivM P a) = evM ι x ks a / evP ι x P := by
  obtain ⟨h1, h2⟩ := afMap_val ι x (rfDiv P) (evP ι x P)⁻¹ (fun a ha ↦ by
    obtain ⟨d, e⟩ := rfDiv_val ι x P hP a ha
    exact ⟨d, by rw [e, div_eq_inv_mul]⟩) ks a ha
  refine ⟨h1, ?_⟩
  show evM ι x ks (a.map (rfDiv P)) = _
  rw [h2, div_eq_inv_mul]

lemma afDerM_val (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1) :
    ∀ (ks : List E) (a : AFM R), (∀ k ∈ ks, k′ = 0) → dnM ι x ks.length a →
      dnM ι x ks.length (afDerM a) ∧ evM ι x ks (afDerM a) = (evM ι x ks a)′
  | [], a, _, ha => by
    obtain ⟨h1, -⟩ := ha
    rw [List.length_nil, List.length_eq_zero_iff] at h1
    subst h1
    simp [dnM, evM, afDerM]
  | k :: ks, r :: a, hk, ha => by
    obtain ⟨h1, h1'⟩ := ha
    have ih := afDerM_val hι hx ks a (fun k' hk' ↦ hk k' (List.mem_cons_of_mem _ hk'))
      ⟨by simpa using h1, fun r hr ↦ h1' r (List.mem_cons_of_mem _ hr)⟩
    obtain ⟨d1, e1⟩ := rfDer_val ι x hι hx r (h1' r (List.mem_cons_self ..))
    refine ⟨⟨by simpa [afDerM] using ih.1.1, fun r' hr' ↦ ?_⟩, ?_⟩
    · rw [afDerM, List.map_cons, List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · exact d1
      · exact ih.1.2 r' hr'
    · unfold evM afDerM at ih ⊢
      rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih.2, e1,
        List.zip_cons_cons, List.map_cons, List.sum_cons, map_add, Derivation.leibniz,
        hk k (List.mem_cons_self ..)]
      simp
  | k :: ks, [], _, ha => by simp [dnM] at ha

lemma afSumNM_val (ks : List E) (n0 : ℕ) (hn0 : ks.length = n0) (g : ℕ → AFM R) (n : ℕ)
    (hg : ∀ j < n, dnM ι x ks.length (g j)) :
    dnM ι x ks.length (afSumNM n0 g n) ∧
      evM ι x ks (afSumNM n0 g n) = ∑ j ∈ Finset.range n, evM ι x ks (g j) := by
  subst hn0
  induction n with
  | zero => exact ⟨afZM_dn ι x _, by simp [afSumNM, afZM_val]⟩
  | succ n ih =>
    obtain ⟨h1, e1⟩ := ih fun j hj ↦ hg j (by omega)
    obtain ⟨h2, e2⟩ := afAddM_val ι x ks _ _ h1 (hg n (by omega))
    exact ⟨h2, by rw [afSumNM, e2, e1, Finset.sum_range_succ]⟩

lemma bAtM_val (cols : List (List (CPoly R) × CPoly R)) (hc : ∀ c ∈ cols, evP ι x c.2 ≠ 0)
    (ks : List E) (hks : ks.length = cols.length) (k : ℕ) :
    dnM ι x ks.length (bAtM cols k) ∧ evM ι x ks (bAtM cols k) =
      ((ks.zip cols).map fun p ↦ p.1 * (evP ι x (p.2.1.getD k []) / evP ι x p.2.2)).sum := by
  refine ⟨⟨by simp [bAtM, hks], fun r hr ↦ ?_⟩, ?_⟩
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hr
    exact hc c hc'
  · unfold evM bAtM
    rw [List.zip_map_right, List.map_map]
    rfl

lemma rfCommon_val : ∀ (ks : List E) (l : List (RF R)), ks.length = l.length →
    (∀ r ∈ l, dnRF ι x r) →
    evP ι x (rfCommon l).2 ≠ 0 ∧ (rfCommon l).1.length = l.length ∧
      ((ks.zip (rfCommon l).1).map fun p ↦ p.1 * evP ι x p.2).sum =
        evM ι x ks l * evP ι x (rfCommon l).2
  | [], [], _, _ => by simp [rfCommon, evM, evP]
  | k :: ks, r :: l, h, hd => by
    have ih := rfCommon_val ks l (by simpa using h) fun r' hr' ↦ hd r' (List.mem_cons_of_mem _ hr')
    have hr := hd r (List.mem_cons_self ..)
    unfold dnRF at hr
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨by rw [rfCommon, evP_mul]; exact mul_ne_zero hr i1, by simp [rfCommon, i2], ?_⟩
    have hm : ((ks.zip ((rfCommon l).1.map fun P ↦ CPoly.mul P r.2)).map
        fun p ↦ p.1 * evP ι x p.2).sum =
        ((ks.zip (rfCommon l).1).map fun p ↦ p.1 * evP ι x p.2).sum * evP ι x r.2 := by
      rw [List.zip_map_right, List.map_map, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, evP_mul]
      ring
    rw [rfCommon, List.zip_cons_cons, List.map_cons, List.sum_cons, hm, i3]
    unfold evM
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, evP_mul, evP_mul]
    simp only [evRF]
    field_simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

end Val

section C

variable {R : Type*} [Field R] {E : Type} [Field E] [Differential E] [CharZero E]

/-- `∑_j K_j U_j(x) = 0` with constants `K_j`: coefficient by coefficient. -/
lemma coef_lin_zeroL (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (L : List (E × R[X])) (hK : ∀ p ∈ L, p.1′ = 0)
    (h : (L.map fun p ↦ p.1 * eval₂ ι x p.2).sum = 0) (i : ℕ) :
    (L.map fun p ↦ p.1 * ι (p.2.coeff i)).sum = 0 := by
  letI := Differential.constDiff (E := E)
  haveI := Differential.constDA (E := E)
  obtain ⟨ιc, hιc⟩ : ∃ ιc : R →+* constants E, ∀ r, ((ιc r : constants E) : E) = ι r :=
    ⟨ι.codRestrict (constants E) hι, fun _ ↦ rfl⟩
  have hcomp : (algebraMap (constants E) E).comp ιc = ι := RingHom.ext fun r ↦ hιc r
  have key : ∀ L : List (E × R[X]), (∀ p ∈ L, p.1′ = 0) → ∃ Q : (constants E)[X],
      eval₂ (algebraMap (constants E) E) x Q = (L.map fun p ↦ p.1 * eval₂ ι x p.2).sum ∧
      ∀ i, ((Q.coeff i : constants E) : E) = (L.map fun p ↦ p.1 * ι (p.2.coeff i)).sum := by
    intro L hL
    induction L with
    | nil => exact ⟨0, by simp, fun i ↦ by simp⟩
    | cons p L ih =>
      obtain ⟨Q, h1, h2⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      obtain ⟨Kc, hKc⟩ : ∃ Kc : constants E, (Kc : E) = p.1 :=
        ⟨⟨p.1, hL p (List.mem_cons_self ..)⟩, rfl⟩
      refine ⟨C Kc * p.2.map ιc + Q, ?_, fun i ↦ ?_⟩
      · rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_map, hcomp, h1, List.map_cons, List.sum_cons,
          ← hKc]
        rfl
      · rw [coeff_add, coeff_C_mul, coeff_map, List.map_cons, List.sum_cons, ← h2 i, ← hιc,
          ← hKc]
        rfl
  obtain ⟨Q, h1, h2⟩ := key L hK
  have h3 := eval₂_x_inj (algebraMap (constants E) E) (fun r : constants E ↦ r.2) x hx Q
    (by rw [h1, h])
  rw [← h2 i, h3, coeff_zero]
  rfl

end C

section Spec

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] {E : Type} [Field E] [Differential E]
  [CharZero E]

set_option maxHeartbeats 3200000 in
-- the coefficients from the top, then the equations of the low degrees
/-- **The rows of the Laurent recursion hold for every solution**: if
`y′ + χ y = ∑_j K_j B_j` has a solution `y ∈ C(x)(v)`, the `K_j` constants (`cs` the
coefficients of the right-hand side in `v`), then `∑_j K_j r_j = 0` for every row `r` of
`lauRowsM`. -/
theorem lauRowsM_spec (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v) (p' : CPoly R) (hlv : lv = evP ι x p')
    (hl0 : lv ≠ 0)
    (S : List (CPoly R)) (hd : 0 < S.length - 1)
    (hSd : evP ι x (S.getD (S.length - 1) []) ≠ 0)
    (hg : ∀ r : ℤ, r < 0 → evP ι x (S.getD 0 []) + (r : E) * lv ≠ 0)
    (cols : List (List (CPoly R) × CPoly R)) (hc0 : ∀ c ∈ cols, evP ι x c.2 ≠ 0)
    (ks : List E) (hks : ks.length = cols.length) (hK : ∀ k ∈ ks, k′ = 0)
    (cs : List E) (hcsm : ∀ c ∈ cs, c ∈ Fl x [])
    (hcsl : cs.length ≤ cols.foldr (fun w m ↦ max w.1.length m) 0)
    (hcsk : ∀ k, cs.getD k 0 = evM ι x ks (bAtM cols k))
    (y : E) (hy : y ∈ Fl x [v])
    (h : y′ + XB.hsum v (S.map (evP ι x)) * y = XB.hsum v cs)
    (row : List R) (hrow : row ∈ lauRowsM p' S cols) :
    ((ks.zip row).map fun p ↦ p.1 * ι p.2).sum = 0 := by
  classical
  obtain ⟨d, hddef⟩ : ∃ d, d = S.length - 1 := ⟨_, rfl⟩
  rw [← hddef] at hd hSd
  obtain ⟨c, hcdef⟩ : ∃ c, c = lauC S cols := ⟨_, rfl⟩
  have hev : ∀ l : List (CPoly R), ∀ k, (l.map (evP ι x)).getD k 0 = evP ι x (l.getD k []) :=
    fun l k ↦ getD_map_ev ι x l k
  have hPX : ∀ P : CPoly R, evP ι x P ∈ XP.PX x := fun P ↦ eval₂_mem_PX ι hι x _
  have hbdn : ∀ k, dnM ι x ks.length (bAtM cols k) := fun k ↦
    (bAtM_val ι x cols hc0 ks hks k).1
  -- the solution is a polynomial in `v`
  obtain ⟨zs, -, hz0, hzeq⟩ := XB.rde_poly_expBase x hx v lv hv0 hv
    (by rw [hlv]; exact hPX _) hl0 (S.map (evP ι x))
    (fun q hq ↦ by
      obtain ⟨P, -, rfl⟩ := List.mem_map.mp hq
      exact hPX _) d (by rw [List.length_map]; omega)
    (by rw [hev]; exact hSd) (by omega)
    (fun r hr ↦ by rw [hev]; exact hg r hr) y hy cs hcsm h
  have hzc : ∀ k, c ≤ k → zs k = 0 := fun k hk ↦ hz0 k (by rw [hcdef, lauC] at hk; omega)
  -- the computed coefficients are the coefficients of the solution
  have hstep : ∀ (Zf : ℕ → AFM R) (i : ℕ), (∀ j, i < j → dnM ι x ks.length (Zf j) ∧
      evM ι x ks (Zf j) = zs j) →
      dnM ι x ks.length (lauStepM p' S cols d Zf i) ∧
        evM ι x ks (lauStepM p' S cols d Zf i) = zs i := by
    intro Zf i hZ
    have hk := hZ (i + d) (by omega)
    have hsum := afSumNM_val ι x ks cols.length hks
      (fun j ↦ afMulM (S.getD j []) (Zf (i + d - j))) d
      (fun j hj ↦ (afMulM_val ι x ks _ _ (hZ (i + d - j) (by omega)).1).1)
    beta_reduce at hsum
    obtain ⟨d1, e1⟩ := afDerM_val ι x hι hx ks _ hK hk.1
    obtain ⟨d2, e2⟩ := afSubM_val ι x ks _ _ (hbdn (i + d)) d1
    obtain ⟨d3, e3⟩ := afMulM_val ι x ks (CPoly.smul ((i + d : ℕ) : R) p') _ hk.1
    obtain ⟨d4, e4⟩ := afSubM_val ι x ks _ _ d2 d3
    obtain ⟨d5, e5⟩ := afSubM_val ι x ks _ _ d4 hsum.1
    obtain ⟨d6, e6⟩ := afDivM_val ι x ks _ hSd _ d5
    refine ⟨d6, ?_⟩
    rw [lauStepM, e6, e5, e4, e3, e2, e1, hsum.2, hk.2, ← hcsk, evP_smul, map_natCast]
    have hs : ∑ j ∈ Finset.range d, evM ι x ks (afMulM (S.getD j []) (Zf (i + d - j))) =
        ∑ j ∈ Finset.range d, evP ι x (S.getD j []) * zs (i + d - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [(afMulM_val ι x ks _ _ (hZ (i + d - j) (by
          have := Finset.mem_range.mp hj
          omega)).1).2, (hZ (i + d - j) (by
          have := Finset.mem_range.mp hj
          omega)).2]
    rw [hs]
    have heq := hzeq (i + d)
    have hs2 : ∑ j ∈ Finset.range d,
        (if j ≤ i + d then (S.map (evP ι x)).getD j 0 * zs (i + d - j) else 0) =
        ∑ j ∈ Finset.range d, evP ι x (S.getD j []) * zs (i + d - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [if_pos (by
          have := Finset.mem_range.mp hj
          omega), hev]
    rw [Finset.sum_range_succ, hs2, if_pos (show d ≤ i + d by omega), Nat.add_sub_cancel, hev,
      hlv] at heq
    push_cast at heq ⊢
    field_simp
    linear_combination -heq
  have hmain : ∀ m, m ≤ c → ∀ i, c - m ≤ i →
      dnM ι x ks.length (zAtM cols.length (lauLM p' S cols d c m) c i) ∧
        evM ι x ks (zAtM cols.length (lauLM p' S cols d c m) c i) = zs i := by
    intro m
    induction m with
    | zero =>
      intro _ i hi
      rw [zAtM, if_neg (by omega), hzc i (by omega)]
      exact ⟨by rw [hks]; exact afZM_dn ι x _, afZM_val ι x ks _⟩
    | succ m ih =>
      intro hm i hi
      by_cases hic : c ≤ i
      · rw [zAtM, if_neg (by omega), hzc i hic]
        exact ⟨by rw [hks]; exact afZM_dn ι x _, afZM_val ι x ks _⟩
      have hlen := lauLM_length p' S cols d c m
      rcases Nat.lt_or_ge i (c - m) with hlt | hge
      · -- the new coefficient
        have hi' : i = c - 1 - m := by omega
        have hz : zAtM cols.length (lauLM p' S cols d c (m + 1)) c i =
            lauStepM p' S cols d (zAtM cols.length (lauLM p' S cols d c m) c) (c - 1 - m) := by
          rw [zAtM, if_pos (by omega), lauLM, List.getD_append_right _ _ _ _ (by omega),
            show c - 1 - i - (lauLM p' S cols d c m).length = 0 by omega]
          rfl
        rw [hz, hi']
        exact hstep _ _ fun j hj ↦ ih (by omega) j (by omega)
      · have hz : zAtM cols.length (lauLM p' S cols d c (m + 1)) c i =
            zAtM cols.length (lauLM p' S cols d c m) c i := by
          rw [zAtM, zAtM, if_pos (by omega), if_pos (by omega), lauLM,
            List.getD_append _ _ _ _ (by omega)]
        rw [hz]
        exact ih (by omega) i hge
  have hall : ∀ i, dnM ι x ks.length (zAtM cols.length (lauLM p' S cols d c c) c i) ∧
      evM ι x ks (zAtM cols.length (lauLM p' S cols d c c) c i) = zs i :=
    fun i ↦ hmain c le_rfl i (by omega)
  -- the equations of the low degrees
  unfold lauRowsM at hrow
  rw [← hddef, ← hcdef] at hrow
  obtain ⟨k, hk, hrow⟩ := List.mem_flatMap.mp hrow
  have hkd : k < d := List.mem_range.mp hk
  obtain ⟨r, hrdef⟩ : ∃ r : AFM R,
      r = lauRM p' S cols d (zAtM cols.length (lauLM p' S cols d c c) c) k := ⟨_, rfl⟩
  rw [← hrdef] at hrow
  have hsum := afSumNM_val ι x ks cols.length hks (fun j ↦ if j ≤ k then afMulM (S.getD j [])
      (zAtM cols.length (lauLM p' S cols d c c) c (k - j)) else afZM cols.length) (d + 1)
    (fun j _ ↦ by
      split_ifs
      · exact (afMulM_val ι x ks _ _ (hall (k - j)).1).1
      · rw [hks]
        exact afZM_dn ι x _)
  beta_reduce at hsum
  obtain ⟨d1, e1⟩ := afDerM_val ι x hι hx ks _ hK (hall k).1
  obtain ⟨d3, e3⟩ := afMulM_val ι x ks (CPoly.smul (k : R) p') _ (hall k).1
  obtain ⟨d4, e4⟩ := afAddM_val ι x ks _ _ d1 d3
  obtain ⟨d5, e5⟩ := afAddM_val ι x ks _ _ d4 hsum.1
  obtain ⟨d6, e6⟩ := afSubM_val ι x ks _ _ d5 (hbdn k)
  have hr0 : evM ι x ks r = 0 := by
    rw [hrdef, lauRM, e6, e5, e4, e3, e1, hsum.2, (hall k).2, ← hcsk, evP_smul, map_natCast]
    have hs : ∑ j ∈ Finset.range (d + 1), evM ι x ks (if j ≤ k then afMulM (S.getD j [])
        (zAtM cols.length (lauLM p' S cols d c c) c (k - j)) else afZM cols.length) =
        ∑ j ∈ Finset.range (d + 1),
          (if j ≤ k then (S.map (evP ι x)).getD j 0 * zs (k - j) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        split_ifs
        · rw [(afMulM_val ι x ks _ _ (hall (k - j)).1).2, (hall (k - j)).2, hev]
        · exact afZM_val ι x ks _
    rw [hs, ← hzeq k, hlv]
    ring
  have d6' : dnM ι x ks.length r := by rw [hrdef, lauRM]; exact d6
  -- over one denominator, then coefficient by coefficient
  obtain ⟨c1, c2, c3⟩ := rfCommon_val ι x ks r (by rw [d6'.1]) d6'.2
  rw [hr0, zero_mul] at c3
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hrow
  have h4 := coef_lin_zeroL ι hι x hx ((ks.zip (rfCommon r).1).map fun p ↦ (p.1, toPoly p.2))
    (fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hK _ (List.of_mem_zip hq).1)
    (by rw [List.map_map]; exact c3) i
  rw [List.map_map] at h4
  rw [List.zip_map_right, List.map_map]
  refine Eq.trans ?_ h4
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, coeff_toPoly]

end Spec

end Uni
