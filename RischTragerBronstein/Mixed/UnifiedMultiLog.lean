import RischTragerBronstein.Mixed.UnifiedMultiPoly

/-!
# Classes of several terms over `ℚ(i)(x)(log(αx + β))`: several parameters

`uncL` (`UnifiedPairLog.lean`) excludes `(a_s + K a_t) m_s` elementary for one constant `K` by
the parametric equation of the top coefficients in `v = log(x − a)` (`rde_top_logBase`) or of the
next ones (`rde_top2_logBase`). Both conditions are linear in the right-hand side, so they hold
with several parameters: a solution `y ∈ C(x)(v)` of `y′ + χ y = a_s + ∑ K_u a_u` gives
`z ∈ C(x)` with `z′ + χ z = c_{s,n} + ∑ K_u c_{u,n}` (the coefficients of `vⁿ`); and when every
top equation has a solution `z_j = Y_j/D_j` (checked by `solOK`), `z = z_s + ∑ K_u z_u` solves the
merged top equation, and `w′ + χ w = ∑_j K_j (c_{j,n−1} − n z_j v′)` has a solution in `C(x)`.
The parametric equations over `C(x)` with several parameters then give no solution (no
hypothesis) or a relation between the constants (`relPar`, `relND`).

* `Uni.accL` (`accL_spec`): the pairs (numerator, denominator) over one denominator;
  `Uni.relND` (**`relND_spec`**);
* `Uni.relLM`: the test of the two levels; **`Uni.xlMultiK`** (`xlMultiK_spec`,
  `xlMultiK_ok : UOKN xlMultiK`), `Uni.tDecideXLMK`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Combinations of lists of coefficients -/

section CS

variable {E : Type*} [Field E]

/-- `c₀ + ∑_q b_q m_q`, coefficient by coefficient. -/
def csF (c0 : List E) : List (E × List E) → List E
  | [] => c0
  | q :: Q => csF (lcomb 1 q.1 c0 q.2) Q

lemma csF_hsum (v : E) : ∀ (Q : List (E × List E)) (c0 : List E),
    Differential.XB.hsum v (csF c0 Q) =
      Differential.XB.hsum v c0 + (Q.map fun q ↦ q.1 * Differential.XB.hsum v q.2).sum
  | [], c0 => by simp [csF]
  | q :: Q, c0 => by
    rw [csF, csF_hsum v Q, hsum_lcomb, List.map_cons, List.sum_cons]
    ring

lemma csF_getD (k : ℕ) : ∀ (Q : List (E × List E)) (c0 : List E),
    (csF c0 Q).getD k 0 = c0.getD k 0 + (Q.map fun q ↦ q.1 * q.2.getD k 0).sum
  | [], c0 => by simp [csF]
  | q :: Q, c0 => by
    rw [csF, csF_getD k Q, getD_lcomb, List.map_cons, List.sum_cons]
    ring

lemma csF_length (N : ℕ) : ∀ (Q : List (E × List E)) (c0 : List E), c0.length ≤ N →
    (∀ q ∈ Q, q.2.length ≤ N) → (csF c0 Q).length ≤ N
  | [], c0, h, _ => h
  | q :: Q, c0, h, hQ => by
    rw [csF]
    refine csF_length N Q _ ?_ fun q' hq' ↦ hQ q' (List.mem_cons_of_mem _ hq')
    rw [length_lcomb]
    exact max_le h (hQ q (List.mem_cons_self ..))

lemma csF_mem {S : Type*} [SetLike S E] [SubringClass S E] (M : S) :
    ∀ (Q : List (E × List E)) (c0 : List E), (∀ c ∈ c0, c ∈ M) →
      (∀ q ∈ Q, q.1 ∈ M ∧ ∀ c ∈ q.2, c ∈ M) → ∀ c ∈ csF c0 Q, c ∈ M
  | [], c0, h, _ => h
  | q :: Q, c0, h, hQ => by
    rw [csF]
    refine csF_mem M Q _ ?_ fun q' hq' ↦ hQ q' (List.mem_cons_of_mem _ hq')
    exact mem_lcomb M 1 q.1 (one_mem _) (hQ q (List.mem_cons_self ..)).1 c0 q.2 h
      (hQ q (List.mem_cons_self ..)).2

lemma hsum_map_div (v d : E) : ∀ l : List E,
    Differential.XB.hsum v (l.map (· / d)) = Differential.XB.hsum v l / d
  | [] => by simp [Differential.XB.hsum]
  | c :: l => by
    rw [List.map_cons, Differential.XB.hsum, Differential.XB.hsum, hsum_map_div v d l]
    ring

lemma getD_map_div (d : E) (l : List E) (k : ℕ) :
    (l.map (· / d)).getD k 0 = l.getD k 0 / d := by
  rcases Nat.lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ hk, zero_div]

end CS

/-! ### Pairs over one denominator, then the relations -/

section ND

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The pairs `(N_j, D_j)` over one denominator. -/
def accL : CPoly (NFC.NF f) × List (CPoly (NFC.NF f)) × CPoly (NFC.NF f) →
    List (CPoly (NFC.NF f) × CPoly (NFC.NF f)) →
    CPoly (NFC.NF f) × List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)
  | acc, [] => acc
  | acc, p :: l => accL (CPoly.mul acc.1 p.2,
      (acc.2.1.map fun A ↦ CPoly.mul A p.2) ++ [CPoly.mul p.1 acc.2.2], CPoly.mul acc.2.2 p.2) l

/-- **The relations of `y′ + Gn y = N₀/D₀ + ∑ K_j N_j/D_j`**. -/
def relND (Gn : CPoly (NFC.NF f)) (P0 : CPoly (NFC.NF f) × CPoly (NFC.NF f))
    (Ps : List (CPoly (NFC.NF f) × CPoly (NFC.NF f))) : Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  relPar f Gn (accL f (P0.1, [], P0.2) Ps).1 (accL f (P0.1, [], P0.2) Ps).2.1
    (accL f (P0.1, [], P0.2) Ps).2.2

variable {E : Type} [Field E] [Differential E] [CharZero E]

lemma accL_spec (ι : NFC.NF f →+* E) (x : E) :
    ∀ (l : List (CPoly (NFC.NF f) × CPoly (NFC.NF f)))
      (acc : CPoly (NFC.NF f) × List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)) (vs : List E),
      eval₂ ι x (toPoly acc.2.2) ≠ 0 → acc.2.1.length = vs.length →
      (∀ ks : List E, ks.length = vs.length →
        Differential.XB.sumKA ι x acc.2.2 ks acc.2.1 = ((ks.zip vs).map fun kv ↦ kv.1 * kv.2).sum) →
      (∀ p ∈ l, eval₂ ι x (toPoly p.2) ≠ 0) →
      eval₂ ι x (toPoly (accL f acc l).2.2) ≠ 0 ∧
      eval₂ ι x (toPoly (accL f acc l).1) / eval₂ ι x (toPoly (accL f acc l).2.2) =
        eval₂ ι x (toPoly acc.1) / eval₂ ι x (toPoly acc.2.2) ∧
      (accL f acc l).2.1.length = vs.length + l.length ∧
      ∀ ks : List E, ks.length = vs.length + l.length →
        Differential.XB.sumKA ι x (accL f acc l).2.2 ks (accL f acc l).2.1 =
          ((ks.zip (vs ++ l.map fun p ↦ eval₂ ι x (toPoly p.1) / eval₂ ι x (toPoly p.2))).map
            fun kv ↦ kv.1 * kv.2).sum
  | [], acc, vs, h1, h2, h3, _ => by
    refine ⟨h1, rfl, by simpa [accL] using h2, fun ks hks ↦ ?_⟩
    simp only [accL, List.map_nil, List.append_nil]
    exact h3 ks (by simpa using hks)
  | p :: l, acc, vs, h1, h2, h3, hl => by
    have hp := hl p (List.mem_cons_self ..)
    have key := accL_spec ι x l (CPoly.mul acc.1 p.2,
      (acc.2.1.map fun A ↦ CPoly.mul A p.2) ++ [CPoly.mul p.1 acc.2.2], CPoly.mul acc.2.2 p.2)
      (vs ++ [eval₂ ι x (toPoly p.1) / eval₂ ι x (toPoly p.2)])
      (by simp only [toPoly_mul, eval₂_mul]; exact mul_ne_zero h1 hp)
      (by simp [h2])
      (fun ks hks ↦ by
        simp only
        obtain ⟨ks', k, rfl⟩ : ∃ ks' k, ks = ks' ++ [k] := by
          rcases List.eq_nil_or_concat ks with rfl | ⟨L, b, rfl⟩
          · simp at hks
          · exact ⟨L, b, List.concat_eq_append ..⟩
        have hl' : ks'.length = vs.length := by simpa using hks
        rw [sumKA_append f ι x _ _ _ (by simp [h2, hl']), sumKA_scale f ι x _ _ hp, h3 ks' hl',
          List.zip_append hl', List.map_append, List.sum_append]
        simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, toPoly_mul, eval₂_mul]
        rw [mul_comm (eval₂ ι x (toPoly acc.2.2)), mul_div_mul_right _ _ h1])
      (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
    obtain ⟨k1, k2, k3, k4⟩ := key
    refine ⟨k1, ?_, ?_, fun ks hks ↦ ?_⟩
    · rw [accL, k2, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul, mul_div_mul_right _ _ hp]
    · rw [accL, k3]
      simp
      omega
    · rw [accL, k4 ks (by simp at hks ⊢; omega), List.map_cons, List.append_assoc]
      rfl

set_option maxHeartbeats 1600000 in
/-- **The relations of `relND` hold.** -/
theorem relND_spec (ι : NFC.NF f →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    (Gn : CPoly (NFC.NF f)) (P0 : CPoly (NFC.NF f) × CPoly (NFC.NF f))
    (Ps : List (CPoly (NFC.NF f) × CPoly (NFC.NF f))) (c : (ℚ × ℚ) × List (ℚ × ℚ))
    (h : relND f Gn P0 Ps = some c) (hGn : toPoly Gn ≠ 0)
    (hD : ∀ p ∈ P0 :: Ps, eval₂ ι x (toPoly p.2) ≠ 0)
    (ks : List E) (hlen : ks.length = Ps.length) (hks : ∀ k ∈ ks, k′ = 0)
    (y : E) (hy : y ∈ Fl x [])
    (heq : y′ + eval₂ ι x (toPoly Gn) * y =
      eval₂ ι x (toPoly P0.1) / eval₂ ι x (toPoly P0.2) + ((ks.zip Ps).map fun kp ↦
        kp.1 * (eval₂ ι x (toPoly kp.2.1) / eval₂ ι x (toPoly kp.2.2))).sum) :
    qv f ι c.1 + ((ks.zip c.2).map fun kq ↦ qv f ι kq.2 * kq.1).sum = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := accL_spec f ι x Ps (P0.1, [], P0.2) [] (hD P0 (List.mem_cons_self ..))
    rfl (fun ks hks ↦ by
      rw [List.length_nil, List.length_eq_zero_iff] at hks
      subst hks
      simp [Differential.XB.sumKA]) fun p hp ↦ hD p (List.mem_cons_of_mem _ hp)
  refine relPar_spec f ι hι x hx Gn _ _ _ c h hGn (fun h0 ↦ a1 (by rw [h0, eval₂_zero])) ks
    (by rw [a3, hlen]; simp) hks y hy ?_
  rw [heq, a2, a4 ks (by simp [hlen]), List.nil_append, List.zip_map_right, List.map_map]
  rfl

end ND

/-! ### The test over the logarithm -/

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The solution `Y/D` of the equation of the coefficient of `vⁿ`, checked. -/
def solL (Gn : CPoly (NFC.NF f)) (n : ℕ) (us : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)) :
    Option (CPoly (NFC.NF f)) :=
  match CPoly.prdeRationalG Gn [1] (us.1.getD n []) [] us.2 with
  | some ys => if solOK Gn ys.2 (us.1.getD n []) us.2 then some ys.2 else none
  | none => none

/-- The right-hand side of the level below the top: `c_{n−1} − n (Y/D) v′`, `v′ = En/Ed`. -/
def lev2 (En Ed : CPoly (NFC.NF f)) (n : ℕ) (us : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))
    (Y : CPoly (NFC.NF f)) : CPoly (NFC.NF f) × CPoly (NFC.NF f) :=
  (CPoly.sub (CPoly.mul (us.1.getD (n - 1) []) Ed) (CPoly.smul ((n : ℕ) : NFC.NF f)
    (CPoly.mul Y En)), CPoly.mul us.2 Ed)

/-- The degree bound `n`: every list has length `≤ n + 1`. -/
def degLM (us : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))
    (wts : List (List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))) : ℕ :=
  wts.foldr (fun w m ↦ max w.1.length m) us.1.length - 1

/-- **The relations over the logarithm**: the coefficients of `vⁿ`, then of `v^{n−1}`. -/
def relLM (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f))) (s : XT)
    (R : List XT) : Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  match rdV f base s.2, mapO (fun u ↦ rdV f base u.2) R with
  | some us, some wts =>
    (relND f (CPoly.deriv (qcomb ps s.1)) (us.1.getD (degLM f us wts) [], us.2)
      (wts.map fun w ↦ (w.1.getD (degLM f us wts) [], w.2))).orElse fun _ ↦
      if 0 < degLM f us wts then
        match solL f (CPoly.deriv (qcomb ps s.1)) (degLM f us wts) us,
          mapO (solL f (CPoly.deriv (qcomb ps s.1)) (degLM f us wts)) wts with
        | some ys, some yts =>
          relND f (CPoly.deriv (qcomb ps s.1)) (lev2 f En Ed (degLM f us wts) us ys)
            ((wts.zip yts).map fun wy ↦ lev2 f En Ed (degLM f us wts) wy.1 wy.2)
        | _, _ => none
      else none
  | _, _ => none

end Dec

/-- **A class of terms of one character over `ℚ(i)(x)(log u)`, several parameters.** -/
def xlMultiForK (u e : UE) : Option (Option UE) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.log u) ||
          decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.log u ∈ e.nodes) then
      (primED false u).bind fun ED ↦
        if primChk false u ED.1 ED.2 && !isZero ED.2 && affChk ED then
          (polys fIae (expNodes e)).bind fun ps ↦
            (xparN (.log u) (expNodes e) e).bind fun l ↦
              if (grpX l).any (fun s ↦ !isZero (CPoly.deriv (qcomb ps s.1)) &&
                  decide (3 ≤ ((grpX l).filter fun u ↦ sameCh fIae ps u.1 s.1).length)) then
                multiRuleK 2 (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
                  (fun c c' ↦ !sameCh fIae ps c c') (lwP fIae ps)
                  (relLM fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps) (expNodes e)
                  ((grpX l).map fun s ↦
                    (s, decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps s))
              else none
        else none
    else none
  else none

/-- **A class of terms of one character over `ℚ(i)(x)(log u)`, several parameters**: the
unique logarithm node. -/
def xlMultiK (e : UE) : Option (Option UE) :=
  match primNodes e with
  | [(false, u)] => xlMultiForK u e
  | _ => none

/-- `runTrigNK` with `xlMultiK`, under the gate of `tDecideXL`. -/
def tDecideXLMK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xlMultiK bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma sum_val_rdV (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] {E' : Type} [Field E']
    (x : E) (ρ : UE → E) (base : UE) (ι : NFC.NF f →+* E) (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) (ψ : E →+* E') (K : XT → E) :
    ∀ (R : List XT) (wts : List (List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))),
      R.map (fun u ↦ rdV f base u.2) = wts.map some →
      ψ ((R.map fun u ↦ K u * UE.val x ρ u.2).sum) =
        ((R.zip wts).map fun uw ↦ ψ (K uw.1) *
          (evV (ψ.comp ι) (ψ x) (ψ (ρ base)) uw.2.1 /
            eval₂ (ψ.comp ι) (ψ x) (toPoly uw.2.2))).sum
  | u :: R, w :: wts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨-, hv⟩ := rdV_val f x ρ base ι hι hinj u.2 w h.1
    rw [List.map_cons, List.sum_cons, map_add, map_mul, hv, map_div₀, evV_map,
      Polynomial.hom_eval₂, sum_val_rdV f x ρ base ι hι hinj ψ K R wts h.2, List.zip_cons_cons,
      List.map_cons, List.sum_cons]
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma rdV_den (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (x : E) (ρ : UE → E) (base : UE) (ι : NFC.NF f →+* E) (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (R : List XT) (wts : List (List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))),
      R.map (fun u ↦ rdV f base u.2) = wts.map some → ∀ w ∈ wts, toPoly w.2 ≠ 0
  | u :: R, w :: wts, h, w', hw' => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact (rdV_val f x ρ base ι hι hinj u.2 w' h.1).1
    · exact rdV_den f x ρ base ι hι hinj R wts h.2 w' hw'
  | [], [], _, _, hw' => by cases hw'
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

lemma degLM_le (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (us : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))
    (wts : List (List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))) :
    us.1.length ≤ degLM f us wts + 1 ∧ ∀ w ∈ wts, w.1.length ≤ degLM f us wts + 1 := by
  have h1 : ∀ (l : List (List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))) (b : ℕ),
      b ≤ l.foldr (fun w m ↦ max w.1.length m) b ∧
        ∀ w ∈ l, w.1.length ≤ l.foldr (fun w m ↦ max w.1.length m) b := by
    intro l b
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨le_trans ih.1 (le_max_right _ _), le_max_left _ _,
        fun w' hw' ↦ le_trans (ih.2 w' hw') (le_max_right _ _)⟩
  obtain ⟨h2, h3⟩ := h1 wts us.1.length
  unfold degLM
  exact ⟨by omega, fun w hw ↦ by have := h3 w hw; omega⟩

lemma sum_deriv_lin {α : Type*} (μ : E) (k z : α → E) :
    ∀ l : List α, (∀ a ∈ l, (k a)′ = 0) →
      ((l.map fun a ↦ k a * z a).sum)′ + μ * (l.map fun a ↦ k a * z a).sum =
        (l.map fun a ↦ k a * ((z a)′ + μ * z a)).sum
  | [], _ => by simp
  | a :: l, hk => by
    rw [List.map_cons, List.sum_cons, map_add, Derivation.leibniz, hk a (List.mem_cons_self ..),
      List.map_cons, List.sum_cons, ← sum_deriv_lin μ k z l fun a' ha' ↦
        hk a' (List.mem_cons_of_mem _ ha')]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring

lemma sum_mul_sub {α : Type*} (k A B : α → E) (c : E) : ∀ l : List α,
    (l.map fun a ↦ k a * (A a - c * B a)).sum =
      (l.map fun a ↦ k a * A a).sum - c * (l.map fun a ↦ k a * B a).sum
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      sum_mul_sub k A B c l]
    ring

lemma sum_zip3 {β γ : Type*} (g : E → β → E) : ∀ (ks : List E) (ws : List β) (ys : List γ),
    ws.length = ys.length →
    ((ks.zip (ws.zip ys)).map fun t ↦ g t.1 t.2.1).sum = ((ks.zip ws).map fun p ↦ g p.1 p.2).sum
  | k :: ks, w :: ws, y :: ys, h => by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, sum_zip3 g ks ws ys (by simpa using h)]
  | [], _, _, _ => by simp
  | _ :: _, [], [], _ => by simp
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

set_option maxHeartbeats 12800000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xlMultiForK` is correct**: not elementary, when the expression it returns does not
vanish. -/
theorem xlMultiForK_spec (u e : UE) (r : Option UE) (h : xlMultiForK u e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlMultiForK at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨hnodes0, hκm⟩, hbm⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.log u ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨hpc, hEd⟩, haff⟩ := hchk
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hps hl
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.log u ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, expNodes, List.mem_dedup] at hN
    exact (List.mem_filter.mp hN).1
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  -- the logarithm
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.log u) := ⟨_, rfl⟩
  have hpd : v′ = P x ED.1 / P x ED.2 := by
    rw [hvdef]
    exact prim_deriv false u ED.1 ED.2 hpc hC x ρ hx e hR hbm
  have hEd0 : P x ED.2 ≠ 0 := P_ne_zero hC x hx _ hEd
  have hvι : v′ = eval₂ ι x (toPoly (castNF fIae ED.1)) /
      eval₂ ι x (toPoly (castNF fIae ED.2)) := by
    rw [eval₂_castNF, eval₂_castNF]; exact hpd
  obtain ⟨a, ha, hv⟩ : ∃ a : E, a′ = 0 ∧ v′ * (x - a) = 1 := by
    unfold affChk at haff
    split at haff
    · rename_i c b c' h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at haff
      obtain ⟨rfl, hc0⟩ := haff
      have hcE : (c : E) ≠ 0 := by exact_mod_cast hc0
      have hP1 : P x ED.1 = (c : E) := by
        unfold P
        rw [← toPoly_trim, h1]
        simp [CPoly.toPoly]
      have hP2 : P x ED.2 = (b : E) + (c : E) * x := by
        unfold P
        rw [← toPoly_trim, h2]
        simp [CPoly.toPoly]
      refine ⟨((-(b / c) : ℚ) : E), Differential.deriv_ratCast_L _, ?_⟩
      rw [hP2] at hEd0
      rw [hpd, hP1, hP2]
      push_cast
      field_simp
      ring
    · cases haff
  -- the generators
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative Q) * ρ N := fun N hN ↦ by
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, toPoly p, by rw [h1, hv, deriv_eval₂_const ι hιc x hx]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
  have hgsP : Differential.XP.GenP x gs := by
    intro g hg
    rw [hgsdef] at hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    refine ⟨h2, h1, ?_, UE.val x ρ a, ?_, rfl⟩
    · show (UE.val x ρ a)′ ∈ _
      rw [hv, deriv_eval₂_const ι hιc x hx]
      exact eval₂_mem_PX ι hιc x _
    · rw [hv]
      exact eval₂_mem_PX ι hιc x _
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgsP g hg).1, (hgsP g hg).2.1⟩
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]
        exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative Q) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xparN_spec x ρ (.log u) ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpXN_spec x ρ (.log u) ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hchar : ∀ c : List ℤ, Differential.lin gs c =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps c))) := fun c ↦ by
    rw [hgsdef, hlin c, toPoly_deriv]
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      eval₂ ι x (derivative (toPoly (qcomb ps c))) * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlin]
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEn (.log u) c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c :=
    fun c t t₂ ht ↦ by
      rw [hvdef]
      exact toMEn_val x ρ (.log u) _ rfl rfl hιg c t ht
  -- a tree over `x`, `v` and a monomial of the exponentials
  have hGD : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      gDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) ps c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold gDecL at hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expPrim_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) _ _ _ (qcomb ps c) (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι (hmd c) (hm0 c) (ns.map ρ) hts
      (genT _) t
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool),
      zDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecL at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGD w t bz hw
    rw [hvc c t _ ht] at key
    exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool),
      decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTL at hb'
    split_ifs at hb' with hz
    · -- the monomial is a constant
      have hz' : derivative (toPoly (qcomb ps s.1)) = 0 := by
        rw [← toPoly_deriv]
        exact (CPoly.isZero_iff _).mp hz
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [hmd, hz', eval₂_zero, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecL at hb'
      obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      have key := hGD s.1 (ME.mul t (ME.atom 2)) b' hb'
      have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
          (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
        rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
        rfl
      rw [hv'] at key
      exact key
  have hinj : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have hsm : ∀ c c' : List ℤ, sameCh fIae ps c c' = true ↔
      Differential.lin gs c = Differential.lin gs c' := fun c c' ↦ by
    rw [hchar, hchar, sameCh, CPoly.isZero_iff, toPoly_sub]
    constructor
    · intro h1
      rw [sub_eq_zero.mp h1]
    · intro h1
      refine sub_eq_zero.mpr (sub_eq_zero.mp (hinj _ ?_))
      rw [eval₂_sub, h1, sub_self]
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XB.RXV x v := fun s hs ↦ by
    obtain ⟨-, t, ht⟩ := g1 s hs
    rw [hvdef]
    exact toMEn_RXV x ρ (.log u) hκ' s.2 t ht
  have hSc : ∀ c : E, c′ = 0 → c ∈ Differential.XB.RXV x v := fun c hc ↦
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  subst hgsdef
  split_ifs at h with hgate
  rw [← hnsdef] at h
  refine multiRuleK_spec x ρ ns
    (fun N hN ↦ by
      obtain ⟨a', p, rfl, -⟩ := hpm N hN
      rfl) hgs2 l' g2 (Differential.XB.RXV x v) hSc hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XB.hasElementaryIntegral_term_of_sum_logBase x hx v a ha hv _ hgsP gen
        G c2 c1 w hwG hw0 hEG)
    2 (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
    (fun c c' ↦ !sameCh fIae ps c c')
    (fun s _ hnz h0 ↦ by
      rw [hchar] at h0
      have h1 := (CPoly.isZero_iff _).mpr (hinj _ h0)
      simp [h1] at hnz)
    (fun s _ t _ h1 ↦ (hsm _ _).mp h1)
    (fun s _ t _ h1 h2 ↦ by
      simp [(hsm _ _).mpr h2] at h1)
    (decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps) hT
    (lwP fIae ps) (relLM fIae (castNF fIae ED.1) (castNF fIae ED.2) (.log u) ps) ?_
    e hvale r h hw
  -- the relations of the two levels
  intro s hs R hRl c hu hclen hs0 K hK hE
  unfold relLM at hu
  split at hu
  swap
  · cases hu
  rename_i us wts hus hwts
  obtain ⟨hu0, hua⟩ := rdV_val fIae x ρ (.log u) ι hιg hinj s.2 us hus
  have hwts' := mapO_spec _ R wts hwts
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = degLM fIae us wts := ⟨_, rfl⟩
  rw [← hndef] at hu
  obtain ⟨hn1, hn2⟩ := degLM_le fIae us wts
  rw [← hndef] at hn1 hn2
  obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
    Differential.XB.exists_rde_of_sum_logBase x hx v a ha hv _ hgsP gen
      [(s.1, UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum)]
      (fun p hp ↦ by
        rw [List.mem_singleton.mp hp]
        refine add_mem (hcoefR s hs) (list_sum_mem fun z hz ↦ ?_)
        obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hz
        exact mul_mem (hSc _ (hK u' hu')) (hcoefR u' (hRl u' hu')))
      (List.nodup_singleton _) (s.1, UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum)
      (List.mem_singleton_self _) hs0
      (by
        rw [List.map_singleton, List.sum_singleton, Differential.XP.termVal', mono_gsOf]
        exact hE)
  -- the equation in the extension, on the codes
  have hev : ∀ P : (NFC.NF fIae)[X], ψ (eval₂ ι x P) = eval₂ (ψ.comp ι) (ψ x) P :=
    fun P ↦ Polynomial.hom_eval₂ P ι ψ x
  have hιc' : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ by
    change (ψ (ι r))′ = 0
    rw [hψd, hιc, map_zero]
  have hx' : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
  have hinj' : ∀ P : (NFC.NF fIae)[X], eval₂ (ψ.comp ι) (ψ x) P = 0 → P = 0 :=
    eval₂_x_inj (ψ.comp ι) hιc' (ψ x) hx'
  have hu1 : eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) ≠ 0 := fun h0 ↦ hu0 (hinj' _ h0)
  have hwd := rdV_den fIae x ρ (.log u) ι hιg hinj R wts hwts'
  have hw1 : ∀ w ∈ wts, eval₂ (ψ.comp ι) (ψ x) (toPoly w.2) ≠ 0 := fun w hw h0 ↦
    hwd w hw (hinj' _ h0)
  have hGn0 : toPoly (CPoly.deriv (qcomb ps s.1)) ≠ 0 := fun h0 ↦ hs0 (by
    rw [hchar, h0, eval₂_zero])
  have hK' : ∀ u ∈ R, (ψ (K u))′ = 0 := fun u hu ↦ by rw [hψd, hK u hu, map_zero]
  have hPXm : ∀ P : (NFC.NF fIae)[X],
      eval₂ (ψ.comp ι) (ψ x) P ∈ Differential.Fl (ψ x) [] := fun P ↦
    Differential.XP.PX_le_Fl (ψ x) [] (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) P)
  have hlen : R.length = wts.length := by
    have := congrArg List.length hwts'
    simpa using this
  have hzipK : ∀ u ∈ (R.zip wts).map Prod.fst, (ψ (K u))′ = 0 := fun u hu ↦ by
    obtain ⟨uw, huw, rfl⟩ := List.mem_map.mp hu
    exact hK' _ (List.of_mem_zip huw).1
  obtain ⟨cs, hcsdef⟩ : ∃ cs : List E', cs = csF (us.1.map fun q ↦
      eval₂ (ψ.comp ι) (ψ x) (toPoly q) / eval₂ (ψ.comp ι) (ψ x) (toPoly us.2))
      ((R.zip wts).map fun uw ↦ (ψ (K uw.1) / eval₂ (ψ.comp ι) (ψ x) (toPoly uw.2.2),
        uw.2.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q))) := ⟨_, rfl⟩
  have hcs : ∀ c ∈ cs, c ∈ Differential.Fl (ψ x) [] := by
    rw [hcsdef]
    refine csF_mem _ _ _ (fun c hc ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
      exact div_mem (hPXm _) (hPXm _)
    · obtain ⟨uw, huw, rfl⟩ := List.mem_map.mp hq
      refine ⟨div_mem (Differential.const_mem_Fl (ψ x) [] (hK' _ (List.of_mem_zip huw).1))
        (hPXm _), fun c hc ↦ ?_⟩
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
      exact hPXm _
  have hcslen : cs.length ≤ n + 1 := by
    rw [hcsdef]
    refine csF_length _ _ _ (by simpa using hn1) fun q hq ↦ ?_
    obtain ⟨uw, huw, rfl⟩ := List.mem_map.mp hq
    simpa using hn2 _ (List.of_mem_zip huw).2
  have hsum : y′ + eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * y =
      Differential.XB.hsum (ψ v) cs := by
    simp only at heq
    rw [hchar, hua, map_add, map_div₀, hev, hev, evV_map,
      sum_val_rdV fIae x ρ (.log u) ι hιg hinj ψ K R wts hwts'] at heq
    have h1 : (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q) /
        eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) =
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)).map
          (· / eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) := by
      rw [List.map_map]
      rfl
    rw [heq, hcsdef, csF_hsum, h1, hsum_map_div, ← hvdef, evV]
    congr 1
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun uw _ ↦ ?_)
    simp only [Function.comp, evV]
    ring
  have hgetD : ∀ k : ℕ, cs.getD k 0 =
      eval₂ (ψ.comp ι) (ψ x) (toPoly (us.1.getD k [])) /
        eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) +
      (((R.map fun u ↦ ψ (K u)).zip (wts.map fun w ↦ (w.1.getD k [], w.2))).map fun kp ↦
        kp.1 * (eval₂ (ψ.comp ι) (ψ x) (toPoly kp.2.1) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly kp.2.2))).sum := fun k ↦ by
    rw [hcsdef, csF_getD]
    have h1 : (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q) /
        eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) =
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)).map
          (· / eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) := by
      rw [List.map_map]
      rfl
    rw [h1, getD_map_div, getD_map_ev, List.zip_map_left, List.zip_map_right, List.map_map,
      List.map_map, List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun uw _ ↦ ?_)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, getD_map_ev]
    ring
  have hq : ∀ q : ℚ × ℚ, ψ (UE.val x ρ (cstU q.1 q.2)) = qv fIae (ψ.comp ι) q := fun q ↦ by
    rw [qv_cstU fIae x ρ ι hιg q, qv, qv, map_add, map_mul, map_ratCast, map_ratCast]
    rfl
  have hfin : qv fIae (ψ.comp ι) c.1 +
      (((R.map fun u ↦ ψ (K u)).zip c.2).map fun kq ↦ qv fIae (ψ.comp ι) kq.2 * kq.1).sum = 0 →
      UE.val x ρ (cstU c.1.1 c.1.2) +
        ((R.zip c.2).map fun uc ↦ UE.val x ρ (cstU uc.2.1 uc.2.2) * K uc.1).sum = 0 := by
    intro key
    apply ψ.injective
    rw [map_add, map_list_sum, map_zero, List.map_map, hq]
    rw [List.zip_map_left, List.map_map] at key
    refine Eq.trans ?_ key
    congr 1
    refine congrArg List.sum (List.map_congr_left fun uc _ ↦ ?_)
    simp only [Function.comp_apply, map_mul, hq, Prod.map_fst, Prod.map_snd, id_eq]
  have hD2 : ∀ k, ∀ p ∈ ((us.1.getD k [], us.2) :: wts.map fun w ↦ (w.1.getD k [], w.2)),
      eval₂ (ψ.comp ι) (ψ x) (toPoly p.2) ≠ 0 := fun k p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hu1
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      exact hw1 w hw
  have hRK : ∀ k ∈ R.map fun u ↦ ψ (K u), k′ = 0 := fun k hk ↦ by
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hk
    exact hK' u' hu'
  rcases hrn : relND fIae (CPoly.deriv (qcomb ps s.1)) (us.1.getD n [], us.2)
      (wts.map fun w ↦ (w.1.getD n [], w.2)) with _ | c'
  · -- the coefficients of `v^{n−1}`
    rw [hrn] at hu
    simp only [Option.orElse] at hu
    split_ifs at hu with hn0
    split at hu
    swap
    · cases hu
    rename_i ys yts hys hyts
    have hyts' := mapO_spec _ wts yts hyts
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hsolL : ∀ (us' : List (CPoly (NFC.NF fIae)) × CPoly (NFC.NF fIae)) (Y : CPoly _),
        solL fIae (CPoly.deriv (qcomb ps s.1)) (m + 1) us' = some Y →
        eval₂ (ψ.comp ι) (ψ x) (toPoly us'.2) ≠ 0 →
        (eval₂ (ψ.comp ι) (ψ x) (toPoly Y) / eval₂ (ψ.comp ι) (ψ x) (toPoly us'.2))′ +
          eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) *
            (eval₂ (ψ.comp ι) (ψ x) (toPoly Y) / eval₂ (ψ.comp ι) (ψ x) (toPoly us'.2)) =
          eval₂ (ψ.comp ι) (ψ x) (toPoly (us'.1.getD (m + 1) [])) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly us'.2) := fun us' Y hY hD ↦ by
      unfold solL at hY
      split at hY
      · split_ifs at hY with hok
        obtain rfl := Option.some.inj hY
        exact solOK_val (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hok hD
      · cases hY
    have hlen2 : wts.length = yts.length := by
      have := congrArg List.length hyts'
      simpa using this
    obtain ⟨T, hTdef⟩ : ∃ T : List (E' × (List (CPoly (NFC.NF fIae)) × CPoly (NFC.NF fIae)) ×
        CPoly (NFC.NF fIae)), T = (R.map fun u ↦ ψ (K u)).zip (wts.zip yts) := ⟨_, rfl⟩
    have hTk : ∀ t ∈ T, t.1′ = 0 := fun t ht ↦ by
      rw [hTdef] at ht
      exact hRK _ (List.of_mem_zip ht).1
    have hTsol : ∀ t ∈ T, eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2) ≠ 0 ∧
        solL fIae (CPoly.deriv (qcomb ps s.1)) (m + 1) t.2.1 = some t.2.2 := fun t ht ↦ by
      rw [hTdef] at ht
      have h1 := (List.of_mem_zip ht).2
      refine ⟨hw1 _ (List.of_mem_zip h1).1, ?_⟩
      obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem h1
      have hi1 : i < wts.length := by simp at hi; omega
      have hi2 : i < yts.length := by simp at hi; omega
      have h2 := congrArg (·[i]?) hyts'
      simp only [List.getElem?_map] at h2
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      rw [← hi', List.getElem_zip]
      exact h2
    have hzT : ∀ k : ℕ, (T.map fun t ↦ t.1 *
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (t.2.1.1.getD k [])) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2))).sum =
        (((R.map fun u ↦ ψ (K u)).zip (wts.map fun w ↦ (w.1.getD k [], w.2))).map
          fun kp ↦ kp.1 * (eval₂ (ψ.comp ι) (ψ x) (toPoly kp.2.1) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly kp.2.2))).sum := fun k ↦ by
      rw [hTdef, sum_zip3 (fun (k' : E') (w : List (CPoly (NFC.NF fIae)) × CPoly (NFC.NF fIae)) ↦
        k' * (eval₂ (ψ.comp ι) (ψ x) (toPoly (w.1.getD k [])) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly w.2))) _ wts yts hlen2, List.zip_map_right,
        List.map_map]
      rfl
    have hvE : (ψ v)′ = eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.1)) /
        eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.2)) := by
      rw [hψd, hvι, map_div₀, hev, hev]
    have hEd1 : eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.2)) ≠ 0 := by
      rw [← hev, eval₂_castNF]
      exact (map_ne_zero_iff _ ψ.injective).mpr hEd0
    have hlev : ∀ (w : List (CPoly (NFC.NF fIae)) × CPoly (NFC.NF fIae)) (Y : CPoly _),
        eval₂ (ψ.comp ι) (ψ x) (toPoly w.2) ≠ 0 →
        eval₂ (ψ.comp ι) (ψ x) (toPoly (lev2 fIae (castNF fIae ED.1) (castNF fIae ED.2)
          (m + 1) w Y).1) / eval₂ (ψ.comp ι) (ψ x) (toPoly (lev2 fIae (castNF fIae ED.1)
            (castNF fIae ED.2) (m + 1) w Y).2) =
          eval₂ (ψ.comp ι) (ψ x) (toPoly (w.1.getD m [])) / eval₂ (ψ.comp ι) (ψ x) (toPoly w.2) -
            ((m : E') + 1) * (eval₂ (ψ.comp ι) (ψ x) (toPoly Y) /
              eval₂ (ψ.comp ι) (ψ x) (toPoly w.2)) * (ψ v)′ := fun w Y hw0 ↦ by
      rw [hvE]
      simp only [lev2, Nat.add_sub_cancel, toPoly_mul, toPoly_sub, toPoly_smul, eval₂_mul,
        eval₂_sub, eval₂_C, Nat.cast_add, Nat.cast_one]
      field_simp
      rw [map_add, map_natCast, map_one]
      ring
    obtain ⟨z, hzdef⟩ : ∃ z : E', z = eval₂ (ψ.comp ι) (ψ x) (toPoly ys) /
        eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) + (T.map fun t ↦ t.1 *
          (eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.2) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2))).sum := ⟨_, rfl⟩
    have hzm : z ∈ Differential.Fl (ψ x) [] := by
      rw [hzdef]
      refine add_mem (div_mem (hPXm _) (hPXm _)) (list_sum_mem fun c hc ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact mul_mem (Differential.const_mem_Fl (ψ x) [] (hTk t ht)) (div_mem (hPXm _) (hPXm _))
    have hztop : z′ + eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * z =
        cs.getD (m + 1) 0 := by
      have h1 := sum_deriv_lin (eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))))
        (fun t : E' × (List (CPoly (NFC.NF fIae)) × CPoly (NFC.NF fIae)) × CPoly (NFC.NF fIae) ↦
          t.1) (fun t ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.2) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2)) T hTk
      have h2 := hsolL us ys hys hu1
      have h3 : (T.map fun t ↦ t.1 * ((eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.2) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2))′ +
          eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) *
            (eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.2) /
              eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2)))).sum =
          (T.map fun t ↦ t.1 * (eval₂ (ψ.comp ι) (ψ x) (toPoly (t.2.1.1.getD (m + 1) [])) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2))).sum :=
        congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [hsolL _ _ (hTsol t ht).2 (hTsol t ht).1])
      rw [hgetD, ← hzT, hzdef, map_add]
      linear_combination h2 + h1 + h3
    obtain ⟨w, hwm, hweq⟩ := Differential.XB.rde_top2_logBase (ψ x) hx' (ψ v) (ψ a)
      (by rw [hψd, ha, map_zero])
      (by rw [hψd, ← map_sub, ← map_mul, hv, map_one])
      _ (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) (fun h0 ↦ hGn0 (hinj' _ h0)) y hy cs hcs m
      (by omega) hsum z hzm hztop
    refine hfin (relND_spec fIae (ψ.comp ι) hιc' (ψ x) hx' _ _ _ c hu hGn0 ?_ _
      (by simp [hlen, hlen2]) hRK w hwm ?_)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [lev2, toPoly_mul, eval₂_mul]
        exact mul_ne_zero hu1 hEd1
      · obtain ⟨wy, hwy, rfl⟩ := List.mem_map.mp hp
        simp only [lev2, toPoly_mul, eval₂_mul]
        exact mul_ne_zero (hw1 _ (List.of_mem_zip hwy).1) hEd1
    · rw [hweq, hlev us ys hu1, hgetD m, ← hzT m, List.zip_map_right, List.map_map, ← hTdef]
      have h4 : (T.map ((fun kp : E' × CPoly (NFC.NF fIae) × CPoly (NFC.NF fIae) ↦
          kp.1 * (eval₂ (ψ.comp ι) (ψ x) (toPoly kp.2.1) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly kp.2.2))) ∘
          Prod.map id (fun wy ↦ lev2 fIae (castNF fIae ED.1) (castNF fIae ED.2) (m + 1)
            wy.1 wy.2))).sum =
          (T.map fun t ↦ t.1 * (eval₂ (ψ.comp ι) (ψ x) (toPoly (t.2.1.1.getD m [])) /
            eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2) - ((m : E') + 1) * (ψ v)′ *
              (eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.2) /
                eval₂ (ψ.comp ι) (ψ x) (toPoly t.2.1.2)))).sum :=
        congrArg List.sum (List.map_congr_left fun t ht ↦ by
          simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
          rw [hlev _ _ (hTsol t ht).1]
          ring)
      rw [h4, sum_mul_sub, hzdef]
      ring
  · -- the coefficients of `vⁿ`
    rw [hrn] at hu
    simp only [Option.orElse] at hu
    obtain rfl := Option.some.inj hu
    obtain ⟨z, hz, hzeq⟩ := Differential.XB.rde_top_logBase (ψ x) hx' (ψ v) (ψ a)
      (by rw [hψd, ha, map_zero])
      (by rw [hψd, ← map_sub, ← map_mul, hv, map_one])
      _ (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) (fun h0 ↦ hGn0 (hinj' _ h0)) y hy cs hcs n hcslen
      hsum
    rw [hgetD] at hzeq
    exact hfin (relND_spec fIae (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hrn hGn0 (hD2 n) _
      (by simp [hlen]) hRK z hz hzeq)

/-- **`xlMultiK` is correct.** -/
theorem xlMultiK_spec (e : UE) (r : Option UE) (h : xlMultiK e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlMultiK at h
  split at h
  · exact xlMultiForK_spec _ e r h hC hconst x ρ hx hR hG hw
  · cases h

theorem xlMultiK_ok : UOKN xlMultiK :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xlMultiK_spec e₀ r h hC hconst x ρ hx hR hG hw

/-- **Sines and cosines of several polynomial arguments over a logarithm, a class of three or
more terms, several parameters**: an answer of `tDecideXLMK` means *not elementary* when the
expression `W` it returns does not vanish in the realizations of the reading
(`runTrigNK_spec`). -/
theorem tDecideXLMK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXLMK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXLMK at h
  split_ifs at h
  exact runTrigNK_spec xlMultiK xlMultiK_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Spec

end Uni
