import RischTragerBronstein.Mixed.NKNormalTRE253

/-!
# (a253) The first candidate of `preTRE` on smooth one-segment curves

`preTRE_complete`: under the hypotheses of `exactTRE_normal` (constant curve over an exponential,
one-segment Newton polygons at `t = 0` and at infinity, no singular point with `t ≠ 0`), and when
the code `Pp` of the curve has the length, the order at `0` and the degree of `F₀`'s data
(`Pp.length = n`, `trailG a₀ = d₀`, `degG a₀ = d`: what the candidate generator reads), **some
candidate of `preTRE` (the first) is accepted by the exact test `exactTRE`**.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Polynomial IntermediateField Differential

namespace RTB.Lat253

/-- `ρ = (e j) mod n`. -/
lemma rho_emod (n : ℕ) (e : ℤ) (j : ℕ) : rho n e j = (e * j) % (n : ℤ) := by
  unfold rho al
  rw [sub_zero, Int.emod_def]
  ring

lemma rho_neg_nat {n : ℕ} (hn : 0 < n) (d j : ℕ) :
    rho n (-(d : ℤ)) j = (((n - j * d % n) % n : ℕ) : ℤ) := by
  rw [rho_emod]
  have hlt : j * d % n < n := Nat.mod_lt _ hn
  have hx : ((j * d : ℕ) : ℤ) = n * ((j * d / n : ℕ) : ℤ) + ((j * d % n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (j * d) n).symm
  have e1 : -(d : ℤ) * j = ((n - j * d % n : ℕ) : ℤ) + n * (-((j * d / n : ℕ) : ℤ) - 1) := by
    rw [Nat.cast_sub hlt.le]
    push_cast at hx ⊢
    linarith
  rw [e1, Int.add_mul_emod_self_left]
  norm_cast

/-- `⌈i d/n⌉ − ⌊i d₀/n⌋` on natural numbers. -/
lemma rr_nat {n : ℕ} (hn : 0 < n) (d0 d i : ℕ) :
    rr n d0 d i = (((i * d + n - 1) / n : ℕ) : ℤ) - ((i * d0 / n : ℕ) : ℤ) := by
  unfold rr
  rw [al_nat]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have key : al n (-(d : ℤ)) i 0 = (((i * d + n - 1) / n : ℕ) : ℤ) := by
    set q := (i * d + n - 1) / n with hq
    have h1 : n * q ≤ i * d + n - 1 := Nat.mul_div_le _ _
    have h2 : i * d + n - 1 < n * (q + 1) := Nat.lt_mul_div_succ _ hn
    have h1' : (n : ℤ) * q ≤ i * d + n - 1 := by
      have : ((n * q : ℕ) : ℤ) ≤ ((i * d + n - 1 : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    have h2' : (i : ℤ) * d + n - 1 < n * (q + 1) := by
      have : ((i * d + n - 1 : ℕ) : ℤ) < ((n * (q + 1) : ℕ) : ℤ) := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    obtain ⟨s1, s2⟩ := al_spec hn (-(d : ℤ)) i 0
    apply le_antisymm
    · exact al_le hn _ _ _ _ (by nlinarith)
    · have : (n : ℤ) * ((q : ℤ) - 1) < n * al n (-(d : ℤ)) i 0 := by nlinarith
      have := lt_of_mul_lt_mul_left this hn'.le
      omega
  rw [key]
  ring

end RTB.Lat253

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX RTB.Lat253

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma toPoly_rep253 (m : ℕ) (h : T.Tr m) (k : ℕ) :
    GPoly.toPoly (T.MP m h) (List.replicate k (MO Fc ks m).zero ++ [(MO Fc ks m).one]) = X ^ k := by
  induction k with
  | zero => simp [GPoly.toPoly_cons, GPoly.toPoly_nil, (T.MP m h).sem_one]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, GPoly.toPoly_cons, ih, (T.MP m h).sem_zero, map_zero,
      zero_add, pow_succ, mul_comm]

lemma sem_tPowC253 (m : ℕ) (h1 : T.Tr (m + 1)) (k : ℕ) :
    (T.MPr (m + 1) h1).sem (tPowC Fc ks m k) = T.tau m ^ k := by
  rw [MPr_sem, T.sem_MP_succ]
  change T.phi m (GPoly.toPoly (T.MP m _) (List.replicate k (MO Fc ks m).zero ++ [(MO Fc ks m).one])) /
    T.phi m (GPoly.toPoly (T.MP m _) [(MO Fc ks m).one]) = _
  rw [T.toPoly_rep253, show ([(MO Fc ks m).one] : GPoly (LC m)) =
    List.replicate 0 (MO Fc ks m).zero ++ [(MO Fc ks m).one] from rfl, T.toPoly_rep253, pow_zero,
    map_one, div_one, map_pow]

lemma sem_tInvPowC253 (m : ℕ) (h1 : T.Tr (m + 1)) (k : ℕ) :
    (T.MPr (m + 1) h1).sem (tInvPowC Fc ks m k) = (T.tau m)⁻¹ ^ k := by
  rw [MPr_sem, T.sem_MP_succ]
  change T.phi m (GPoly.toPoly (T.MP m _) [(MO Fc ks m).one]) /
    T.phi m (GPoly.toPoly (T.MP m _) (List.replicate k (MO Fc ks m).zero ++ [(MO Fc ks m).one])) = _
  rw [T.toPoly_rep253, show ([(MO Fc ks m).one] : GPoly (LC m)) =
    List.replicate 0 (MO Fc ks m).zero ++ [(MO Fc ks m).one] from rfl, T.toPoly_rep253, pow_zero,
    map_one, map_pow, one_div, inv_pow]

/-- **Some candidate of `preTRE` is accepted by `exactTRE`** on smooth one-segment constant
curves over an exponential (see the header). -/
theorem preTRE_complete (m : ℕ) (h1 : T.Tr (m + 1)) (hm : m < T.n) {a : LC m}
    (hk : ks m = .exp a) (htr : Transcendental (T.F m) (T.ts m))
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (hb0 : (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) ≠ 0)
    (F0 : ℚ[X][X]) (hF0 : F0.Monic) (hn : F0.natDegree ≠ 0)
    (P : GPoly (LC (m + 1))) (hPlen : P.length = F0.natDegree + 1)
    (hPsem : ∀ i, (T.MPr (m + 1) h1).sem (P.getD i (MOr Fc ks (m + 1)).zero) =
      T.phi m ((F0.coeff i).map (algebraMap ℚ (T.F m))))
    (θ : L) (hP : T.evθ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range F0.natDegree, (a j : L) * θ ^ j = 0 →
      ∀ j < F0.natDegree, a j = 0)
    (ha0 : F0.coeff 0 ≠ 0)
    (hw0 : ∀ i, 0 < i → i < F0.natDegree → F0.coeff i = 0 ∨
      (F0.coeff 0).natTrailingDegree * (F0.natDegree - i) <
        F0.natDegree * (F0.coeff i).natTrailingDegree)
    (hw : ∀ i, 0 < i → i < F0.natDegree → F0.coeff i = 0 ∨
      F0.natDegree * (F0.coeff i).natDegree < (F0.coeff 0).natDegree * (F0.natDegree - i))
    (U V : ℚ[X][X]) (k : ℕ) (S1 : ℚ[X]) (hS1 : S1.coeff 0 ≠ 0) (hS1sq : Squarefree S1)
    (hUV : U * F0 + V * derivative F0 = C (X ^ k * S1))
    (Pp : List (GPoly (LC m))) (hlenP : Pp.length = F0.natDegree)
    (hd0c : trailG (MO Fc ks m) (Pp.getD 0 []) = (F0.coeff 0).natTrailingDegree)
    (hdc : degG (MO Fc ks m) (Pp.getD 0 []) = (F0.coeff 0).natDegree)
    (f : List (LC (m + 1))) :
    ∃ c ∈ preTRE Fc ks m Pp,
      (exactTRE Fc ks m a rdeD c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 P c.1 c.2.1 f).isSome := by
  classical
  set n := F0.natDegree with hn'
  set d0 := (F0.coeff 0).natTrailingDegree with hd0
  set d := (F0.coeff 0).natDegree with hd
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  set ce : List ℤ := (List.range n).map fun i ↦
    (((i * d + n - 1) / n : ℕ) : ℤ) - ((i * d0 / n : ℕ) : ℤ) with hce
  set le : ℕ → ℕ → Bool := fun i j ↦ decide ((n - j * d % n) % n ≤ (n - i * d % n) % n) with hle
  set σ : List ℕ := (List.range n).mergeSort le with hσdef
  have hmem : (nkTc0 Fc ks m Pp, nkTi0 Fc ks m Pp, fun i ↦ ce.getD i 0, n, permQ n σ,
      transpQ n (permQ n σ)) ∈ preTRE Fc ks m Pp := by
    unfold preTRE
    rw [hlenP, hd0c, hdc]
    exact List.mem_map.mpr ⟨(ce, σ), List.mem_eraseDups.mpr List.mem_cons_self, rfl⟩
  refine ⟨_, hmem, ?_⟩
  have hσ : σ.Perm (List.range n) := List.mergeSort_perm _ _
  have hsorted : σ.Pairwise (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc ↦ by
      simp only [hle, decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b ↦ by simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hlen : σ.length = n := by rw [hσ.length_eq, List.length_range]
  refine T.exactTRE_normal m h1 hm hk htr rdeD hb0 F0 hF0 hn P hPlen hPsem θ hP hind d0 d ha0 rfl
    hw0 rfl hw U V k S1 hS1 hS1sq hUV _ _ ?_ ?_ _ ?_ σ hσ ?_ f
  · intro i hi j hj
    unfold nkTc0
    rw [hlenP, hd0c, NestTower.getD_range_map _ _ hi, NestTower.getD_range_map _ _ hj]
    split_ifs
    · exact T.sem_tInvPowC253 m h1 _
    · exact (T.MPr (m + 1) h1).sem_zero
  · intro i hi j hj
    unfold nkTi0
    rw [hlenP, hd0c, NestTower.getD_range_map _ _ hi, NestTower.getD_range_map _ _ hj]
    split_ifs
    · exact T.sem_tPowC253 m h1 _
    · exact (T.MPr (m + 1) h1).sem_zero
  · intro i hi
    show ce.getD i 0 = _
    rw [hce, NestTower.getD_range_map _ _ hi, rr_nat hnpos]
  · intro i j hij hj
    have := List.pairwise_iff_getElem.mp hsorted i j (by omega) (by omega) hij
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      rho_neg_nat hnpos, rho_neg_nat hnpos]
    simp only [hle, decide_eq_true_eq] at this
    exact_mod_cast this

end MTower

end Curves.MT
