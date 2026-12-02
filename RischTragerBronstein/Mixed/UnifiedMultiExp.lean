import RischTragerBronstein.Mixed.UnifiedMultiLog
import RischTragerBronstein.Mixed.UnifiedPairLauM

/-!
# Classes of several terms over `ℚ(i)(x)(v)`, `v = exp(a₁(x))`: the linear system of the
Laurent recursion

`lauOK` (`UnifiedPairExp.lean`) tests the conditions `U_k + K W_k = 0` of the Laurent recursion
one by one, for one constant. With several constants (`lauRowsM`, `UnifiedPairLauM.lean`) the
conditions are a linear system `∑_j K_j r_j = 0` (`K₀ = 1`), one row per degree `k < d` and power
of `x`. A combination `∑ λ_r r` of the rows (`λ` found by Gauss–Jordan elimination, untrusted;
the combination is recomputed and checked) is again a relation: with zero coefficients for the
constants `K_u` and a nonzero first coefficient it is the contradiction `c₀ = 0` (*not
elementary*, no hypothesis); otherwise it is a relation `c₀ + ∑ c_u K_u = 0`, *not elementary*
under `W = c₀ + ∑ c_u m_u/m_s ≠ 0`.

* `Uni.combRows` (`combRows_rel`), `Uni.relOf` (`relOf_spec`), `Uni.relRows` (**`relRows_spec`**);
* `Uni.relBM`: the test over the base; **`Uni.xbMultiK`** (`xbMultiK_spec`,
  `xbMultiK_ok : UOKN xbMultiK`), `Uni.tDecideXBMK`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Combinations of the rows -/

section Rows

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- `∑_r λ_r r`, the first `n` coefficients. -/
def combRows (rows : List (List (NFC.NF f))) (lam : List (NFC.NF f)) (n : ℕ) :
    List (NFC.NF f) :=
  (List.range n).map fun j ↦ ((rows.zip lam).map fun rl ↦ rl.2 * rl.1.getD j 0).sum

/-- The combinations `λ` proposed (untrusted): Gauss–Jordan elimination on the rows
`(r₁, …, r_{n−1}, r₀)` with the identity beside them; the rows with zero coefficients for the
constants and a nonzero last one first (no constants at all), then the others, the shorter
first. -/
def lamCands (rows : List (List (NFC.NF f))) (n : ℕ) : List (List (NFC.NF f)) :=
  let N := rows.length
  let aug := (rows.zip (List.range N)).map fun ri ↦
    ri.1.tail ++ [ri.1.headD 0] ++ (List.range N).map fun j ↦ if j = ri.2 then 1 else 0
  let red := rrefAux n 0 [] aug
  let bad := red.filter fun r ↦ (r.take (n - 1)).all (fun a ↦ decide (a = 0)) &&
    !decide (r.getD (n - 1) 0 = 0)
  let good := (red.filter fun r ↦ (r.take (n - 1)).any fun a ↦ !decide (a = 0)).mergeSort
    fun a b ↦ decide (((a.take (n - 1)).filter fun c ↦ c ≠ 0).length ≤
      ((b.take (n - 1)).filter fun c ↦ c ≠ 0).length)
  (bad ++ good).map (·.drop n)

/-- The scaling of a relation: `c₀⁻¹`, or the inverse of the first nonzero `c_j` when
`c₀ = 0`. -/
def sclN (c₀ : NFC.NF f) (cs : List (NFC.NF f)) : NFC.NF f :=
  if c₀ = 0 then
    match cs.find? fun c ↦ !decide (c = 0) with
    | some c => c⁻¹
    | none => 1
  else c₀⁻¹

/-- The relation `c₀ + ∑ c_j K_j = 0` read in `ℚ(i)`: `c₀ = 0` alone (no constants) gives
`(1, 0)`; otherwise the relation scaled so that `c₀ = 1` when it is not zero. -/
def relOf (c₀ : NFC.NF f) (cs : List (NFC.NF f)) : Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  if cs.all fun c ↦ decide (c = 0) then
    if c₀ = 0 then none else some ((1, 0), cs.map fun _ ↦ (0, 0))
  else
    (toQQ f (sclN f c₀ cs * c₀)).bind fun q0 ↦
      (mapO (toQQ f) (cs.map (sclN f c₀ cs * ·))).map fun qs ↦ (q0, qs)

/-- **A relation from the rows** (of length `n`, the first coefficient for `K₀ = 1`). -/
def relRows (n : ℕ) (rows0 : List (List (NFC.NF f))) : Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  ((lamCands f (rows0.filter fun r ↦ decide (r.length = n)) n).take 8).findSome? fun lam ↦
    match combRows f (rows0.filter fun r ↦ decide (r.length = n)) lam n with
    | c₀ :: cs => relOf f c₀ cs
    | [] => none

variable {E : Type} [Field E]

lemma zip_range_sum (ι : NFC.NF f →+* E) : ∀ (ks : List E) (row : List (NFC.NF f)),
    row.length = ks.length →
    ((ks.zip row).map fun p ↦ p.1 * ι p.2).sum =
      ∑ j ∈ Finset.range ks.length, ks.getD j 0 * ι (row.getD j 0)
  | [], _, _ => by simp
  | k :: ks, r :: row, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons,
      zip_range_sum ι ks row (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | _ :: _, [], h => by simp at h

lemma combRows_getD (rows : List (List (NFC.NF f))) (lam : List (NFC.NF f)) (n j : ℕ)
    (hj : j < n) : (combRows f rows lam n).getD j 0 =
      ((rows.zip lam).map fun rl ↦ rl.2 * rl.1.getD j 0).sum := by
  rw [combRows, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_range]

lemma combRows_rel (ι : NFC.NF f →+* E) (ks : List E) (rows : List (List (NFC.NF f)))
    (hlen : ∀ r ∈ rows, r.length = ks.length)
    (hrel : ∀ r ∈ rows, ((ks.zip r).map fun p ↦ p.1 * ι p.2).sum = 0) (lam : List (NFC.NF f)) :
    ((ks.zip (combRows f rows lam ks.length)).map fun p ↦ p.1 * ι p.2).sum = 0 := by
  rw [zip_range_sum f ι ks _ (by simp [combRows])]
  have h1 : ∀ j ∈ Finset.range ks.length, ks.getD j 0 * ι ((combRows f rows lam ks.length).getD j 0) =
      ((rows.zip lam).map fun rl ↦ ι rl.2 * (ks.getD j 0 * ι (rl.1.getD j 0))).sum := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [combRows_getD f rows lam _ j hj', map_list_sum, List.map_map,
      ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun rl _ ↦ ?_)
    simp only [Function.comp_apply, map_mul]
    ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ L : List (List (NFC.NF f) × NFC.NF f), (∀ rl ∈ L, rl.1 ∈ rows) →
      ∑ j ∈ Finset.range ks.length,
        (L.map fun rl ↦ ι rl.2 * (ks.getD j 0 * ι (rl.1.getD j 0))).sum = 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons rl L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih fun rl' h ↦ hL rl' (List.mem_cons_of_mem _ h),
        ← Finset.mul_sum, ← zip_range_sum f ι ks rl.1 (hlen _ (hL rl (List.mem_cons_self ..))),
        hrel _ (hL rl (List.mem_cons_self ..))]
      simp
  exact h2 _ fun rl h ↦ (List.of_mem_zip h).1

end Rows

section RowsSpec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
variable {E : Type} [Field E] [Differential E] [CharZero E]

lemma zip_qv (ι : NFC.NF f →+* E) : ∀ (ks : List E) (cs : List (NFC.NF f)) (qs : List (ℚ × ℚ)),
    cs.map (toQQ f) = qs.map some →
    ((ks.zip cs).map fun p ↦ p.1 * ι p.2).sum = ((ks.zip qs).map fun kq ↦ qv f ι kq.2 * kq.1).sum
  | k :: ks, c :: cs, q :: qs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, zip_qv ι ks cs qs h.2, toQQ_ι f ι c q h.1, mul_comm]
  | [], _, _, _ => by simp
  | _ :: _, [], [], _ => by simp
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

lemma relOf_spec (ι : NFC.NF f →+* E) (c₀ : NFC.NF f) (cs : List (NFC.NF f))
    (r : (ℚ × ℚ) × List (ℚ × ℚ)) (h : relOf f c₀ cs = some r) (ks : List E)
    (hrel : ι c₀ + ((ks.zip cs).map fun p ↦ p.1 * ι p.2).sum = 0) :
    qv f ι r.1 + ((ks.zip r.2).map fun kq ↦ qv f ι kq.2 * kq.1).sum = 0 := by
  unfold relOf at h
  split_ifs at h with hall hc0
  · obtain rfl := Option.some.inj h
    have hz : ((ks.zip cs).map fun p ↦ p.1 * ι p.2).sum = 0 := by
      refine List.sum_eq_zero fun a ha ↦ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have := List.all_eq_true.mp hall p.2 (List.of_mem_zip hp).2
      simp only [decide_eq_true_eq] at this
      rw [this, map_zero, mul_zero]
    rw [hz, add_zero, map_eq_zero_iff ι ι.injective] at hrel
    exact absurd hrel hc0
  · obtain ⟨q0, hq0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := mapO_spec _ _ qs hqs
    simp only
    rw [← zip_qv f ι ks _ qs hm, ← toQQ_ι f ι _ q0 hq0, List.zip_map_right, List.map_map]
    have h1 : ((ks.zip cs).map ((fun p : E × NFC.NF f ↦ p.1 * ι p.2) ∘
        Prod.map id (sclN f c₀ cs * ·))).sum =
        ι (sclN f c₀ cs) * ((ks.zip cs).map fun p ↦ p.1 * ι p.2).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, map_mul]
      ring
    rw [h1, map_mul, ← mul_add, hrel, mul_zero]

/-- **The relations of `relRows` hold**: if every row of length `n` holds for the constants
`1 :: ks`, so does the relation it returns. -/
theorem relRows_spec (ι : NFC.NF f →+* E) (n : ℕ) (rows : List (List (NFC.NF f)))
    (r : (ℚ × ℚ) × List (ℚ × ℚ)) (h : relRows f n rows = some r) (ks : List E)
    (hn : ks.length + 1 = n)
    (hrel : ∀ row ∈ rows, ((((1 : E) :: ks).zip row).map fun p ↦ p.1 * ι p.2).sum = 0) :
    qv f ι r.1 + ((ks.zip r.2).map fun kq ↦ qv f ι kq.2 * kq.1).sum = 0 := by
  unfold relRows at h
  obtain ⟨lam, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i c₀ cs hc
    refine relOf_spec f ι c₀ cs r h ks ?_
    have key := combRows_rel f ι ((1 : E) :: ks) (rows.filter fun r ↦ decide (r.length = n))
      (fun r hr ↦ by
        have := (List.mem_filter.mp hr).2
        simp only [decide_eq_true_eq] at this
        rw [this, List.length_cons, hn])
      (fun r hr ↦ hrel r (List.mem_filter.mp hr).1) lam
    rw [List.length_cons, hn, hc, List.zip_cons_cons, List.map_cons, List.sum_cons,
      one_mul] at key
    exact key
  · cases h

end RowsSpec

/-! ### The test over the base -/

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **The relations over `ℚ(i)(x)(v)`**: the rows of the Laurent recursion with several
constants (`d ≥ 1`, `S_d ≠ 0`, `S₀ + r a₁′ ≠ 0` for the negative integers `r`, at most three
coefficients of the solution). -/
def relBM (base : UE) (p' : CPoly (NFC.NF f)) (ns : List UE) (s : XT) (R : List XT) :
    Option ((ℚ × ℚ) × List (ℚ × ℚ)) :=
  match rdV f base s.2, mapO (fun u ↦ rdV f base u.2) R, qcV f base ns s.1 with
  | some us, some wts, some Q =>
    if decide (0 < (dVx p' 0 Q).length - 1) &&
        !isZero ((dVx p' 0 Q).getD ((dVx p' 0 Q).length - 1) []) &&
        intOK f ((dVx p' 0 Q).getD 0 []) p' (-1) && decide (lauC (dVx p' 0 Q) (us :: wts) ≤ 3) then
      relRows f (wts.length + 1) (lauRowsM p' (dVx p' 0 Q) (us :: wts))
    else none
  | _, _, _ => none

/-- The exponents of two monomials differ by a nonzero constant. -/
def lwB (base : UE) (ns : List UE) (u s : XT) : Bool :=
  match etaB base ns (List.zipWith (· - ·) u.1 s.1) with
  | some pq => !decide (pq = (0, 0))
  | none => false

end Dec

/-- **A class of terms of one character over `ℚ(i)(x)(v)`, several constants.** -/
def xbMultiForK (a1 e : UE) : Option (Option UE) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
          decide (s ∈ xbNs a1 e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
        (xbNs a1 e).all (gateN (.exp a1)) && kfreeP .x a1 then
      (polyK fIae UT.kap a1).bind fun p ↦
        if isZero (CPoly.deriv p) then none
        else
          (argTrees (.exp a1) (xbNs a1 e)).bind fun tAs ↦
            (xparB (.exp a1) (xbNs a1 e) e).bind fun l ↦
              if (grpX l).any (fun s ↦ (grpX l).any fun t ↦ !decide (t.1 = s.1) &&
                  Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs s.1) == some false &&
                  Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
                    (ctree tAs (List.zipWith (· - ·) t.1 s.1)) == some true) then
                multiRuleK 1
                  (fun c ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) == some false)
                  (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
                    (ctree tAs (List.zipWith (· - ·) c c')) == some true)
                  (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
                    (ctree tAs (List.zipWith (· - ·) c c')) == some false)
                  (lwB (.exp a1) (xbNs a1 e))
                  (relBM fIae (.exp a1) (CPoly.deriv p) (xbNs a1 e)) (xbNs a1 e)
                  ((grpX l).map fun s ↦
                    (s, decTB2 fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs (xbNs a1 e) s))
              else none
    else none
  else none

/-- **A class of terms of one character over `ℚ(i)(x)(v)`, several constants**: the unique base
node. -/
def xbMultiK (e : UE) : Option (Option UE) :=
  match baseNodes e with
  | [.exp a1] => xbMultiForK a1 e
  | _ => none

/-- `runTrigNK` with `xbMultiK`, under the gate of `tDecideXB`. -/
def tDecideXBMK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xbMultiK bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma foldr_max_le {α : Type*} (g : α → ℕ) : ∀ (l : List α) (b : ℕ),
    b ≤ l.foldr (fun w m ↦ max (g w) m) b ∧ ∀ w ∈ l, g w ≤ l.foldr (fun w m ↦ max (g w) m) b
  | [], b => by simp
  | w :: l, b => by
    obtain ⟨ih1, ih2⟩ := foldr_max_le g l b
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨le_trans ih1 (le_max_right _ _), le_max_left _ _,
      fun w' hw' ↦ le_trans (ih2 w' hw') (le_max_right _ _)⟩

set_option maxHeartbeats 12800000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xbMultiForK` is correct**: not elementary, when the expression it returns does not
vanish. -/
theorem xbMultiForK_spec (a1 e : UE) (r : Option UE) (h : xbMultiForK a1 e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbMultiForK at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨hnodes0, hκm⟩, hbm⟩, hgate0⟩, hkf⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.exp a1 ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hdp
  obtain ⟨tAs, htAs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hlx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = xbNs a1 e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hgate0 htAs hlx h
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hgate : ∀ N ∈ ns, gateN (.exp a1) N = true := List.all_eq_true.mp hgate0
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, xbNs] at hN
    have h1 := (List.mem_filter.mp hN).1
    rw [expNodes, List.mem_dedup] at h1
    exact (List.mem_filter.mp h1).1
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  -- the base
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.exp a1) := ⟨_, rfl⟩
  obtain ⟨hτ₁, hv0'⟩ := hR.2.1 a1 hbm
  have hv0 : v ≠ 0 := by rw [hvdef]; exact hv0'
  have hav := polyK_val x ρ fIae UT.kap ι hιg a1 p hp
  obtain ⟨lv, hlvdef⟩ : ∃ lv : E, lv = eval₂ ι x (derivative (toPoly p)) := ⟨_, rfl⟩
  have hlv' : (UE.val x ρ a1)′ = lv := by
    rw [hlvdef, hav, deriv_eval₂_const ι hιc x hx]
  have hv : v′ = lv * v := by rw [hvdef, hτ₁, hlv']
  have hvι : v′ = eval₂ ι x (derivative (toPoly p)) * v := by rw [hv, hlvdef]
  have hl : lv ∈ Differential.XP.PX x := by
    rw [hlvdef]
    exact eval₂_mem_PX ι hιc x _
  have hl0 : lv ≠ 0 := by
    rw [hlvdef]
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    rw [(CPoly.isZero_iff _).mpr h1] at hdp
    exact hdp rfl
  have hlp : ∃ q ∈ Differential.XP.PX x, q′ = lv :=
    ⟨UE.val x ρ a1, by rw [hav]; exact eval₂_mem_PX ι hιc x _, hlv'⟩
  have inj₁ : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have inj₂ := exp_inj₂ ι hιc x hx inj₁ v lv hv0 hv hl hl0
  have hinjQ := ev2_inj x hx v lv hv0 hv hl hl0
  -- rational polynomials in `x` and `v`
  have hlvS : lv ∈ SQ ({x, v} : Set E) := by
    have h1 : UE.val x ρ a1 ∈ SQ ({x} : Set E) :=
      kfreeP_mem x ρ .x ({x} : Set E) rfl (fun a ha ↦ by cases ha) a1 hkf
    have h2 := SQ_deriv ({x} : Set E) (fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht, hx]
      exact one_mem _) h1
    rw [hlv'] at h2
    exact SQ_mono (by intro t ht; exact Or.inl ht) h2
  have hSd : ∀ z ∈ SQ ({x, v} : Set E), z′ ∈ SQ ({x, v} : Set E) := fun z hz ↦
    SQ_deriv _ (fun t ht ↦ by
      rcases ht with rfl | ht
      · rw [hx]
        exact one_mem _
      · rw [Set.mem_singleton_iff.mp ht, hv]
        exact mul_mem hlvS (Subring.subset_closure (Or.inl (Or.inr rfl)))) hz
  have hS_PXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.PXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ Differential.XB.PXV x v := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert _ _))
      · exact Subring.subset_closure (Set.mem_insert _ _)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure
          (Set.mem_insert_of_mem _ (Differential.deriv_ratCast_L q)))
    exact fun z hz ↦ hle hz
  have hS_RXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.RXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ (Differential.XB.RXV x v).toSubring := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact SubfieldClass.ratCast_mem (Differential.XB.RXV x v) q
    exact fun z hz ↦ hle hz
  have hκP : ρ UT.kap ∈ Differential.XB.PXV x v :=
    Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ'))
  have hκR : ρ UT.kap ∈ Differential.XB.RXV x v :=
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ'))
  -- the generators
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → E, g = Tower.envA ι x v (fun _ ↦ NFC.mk fIae [0, 1]) := ⟨_, rfl⟩
  have hgv : ∀ (a : UE) (t : ME), toMEkp UT.kap (.exp a1) (.exp a1) a = some t →
      t.ev g = UE.val x ρ a := fun a t ht ↦ by
    rw [hgdef, hvdef]
    exact toMEkp_val x ρ UT.kap (.exp a1) (.exp a1) _ rfl rfl rfl hιg a t ht
  have hatm := argTrees_mem (.exp a1) ns tAs htAs
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ tq : ME, (ρ N)′ = (tq.ev g)′ * ρ N := fun N hN ↦ by
    obtain ⟨a, t, rfl, ht⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, t, by rw [hgv a t ht, h1]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
  have hgslen : gs.length = ns.length := by rw [hgsdef, gsOf, List.length_map]
  have hgsB : ∀ g' ∈ gs, (g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 ∧ g'.2 ∈ Differential.XB.PXV x v ∧
      ∃ q ∈ Differential.XB.RXV x v, q′ = g'.2) ∧
      ∃ s ∈ SQ ({x, v} : Set E), g'.2 = ρ UT.kap * s := by
    intro g' hg'
    rw [hgsdef] at hg'
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg'
    have hgN := hgate N hN
    obtain ⟨a, t, rfl, -⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    match a, hgN with
    | .mul k r, hgN =>
      simp only [gateN, Bool.and_eq_true, decide_eq_true_eq] at hgN
      obtain ⟨rfl, hr⟩ := hgN
      have hrS : UE.val x ρ r ∈ SQ ({x, v} : Set E) :=
        kfreeP_mem x ρ (.exp a1) _ (Or.inl rfl) (fun a' ha' ↦ by
          rw [ha', ← hvdef]
          exact Subring.subset_closure (Or.inl (Or.inr rfl))) r hr
      have hval : UE.val x ρ (.mul UT.kap r) = ρ UT.kap * UE.val x ρ r := rfl
      have hd : (UE.val x ρ (.mul UT.kap r))′ = ρ UT.kap * (UE.val x ρ r)′ := by
        rw [hval, Derivation.leibniz, hκ']
        simp
      refine ⟨⟨h2, h1, ?_, UE.val x ρ (.mul UT.kap r), ?_, rfl⟩, (UE.val x ρ r)′, hSd _ hrS, ?_⟩
      · change (UE.val x ρ (.mul UT.kap r))′ ∈ _
        rw [hd]
        exact mul_mem hκP (hS_PXV _ (hSd _ hrS))
      · rw [hval]
        exact mul_mem hκR (hS_RXV _ hrS)
      · exact hd
  have hgs2 : ∀ g' ∈ gs, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 := fun g' hg' ↦
    ⟨(hgsB g' hg').1.1, (hgsB g' hg').1.2.1⟩
  have hspan : ∀ (c : List ℤ) (n : ℤ), Differential.lin gs c = n * lv → n = 0 := by
    intro c n hcn
    obtain ⟨s, hs, hlin⟩ := lin_kappa (SQ ({x, v} : Set E)) (ρ UT.kap) gs
      (fun g' hg' ↦ (hgsB g' hg').2) c
    rw [hlin] at hcn
    exact kappa_span x v (ρ UT.kap) hκ2 hinjQ s lv hs hlvS hl0 n hcn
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
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev g)′ * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xparB_spec x ρ (.exp a1) ns hns0 e l hlx
  obtain ⟨g1, g2, g3⟩ := grpXB_spec x ρ (.exp a1) ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hcd : ∀ c : List ℤ, ((ctree tAs c).ev g)′ = Differential.lin gs c := fun c ↦ by
    rw [hgsdef]
    exact ctree_deriv x ρ (.exp a1) g hgv ns tAs htAs c
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      ((ctree tAs c).ev g)′ * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hcd]
  have hch : ∀ (c : List ℤ) (bz : Bool), Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) = some bz →
      (bz = true ↔ Differential.lin gs c = 0) := fun c bz hbz ↦ by
    rw [← hcd c, hgdef]
    exact Tower.chZero_spec (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) _ bz hbz ι x v
      (Differential.mono gs c) hιc hx inj₁ inj₂ hvι (by rw [← hgdef]; exact hmd c) (hm0 c)
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEb (.exp a1) c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c := fun c t t₂ ht ↦ by
    rw [hvdef]
    exact toMEb_val x ρ (.exp a1) _ rfl rfl hιg c t ht
  -- a tree over `x`, `v` and a monomial of the exponentials
  have hlinq := qcombO_lin fIae x ρ ι hιg hιc hx ns
  have hGA : ∀ (c : List ℤ) (t : ME) (b' : Bool), termDecA fIae p tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecA at hb'
    obtain ⟨a, ha, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expArgExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) a ha hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [← hgdef]; exact hmd c) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGE : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecE fIae p (polysO fIae ns) c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecE at hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlinq c q hq]) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGG : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecG fIae p (polysO fIae ns) tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecG at hb'
    rcases h1 : termDecA fIae p tAs c t with _ | b1
    · rw [h1] at hb'
      exact hGE c t b' hb'
    · rw [h1] at hb'
      obtain rfl := Option.some.inj hb'
      exact hGA c t _ h1
  -- a term free of the base
  have hFx : ∀ F : IntermediateField Kc E, x ∈ F → ∀ P : (NFC.NF fIae)[X], eval₂ ι x P ∈ F :=
    fun F hxF P ↦ by
      rw [eval₂_eq_sum_range]
      refine sum_mem fun i _ ↦ mul_mem ?_ (pow_mem hxF i)
      obtain ⟨k, hk⟩ := hconst _ (hιc (P.coeff i))
      rw [← hk]
      exact F.algebraMap_mem k
  have hFg : ∀ F : IntermediateField Kc E, x ∈ F → v ∈ F → ∀ tq : ME, tq.ev g ∈ F :=
    fun F hxF hvF tq ↦ Tower.ev_mem_subfield F.toSubfield g (fun i ↦ by
      rw [hgdef]
      match i with
      | 0 => exact hxF
      | 1 => exact hvF
      | 2 => exact hvF
      | n + 3 =>
        obtain ⟨k, hk⟩ := hconst _ (hιc (NFC.mk fIae [0, 1]))
        change ι (NFC.mk fIae [0, 1]) ∈ F
        rw [← hk]
        exact F.algebraMap_mem k) tq
  have hchain : ∀ (t : E) (ns' : List UE), (∀ N ∈ ns', N ∈ ns) →
      Tower.ExpChain Kc x t (ns'.map ρ ++ [v]) := by
    intro t ns'
    induction ns' with
    | nil =>
      intro _
      refine ⟨trivial, hv0, UE.val x ρ a1, ?_, by rw [hlv']; exact hv⟩
      rw [hav]
      exact hFx _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl))) _
    | cons N ns' ih =>
      intro hsub
      obtain ⟨hN0, tq, htq⟩ := hnode N (hsub N (List.mem_cons_self ..))
      refine ⟨ih fun N' hN' ↦ hsub N' (List.mem_cons_of_mem _ hN'), hN0, tq.ev g, ?_, htq⟩
      exact hFg _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl)))
        (subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))) tq
  have genX : ∀ t : E, ∀ z : E,
      z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ns.map ρ ++ [v]}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hs')))
  have hX : ∀ (s : XT) (b' : Bool), termDecX fIae (polysO fIae ns) s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold termDecX at hb'
    obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hda
    obtain rfl := Option.some.inj hb'
    have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
      q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
      (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hgsdef, hlinq s.1 q hq]) (hm0 s.1)
      (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
      (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
    have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
        fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
      rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
      rfl
    rw [hv'] at key
    exact key
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool), zDecB fIae (.exp a1) p (polysO fIae ns) tAs c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecB at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGG u t bz hu
    rw [hvc c t _ ht] at key
    exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool),
      decTB fIae (.exp a1) p (polysO fIae ns) tAs s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB at hb'
    obtain ⟨z, hz, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    have hzc := hch s.1 z hz
    split_ifs at hb' with hzt
    · -- the monomial is a constant
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [Differential.XP.mono_deriv' gs s.1 hgs2, hzc.mp hzt, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecB at hb'
      have hB1 : ∀ b₁ : Bool, ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) = some b₁ →
          (HasElementaryIntegral (tvx x ρ ns s) ↔ b₁ = true) := by
        intro b₁ hb₁
        obtain ⟨t, ht, hb₁⟩ := Option.bind_eq_some_iff.mp hb₁
        have key := hGG s.1 (ME.mul t (ME.atom 2)) b₁ hb₁
        have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
            (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
          rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
          rfl
        rw [hv'] at key
        exact key
      rcases h1 : ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) with _ | b1
      · rw [h1] at hb'
        exact hX s b' hb'
      · rw [h1] at hb'
        obtain rfl := Option.some.inj hb'
        exact hB1 _ h1
  have hlinQ : ∀ (c : List ℤ) (Q : List (CPoly (NFC.NF fIae))) (q : CPoly (NFC.NF fIae)),
      qcV fIae (.exp a1) ns c = some Q → qOfV Q = some q →
      Differential.lin gs c = eval₂ ι x (derivative (toPoly q)) := fun c Q q hQ hq ↦ by
    rw [hgsdef, qcV_lin fIae x ρ (.exp a1) ι hιg ns c Q hQ, qOfV_val ι x _ Q q hq,
      deriv_eval₂_const ι hιc x hx]
  have hT2 : ∀ (s : XT) (b' : Bool),
      decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB2 at hb'
    split at hb'
    · -- the coefficient vanishes
      rename_i bz hz
      obtain rfl := Option.some.inj hb'
      obtain ⟨hb1, hval0⟩ := zeroC_val fIae x ρ (.exp a1) ι hιg inj₁ s.2 bz hz
      rw [hb1, tvx, hval0, zero_mul]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hei_list_sum (fun a : E ↦ a) [] (fun a ha ↦ by cases ha)⟩
    · split at hb'
      · rename_i b1 h1
        obtain rfl := Option.some.inj hb'
        exact hT s _ h1
      · -- the exponent is free of the base after cancellation
        split at hb'
        · rename_i b3 h3
          cases hb'
          revert h3
          intro hb'
          unfold qDec at hb'
          obtain ⟨Q, hQ, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          have hlq := hlinQ s.1 Q q hQ hq
          split at hb'
          · rename_i b2 h2
            obtain rfl := Option.some.inj hb'
            obtain ⟨t, ht, h2⟩ := Option.bind_eq_some_iff.mp h2
            unfold termDecEq at h2
            split_ifs at h2 with hcert
            obtain rfl := Option.some.inj h2
            have key := Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
              (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
              hC hconst ι x v (Differential.mono gs s.1) hιc hx hvι hv0
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1) (ns.map ρ)
              (by rw [← hgdef]; exact hts) (genT _) (ME.mul t (ME.atom 2))
            have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
                (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
              rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
          · unfold termDecXq at hb'
            obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
            split_ifs at hb' with hda
            obtain rfl := Option.some.inj hb'
            have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
              q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1)
              (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
              (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
            have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
                fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
              rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
        · -- the base in the coefficient: level by level in `v`
          exact vDec_tvx fIae x ρ ι hιg hιc hx a1 v lv hvdef p hv0 hlvdef hv hl hl0 hlp inj₁ ns
            (by rw [← hgsdef]; exact fun g' hg' ↦ (hgsB g' hg').1)
            (by rw [← hgsdef]; exact hspan) (by rw [← hgsdef]; exact gen)
            (by rw [← hgsdef]; exact hlinQ) s b' hb'
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XB.RXV x v := fun s hs ↦ by
    obtain ⟨-, t, ht⟩ := g1 s hs
    rw [hvdef]
    exact toMEb_RXV x ρ (.exp a1) hκ' s.2 t ht
  have hSc : ∀ c : E, c′ = 0 → c ∈ Differential.XB.RXV x v := fun c hc ↦
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  have hlsub : ∀ s ∈ l', ∀ t ∈ l', Differential.lin gs (List.zipWith (· - ·) t.1 s.1) =
      Differential.lin gs t.1 - Differential.lin gs s.1 := fun s hs t ht ↦
    Differential.lin_sub gs t.1 s.1 (by rw [hgslen]; exact (g1 t ht).1)
      (by rw [hgslen]; exact (g1 s hs).1)
  subst hgsdef
  split_ifs at h with hgate
  refine multiRuleK_spec x ρ ns
    (fun N hN ↦ by
      obtain ⟨a', t', rfl, -⟩ := hatm N hN
      rfl) hgs2 l' g2 (Differential.XB.RXV x v) hSc hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XB.hasElementaryIntegral_term_of_sum_expBase x hx v lv hv0 hv hl hl0 hlp _
        (fun g' hg' ↦ (hgsB g' hg').1) hspan gen G c2 c1 w hwG hw0 hEG)
    1 (fun c ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) == some false)
    (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
      (ctree tAs (List.zipWith (· - ·) c c')) == some true)
    (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
      (ctree tAs (List.zipWith (· - ·) c c')) == some false)
    (fun s _ hnz h0 ↦ by
      simp only [beq_iff_eq] at hnz
      have := (hch s.1 false hnz).mpr h0
      cases this)
    (fun s hs t ht h1 ↦ by
      simp only [beq_iff_eq] at h1
      have h2 := (hch _ true h1).mp rfl
      rw [hlsub s hs t ht] at h2
      exact sub_eq_zero.mp h2)
    (fun s hs t ht h1 h2 ↦ by
      simp only [beq_iff_eq] at h1
      have h3 := (hch _ false h1).mpr (by rw [hlsub s hs t ht, h2, sub_self])
      cases h3)
    (decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns) hT2
    (lwB (.exp a1) ns) (relBM fIae (.exp a1) (CPoly.deriv p) ns) ?_ e hvale r h hw
  -- the relations of the Laurent recursion with several constants
  intro s hs R hRl c hu hclen hs0 K hK hE
  unfold relBM at hu
  split at hu
  swap
  · cases hu
  rename_i us wts Q hus hwts hQ
  split_ifs at hu with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨hd1, hSd1⟩, hint⟩, -⟩ := hcond
  obtain ⟨hu0, hua⟩ := rdV_val fIae x ρ (.exp a1) ι hιg inj₁ s.2 us hus
  have hwts' := mapO_spec _ R wts hwts
  rw [← hvdef] at hua
  obtain ⟨S, hSdef⟩ : ∃ S : List (CPoly (NFC.NF fIae)), S = dVx (CPoly.deriv p) 0 Q :=
    ⟨_, rfl⟩
  rw [← hSdef] at hd1 hSd1 hint hu
  -- the character
  have hchi : Differential.lin (gsOf x ρ ns) s.1 = evV ι x v S := by
    have h1 := qcV_lin fIae x ρ (.exp a1) ι hιg ns s.1 Q hQ
    have h2 := evV_dVx ι hιc x v hx (CPoly.deriv p) (by rw [toPoly_deriv]; exact hvι) Q 0
    rw [pow_zero, one_mul, one_mul] at h2
    rw [h1, ← hvdef, h2, hSdef]
  obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
    Differential.XB.exists_rde_of_sum_expBase x hx v lv hv0 hv hl hl0 hlp _
      (fun g' hg' ↦ (hgsB g' hg').1) hspan gen
      [(s.1, UE.val x ρ s.2 + (R.map fun u ↦ K u * UE.val x ρ u.2).sum)]
      (fun q hq ↦ by
        rw [List.mem_singleton.mp hq]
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
  have hwd := rdV_den fIae x ρ (.exp a1) ι hιg inj₁ R wts hwts'
  have hw1 : ∀ w ∈ wts, eval₂ (ψ.comp ι) (ψ x) (toPoly w.2) ≠ 0 := fun w hw h0 ↦
    hwd w hw (hinj' _ h0)
  have hK' : ∀ u ∈ R, (ψ (K u))′ = 0 := fun u hu ↦ by rw [hψd, hK u hu, map_zero]
  have hPXm : ∀ P : (NFC.NF fIae)[X],
      eval₂ (ψ.comp ι) (ψ x) P ∈ Differential.Fl (ψ x) [] := fun P ↦
    Differential.XP.PX_le_Fl (ψ x) [] (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) P)
  have hlvE : ψ lv = eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv p)) := by
    rw [hlvdef, hev, toPoly_deriv]
  have hlen : R.length = wts.length := by
    have := congrArg List.length hwts'
    simpa using this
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
  obtain ⟨hm1, hm2⟩ := foldr_max_le (fun w : List (CPoly (NFC.NF fIae)) × CPoly (NFC.NF fIae) ↦
    w.1.length) (us :: wts) 0
  have hcsl : cs.length ≤ (us :: wts).foldr (fun w m ↦ max w.1.length m) 0 := by
    rw [hcsdef]
    refine csF_length _ _ _ (by simpa using hm2 us (List.mem_cons_self ..)) fun q hq ↦ ?_
    obtain ⟨uw, huw, rfl⟩ := List.mem_map.mp hq
    simpa using hm2 _ (List.mem_cons_of_mem _ (List.of_mem_zip huw).2)
  have hsum : y′ + Differential.XB.hsum (ψ v) (S.map (evP (ψ.comp ι) (ψ x))) * y =
      Differential.XB.hsum (ψ v) cs := by
    simp only at heq
    rw [hchi, hua, map_add, map_div₀, hev, evV_map, evV_map,
      sum_val_rdV fIae x ρ (.exp a1) ι hιg inj₁ ψ K R wts hwts', ← hvdef] at heq
    have h1 : (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q) /
        eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) =
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)).map
          (· / eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) := by
      rw [List.map_map]
      rfl
    change y′ + evV (ψ.comp ι) (ψ x) (ψ v) S * y = _
    rw [heq, hcsdef, csF_hsum, h1, hsum_map_div, evV]
    congr 1
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun uw _ ↦ ?_)
    simp only [Function.comp, evV]
    ring
  have hcsk : ∀ k, cs.getD k 0 = evM (ψ.comp ι) (ψ x) (1 :: R.map fun u ↦ ψ (K u))
      (bAtM (us :: wts) k) := fun k ↦ by
    rw [(bAtM_val (ψ.comp ι) (ψ x) (us :: wts) (fun w hw ↦ by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hu1
      · exact hw1 w hw) _ (by simp [hlen]) k).2, hcsdef, csF_getD]
    have h1 : (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q) /
        eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) =
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)).map
          (· / eval₂ (ψ.comp ι) (ψ x) (toPoly us.2)) := by
      rw [List.map_map]
      rfl
    rw [h1, getD_map_div, getD_map_ev, List.zip_cons_cons, List.map_cons, List.sum_cons,
      List.zip_map_left, List.map_map, List.map_map, one_mul]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun uw _ ↦ ?_)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, getD_map_ev, evP]
    ring
  have hq : ∀ q : ℚ × ℚ, ψ (UE.val x ρ (cstU q.1 q.2)) = qv fIae (ψ.comp ι) q := fun q ↦ by
    rw [qv_cstU fIae x ρ ι hιg q, qv, qv, map_add, map_mul, map_ratCast, map_ratCast]
    rfl
  have key := relRows_spec fIae (ψ.comp ι) (wts.length + 1) _ c hu (R.map fun u ↦ ψ (K u))
    (by simp [hlen]) (fun row hrow ↦ lauRowsM_spec (ψ.comp ι) hιc' (ψ x) hx' (ψ v) (ψ lv)
      ((map_ne_zero_iff _ ψ.injective).mpr hv0) (by rw [hψd, hv, map_mul]) (CPoly.deriv p)
      hlvE ((map_ne_zero_iff _ ψ.injective).mpr hl0) S hd1
      (fun h0 ↦ by
        rw [(CPoly.isZero_iff _).mpr (hinj' _ h0)] at hSd1
        cases hSd1)
      (fun r hr h0 ↦ by
        refine intOK_spec fIae _ _ _ hint r (by omega) (hinj' _ ?_)
        rw [eval₂_add, eval₂_mul, eval₂_C, map_intCast, ← hlvE]
        exact h0)
      (us :: wts) (fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hu1
        · exact hw1 w hw) _ (by simp [hlen])
      (fun k hk ↦ by
        rcases List.mem_cons.mp hk with rfl | hk
        · simp
        · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hk
          exact hK' u' hu') cs hcs hcsl hcsk y hy hsum row hrow)
  apply ψ.injective
  rw [map_add, map_list_sum, map_zero, List.map_map, hq]
  rw [List.zip_map_left, List.map_map] at key
  refine Eq.trans ?_ key
  congr 1
  refine congrArg List.sum (List.map_congr_left fun uc _ ↦ ?_)
  simp only [Function.comp_apply, map_mul, hq, Prod.map_fst, Prod.map_snd, id_eq]

/-- **`xbMultiK` is correct.** -/
theorem xbMultiK_spec (e : UE) (r : Option UE) (h : xbMultiK e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbMultiK at h
  split at h
  · exact xbMultiForK_spec _ e r h hC hconst x ρ hx hR hG hw
  · cases h

theorem xbMultiK_ok : UOKN xbMultiK :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xbMultiK_spec e₀ r h hC hconst x ρ hx hR hG hw

/-- **Sines and cosines of several arguments over `ℚ(i)(x)(eˣ)`-type bases, a class of terms of
one character, several constants**: an answer of `tDecideXBMK` means *not elementary* when the
expression `W` it returns does not vanish in the realizations of the reading
(`runTrigNK_spec`). -/
theorem tDecideXBMK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXBMK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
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
  unfold tDecideXBMK at h
  split_ifs at h
  exact runTrigNK_spec xbMultiK xbMultiK_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Spec

theorem tDecideXPMK_tok : TOKN tDecideXPMK :=
  fun bs e r h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw ↦
    tDecideXPMK_spec bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

theorem tDecideXLMK_tok : TOKN tDecideXLMK :=
  fun bs e r h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw ↦
    tDecideXLMK_spec bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

theorem tDecideXBMK_tok : TOKN tDecideXBMK :=
  fun bs e r h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw ↦
    tDecideXBMK_spec bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Uni
