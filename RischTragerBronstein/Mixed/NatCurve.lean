import RischTragerBronstein.Mixed.FrontNatural
import RischTragerBronstein.Mixed.KumQuotTree

/-!
# The total integrator over a radical curve, stated without the compiled tower

`FrontNatural.lean` builds the realization `MTower` of the natural data over the line. The
same over a curve with a given base: a differential field `L`, `x′ = 1`, an element `y` on the
curve, and for each node of `e` an element `ts i` which is an exponential or a logarithm of the
value of its argument. `natTowerC` builds the realization from a realization of height `0`
(`natTowerC_aux`, the induction of `natTower_aux`); `exists_kumBase` is that realization for
`yⁿ = p(x)`, `p` squarefree of positive degree. Hence `integrateKum_none_nat`,
`integrateKum_some_nat`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **The value of an expression**, from `x`, `y` and the values `ts i` of its nodes. -/
noncomputable def evNy (x y : L) (ts : ℕ → L) (nodes : List EE) : EE → L
  | EE.x => x
  | EE.y => y
  | EE.cst c => (c : L)
  | EE.add a b => evNy x y ts nodes a + evNy x y ts nodes b
  | EE.mul a b => evNy x y ts nodes a * evNy x y ts nodes b
  | EE.neg a => -evNy x y ts nodes a
  | EE.inv a => (evNy x y ts nodes a)⁻¹
  | EE.exp a => match nodes.idxOf? (EE.exp a) with
    | some i => ts i
    | none => 0
  | EE.log a => match nodes.idxOf? (EE.log a) with
    | some i => ts i
    | none => 0

/-- **The check on the nodes**, over a curve: the argument of node `i` compiles at level `i` and
refers only to earlier nodes; `e` itself refers only to its nodes. -/
def nodesOKc (Fc : BPoly ℚ) (e : EE) : Bool :=
  belowE e.nodesOf e.nodesOf.length e &&
    (List.range e.nodesOf.length).all fun i ↦
      match nodeArg e.nodesOf i with
      | some (_, a) => (comp Fc e.nodesOf (ksOf Fc e) i a).isSome && belowE e.nodesOf i a
      | none => false

section Tower

variable (Fc : BPoly ℚ) (e : EE) (x y : L) (ts : ℕ → L)

/-- In a tower whose curve and lower generators are the given ones, the value of an expression
referring only to nodes below `k` is its natural value. -/
lemma evE_eq_evNy (T : MTower Fc (ksOf Fc e) Cc L) (k : ℕ)
    (hSx : T.S.x = x) (hSy : T.S.y = y) (hts : ∀ i < k, T.ts i = ts i) :
    ∀ a : EE, belowE e.nodesOf k a = true →
      evE Fc T e.nodesOf a = evNy x y ts e.nodesOf a
  | EE.x, _ => hSx
  | EE.y, _ => hSy
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evE, evNy, evE_eq_evNy T k hSx hSy hts a h.1, evE_eq_evNy T k hSx hSy hts b h.2]
  | EE.mul a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evE, evNy, evE_eq_evNy T k hSx hSy hts a h.1, evE_eq_evNy T k hSx hSy hts b h.2]
  | EE.neg a, h => by
    simp only [belowE] at h
    simp only [evE, evNy, evE_eq_evNy T k hSx hSy hts a h]
  | EE.inv a, h => by
    simp only [belowE] at h
    simp only [evE, evNy, evE_eq_evNy T k hSx hSy hts a h]
  | EE.exp a, h => by
    simp only [belowE] at h
    simp only [evE, evNy]
    cases hi : e.nodesOf.idxOf? (EE.exp a) with
    | none => rfl
    | some i =>
      rw [hi] at h
      exact hts i (of_decide_eq_true h)
  | EE.log a, h => by
    simp only [belowE] at h
    simp only [evE, evNy]
    cases hi : e.nodesOf.idxOf? (EE.log a) with
    | none => rfl
    | some i =>
      rw [hi] at h
      exact hts i (of_decide_eq_true h)

set_option maxHeartbeats 1600000 in
/-- **The tower of the natural data over a curve**, from a realization of height `0`, by
induction on the height. -/
theorem natTowerC_aux (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T₀ : MTower Fc (ksOf Fc e) Cc L) (h0 : T₀.n = 0) (hSx0 : T₀.S.x = x) (hSy0 : T₀.S.y = y)
    (hc : certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length = true)
    (hnodes : ∀ i < e.nodesOf.length, ∃ ba : Bool × EE, nodeArg e.nodesOf i = some ba ∧
      (comp Fc e.nodesOf (ksOf Fc e) i ba.2).isSome = true ∧
      belowE e.nodesOf i ba.2 = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a) :
    ∀ k, k ≤ e.nodesOf.length →
      ∃ T : MTower Fc (ksOf Fc e) Cc L, T.n = k ∧ T.S.x = x ∧
        T.S.y = y ∧ ∀ i, T.ts i = if i < k then ts i else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨T₀, h0, hSx0, hSy0, fun i ↦ by
      rw [T₀.hts i (by rw [h0]; exact Nat.zero_le i), if_neg (Nat.not_lt_zero i)]⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hn, hSx, hSy, hts⟩ := ih (by omega)
    have hklt : k < e.nodesOf.length := by omega
    -- the specifications below `k`
    have hck : certC Fc (ksOf Fc e) (lvOf Fc e) k = true := certC_le Fc (ksOf Fc e) _ _ k (by omega) hc
    have hTr : T.Tr k := (T.mspecs hmon hdeg (lvOf Fc e) k (by omega)
      hck).hyp.tr
    obtain ⟨⟨isE, a⟩, hna, hcomp, hbel⟩ := hnodes k hklt
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hcomp
    have hval : T.ev k g = evNy x y ts e.nodesOf a := by
      rw [comp_spec Fc T e.nodesOf k hTr a g hg]
      exact evE_eq_evNy Fc e x y ts T k hSx hSy (fun i hi ↦ by rw [hts i, if_pos hi]) a hbel
    have hks : (ksOf Fc e) k = kindAt Fc e.nodesOf (ksOf Fc e) k := ksB_fix Fc _ _ k hklt
    set ts'' : ℕ → L := fun i ↦ if i < k + 1 then ts i else 0 with hts''
    have hlt : ∀ i, i < k → ts'' i = T.ts i := fun i hi ↦ by
      rw [hts'', hts i, if_pos hi]; simp only [if_pos (show i < k + 1 by omega)]
    have hevc : ∀ i, i ≤ k → evL (cM T.hC T.S T.hx Fc T.hSF).sem ts'' i = T.ev i := fun i hi ↦
      funext fun q ↦ evL_congr _ _ _ i (fun j hj ↦ hlt j (by omega)) q
    have hsk : ts'' k = ts k := by simp only [hts'', if_pos (Nat.lt_succ_self k)]
    -- the node at `k`
    have hnode : (isE = true ∧ e.nodesOf[k]? = some (EE.exp a)) ∨
        (isE = false ∧ e.nodesOf[k]? = some (EE.log a)) := by
      unfold nodeArg at hna
      split at hna
      · rename_i b hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hna
        exact Or.inl ⟨hna.1.symm, by rw [hb, hna.2]⟩
      · rename_i b hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hna
        exact Or.inr ⟨hna.1.symm, by rw [hb, hna.2]⟩
      · cases hna
    -- the derivative at level `k`
    have hder : (ts k)′ = kderC (T.ev k) (ts k) ((ksOf Fc e) k) := by
      rw [hks]
      unfold kindAt
      rcases hnode with ⟨-, hnd⟩ | ⟨-, hnd⟩
      · rw [hnd]
        simp only [hg, Option.getD_some, kderC]
        rw [hval]
        exact (hexp k a hnd).1
      · rw [hnd]
        simp only [hg, Option.getD_some, kderC]
        change _ = T.ev k ((MO Fc (ksOf Fc e) k).mul ((MO Fc (ksOf Fc e) k).deriv g) ((MO Fc (ksOf Fc e) k).inv g))
        rw [← T.sem_MP k hTr, (T.MP k hTr).sem_mul, (T.MP k hTr).sem_deriv, (T.MP k hTr).sem_inv,
          IntermediateField.coe_mul, IntermediateField.coe_inv, T.coe_deriv, T.sem_MP, hval,
          ← div_eq_mul_inv]
        exact hlog k a hnd
    let T'' : MTower Fc (ksOf Fc e) Cc L :=
      { S := T.S
        hC := T.hC
        hx := T.hx
        hSF := T.hSF
        n := k + 1
        ts := ts''
        hts := fun i hi ↦ by simp only [hts'', if_neg (show ¬i < k + 1 by omega)]
        ht := fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · rw [hlt i hi', hevc i hi'.le]
            exact T.ht i (by omega)
          · rw [hsk, hevc i le_rfl]
            exact hder
        hts0 := fun i hi a' ha' ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · rw [hlt i hi']
            exact T.hts0 i (by omega) a' ha'
          · rw [hsk]
            rcases hnode with ⟨-, hnd⟩ | ⟨-, hnd⟩
            · exact (hexp i a hnd).2
            · rw [hks] at ha'
              unfold kindAt at ha'
              rw [hnd] at ha'
              cases ha'
        hconst := T.hconst }
    exact ⟨T'', rfl, hSx, hSy, fun i ↦ rfl⟩

/-- **The realization of the natural data over a curve**: it has the height of the tower of
`e`, generates `L`, and the value of `e` in it is the natural one. -/
theorem natTowerC (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (T₀ : MTower Fc (ksOf Fc e) Cc L) (h0 : T₀.n = 0) (hSx0 : T₀.S.x = x) (hSy0 : T₀.S.y = y)
    (h : frontOKc Fc e = true) (hno : nodesOKc Fc e = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin Cc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length)))) :
    ∃ T : MTower Fc (ksOf Fc e) Cc L, T.n = e.nodesOf.length ∧
      (∀ z : L, z ∈ T.F e.nodesOf.length) ∧
      evE Fc T e.nodesOf e = evNy x y ts e.nodesOf e := by
  simp only [frontOKc, Bool.and_eq_true] at h
  obtain ⟨⟨-, hc⟩, -⟩ := h
  simp only [nodesOKc, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  have hnodes : ∀ i < e.nodesOf.length, ∃ ba : Bool × EE, nodeArg e.nodesOf i = some ba ∧
      (comp Fc e.nodesOf (ksOf Fc e) i ba.2).isSome = true ∧
      belowE e.nodesOf i ba.2 = true := by
    intro i hi
    have := hall i hi
    rcases hna : nodeArg e.nodesOf i with _ | ⟨b, a⟩
    · rw [hna] at this; cases this
    · rw [hna] at this
      simp only [Bool.and_eq_true] at this
      exact ⟨(b, a), rfl, this.1, this.2⟩
  obtain ⟨T, hn, hSx, hSy, hts⟩ :=
    natTowerC_aux Fc e x y ts hmon hdeg T₀ h0 hSx0 hSy0 hc hnodes hexp hlog e.nodesOf.length
      le_rfl
  refine ⟨T, hn, ?_, ?_⟩
  · have hx0 : x ∈ T.F e.nodesOf.length := by
      rw [← hSx]
      exact T.F_mono (Nat.zero_le _)
        ((Cc⟮T.S.x⟯⟮T.S.y⟯).algebraMap_mem ⟨T.S.x, mem_adjoin_simple_self _ T.S.x⟩)
    have hy0 : y ∈ T.F e.nodesOf.length := by
      rw [← hSy]
      refine T.F_mono (Nat.zero_le _) ?_
      change T.S.y ∈ (Cc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Cc
      exact mem_adjoin_simple_self _ T.S.y
    have hsub : insert x (insert y (ts '' Set.Iio e.nodesOf.length)) ⊆
        (T.F e.nodesOf.length : Set L) := by
      intro w hw
      rcases hw with rfl | rfl | ⟨i, hi, rfl⟩
      · exact hx0
      · exact hy0
      · have hi' : i < e.nodesOf.length := hi
        have := T.F_mono (show i + 1 ≤ e.nodesOf.length by omega) (T.ts_mem i)
        rwa [hts i, if_pos hi'] at this
    intro z
    exact (IntermediateField.adjoin_le_iff.mpr hsub) (hgen z)
  · exact evE_eq_evNy Fc e x y ts T e.nodesOf.length hSx hSy
      (fun i hi ↦ by rw [hts i, if_pos hi]) e hbe

end Tower

/-! ### The curve `yⁿ = p(x)` -/

/-- **The curve `yⁿ = p(x)` in a differential field** with `x′ = 1`, `yⁿ = p(x)`: a
realization of height `0`. -/
theorem exists_kumBase (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L))
    (x y : L) (hx : x′ = 1) (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) (hsq : Squarefree (toPoly p))
    (hp : 0 < (toPoly p).natDegree)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Cc))) (ks : (m : ℕ) → KindC m) :
    ∃ T : MTower (kumC n p) ks Cc L, T.n = 0 ∧ T.S.x = x ∧ T.S.y = y := by
  classical
  have htr : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set pC : Cc[X] := (toPoly p).map (algebraMap ℚ Cc) with hpC
  set Fp : Cc[X][X] := (toB (kumC n p)).map (mapRingHom (algebraMap ℚ Cc)) with hFp
  have hFe : Fp = X ^ n - C pC := by
    rw [hFp, toB_kumC n hn]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      coe_mapRingHom]
    rfl
  have hsep : (toPoly p).Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hsqC : Squarefree pC := (hsep.map (f := algebraMap ℚ Cc)).squarefree
  have hdegC : 0 < pC.natDegree := by rw [hpC, natDegree_map]; exact hp
  have hFm : Fp.Monic := by rw [hFe]; exact monic_X_pow_sub_C _ hn.ne'
  have hFirr : Irreducible Fp := by
    rw [hFe]; exact irreducible_X_pow_sub_C_of_squarefree n hn pC hsqC hdegC
  have hroot : (Fp.map (aeval x).toRingHom).eval y = 0 := by
    rw [hFe]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hy, sub_self]
  let S : CurveData Cc L :=
    ⟨x, y, Fp, htr, hFm, curve_irr x y htr Fp hFm hFirr hroot, hroot⟩
  let T : MTower (kumC n p) ks Cc L :=
    { S := S
      hC := hC
      hx := hx
      hSF := rfl
      n := 0
      ts := fun _ ↦ 0
      hts := fun _ _ ↦ rfl
      ht := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hts0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hconst := hconst }
  exact ⟨T, rfl, rfl, rfl⟩

section Kum

variable (n : ℕ) (p : CPoly ℚ) (e : EE) (x y : L) (ts : ℕ → L)

/-- The realization of the natural data over `yⁿ = p(x)`. -/
theorem natTowerKum (hk : kumOK n p = true) (h : frontOKc (kumC n p) e = true)
    (hno : nodesOKc (kumC n p) e = true) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)) (hx : x′ = 1)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Cc)))
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin Cc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length)))) :
    ∃ T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L, T.n = e.nodesOf.length ∧
      (∀ z : L, z ∈ T.F e.nodesOf.length) ∧
      evE (kumC n p) T e.nodesOf e = evNy x y ts e.nodesOf e := by
  have hk' := hk
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨hn, hsqc⟩, hlen⟩ := hk'
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  obtain ⟨T₀, h0, hSx0, hSy0⟩ :=
    exists_kumBase hC hconst x y hx n hn p hsq hdeg hy (ksOf (kumC n p) e)
  exact natTowerC (kumC n p) e x y ts (kumC_monic n hn p) (kumC_deg n hn p) T₀ h0 hSx0 hSy0 h
    hno hexp hlog hgen

/-- **`none` means not elementary**, over `yⁿ = p(x)`, for the natural data. -/
theorem integrateKum_none_nat (hk : kumOK n p = true) (h : frontOKc (kumC n p) e = true)
    (hno : nodesOKc (kumC n p) e = true) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)) (hx : x′ = 1)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Cc)))
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin Cc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length))))
    (hw : integrateKum n p hk e h = none) :
    ¬HasElementaryIntegral (evNy x y ts e.nodesOf e) := by
  obtain ⟨T, hn, hgenT, hval⟩ := natTowerKum n p e x y ts hk h hno hC hconst hx hy hexp hlog hgen
  rw [← hval]
  exact integrateKum_none n p hk e h hw T hn hgenT

/-- **`some w` means elementary**, over `yⁿ = p(x)`, for the natural data. -/
theorem integrateKum_some_nat (hk : kumOK n p = true) (h : frontOKc (kumC n p) e = true)
    (hno : nodesOKc (kumC n p) e = true) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)) (hx : x′ = 1)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Cc)))
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin Cc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length))))
    (w : ADW e.nodesOf.length) (hw : integrateKum n p hk e h = some w) :
    HasElementaryIntegral (evNy x y ts e.nodesOf e) := by
  obtain ⟨T, hn, hgenT, hval⟩ := natTowerKum n p e x y ts hk h hno hC hconst hx hy hexp hlog hgen
  rw [← hval]
  exact (integrateKum_some n p hk e h w hw T hn hgenT).1

end Kum

end Curves.MT.Front
