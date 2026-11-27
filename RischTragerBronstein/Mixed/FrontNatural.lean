import RischTragerBronstein.Mixed.FrontTotal

/-!
# The total integrator, stated without the compiled tower

`integrateTF_none`, `integrateTF_some` speak of realizations `MTower` with the kinds `ksOf e`
computed by the compiler. Here the hypothesis is the natural one: a differential field `L`, an
element `x` with `x′ = 1`, and for each node of `e` an element `ts i` which **is** an exponential
or a logarithm of the value of its argument,

* node `i = exp a`:  `(ts i)′ = ⟦a⟧′ · ts i`, `ts i ≠ 0`;
* node `i = log a`:  `(ts i)′ = ⟦a⟧′ / ⟦a⟧`;

`L` being generated over its constants by `x` and the `ts i`. `natTower` builds the realization
`MTower` from these data, level by level (the kind of level `k` is evaluated with the
specifications of the levels below, which the certificate provides). Hence
`integrateTF_none_nat`, `integrateTF_elementary_nat`, `integrateTF_some_nat`.

`nodesOK e` is a decidable check on the expression: the argument of each node compiles at the
level of the node and refers only to earlier nodes (true for the nodes produced by `nodesOf`; it is
checked rather than proved).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **The value of an expression**, from `x` and the values `ts i` of its nodes. -/
noncomputable def evN (c0 : CPoly ℚ) (x : L) (ts : ℕ → L) (nodes : List EE) : EE → L
  | EE.x => x
  | EE.y => -aeval x (toPoly c0)
  | EE.cst c => (c : L)
  | EE.add a b => evN c0 x ts nodes a + evN c0 x ts nodes b
  | EE.mul a b => evN c0 x ts nodes a * evN c0 x ts nodes b
  | EE.neg a => -evN c0 x ts nodes a
  | EE.inv a => (evN c0 x ts nodes a)⁻¹
  | EE.exp a => match nodes.idxOf? (EE.exp a) with
    | some i => ts i
    | none => 0
  | EE.log a => match nodes.idxOf? (EE.log a) with
    | some i => ts i
    | none => 0

/-- Every `exp`/`log` at the top of `a` is a node of index `< k`. -/
def belowE (nodes : List EE) (k : ℕ) : EE → Bool
  | EE.x => true
  | EE.y => true
  | EE.cst _ => true
  | EE.add a b => belowE nodes k a && belowE nodes k b
  | EE.mul a b => belowE nodes k a && belowE nodes k b
  | EE.neg a => belowE nodes k a
  | EE.inv a => belowE nodes k a
  | EE.exp a => match nodes.idxOf? (EE.exp a) with
    | some i => decide (i < k)
    | none => false
  | EE.log a => match nodes.idxOf? (EE.log a) with
    | some i => decide (i < k)
    | none => false

/-- The data of node `i`: `(isExp, argument)`. -/
def nodeArg (nodes : List EE) (i : ℕ) : Option (Bool × EE) :=
  match nodes[i]? with
  | some (EE.exp a) => some (true, a)
  | some (EE.log a) => some (false, a)
  | _ => none

/-- **The check on the nodes**: the argument of node `i` compiles at level `i` and refers only to
earlier nodes; `e` itself refers only to its nodes. -/
def nodesOK (c0 : CPoly ℚ) (e : EE) : Bool :=
  belowE e.nodesOf e.nodesOf.length e &&
    (List.range e.nodesOf.length).all fun i ↦
      match nodeArg e.nodesOf i with
      | some (_, a) => (comp (lineC c0) e.nodesOf (ksOf (lineC c0) e) i a).isSome &&
          belowE e.nodesOf i a
      | none => false

lemma certC_le (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) :
    ∀ (n k : ℕ), k ≤ n → certC Fc ks lv n = true → certC Fc ks lv k = true := by
  intro n
  induction n with
  | zero => intro k hk h; rwa [Nat.le_zero.mp hk]
  | succ n ih =>
    intro k hk h
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · rw [certX_succ, Bool.and_eq_true] at h
      exact ih k (by omega) h.1
    · rwa [show k = n + 1 by omega]

section Tower

variable (c0 : CPoly ℚ) (e : EE) (x : L) (hx : x′ = 1) (ts : ℕ → L)

/-- In a tower whose curve and lower generators are the given ones, the value of an expression
referring only to nodes below `k` is its natural value. -/
lemma evE_eq_evN (T : MTower (lineC c0) (ksOf (lineC c0) e) (constants L) L) (k : ℕ)
    (hSx : T.S.x = x) (hSy : T.S.y = -aeval x (toPoly c0)) (hts : ∀ i < k, T.ts i = ts i) :
    ∀ a : EE, belowE e.nodesOf k a = true →
      evE (lineC c0) T e.nodesOf a = evN c0 x ts e.nodesOf a
  | EE.x, _ => hSx
  | EE.y, _ => hSy
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evE, evN, evE_eq_evN T k hSx hSy hts a h.1, evE_eq_evN T k hSx hSy hts b h.2]
  | EE.mul a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evE, evN, evE_eq_evN T k hSx hSy hts a h.1, evE_eq_evN T k hSx hSy hts b h.2]
  | EE.neg a, h => by
    simp only [belowE] at h
    simp only [evE, evN, evE_eq_evN T k hSx hSy hts a h]
  | EE.inv a, h => by
    simp only [belowE] at h
    simp only [evE, evN, evE_eq_evN T k hSx hSy hts a h]
  | EE.exp a, h => by
    simp only [belowE] at h
    simp only [evE, evN]
    cases hi : e.nodesOf.idxOf? (EE.exp a) with
    | none => rfl
    | some i =>
      rw [hi] at h
      exact hts i (of_decide_eq_true h)
  | EE.log a, h => by
    simp only [belowE] at h
    simp only [evE, evN]
    cases hi : e.nodesOf.idxOf? (EE.log a) with
    | none => rfl
    | some i =>
      rw [hi] at h
      exact hts i (of_decide_eq_true h)

end Tower

/-! ### The realization of height `0` in a given field -/

lemma toB_lineC_map (K : Type u) [Field K] [CharZero K] (c0 : CPoly ℚ) :
    (toB (lineC c0)).map (mapRingHom (algebraMap ℚ K)) =
      X + C ((toPoly c0).map (algebraMap ℚ K)) := by
  rw [toB_lineC]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, coe_mapRingHom]

/-- **The line in a differential field** `L` with `x′ = 1`, over the constants of `L`. -/
theorem exists_lineBase (c0 : CPoly ℚ) (ks : (m : ℕ) → KindC m) (x : L) (hx : x′ = 1) :
    ∃ T : MTower (lineC c0) ks (constants L) L, T.n = 0 ∧ T.S.x = x ∧
      T.S.y = -aeval x (toPoly c0) ∧ ∀ i, T.ts i = 0 := by
  classical
  have hQ : ∀ a : constants L, a′ = 0 := fun _ ↦ rfl
  have htr : Transcendental (constants L) x :=
    transcendental_of_deriv_ne_zero hQ (by rw [hx]; exact one_ne_zero)
  set p0 : (constants L)[X] := (toPoly c0).map (algebraMap ℚ (constants L)) with hp0
  set y : L := -aeval x p0 with hydef
  set Fp : (constants L)[X][X] :=
    (toB (lineC c0)).map (mapRingHom (algebraMap ℚ (constants L))) with hFp
  have hFe : Fp = X + C p0 := toB_lineC_map (constants L) c0
  let S : CurveData (constants L) L :=
    { x := x
      y := y
      F := Fp
      htr := htr
      monic := by rw [hFe]; exact monic_X_add_C _
      irr := fun G hG h0 ↦ by
        rw [hFe, natDegree_X_add_C, Nat.lt_one_iff] at hG
        rw [eq_C_of_natDegree_eq_zero hG] at h0 ⊢
        simp only [Polynomial.map_C, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
        rw [(injective_iff_map_eq_zero _).mp (transcendental_iff_injective.mp htr) _ h0, map_zero]
      root := by
        rw [hFe]
        simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hydef]
        ring }
  let T : MTower (lineC c0) ks (constants L) L :=
    { S := S
      hC := hQ
      hx := hx
      hSF := rfl
      n := 0
      ts := fun _ ↦ 0
      hts := fun _ _ ↦ rfl
      ht := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hts0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hconst := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩ }
  refine ⟨T, rfl, rfl, ?_, fun _ ↦ rfl⟩
  change -aeval x p0 = -aeval x (toPoly c0)
  rw [hp0, aeval_map_algebraMap]

/-! ### The realization from the natural data -/

section Nat

variable (c0 : CPoly ℚ) (e : EE) (x : L) (ts : ℕ → L)

local notation "Fcc" => lineC c0
local notation "kss" => ksOf (lineC c0) e

set_option maxHeartbeats 1600000 in
/-- **The tower of the natural data**, by induction on the height. -/
theorem natTower_aux (hx : x′ = 1) (hc : certC (lineC c0) (ksOf (lineC c0) e) (lvOf (lineC c0) e)
      e.nodesOf.length = true)
    (hnodes : ∀ i < e.nodesOf.length, ∃ ba : Bool × EE, nodeArg e.nodesOf i = some ba ∧
      (comp (lineC c0) e.nodesOf (ksOf (lineC c0) e) i ba.2).isSome = true ∧
      belowE e.nodesOf i ba.2 = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ / evN c0 x ts e.nodesOf a) :
    ∀ k, k ≤ e.nodesOf.length →
      ∃ T : MTower (lineC c0) (ksOf (lineC c0) e) (constants L) L, T.n = k ∧ T.S.x = x ∧
        T.S.y = -aeval x (toPoly c0) ∧ ∀ i, T.ts i = if i < k then ts i else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨T, hn, hSx, hSy, hts⟩ := exists_lineBase c0 (ksOf (lineC c0) e) x hx
    exact ⟨T, hn, hSx, hSy, fun i ↦ by rw [hts i, if_neg (Nat.not_lt_zero i)]⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hn, hSx, hSy, hts⟩ := ih (by omega)
    have hklt : k < e.nodesOf.length := by omega
    -- the specifications below `k`
    have hck : certC Fcc kss (lvOf Fcc e) k = true := certC_le Fcc kss _ _ k (by omega) hc
    have hTr : T.Tr k := (T.mspecs (lineC_monic c0) (lineC_deg c0) (lvOf Fcc e) k (by omega)
      hck).hyp.tr
    obtain ⟨⟨isE, a⟩, hna, hcomp, hbel⟩ := hnodes k hklt
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hcomp
    have hval : T.ev k g = evN c0 x ts e.nodesOf a := by
      rw [comp_spec Fcc T e.nodesOf k hTr a g hg]
      exact evE_eq_evN c0 e x ts T k hSx hSy (fun i hi ↦ by rw [hts i, if_pos hi]) a hbel
    have hks : kss k = kindAt Fcc e.nodesOf kss k := ksB_fix Fcc _ _ k hklt
    set ts'' : ℕ → L := fun i ↦ if i < k + 1 then ts i else 0 with hts''
    have hlt : ∀ i, i < k → ts'' i = T.ts i := fun i hi ↦ by
      rw [hts'', hts i, if_pos hi]; simp only [if_pos (show i < k + 1 by omega)]
    have hevc : ∀ i, i ≤ k → evL (cM T.hC T.S T.hx Fcc T.hSF).sem ts'' i = T.ev i := fun i hi ↦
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
    have hder : (ts k)′ = kderC (T.ev k) (ts k) (kss k) := by
      rw [hks]
      unfold kindAt
      rcases hnode with ⟨-, hnd⟩ | ⟨-, hnd⟩
      · rw [hnd]
        simp only [hg, Option.getD_some, kderC]
        rw [hval]
        exact (hexp k a hnd).1
      · rw [hnd]
        simp only [hg, Option.getD_some, kderC]
        change _ = T.ev k ((MO Fcc kss k).mul ((MO Fcc kss k).deriv g) ((MO Fcc kss k).inv g))
        rw [← T.sem_MP k hTr, (T.MP k hTr).sem_mul, (T.MP k hTr).sem_deriv, (T.MP k hTr).sem_inv,
          IntermediateField.coe_mul, IntermediateField.coe_inv, T.coe_deriv, T.sem_MP, hval,
          ← div_eq_mul_inv]
        exact hlog k a hnd
    let T'' : MTower Fcc kss (constants L) L :=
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

/-- **The realization of the natural data**: it has the height of the tower of `e`, generates
`L`, and the value of `e` in it is the natural one. -/
theorem natTower (hx : x′ = 1) (h : frontOK c0 e = true) (hno : nodesOK c0 e = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ / evN c0 x ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (constants L)
      (insert x (ts '' Set.Iio e.nodesOf.length))) :
    ∃ T : MTower (lineC c0) (ksOf (lineC c0) e) (constants L) L, T.n = e.nodesOf.length ∧
      (∀ z : L, z ∈ T.F e.nodesOf.length) ∧
      evE (lineC c0) T e.nodesOf e = evN c0 x ts e.nodesOf e := by
  simp only [frontOK, Bool.and_eq_true] at h
  obtain ⟨⟨-, hc⟩, -⟩ := h
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  have hnodes : ∀ i < e.nodesOf.length, ∃ ba : Bool × EE, nodeArg e.nodesOf i = some ba ∧
      (comp (lineC c0) e.nodesOf (ksOf (lineC c0) e) i ba.2).isSome = true ∧
      belowE e.nodesOf i ba.2 = true := by
    intro i hi
    have := hall i hi
    rcases hna : nodeArg e.nodesOf i with _ | ⟨b, a⟩
    · rw [hna] at this; cases this
    · rw [hna] at this
      simp only [Bool.and_eq_true] at this
      exact ⟨(b, a), rfl, this.1, this.2⟩
  obtain ⟨T, hn, hSx, hSy, hts⟩ :=
    natTower_aux c0 e x ts hx hc hnodes hexp hlog e.nodesOf.length le_rfl
  refine ⟨T, hn, ?_, ?_⟩
  · have hx0 : x ∈ T.F e.nodesOf.length := by
      rw [← hSx]
      exact T.F_mono (Nat.zero_le _)
        ((((constants L)⟮T.S.x⟯⟮T.S.y⟯)).algebraMap_mem ⟨T.S.x, mem_adjoin_simple_self _ T.S.x⟩)
    have hsub : insert x (ts '' Set.Iio e.nodesOf.length) ⊆ (T.F e.nodesOf.length : Set L) := by
      intro w hw
      rcases hw with rfl | ⟨i, hi, rfl⟩
      · exact hx0
      · have hi' : i < e.nodesOf.length := hi
        have := T.F_mono (show i + 1 ≤ e.nodesOf.length by omega) (T.ts_mem i)
        rwa [hts i, if_pos hi'] at this
    intro z
    exact (IntermediateField.adjoin_le_iff.mpr hsub) (hgen z)
  · exact evE_eq_evN c0 e x ts T e.nodesOf.length hSx hSy
      (fun i hi ↦ by rw [hts i, if_pos hi]) e hbe

/-- **`none` means not elementary**, for the natural data. -/
theorem integrateTF_none_nat (hx : x′ = 1) (h : frontOK c0 e = true)
    (hno : nodesOK c0 e = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ / evN c0 x ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (constants L)
      (insert x (ts '' Set.Iio e.nodesOf.length)))
    (hw : integrateTF c0 e h = none) :
    ¬HasElementaryIntegral (evN c0 x ts e.nodesOf e) := by
  obtain ⟨T, hn, hgenT, hval⟩ := natTower c0 e x ts hx h hno hexp hlog hgen
  rw [← hval]
  exact integrateTF_none e h hw T hn hgenT

/-- **`some w` means elementary**, for the natural data; and `w` is a valid antiderivative
witness in the realization `natTower` of these data. -/
theorem integrateTF_some_nat (hx : x′ = 1) (h : frontOK c0 e = true)
    (hno : nodesOK c0 e = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN c0 x ts e.nodesOf a)′ / evN c0 x ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (constants L)
      (insert x (ts '' Set.Iio e.nodesOf.length)))
    (w : ADW e.nodesOf.length) (hw : integrateTF c0 e h = some w) :
    HasElementaryIntegral (evN c0 x ts e.nodesOf e) ∧
      ∃ T : MTower (lineC c0) (ksOf (lineC c0) e) (constants L) L, ∃ q,
        T.ev e.nodesOf.length q = evN c0 x ts e.nodesOf e ∧ T.ValidW e.nodesOf.length q w := by
  obtain ⟨T, hn, hgenT, hval⟩ := natTower c0 e x ts hx h hno hexp hlog hgen
  obtain ⟨q, hq, hvw⟩ := integrateTF_some e h w hw T hn hgenT
  refine ⟨?_, T, q, by rw [hq, hval], hvw⟩
  -- elementary: the witness answer is an answer `true` of the decision at some bound
  have he := integrateTF_eq c0 e h
  rw [hw] at he
  have hok := h
  simp only [frontOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hsh, hc⟩, -⟩ := hok
  unfold frontIntegrateF at he
  rw [if_pos (by rw [hsh, hc]; rfl)] at he
  obtain ⟨q', hq', hw'⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨N', hN'⟩ := elMWF_elMW
    (fun hl q0 ↦ elM_line (lineC_monic c0) (lineC_deg c0) hsh T e.nodesOf.length hc hl q0)
    e.nodesOf.length q' _ _ hw'
  have h1 := elMW_isSome (lineC c0) (ksOf (lineC c0) e) (lvOf (lineC c0) e) e.nodesOf.length q' N'
  rw [hN'] at h1
  have h2 := (elM_sound (lineC_monic c0) (lineC_deg c0) hsh T e.nodesOf.length hn hc hgenT q' N'
    true h1.symm).1
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs (lineC_monic c0) (lineC_deg c0) (lvOf (lineC c0) e) e.nodesOf.length (by omega)
      hc).hyp.tr
  rw [← hval, ← comp_spec (lineC c0) T e.nodesOf e.nodesOf.length hTr e q' hq']
  exact h2.mpr rfl

end Nat

end Curves.MT.Front
