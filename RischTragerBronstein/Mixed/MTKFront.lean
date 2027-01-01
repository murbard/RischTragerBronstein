import RischTragerBronstein.Mixed.MTKSound
import RischTragerBronstein.Mixed.MTKCanon
import RischTragerBronstein.Mixed.FrontSem

/-!
# The expression front end over a constant field `Rk`, on the line

`Mixed/FrontExpr.lean`, `FrontNatural.lean` and the first part of `FrontSem.lean` for towers over
`Rk(x)` with constants in a computable field `Rk` (`ℚ`, a number field `NFC.NF M`, …), on top of
`MTK.elM` (a288, range B; the text is that of the `ℚ` files, the curve and `y` removed).

* `EE Rk`: expressions in `x`, constants of `Rk`, `+`, `·`, `−`, `⁻¹`, `exp`, `log`;
  `nodesOf`, `comp`, `ksOf`, `lvOf` as over `ℚ`; `comp_spec`.
* `frontDecide Rk e N`: if the tower of `e` passes `certC` and `e` compiles, the answer of `elM`.
  It answers exactly on `frontOK` (`frontDecide_isSome`), whatever the bound, and every answer is
  correct in every realization of the tower that generates its field (`front_sound`).
* `natTower`: a differential field `L` over constants `Cc ⊇ Rk`, an element `x` with `x′ = 1` and
  elements `ts i` that are exponentials/logarithms of the values of the arguments of the nodes
  give a realization. Hence `frontDecide_nat`.
* `frontDecide_sem`: the statement for maps `exp, log : L → L` (`Curves.MT.Front.ExpLog`):
  `frontDecide Rk e N = some b` implies that the value `evF Cc X x e` of the expression has an
  elementary integral exactly when `b = true`, when `L` is generated over `Cc` by `x` and the
  values of the nodes.

The constant field `Cc` of `L` is a parameter: any field with `Rk → Cc → L` whose elements are
exactly the constants of `L` (`hC`, `hconst`); a constant `c : Rk` of the expression is read as
`algebraMap Cc L (algebraMap Rk Cc c)`.

Not here: the tower certificate is `certC` (no relation with coefficients in `Rk` between the
exponents); `exp x` and `exp (i x)` over `ℚ(i)` fail it. The normalization of dependent
exponentials (`normalizeS` of `FrontSem.lean`) is not ported.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace MTK.Front

open CPoly Sup Curves

/-- Elementary expressions in `x` with constants in `Rk`. -/
inductive EE (Rk : Type) where
  | x
  | cst (c : Rk)
  | add (a b : EE Rk)
  | mul (a b : EE Rk)
  | neg (a : EE Rk)
  | inv (a : EE Rk)
  | exp (a : EE Rk)
  | log (a : EE Rk)
  deriving DecidableEq

namespace EE

variable {Rk : Type} [Field Rk] [DecidableEq Rk]

/-- `a − b`. -/
def sub (a b : EE Rk) : EE Rk := add a (neg b)
/-- `a / b`. -/
def div (a b : EE Rk) : EE Rk := mul a (inv b)
/-- `aᵏ`. -/
def pow (a : EE Rk) : ℕ → EE Rk
  | 0 => cst 1
  | k + 1 => mul (pow a k) a

/-- The `exp`/`log` nodes, post-order, appended to `acc` without repetitions. -/
def nodesAux : EE Rk → List (EE Rk) → List (EE Rk)
  | x, acc => acc
  | cst _, acc => acc
  | add a b, acc => nodesAux b (nodesAux a acc)
  | mul a b, acc => nodesAux b (nodesAux a acc)
  | neg a, acc => nodesAux a acc
  | inv a, acc => nodesAux a acc
  | exp a, acc => let l := nodesAux a acc; if exp a ∈ l then l else l ++ [exp a]
  | log a, acc => let l := nodesAux a acc; if log a ∈ l then l else l ++ [log a]

/-- The nodes of `e`. -/
def nodesOf (e : EE Rk) : List (EE Rk) := nodesAux e []


end EE

open EE

section Codes

variable {Rk : Type} [Field Rk] [DecidableEq Rk]

/-- The code `0` of level `m` (used only for unused levels). -/
def zeroL : (m : ℕ) → LC Rk m
  | 0 => (([], [1]) : GFrac Rk)
  | m + 1 => (([], []) : GFrac (LC Rk m))

/-- Codes of the line. -/
def xCode : LC Rk 0 := (([0, 1], [1]) : GFrac Rk)
def cCode (c : Rk) : LC Rk 0 := (([c], [1]) : GFrac Rk)

/-- Compilation at level `0`. -/
def comp0 (O : COps (LC Rk 0)) : EE Rk → Option (LC Rk 0)
  | EE.x => some xCode
  | EE.cst c => some (cCode c)
  | EE.add a b => do let u ← comp0 O a; let v ← comp0 O b; pure (O.add u v)
  | EE.mul a b => do let u ← comp0 O a; let v ← comp0 O b; pure (O.mul u v)
  | EE.neg a => (comp0 O a).map O.neg
  | EE.inv a => (comp0 O a).map O.inv
  | EE.exp _ => none
  | EE.log _ => none


/-- A code of level `m` as a code of level `m + 1`. -/
def liftL (m : ℕ) (om : LC Rk m) (c : LC Rk m) : LC Rk (m + 1) := ([c], [om])

/-- The generator `tₘ` as a code of level `m + 1`. -/
def tCode (m : ℕ) (zm om : LC Rk m) : LC Rk (m + 1) := ([zm, om], [om])

/-- Compilation at level `m + 1`, from the compiler `low` of level `m`. -/
def compS (nodes : List (EE Rk)) (m : ℕ) (O : COps (LC Rk (m + 1))) (zm om : LC Rk m)
    (low : EE Rk → Option (LC Rk m)) : EE Rk → Option (LC Rk (m + 1))
  | EE.x => (low EE.x).map (liftL m om)
  | EE.cst c => (low (EE.cst c)).map (liftL m om)
  | EE.add a b => do
    let u ← compS nodes m O zm om low a; let v ← compS nodes m O zm om low b; pure (O.add u v)
  | EE.mul a b => do
    let u ← compS nodes m O zm om low a; let v ← compS nodes m O zm om low b; pure (O.mul u v)
  | EE.neg a => (compS nodes m O zm om low a).map O.neg
  | EE.inv a => (compS nodes m O zm om low a).map O.inv
  | EE.exp a => match nodes.idxOf? (EE.exp a) with
    | some i => if i = m then some (tCode m zm om) else if i < m then
        (low (EE.exp a)).map (liftL m om) else none
    | none => none
  | EE.log a => match nodes.idxOf? (EE.log a) with
    | some i => if i = m then some (tCode m zm om) else if i < m then
        (low (EE.log a)).map (liftL m om) else none
    | none => none

end Codes

section Front

variable (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk] [HasNatTest Rk]

/-- **The compiler**: the code of `e` at level `m`. -/
def comp (nodes : List (EE Rk)) (ks : (m : ℕ) → KindC Rk m) : (m : ℕ) → EE Rk → Option (LC Rk m)
  | 0 => comp0 (MO Rk ks 0)
  | m + 1 => compS nodes m (MO Rk ks (m + 1)) (MO Rk ks m).zero (MO Rk ks m).one
      (comp nodes ks m)

/-- The kind of level `m` (node `m`), given the kinds below. -/
def kindAt (nodes : List (EE Rk)) (ks : (m : ℕ) → KindC Rk m) (m : ℕ) : KindC Rk m :=
  match nodes[m]? with
  | some (exp a) => .exp ((comp Rk nodes ks m a).getD (zeroL m))
  | some (log a) =>
    let O := MO Rk ks m
    let g := (comp Rk nodes ks m a).getD (zeroL m)
    .prim (O.mul (O.deriv g) (O.inv g))
  | _ => .prim (zeroL m)

/-- The kinds, correct below `m`. -/
def ksB (nodes : List (EE Rk)) : ℕ → (k : ℕ) → KindC Rk k
  | 0 => fun k ↦ .prim (zeroL k)
  | m + 1 => fun k ↦ if h : k = m then h ▸ kindAt Rk nodes (ksB nodes m) m else ksB nodes m k

/-- The kinds of the tower of `e`. -/
def ksOf (e : EE Rk) : (k : ℕ) → KindC Rk k := ksB Rk e.nodesOf e.nodesOf.length

/-- The logarithm arguments (`lv`). -/
def lvOf (e : EE Rk) (m : ℕ) : LC Rk m :=
  match e.nodesOf[m]? with
  | some (log a) => (comp Rk e.nodesOf (ksOf Rk e) m a).getD (zeroL m)
  | _ => zeroL m

/-- **The front end**: `some b` decides `∫ e` (for large `N`, `front_decided`). -/
def frontDecide (e : EE Rk) (N : ℕ) : Option Bool :=
  let n := e.nodesOf.length
  if certC Rk (ksOf Rk e) (lvOf Rk e) n then
    (comp Rk e.nodesOf (ksOf Rk e) n e).bind fun q ↦ elM Rk (ksOf Rk e) (lvOf Rk e) n q N
  else none


/-! ### The kinds are a fixed point -/

lemma MO_congr {ks ks' : (m : ℕ) → KindC Rk m} :
    ∀ m, (∀ k < m, ks k = ks' k) → MO Rk ks m = MO Rk ks' m
  | 0, _ => rfl
  | m + 1, h => by
    rw [MO_succ, MO_succ, MO_congr m (fun k hk ↦ h k (by omega)), h m (by omega)]

lemma comp_congr (nodes : List (EE Rk)) {ks ks' : (m : ℕ) → KindC Rk m} :
    ∀ m, (∀ k < m, ks k = ks' k) → comp Rk nodes ks m = comp Rk nodes ks' m
  | 0, h => by simp only [comp]; rw [MO_congr Rk 0 h]
  | m + 1, h => by
    simp only [comp]
    rw [MO_congr Rk (m + 1) h, MO_congr Rk m (fun k hk ↦ h k (by omega)),
      comp_congr nodes m (fun k hk ↦ h k (by omega))]

lemma kindAt_congr (nodes : List (EE Rk)) {ks ks' : (m : ℕ) → KindC Rk m} (m : ℕ)
    (h : ∀ k < m, ks k = ks' k) : kindAt Rk nodes ks m = kindAt Rk nodes ks' m := by
  unfold kindAt
  rw [comp_congr Rk nodes m h, MO_congr Rk m h]

lemma ksB_lt (nodes : List (EE Rk)) : ∀ N k, k < N → ksB Rk nodes N k = ksB Rk nodes (k + 1) k
  | 0, k, h => absurd h (by omega)
  | N + 1, k, h => by
    by_cases hk : k = N
    · subst hk; rfl
    · have e : ksB Rk nodes (N + 1) k = ksB Rk nodes N k := by
        simp only [ksB]; rw [dif_neg hk]
      rw [e, ksB_lt nodes N k (by omega)]

lemma ksB_self (nodes : List (EE Rk)) (k : ℕ) :
    ksB Rk nodes (k + 1) k = kindAt Rk nodes (ksB Rk nodes k) k := by
  simp [ksB]

/-- **Fixed point**: below the height, the kind of level `k` is computed from the kinds. -/
lemma ksB_fix (nodes : List (EE Rk)) (N k : ℕ) (hk : k < N) :
    ksB Rk nodes N k = kindAt Rk nodes (ksB Rk nodes N) k := by
  rw [ksB_lt Rk nodes N k hk, ksB_self]
  refine kindAt_congr Rk nodes k fun j hj ↦ ?_
  rw [ksB_lt Rk nodes N j (by omega), ksB_lt Rk nodes k j hj]

/-! ### Semantics -/


/-! ### Semantics -/

universe u

variable {ks : (m : ℕ) → KindC Rk m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L] [Algebra Rk Cc]

/-- **The value of an expression** in a tower: node `i` is `tᵢ`. -/
noncomputable def evE (T : MTower Rk ks Cc L) (nodes : List (EE Rk)) : EE Rk → L
  | EE.x => T.x
  | EE.cst c => algebraMap Cc L (algebraMap Rk Cc c)
  | EE.add a b => evE T nodes a + evE T nodes b
  | EE.mul a b => evE T nodes a * evE T nodes b
  | EE.neg a => -evE T nodes a
  | EE.inv a => (evE T nodes a)⁻¹
  | EE.exp a => match nodes.idxOf? (EE.exp a) with
    | some i => T.ts i
    | none => 0
  | EE.log a => match nodes.idxOf? (EE.log a) with
    | some i => T.ts i
    | none => 0


lemma ev0_x (T : MTower Rk ks Cc L) : T.ev 0 xCode = T.x := by
  change sem0 Rk Cc T.x (([0, 1], [1]) : GFrac Rk) = T.x
  simp [sem0]

lemma ev0_c (T : MTower Rk ks Cc L) (c : Rk) :
    T.ev 0 (cCode c) = algebraMap Cc L (algebraMap Rk Cc c) := by
  change sem0 Rk Cc T.x (([c], [1]) : GFrac Rk) = _
  simp [sem0]

lemma ev_pair (T : MTower Rk ks Cc L) (m : ℕ) (p q : GPoly (LC Rk m)) :
    T.ev (m + 1) (p, q) = T.evP m p / T.evP m q := rfl

lemma comp0_spec (T : MTower Rk ks Cc L) (nodes : List (EE Rk)) (h : T.Tr 0) :
    ∀ (e : EE Rk) (c : LC Rk 0), comp0 (MO Rk ks 0) e = some c → T.ev 0 c = evE Rk T nodes e
  | EE.x, c, hc => by cases hc; exact ev0_x Rk T
  | EE.cst q, c, hc => by cases hc; exact ev0_c Rk T q
  | EE.add a b, c, hc => by
    simp only [comp0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_add, IntermediateField.coe_add, T.sem_MP, T.sem_MP,
      comp0_spec T nodes h a u hu, comp0_spec T nodes h b v hv]
    rfl
  | EE.mul a b, c, hc => by
    simp only [comp0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_mul, IntermediateField.coe_mul, T.sem_MP, T.sem_MP,
      comp0_spec T nodes h a u hu, comp0_spec T nodes h b v hv]
    rfl
  | EE.neg a, c, hc => by
    simp only [comp0, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_neg, IntermediateField.coe_neg, T.sem_MP,
      comp0_spec T nodes h a u hu]
    rfl
  | EE.inv a, c, hc => by
    simp only [comp0, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_inv, IntermediateField.coe_inv, T.sem_MP,
      comp0_spec T nodes h a u hu]
    rfl
  | EE.exp _, c, hc => by cases hc
  | EE.log _, c, hc => by cases hc

lemma evP_single (T : MTower Rk ks Cc L) (m : ℕ) (c : LC Rk m) : T.evP m [c] = T.ev m c := by
  simp [MTower.evP, evPL]

lemma evP_pair (T : MTower Rk ks Cc L) (m : ℕ) (c d : LC Rk m) :
    T.evP m [c, d] = T.ev m c + T.ts m * T.ev m d := by
  simp [MTower.evP, evPL]

lemma compS_spec (T : MTower Rk ks Cc L) (nodes : List (EE Rk)) (m : ℕ) (h : T.Tr (m + 1))
    (low : ∀ e c, comp Rk nodes ks m e = some c → T.ev m c = evE Rk T nodes e) :
    ∀ (e : EE Rk) (c : LC Rk (m + 1)), comp Rk nodes ks (m + 1) e = some c →
      T.ev (m + 1) c = evE Rk T nodes e := by
  have h' : T.Tr m := h.of_succ
  have hone : T.ev m (MO Rk ks m).one = 1 := by
    rw [← T.sem_MP m h', (T.MP m h').sem_one]; rfl
  have hzero : T.ev m (MO Rk ks m).zero = 0 := by
    rw [← T.sem_MP m h', (T.MP m h').sem_zero]; rfl
  have hlift : ∀ c, T.ev (m + 1) (liftL m (MO Rk ks m).one c) = T.ev m c := fun c ↦ by
    rw [liftL, ev_pair, evP_single, evP_single, hone, div_one]
  have ht : T.ev (m + 1) (tCode m (MO Rk ks m).zero (MO Rk ks m).one) = T.ts m := by
    rw [tCode, ev_pair, evP_pair, evP_single, hone, hzero, div_one, zero_add, mul_one]
  have hop : ∀ (c : LC Rk (m + 1)), T.ev (m + 1) c = ((T.MP (m + 1) h).sem c : L) :=
    fun c ↦ (T.sem_MP (m + 1) h c).symm
  intro e
  induction e with
  | x => intro c hc
         simp only [comp, compS, Option.map_eq_some_iff] at hc
         obtain ⟨d, hd, rfl⟩ := hc
         rw [hlift, low _ _ hd]
  | cst q => intro c hc
             simp only [comp, compS, Option.map_eq_some_iff] at hc
             obtain ⟨d, hd, rfl⟩ := hc
             rw [hlift, low _ _ hd]
  | add a b iha ihb =>
    intro c hc
    simp only [comp, compS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_add, IntermediateField.coe_add, ← hop, ← hop,
      iha u (by simpa only [comp] using hu), ihb v (by simpa only [comp] using hv)]
    rfl
  | mul a b iha ihb =>
    intro c hc
    simp only [comp, compS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_mul, IntermediateField.coe_mul, ← hop, ← hop,
      iha u (by simpa only [comp] using hu), ihb v (by simpa only [comp] using hv)]
    rfl
  | neg a iha =>
    intro c hc
    simp only [comp, compS, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_neg, IntermediateField.coe_neg, ← hop,
      iha u (by simpa only [comp] using hu)]
    rfl
  | inv a iha =>
    intro c hc
    simp only [comp, compS, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_inv, IntermediateField.coe_inv, ← hop,
      iha u (by simpa only [comp] using hu)]
    rfl
  | exp a _ =>
    intro c hc
    simp only [comp, compS] at hc
    simp only [evE]
    rcases hi : nodes.idxOf? (EE.exp a) with _ | i
    · rw [hi] at hc; cases hc
    · rw [hi] at hc
      simp only at hc ⊢
      by_cases him : i = m
      · rw [if_pos him] at hc; cases hc; rw [ht, him]
      · rw [if_neg him] at hc
        by_cases hil : i < m
        · rw [if_pos hil, Option.map_eq_some_iff] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          rw [hlift, low _ _ hd]
          simp only [evE, hi]
        · rw [if_neg hil] at hc; cases hc
  | log a _ =>
    intro c hc
    simp only [comp, compS] at hc
    simp only [evE]
    rcases hi : nodes.idxOf? (EE.log a) with _ | i
    · rw [hi] at hc; cases hc
    · rw [hi] at hc
      simp only at hc ⊢
      by_cases him : i = m
      · rw [if_pos him] at hc; cases hc; rw [ht, him]
      · rw [if_neg him] at hc
        by_cases hil : i < m
        · rw [if_pos hil, Option.map_eq_some_iff] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          rw [hlift, low _ _ hd]
          simp only [evE, hi]
        · rw [if_neg hil] at hc; cases hc

/-- **The compiled code has the value of the expression.** -/
theorem comp_spec (T : MTower Rk ks Cc L) (nodes : List (EE Rk)) :
    ∀ (m : ℕ) (h : T.Tr m) (e : EE Rk) (c : LC Rk m), comp Rk nodes ks m e = some c →
      T.ev m c = evE Rk T nodes e
  | 0, h, e, c, hc => comp0_spec Rk T nodes h e c hc
  | m + 1, h, e, c, hc => compS_spec Rk T nodes m h (comp_spec T nodes m h.of_succ) e c hc

/-! ### The decision -/


/-! ### The decision -/

/-- **The front end decides** (certified tower): for every realization `T`
of the tower of `e` generated by it, for every large bound, `frontDecide` answers, and
`∫ e` is elementary exactly when the answer is `true`. -/
theorem front_decided (e : EE Rk)
    (hc : certC Rk (ksOf Rk e) (lvOf Rk e) e.nodesOf.length = true) {q : LC Rk e.nodesOf.length}
    (hq : comp Rk e.nodesOf (ksOf Rk e) e.nodesOf.length e = some q)
    (T : MTower Rk (ksOf Rk e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, frontDecide Rk e N = some b ∧
      (HasElementaryIntegral (evE Rk T e.nodesOf e) ↔ b = true) := by
  obtain ⟨N₀, hN⟩ := elM_decides_any (lv := lvOf Rk e) T e.nodesOf.length hn hc hgen q
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs (lvOf Rk e) e.nodesOf.length (by omega) hc).hyp.tr
  have hval := comp_spec Rk T e.nodesOf e.nodesOf.length hTr e q hq
  refine ⟨N₀, fun N hN0 ↦ ?_⟩
  obtain ⟨b, hb, hiff, -⟩ := hN N hN0
  refine ⟨b, ?_, by rw [← hval]; exact hiff⟩
  unfold frontDecide
  simp only [hc, if_true, hq, Option.bind_some]
  exact hb

/-- **The meaning of the tower**: node `i = exp a` is an exponential of `a`, node `i = log a` a
logarithm of `a`, in every tower with the compiled kinds. -/
theorem front_nodes (e : EE Rk)
    (hc : certC Rk (ksOf Rk e) (lvOf Rk e) e.nodesOf.length = true)
    (T : MTower Rk (ksOf Rk e) Cc L) (hn : T.n = e.nodesOf.length) (i : ℕ)
    (hi : i < e.nodesOf.length) (a : EE Rk) {g : LC Rk i}
    (hg : comp Rk e.nodesOf (ksOf Rk e) i a = some g) :
    (e.nodesOf[i]? = some (EE.exp a) → (T.ts i)′ = (evE Rk T e.nodesOf a)′ * T.ts i) ∧
    (e.nodesOf[i]? = some (EE.log a) →
      (T.ts i)′ = (evE Rk T e.nodesOf a)′ / evE Rk T e.nodesOf a) := by
  have hTrn := (T.mspecs (lvOf Rk e) e.nodesOf.length (by omega) hc).hyp.tr
  have hTr : T.Tr i := fun j hj ↦ hTrn j (by omega)
  have hks : ksOf Rk e i = kindAt Rk e.nodesOf (ksOf Rk e) i := ksB_fix Rk _ _ i hi
  have hht := T.ht i (by omega)
  have hval := comp_spec Rk T e.nodesOf i hTr a g hg
  rw [hks] at hht
  constructor
  · intro hnode
    unfold kindAt at hht
    rw [hnode] at hht
    simp only [hg, Option.getD_some, kderC] at hht
    rw [hht]
    change (T.ev i g)′ * T.ts i = _
    rw [hval]
  · intro hnode
    unfold kindAt at hht
    rw [hnode] at hht
    simp only [hg, Option.getD_some, kderC] at hht
    rw [hht]
    change T.ev i ((MO Rk (ksOf Rk e) i).mul ((MO Rk (ksOf Rk e) i).deriv g)
      ((MO Rk (ksOf Rk e) i).inv g)) = _
    rw [← T.sem_MP i hTr, (T.MP i hTr).sem_mul, (T.MP i hTr).sem_deriv, (T.MP i hTr).sem_inv,
      IntermediateField.coe_mul, IntermediateField.coe_inv, T.coe_deriv, T.sem_MP, hval,
      div_eq_mul_inv]

/-- **The decidable side conditions**: certified tower, `e` compiles. -/
def frontOK (e : EE Rk) : Bool :=
  certC Rk (ksOf Rk e) (lvOf Rk e) e.nodesOf.length &&
    (comp Rk e.nodesOf (ksOf Rk e) e.nodesOf.length e).isSome

/-- **The front end answers exactly on `frontOK`**, at every bound. -/
theorem frontDecide_isSome (e : EE Rk) (N : ℕ) :
    (frontDecide Rk e N).isSome = frontOK Rk e := by
  unfold frontDecide frontOK
  by_cases hc : certC Rk (ksOf Rk e) (lvOf Rk e) e.nodesOf.length = true
  · simp only [hc, if_true, Bool.true_and]
    rcases hq : comp Rk e.nodesOf (ksOf Rk e) e.nodesOf.length e with _ | q
    · rfl
    · rw [Option.bind_some, Option.isSome_some]
      exact elM_isSome _ q N
  · rw [Bool.not_eq_true] at hc
    simp [hc]

/-- **Every answer of the front end is correct** (at any bound): for every realization `T` of the
compiled tower generated by it. -/
theorem front_sound (e : EE Rk) (N : ℕ) (b : Bool) (h : frontDecide Rk e N = some b)
    (T : MTower Rk (ksOf Rk e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    (HasElementaryIntegral (evE Rk T e.nodesOf e) ↔ b = true) ∧
      (b = true → HasElementaryIntegralIn (evE Rk T e.nodesOf e)) := by
  unfold frontDecide at h
  by_cases hc : certC Rk (ksOf Rk e) (lvOf Rk e) e.nodesOf.length = true
  · simp only [hc, if_true] at h
    rcases hq : comp Rk e.nodesOf (ksOf Rk e) e.nodesOf.length e with _ | q
    · rw [hq] at h; cases h
    · rw [hq, Option.bind_some] at h
      have hTr : T.Tr e.nodesOf.length :=
        (T.mspecs (lvOf Rk e) e.nodesOf.length (by omega) hc).hyp.tr
      rw [← comp_spec Rk T e.nodesOf e.nodesOf.length hTr e q hq]
      exact elM_sound T _ hn hc hgen q N b h
  · rw [Bool.not_eq_true] at hc
    simp [hc] at h

/-- **The front end terminates on `frontOK`** and a realization of the tower exists: the class is
not empty of meaning. -/
theorem front_realized (e : EE Rk) :
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (_ : Algebra Rk Cc)
      (T : MTower Rk (ksOf Rk e) Cc L), T.n = e.nodesOf.length ∧
        ∀ z : L, z ∈ T.F e.nodesOf.length := by
  obtain ⟨Cc, L, i1, i2, i3, i4, i5, i6, i7, i8, i9, T, hn, hgen⟩ :=
    MTower.exists_line Rk (ksOf Rk e) e.nodesOf.length
  exact ⟨Cc, L, i1, i2, i3, i4, i5, i6, i7, i8, i9, T, hn, fun z ↦ hn ▸ hgen z⟩

end Front

/-! ### The natural data -/

section Natural

variable {Rk : Type} [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk] [HasNatTest Rk]

universe u

variable {ks : (m : ℕ) → KindC Rk m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L] [Algebra Rk Cc]

variable (Cc) in
/-- **The value of an expression**, from `x` and the values `ts i` of its nodes. -/
noncomputable def evN (x : L) (ts : ℕ → L) (nodes : List (EE Rk)) : EE Rk → L
  | EE.x => x
  | EE.cst c => algebraMap Cc L (algebraMap Rk Cc c)
  | EE.add a b => evN x ts nodes a + evN x ts nodes b
  | EE.mul a b => evN x ts nodes a * evN x ts nodes b
  | EE.neg a => -evN x ts nodes a
  | EE.inv a => (evN x ts nodes a)⁻¹
  | EE.exp a => match nodes.idxOf? (EE.exp a) with
    | some i => ts i
    | none => 0
  | EE.log a => match nodes.idxOf? (EE.log a) with
    | some i => ts i
    | none => 0

/-- Every `exp`/`log` at the top of `a` is a node of index `< k`. -/
def belowE (nodes : List (EE Rk)) (k : ℕ) : EE Rk → Bool
  | EE.x => true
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
def nodeArg (nodes : List (EE Rk)) (i : ℕ) : Option (Bool × EE Rk) :=
  match nodes[i]? with
  | some (EE.exp a) => some (true, a)
  | some (EE.log a) => some (false, a)
  | _ => none

/-- **The check on the nodes**: the argument of node `i` compiles at level `i` and refers only to
earlier nodes; `e` itself refers only to its nodes. -/
def nodesOK (e : EE Rk) : Bool :=
  belowE e.nodesOf e.nodesOf.length e &&
    (List.range e.nodesOf.length).all fun i ↦
      match nodeArg e.nodesOf i with
      | some (_, a) => (comp Rk e.nodesOf (ksOf Rk e) i a).isSome &&
          belowE e.nodesOf i a
      | none => false

lemma certC_le (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk] [HasNatTest Rk] (ks : (m : ℕ) → KindC Rk m) (lv : (m : ℕ) → LC Rk m) :
    ∀ (n k : ℕ), k ≤ n → certC Rk ks lv n = true → certC Rk ks lv k = true := by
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

variable (e : EE Rk) (x : L) (hx : x′ = 1) (ts : ℕ → L)

/-- In a tower whose curve and lower generators are the given ones, the value of an expression
referring only to nodes below `k` is its natural value. -/
lemma evE_eq_evN (T : MTower Rk (ksOf Rk e) Cc L) (k : ℕ)
    (hSx : T.x = x) (hts : ∀ i < k, T.ts i = ts i) :
    ∀ a : EE Rk, belowE e.nodesOf k a = true →
      evE Rk T e.nodesOf a = evN Cc x ts e.nodesOf a
  | EE.x, _ => hSx
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evE, evN, evE_eq_evN T k hSx hts a h.1, evE_eq_evN T k hSx hts b h.2]
  | EE.mul a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evE, evN, evE_eq_evN T k hSx hts a h.1, evE_eq_evN T k hSx hts b h.2]
  | EE.neg a, h => by
    simp only [belowE] at h
    simp only [evE, evN, evE_eq_evN T k hSx hts a h]
  | EE.inv a, h => by
    simp only [belowE] at h
    simp only [evE, evN, evE_eq_evN T k hSx hts a h]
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

/-- **The line in a differential field** `L` with `x′ = 1`, over its constants `Cc`. -/
theorem exists_lineBase (ks : (m : ℕ) → KindC Rk m) (x : L) (hx : x′ = 1)
    (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)) :
    ∃ T : MTower Rk ks Cc L, T.n = 0 ∧ T.x = x ∧ ∀ i, T.ts i = 0 :=
  ⟨{ x := x
     htrx := transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
     hC := hC
     hx := hx
     n := 0
     ts := fun _ ↦ 0
     hts := fun _ _ ↦ rfl
     ht := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
     hts0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
     hconst := hconst }, rfl, rfl, fun _ ↦ rfl⟩


/-! ### The realization from the natural data -/

section Nat

variable (e : EE Rk) (x : L) (ts : ℕ → L)

set_option maxHeartbeats 1600000 in
/-- **The tower of the natural data**, by induction on the height. -/
theorem natTower_aux (hx : x′ = 1) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L))
    (hc : certC Rk (ksOf Rk e) (lvOf Rk e)
      e.nodesOf.length = true)
    (hnodes : ∀ i < e.nodesOf.length, ∃ ba : Bool × EE Rk, nodeArg e.nodesOf i = some ba ∧
      (comp Rk e.nodesOf (ksOf Rk e) i ba.2).isSome = true ∧
      belowE e.nodesOf i ba.2 = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ / evN Cc x ts e.nodesOf a) :
    ∀ k, k ≤ e.nodesOf.length →
      ∃ T : MTower Rk (ksOf Rk e) Cc L, T.n = k ∧ T.x = x ∧
        ∀ i, T.ts i = if i < k then ts i else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨T, hn, hSx, hts⟩ := exists_lineBase (ksOf Rk e) x hx hC hconst
    exact ⟨T, hn, hSx, fun i ↦ by rw [hts i, if_neg (Nat.not_lt_zero i)]⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hn, hSx, hts⟩ := ih (by omega)
    have hklt : k < e.nodesOf.length := by omega
    -- the specifications below `k`
    have hck : certC Rk (ksOf Rk e) (lvOf Rk e) k = true := certC_le Rk (ksOf Rk e) _ _ k (by omega) hc
    have hTr : T.Tr k := (T.mspecs (lvOf Rk e) k (by omega)
      hck).hyp.tr
    obtain ⟨⟨isE, a⟩, hna, hcomp, hbel⟩ := hnodes k hklt
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hcomp
    have hval : T.ev k g = evN Cc x ts e.nodesOf a := by
      rw [comp_spec Rk T e.nodesOf k hTr a g hg]
      exact evE_eq_evN e x ts T k hSx (fun i hi ↦ by rw [hts i, if_pos hi]) a hbel
    have hks : (ksOf Rk e) k = kindAt Rk e.nodesOf (ksOf Rk e) k := ksB_fix Rk _ _ k hklt
    set ts'' : ℕ → L := fun i ↦ if i < k + 1 then ts i else 0 with hts''
    have hlt : ∀ i, i < k → ts'' i = T.ts i := fun i hi ↦ by
      rw [hts'', hts i, if_pos hi]; simp only [if_pos (show i < k + 1 by omega)]
    have hevc : ∀ i, i ≤ k → evL (sem0 Rk Cc T.x) ts'' i = T.ev i := fun i hi ↦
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
    have hder : (ts k)′ = kderC (T.ev k) (ts k) ((ksOf Rk e) k) := by
      rw [hks]
      unfold kindAt
      rcases hnode with ⟨-, hnd⟩ | ⟨-, hnd⟩
      · rw [hnd]
        simp only [hg, Option.getD_some, kderC]
        rw [hval]
        exact (hexp k a hnd).1
      · rw [hnd]
        simp only [hg, Option.getD_some, kderC]
        change _ = T.ev k ((MO Rk (ksOf Rk e) k).mul ((MO Rk (ksOf Rk e) k).deriv g) ((MO Rk (ksOf Rk e) k).inv g))
        rw [← T.sem_MP k hTr, (T.MP k hTr).sem_mul, (T.MP k hTr).sem_deriv, (T.MP k hTr).sem_inv,
          IntermediateField.coe_mul, IntermediateField.coe_inv, T.coe_deriv, T.sem_MP, hval,
          ← div_eq_mul_inv]
        exact hlog k a hnd
    let T'' : MTower Rk (ksOf Rk e) Cc L :=
      { x := T.x
        htrx := T.htrx
        hC := T.hC
        hx := T.hx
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
    exact ⟨T'', rfl, hSx, fun i ↦ rfl⟩

/-- **The realization of the natural data**: it has the height of the tower of `e`, generates
`L`, and the value of `e` in it is the natural one. -/
theorem natTower (hx : x′ = 1) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L))
    (h : frontOK Rk e = true) (hno : nodesOK e = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ / evN Cc x ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin Cc
      (insert x (ts '' Set.Iio e.nodesOf.length))) :
    ∃ T : MTower Rk (ksOf Rk e) Cc L, T.n = e.nodesOf.length ∧
      (∀ z : L, z ∈ T.F e.nodesOf.length) ∧
      evE Rk T e.nodesOf e = evN Cc x ts e.nodesOf e := by
  simp only [frontOK, Bool.and_eq_true] at h
  obtain ⟨hc, -⟩ := h
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  have hnodes : ∀ i < e.nodesOf.length, ∃ ba : Bool × EE Rk, nodeArg e.nodesOf i = some ba ∧
      (comp Rk e.nodesOf (ksOf Rk e) i ba.2).isSome = true ∧
      belowE e.nodesOf i ba.2 = true := by
    intro i hi
    have := hall i hi
    rcases hna : nodeArg e.nodesOf i with _ | ⟨b, a⟩
    · rw [hna] at this; cases this
    · rw [hna] at this
      simp only [Bool.and_eq_true] at this
      exact ⟨(b, a), rfl, this.1, this.2⟩
  obtain ⟨T, hn, hSx, hts⟩ :=
    natTower_aux e x ts hx hC hconst hc hnodes hexp hlog e.nodesOf.length le_rfl
  refine ⟨T, hn, ?_, ?_⟩
  · have hx0 : x ∈ T.F e.nodesOf.length := by
      rw [← hSx]
      exact T.F_mono (Nat.zero_le _) T.x_mem
    have hsub : insert x (ts '' Set.Iio e.nodesOf.length) ⊆ (T.F e.nodesOf.length : Set L) := by
      intro w hw
      rcases hw with rfl | ⟨i, hi, rfl⟩
      · exact hx0
      · have hi' : i < e.nodesOf.length := hi
        have := T.F_mono (show i + 1 ≤ e.nodesOf.length by omega) (T.ts_mem i)
        rwa [hts i, if_pos hi'] at this
    intro z
    exact (IntermediateField.adjoin_le_iff.mpr hsub) (hgen z)
  · exact evE_eq_evN e x ts T e.nodesOf.length hSx
      (fun i hi ↦ by rw [hts i, if_pos hi]) e hbe


/-- **The realization of the natural data, without the hypothesis of generation**: its base is
`x`, its generators are the given `ts i`, and the value of `e` in it is the natural one. -/
theorem natTower' (hx : x′ = 1) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L))
    (h : frontOK Rk e = true) (hno : nodesOK e = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ / evN Cc x ts e.nodesOf a) :
    ∃ T : MTower Rk (ksOf Rk e) Cc L, T.n = e.nodesOf.length ∧ T.x = x ∧
      (∀ i < e.nodesOf.length, T.ts i = ts i) ∧
      evE Rk T e.nodesOf e = evN Cc x ts e.nodesOf e := by
  simp only [frontOK, Bool.and_eq_true] at h
  obtain ⟨hc, -⟩ := h
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  have hnodes : ∀ i < e.nodesOf.length, ∃ ba : Bool × EE Rk, nodeArg e.nodesOf i = some ba ∧
      (comp Rk e.nodesOf (ksOf Rk e) i ba.2).isSome = true ∧
      belowE e.nodesOf i ba.2 = true := by
    intro i hi
    have := hall i hi
    rcases hna : nodeArg e.nodesOf i with _ | ⟨b, a⟩
    · rw [hna] at this; cases this
    · rw [hna] at this
      simp only [Bool.and_eq_true] at this
      exact ⟨(b, a), rfl, this.1, this.2⟩
  obtain ⟨T, hn, hSx, hts⟩ :=
    natTower_aux e x ts hx hC hconst hc hnodes hexp hlog e.nodesOf.length le_rfl
  exact ⟨T, hn, hSx, fun i hi ↦ by rw [hts i, if_pos hi],
    evE_eq_evN e x ts T e.nodesOf.length hSx (fun i hi ↦ by rw [hts i, if_pos hi]) e hbe⟩

/-- **The answer for the natural data**: if the front end answers `some b`, the value of `e`
has an elementary integral iff `b = true`. -/
theorem frontDecide_nat (hx : x′ = 1) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L))
    (hno : nodesOK e = true)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evN Cc x ts e.nodesOf a)′ / evN Cc x ts e.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin Cc
      (insert x (ts '' Set.Iio e.nodesOf.length)))
    (N : ℕ) (b : Bool) (hb : frontDecide Rk e N = some b) :
    (HasElementaryIntegral (evN Cc x ts e.nodesOf e) ↔ b = true) ∧
      (b = true → HasElementaryIntegralIn (evN Cc x ts e.nodesOf e)) := by
  have h : frontOK Rk e = true := by rw [← frontDecide_isSome Rk e N, hb]; rfl
  obtain ⟨T, hn, hgenT, hval⟩ := natTower e x ts hx hC hconst h hno hexp hlog hgen
  rw [← hval]
  exact front_sound Rk e N b hb T hn hgenT

end Nat


/-! ### `exp` and `log` as maps -/

variable (Cc) in
/-- **The value of an expression**, by recursion on the expression. -/
noncomputable def evF (X : Curves.MT.Front.ExpLog L) (x : L) : EE Rk → L
  | EE.x => x
  | EE.cst c => algebraMap Cc L (algebraMap Rk Cc c)
  | EE.add a b => evF X x a + evF X x b
  | EE.mul a b => evF X x a * evF X x b
  | EE.neg a => -evF X x a
  | EE.inv a => (evF X x a)⁻¹
  | EE.exp a => X.exp (evF X x a)
  | EE.log a => X.log (evF X x a)

variable (Cc) in
/-- The value of node `i`. -/
noncomputable def nodeVal (X : Curves.MT.Front.ExpLog L) (x : L) (nodes : List (EE Rk)) (i : ℕ) : L :=
  match nodes[i]? with
  | some a => evF Cc X x a
  | none => 0

section Sem

variable (X : Curves.MT.Front.ExpLog L) (x : L)

/-- The evaluation through the nodes is the evaluation of the expression. -/
lemma evN_eq_evF (nodes : List (EE Rk)) (k : ℕ) : ∀ a : EE Rk, belowE nodes k a = true →
    evN Cc x (nodeVal Cc X x nodes) nodes a = evF Cc X x a
  | EE.x, _ => rfl
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evF, evN, evN_eq_evF nodes k a h.1, evN_eq_evF nodes k b h.2]
  | EE.mul a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    simp only [evF, evN, evN_eq_evF nodes k a h.1, evN_eq_evF nodes k b h.2]
  | EE.neg a, h => by
    simp only [belowE] at h
    simp only [evF, evN, evN_eq_evF nodes k a h]
  | EE.inv a, h => by
    simp only [belowE] at h
    simp only [evF, evN, evN_eq_evF nodes k a h]
  | EE.exp a, h => by
    simp only [belowE] at h
    simp only [evN]
    cases hi : nodes.idxOf? (EE.exp a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      change nodeVal Cc X x nodes i = _
      unfold nodeVal
      rw [List.getElem?_eq_getElem hlt, hget]
  | EE.log a, h => by
    simp only [belowE] at h
    simp only [evN]
    cases hi : nodes.idxOf? (EE.log a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      change nodeVal Cc X x nodes i = _
      unfold nodeVal
      rw [List.getElem?_eq_getElem hlt, hget]

/-- From the node check: the argument of node `i` refers to earlier nodes. -/
lemma nodesOK_below (e : EE Rk) (hno : nodesOK e = true) (i : ℕ) (b : Bool) (a : EE Rk)
    (hna : nodeArg e.nodesOf i = some (b, a)) (hi : i < e.nodesOf.length) :
    belowE e.nodesOf i a = true := by
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  have := hno.2 i hi
  rw [hna] at this
  simp only [Bool.and_eq_true] at this
  exact this.2

lemma sem_hexp (e : EE Rk) (hno : nodesOK e = true) (i : ℕ) (a : EE Rk)
    (hnd : e.nodesOf[i]? = some (EE.exp a)) :
    (nodeVal Cc X x e.nodesOf i)′ =
        (evN Cc x (nodeVal Cc X x e.nodesOf) e.nodesOf a)′ * nodeVal Cc X x e.nodesOf i ∧
      nodeVal Cc X x e.nodesOf i ≠ 0 := by
  have hi : i < e.nodesOf.length := (List.getElem?_eq_some_iff.mp hnd).1
  have hna : nodeArg e.nodesOf i = some (true, a) := by unfold nodeArg; rw [hnd]
  have hb := nodesOK_below e hno i true a hna hi
  have hts : nodeVal Cc X x e.nodesOf i = X.exp (evF Cc X x a) := by
    unfold nodeVal; rw [hnd]; rfl
  rw [hts, evN_eq_evF X x e.nodesOf i a hb]
  exact ⟨X.exp_deriv _, X.exp_ne _⟩

lemma sem_hlog (e : EE Rk) (hno : nodesOK e = true) (i : ℕ) (a : EE Rk)
    (hnd : e.nodesOf[i]? = some (EE.log a)) :
    (nodeVal Cc X x e.nodesOf i)′ =
      (evN Cc x (nodeVal Cc X x e.nodesOf) e.nodesOf a)′ /
        evN Cc x (nodeVal Cc X x e.nodesOf) e.nodesOf a := by
  have hi : i < e.nodesOf.length := (List.getElem?_eq_some_iff.mp hnd).1
  have hna : nodeArg e.nodesOf i = some (false, a) := by unfold nodeArg; rw [hnd]
  have hb := nodesOK_below e hno i false a hna hi
  have hts : nodeVal Cc X x e.nodesOf i = X.log (evF Cc X x a) := by
    unfold nodeVal; rw [hnd]; rfl
  rw [hts, evN_eq_evF X x e.nodesOf i a hb]
  exact X.log_deriv _

lemma nodesOK_top (e : EE Rk) (hno : nodesOK e = true) :
    belowE e.nodesOf e.nodesOf.length e = true := by
  simp only [nodesOK, Bool.and_eq_true] at hno
  exact hno.1
/-- **The answer is about the value of the expression**: `L` a differential field over its
constants `Cc ⊇ Rk`, `x′ = 1`, `exp` and `log` maps of `L`, `L` generated over `Cc` by `x` and the
values of the nodes of `e`. If the front end answers `some b` (at any bound; it answers exactly
when `frontOK Rk e`), then `evF Cc X x e` has an elementary integral iff `b = true`. -/
theorem frontDecide_sem (hx : x′ = 1) (hC : ∀ c : Cc, c′ = 0)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L)) (e : EE Rk)
    (hno : nodesOK e = true)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin Cc
      (insert x (nodeVal Cc X x e.nodesOf '' Set.Iio e.nodesOf.length)))
    (N : ℕ) (b : Bool) (hb : frontDecide Rk e N = some b) :
    (HasElementaryIntegral (evF Cc X x e) ↔ b = true) ∧
      (b = true → HasElementaryIntegralIn (evF Cc X x e)) := by
  have := frontDecide_nat e x (nodeVal Cc X x e.nodesOf) hx hC hconst hno
    (sem_hexp X x e hno) (sem_hlog X x e hno) hgen N b hb
  rwa [evN_eq_evF X x e.nodesOf _ e (nodesOK_top e hno)] at this

end Sem

end Natural

end MTK.Front
