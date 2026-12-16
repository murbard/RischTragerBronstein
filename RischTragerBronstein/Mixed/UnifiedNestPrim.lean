import RischTragerBronstein.Mixed.NestRDecide
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedRtX
import RischTragerBronstein.Mixed.RootPad

/-!
# Arctangents and logarithms of any nesting: towers of primitives over `ℚ(x)` (a135)

`log(x) atan(eˣ)`, `x^{1/4} atan(log x)`, `atan(log x) log x`: after the readings `v = eˣ`
(`x = log v` a node), `u = log x`, `w = x^{1/k}`, the field of the integrand is a tower of
**primitives** over `ℚ(x)`: each node `log a` (`t′ = a′/a`) or `atan a` (`t′ = a′/(1 + a²)`), with
`a` in the levels below. Over `ℚ` an arctangent is not a logarithm, but it is a primitive, and
towers of primitives with arbitrary (nested) derivatives are decided by `Tower.NestP.nestN_decides`
(Risch's primitive case; no `i` needed), here in its copy with reduced codes
(`Tower.NestR.nestN_decides`, `Mixed/NestRDefs.lean`: the codes of `Tower.NestP` are never reduced
and grow without bound: 19 s instead of 0.06 s on `log log x · atan x / x`).

* `npComp ηs nodes m e`: the code of `e` at level `m` (`Code (m + 1)`: `ℚ(x, t₀, …, t_{m-1})`);
* `npEta ηs nodes m`: the code of `tₘ′`, from the argument of node `m`; `npEtaL`, `npLook`: the
  derivatives computed once, level by level, and stored as data (`npLook_fix`: a fixed point);
* `npDecideN nodes e`: at most `npMax = 4` nodes, all logarithms or arctangents, their arguments
  compiled in the order `nodes`, the tower certificate `nestCert` (no `tₘ′` is a derivative in
  the level below), then `elemN`; **`npDecideN_spec`**, `npDecideN_ok : UOK (npDecideN nodes)`:
  correct in every differential field generated over its constants by `x` and values realizing
  the nodes. The tower `NestTower` is built level by level (`npTower_ht`): at level `m` the tower
  truncated above `m` (`npTr`) has models (from the certificate, by the congruence of `nestCert`
  in the derivatives above), in which the compiled argument has the value of the argument, so
  the derivative of node `m` is the value of its code;
* `npCore e = npDecideN e.nodes.eraseDups e`; **`npChain`** (`npChain_ok`): `npCore` as it is,
  after the readings of `twrRead` (`v = exp x`, `u = log x`, `x = s w + r`), after
  `w = root(x, k)` (`uDecideRtG`), and after both; `npGate` (syntactic): an arctangent, and only
  logarithms, arctangents, exponentials and roots of `x` among the nodes.

Measured (the tool, compiled): `log(x) atan(eˣ)` 0.27 s, `eˣ atan(log x)` 0.34 s,
`x^{1/4} atan(log x)` 0.40 s, towers of height 4 0.5–0.8 s, refusals ≤ 10 ms.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Tower Tower.PrimN Tower.NestR

/-! ### Compilation -/

/-- The argument of a node: `(false, a)` for `log a`, `(true, a)` for `atan a`. -/
def npArg : UE → Option (Bool × UE)
  | .log a => some (false, a)
  | .atan a => some (true, a)
  | _ => none

/-- The zero code of level `m` (its value is `0` in every evaluation). -/
def npZero : (m : ℕ) → Code (m + 1)
  | 0 => (([] : CPoly ℚ), ([1] : CPoly ℚ))
  | m + 1 => ([], [oneC (m + 1)])

/-- A code of level `m` as a code of level `m + 1`. -/
def npLift (m : ℕ) (om : Code (m + 1)) (c : Code (m + 1)) : Code (m + 2) := ([c], [om])

/-- The generator `tₘ` as a code of level `m + 1`. -/
def npT (m : ℕ) (zm om : Code (m + 1)) : Code (m + 2) := ([zm, om], [om])

/-- Compilation at level `0` (`ℚ(x)`), with the operations `O` of `ℚ(x)`. -/
def npComp0 (O : COps (Code 1)) : UE → Option (Code 1)
  | .x => some (([0, 1] : CPoly ℚ), ([1] : CPoly ℚ))
  | .cst c => some (([c] : CPoly ℚ), ([1] : CPoly ℚ))
  | .add a b => do let u ← npComp0 O a; let v ← npComp0 O b; pure (O.add u v)
  | .mul a b => do let u ← npComp0 O a; let v ← npComp0 O b; pure (O.mul u v)
  | .neg a => (npComp0 O a).map O.neg
  | .inv a => (npComp0 O a).map O.inv
  | _ => none

/-- A node at level `m + 1`: the generator `tₘ` if it is node `m`, lifted from below if it is a
node of a smaller index. -/
def npNode (nodes : List UE) (m : ℕ) (zm om : Code (m + 1)) (low : UE → Option (Code (m + 1)))
    (s : UE) : Option (Code (m + 2)) :=
  match nodes.idxOf? s with
  | some i => if i = m then some (npT m zm om) else if i < m then (low s).map (npLift m om)
    else none
  | none => none

/-- Compilation at level `m + 1`, from the compiler `low` of level `m`. -/
def npCompS (nodes : List UE) (m : ℕ) (O : COps (Code (m + 2))) (zm om : Code (m + 1))
    (low : UE → Option (Code (m + 1))) : UE → Option (Code (m + 2))
  | .x => (low .x).map (npLift m om)
  | .cst c => (low (.cst c)).map (npLift m om)
  | .add a b => do
    let u ← npCompS nodes m O zm om low a; let v ← npCompS nodes m O zm om low b; pure (O.add u v)
  | .mul a b => do
    let u ← npCompS nodes m O zm om low a; let v ← npCompS nodes m O zm om low b; pure (O.mul u v)
  | .neg a => (npCompS nodes m O zm om low a).map O.neg
  | .inv a => (npCompS nodes m O zm om low a).map O.inv
  | .root _ _ => none
  | .exp _ => none
  | .log a => npNode nodes m zm om low (.log a)
  | .atan a => npNode nodes m zm om low (.atan a)

/-- **The compiler**: the code of `e` at level `m`. -/
def npComp (ηs : (m : ℕ) → Code (m + 1)) (nodes : List UE) : (m : ℕ) → UE → Option (Code (m + 1))
  | 0 => npComp0 (opsQ ηs 0)
  | m + 1 => npCompS nodes m (opsQ ηs (m + 1)) (opsQ ηs m).zero (opsQ ηs m).one
      (npComp ηs nodes m)

/-- The code of `tₘ′` from the argument `g` of node `m`: `g′/g` or `g′/(1 + g²)`. -/
def npEtaOf {α : Type} (O : COps α) (isA : Bool) (g : α) : α :=
  if isA then O.mul (O.deriv g) (O.inv (O.add O.one (O.mul g g)))
  else O.mul (O.deriv g) (O.inv g)

/-- The derivative of the level-`m` generator (node `m`), given the derivatives below. -/
def npEta (ηs : (m : ℕ) → Code (m + 1)) (nodes : List UE) (m : ℕ) : Code (m + 1) :=
  match nodes[m]?.bind npArg with
  | some (isA, a) => match npComp ηs nodes m a with
    | some g => npEtaOf (opsQ ηs m) isA g
    | none => npZero m
  | none => npZero m

/-- Read a list of derivatives: entry `k` if it is of level `k`, else zero. -/
def npLook (L : List (Σ k : ℕ, Code (k + 1))) (k : ℕ) : Code (k + 1) :=
  match L[k]? with
  | some s => if h : s.1 = k then h ▸ s.2 else npZero k
  | none => npZero k

/-- The derivatives of the first `m` levels, computed once each. -/
def npEtaL (nodes : List UE) : ℕ → List (Σ k : ℕ, Code (k + 1))
  | 0 => []
  | m + 1 => let L := npEtaL nodes m; L ++ [⟨m, npEta (npLook L) nodes m⟩]

/-- The arguments of the nodes compile at their levels. -/
def npArgsOK (ηs : (m : ℕ) → Code (m + 1)) (nodes : List UE) : Bool :=
  (List.range nodes.length).all fun m ↦ match nodes[m]?.bind npArg with
    | some (_, a) => (npComp ηs nodes m a).isSome
    | none => false

/-- The largest height tried (the cost of the reduced operations grows quickly with the height:
refusals stay fast). -/
def npMax : ℕ := 4

/-- **The decision for a tower of logarithms and arctangents** over `ℚ(x)`, the nodes of `e` in
the order `nodes` (any order in which each argument compiles below its node). -/
def npDecideN (nodes : List UE) (e : UE) : Option Bool :=
  if nodes.length ≤ npMax && nodes.all (fun s ↦ (npArg s).isSome) then
    let n := nodes.length
    let ηs := npLook (npEtaL nodes n)
    if nodesIn e nodes && npArgsOK ηs nodes && nestCert ηs n then
      (npComp ηs nodes n e).map (elemN ηs n)
    else none
  else none

/-! ### Congruence: the data of a level depend only on the derivatives below it -/

lemma npOpsQ_congr {f g : (m : ℕ) → Code (m + 1)} :
    ∀ m, (∀ k < m, f k = g k) → opsQ f m = opsQ g m
  | 0, _ => rfl
  | m + 1, h => by
    show ((opsQ f m).monomial [f m]).normalizeBy (redF (opsQ f m)) =
      ((opsQ g m).monomial [g m]).normalizeBy (redF (opsQ g m))
    rw [npOpsQ_congr m (fun k hk ↦ h k (by omega)), h m (by omega)]

lemma npColsOf_congr {f g : (m : ℕ) → Code (m + 1)} :
    ∀ m, (∀ k < m, f k = g k) → colsOf f m = colsOf g m
  | 0, _ => rfl
  | m + 1, h => by
    have ih := npColsOf_congr m (fun k hk ↦ h k (by omega))
    have ho := npOpsQ_congr m (fun k hk ↦ h k (by omega))
    funext vs
    simp only [colsOf, ho, ih]

lemma npParamLim_congr {f g : (m : ℕ) → Code (m + 1)} :
    ∀ m, (∀ k < m, f k = g k) → paramLim f m = paramLim g m
  | 0, _ => rfl
  | m + 1, h => by
    have ih := npParamLim_congr m (fun k hk ↦ h k (by omega))
    have ho := npOpsQ_congr m (fun k hk ↦ h k (by omega))
    have ho' := npOpsQ_congr (m + 1) h
    have hc := npColsOf_congr (m + 1) h
    have hm := h m (by omega)
    funext W
    simp only [paramLim, consys, ho, ho', hc, hm, ih]

lemma npNestCert_congr {f g : (m : ℕ) → Code (m + 1)} (n : ℕ) (h : ∀ k < n, f k = g k) :
    nestCert f n = nestCert g n := by
  unfold nestCert
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro H m hm
    rw [← npParamLim_congr m (fun k hk ↦ h k (by omega)), ← h m hm]
    exact H m hm
  · intro H m hm
    rw [npParamLim_congr m (fun k hk ↦ h k (by omega)), h m hm]
    exact H m hm

lemma npNestCert_le {f : (m : ℕ) → Code (m + 1)} {n m : ℕ} (h : nestCert f n = true)
    (hm : m ≤ n) : nestCert f m = true := by
  simp only [nestCert, List.all_eq_true, List.mem_range] at h ⊢
  exact fun k hk ↦ h k (by omega)

lemma npComp_congr (nodes : List UE) {f g : (m : ℕ) → Code (m + 1)} :
    ∀ m, (∀ k < m, f k = g k) → npComp f nodes m = npComp g nodes m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [npComp]
    rw [npOpsQ_congr (m + 1) h, npOpsQ_congr m (fun k hk ↦ h k (by omega)),
      npComp_congr nodes m (fun k hk ↦ h k (by omega))]

lemma npEta_congr (nodes : List UE) {f g : (m : ℕ) → Code (m + 1)} (m : ℕ)
    (h : ∀ k < m, f k = g k) : npEta f nodes m = npEta g nodes m := by
  unfold npEta
  rw [npComp_congr nodes m h, npOpsQ_congr m h]

/-! ### The derivatives are a fixed point -/

lemma npEtaL_length (nodes : List UE) : ∀ m, (npEtaL nodes m).length = m
  | 0 => rfl
  | m + 1 => by simp [npEtaL, npEtaL_length nodes m]

lemma npEtaL_get (nodes : List UE) : ∀ m k, k < m →
    (npEtaL nodes m)[k]? = some ⟨k, npEta (npLook (npEtaL nodes k)) nodes k⟩
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, k, hk => by
    simp only [npEtaL]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [List.getElem?_append_left (by rw [npEtaL_length]; exact hk)]
      exact npEtaL_get nodes m k hk
    · rw [List.getElem?_append_right (by rw [npEtaL_length]), npEtaL_length, Nat.sub_self]
      rfl

lemma npLook_of_get {L : List (Σ k : ℕ, Code (k + 1))} {k : ℕ} {c : Code (k + 1)}
    (h : L[k]? = some ⟨k, c⟩) : npLook L k = c := by
  simp [npLook, h]

lemma npLook_lt (nodes : List UE) {m k : ℕ} (hk : k < m) :
    npLook (npEtaL nodes m) k = npEta (npLook (npEtaL nodes k)) nodes k :=
  npLook_of_get (npEtaL_get nodes m k hk)

lemma npLook_ge (nodes : List UE) {m k : ℕ} (hk : m ≤ k) :
    npLook (npEtaL nodes m) k = npZero k := by
  unfold npLook
  rw [List.getElem?_eq_none (by rw [npEtaL_length]; exact hk)]

/-- **Fixed point**: below the height, the derivative of level `k` is computed from the
derivatives. -/
lemma npLook_fix (nodes : List UE) {n k : ℕ} (hk : k < n) :
    npLook (npEtaL nodes n) k = npEta (npLook (npEtaL nodes n)) nodes k := by
  rw [npLook_lt nodes hk]
  refine npEta_congr nodes k fun j hj ↦ ?_
  rw [npLook_lt nodes hj, npLook_lt nodes (by omega : j < n)]

/-! ### Semantics -/

section Sem

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc]

lemma npEvN_congr (x : E) : ∀ (m : ℕ) (ts ts' : ℕ → E), (∀ i < m, ts i = ts' i) →
    ∀ q, evN Kc x ts m q = evN Kc x ts' m q
  | 0, _, _, _, _ => rfl
  | m + 1, ts, ts', h, q => by
    have ih := npEvN_congr x m ts ts' (fun i hi ↦ h i (by omega))
    simp only [evN, ih, h m (by omega)]

lemma npEvN_zero (x : E) (ts : ℕ → E) : ∀ m, evN Kc x ts m (npZero m) = 0
  | 0 => by simp [npZero, evN, Tower.PrimN.evx, CPoly.toPoly]
  | m + 1 => by simp [npZero, evN]

variable {ηs : (m : ℕ) → Code (m + 1)} (T : NestTower Kc E ηs)

lemma npComp0_spec (ρ : UE → E) (h : T.Tr 0) :
    ∀ (e : UE) (c : Code 1), npComp0 (opsQ ηs 0) e = some c → evN Kc T.x T.ts 0 c = val T.x ρ e
  | .x, c, hc => by
    cases hc
    simp [evN, Tower.PrimN.evx, CPoly.toPoly, UE.val]
  | .cst q, c, hc => by
    cases hc
    simp [evN, Tower.PrimN.evx, CPoly.toPoly, UE.val]
  | .add a b, c, hc => by
    simp only [npComp0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_add, IntermediateField.coe_add, T.sem_MP, T.sem_MP,
      npComp0_spec ρ h a u hu, npComp0_spec ρ h b v hv]
    rfl
  | .mul a b, c, hc => by
    simp only [npComp0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_mul, IntermediateField.coe_mul, T.sem_MP, T.sem_MP,
      npComp0_spec ρ h a u hu, npComp0_spec ρ h b v hv]
    rfl
  | .neg a, c, hc => by
    simp only [npComp0, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_neg, IntermediateField.coe_neg, T.sem_MP,
      npComp0_spec ρ h a u hu]
    rfl
  | .inv a, c, hc => by
    simp only [npComp0, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_inv, IntermediateField.coe_inv, T.sem_MP,
      npComp0_spec ρ h a u hu]
    rfl
  | .root _ _, c, hc => by cases hc
  | .exp _, c, hc => by cases hc
  | .log _, c, hc => by cases hc
  | .atan _, c, hc => by cases hc

lemma npEvP_single (m : ℕ) (c : Code (m + 1)) : evP Kc T.x T.ts m [c] = evN Kc T.x T.ts m c := by
  simp [evP]

lemma npEvP_pair (m : ℕ) (c d : Code (m + 1)) :
    evP Kc T.x T.ts m [c, d] = evN Kc T.x T.ts m c + T.ts m * evN Kc T.x T.ts m d := by
  simp [evP]

lemma npNode_spec (ρ : UE → E) (nodes : List UE) (m : ℕ) (h : T.Tr (m + 1))
    (hts : ∀ i < m + 1, ∀ s, nodes[i]? = some s → T.ts i = ρ s)
    (low : ∀ e c, npComp ηs nodes m e = some c → evN Kc T.x T.ts m c = val T.x ρ e)
    (s : UE) (hs : val T.x ρ s = ρ s) (c : Code (m + 2))
    (hc : npNode nodes m (opsQ ηs m).zero (opsQ ηs m).one (npComp ηs nodes m) s = some c) :
    evN Kc T.x T.ts (m + 1) c = val T.x ρ s := by
  have h' : T.Tr m := fun i hi ↦ h i (by omega)
  have hone : evN Kc T.x T.ts m (opsQ ηs m).one = 1 := by
    rw [← T.sem_MP m h', (T.MP m h').sem_one]; rfl
  have hzero : evN Kc T.x T.ts m (opsQ ηs m).zero = 0 := by
    rw [← T.sem_MP m h', (T.MP m h').sem_zero]; rfl
  unfold npNode at hc
  rcases hi : nodes.idxOf? s with _ | i
  · rw [hi] at hc; cases hc
  · rw [hi] at hc
    simp only at hc
    obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
    by_cases him : i = m
    · rw [if_pos him] at hc
      cases hc
      subst him
      rw [evN_succ, npT, npEvP_pair, npEvP_single, hone, hzero, div_one, zero_add, mul_one, hs]
      exact hts i (by omega) s (by rw [List.getElem?_eq_getElem hlt, hget])
    · rw [if_neg him] at hc
      by_cases hil : i < m
      · rw [if_pos hil, Option.map_eq_some_iff] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        rw [evN_succ, npLift, npEvP_single, npEvP_single, hone, div_one, low _ _ hd]
      · rw [if_neg hil] at hc; cases hc

lemma npCompS_spec (ρ : UE → E) (nodes : List UE) (m : ℕ) (h : T.Tr (m + 1))
    (hts : ∀ i < m + 1, ∀ s, nodes[i]? = some s → T.ts i = ρ s)
    (low : ∀ e c, npComp ηs nodes m e = some c → evN Kc T.x T.ts m c = val T.x ρ e) :
    ∀ (e : UE) (c : Code (m + 2)), npComp ηs nodes (m + 1) e = some c →
      evN Kc T.x T.ts (m + 1) c = val T.x ρ e := by
  have h' : T.Tr m := fun i hi ↦ h i (by omega)
  have hone : evN Kc T.x T.ts m (opsQ ηs m).one = 1 := by
    rw [← T.sem_MP m h', (T.MP m h').sem_one]; rfl
  have hlift : ∀ c, evN Kc T.x T.ts (m + 1) (npLift m (opsQ ηs m).one c) =
      evN Kc T.x T.ts m c := fun c ↦ by
    rw [evN_succ, npLift, npEvP_single, npEvP_single, hone, div_one]
  have hop : ∀ (c : Code (m + 2)), evN Kc T.x T.ts (m + 1) c = ((T.MP (m + 1) h).sem c : E) :=
    fun c ↦ (T.sem_MP (m + 1) h c).symm
  intro e
  induction e with
  | x => intro c hc
         simp only [npComp, npCompS, Option.map_eq_some_iff] at hc
         obtain ⟨d, hd, rfl⟩ := hc
         rw [hlift, low _ _ hd]
  | cst q => intro c hc
             simp only [npComp, npCompS, Option.map_eq_some_iff] at hc
             obtain ⟨d, hd, rfl⟩ := hc
             rw [hlift, low _ _ hd]
  | add a b iha ihb =>
    intro c hc
    simp only [npComp, npCompS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_add, IntermediateField.coe_add, ← hop, ← hop,
      iha u (by simpa only [npComp] using hu), ihb v (by simpa only [npComp] using hv)]
    rfl
  | mul a b iha ihb =>
    intro c hc
    simp only [npComp, npCompS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨u, hu, v, hv, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_mul, IntermediateField.coe_mul, ← hop, ← hop,
      iha u (by simpa only [npComp] using hu), ihb v (by simpa only [npComp] using hv)]
    rfl
  | neg a iha =>
    intro c hc
    simp only [npComp, npCompS, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_neg, IntermediateField.coe_neg, ← hop,
      iha u (by simpa only [npComp] using hu)]
    rfl
  | inv a iha =>
    intro c hc
    simp only [npComp, npCompS, Option.map_eq_some_iff] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [hop, (T.MP (m + 1) h).sem_inv, IntermediateField.coe_inv, ← hop,
      iha u (by simpa only [npComp] using hu)]
    rfl
  | root _ _ _ => intro c hc; simp only [npComp, npCompS] at hc; cases hc
  | exp _ _ => intro c hc; simp only [npComp, npCompS] at hc; cases hc
  | log a _ =>
    intro c hc
    simp only [npComp, npCompS] at hc
    exact npNode_spec T ρ nodes m h hts low _ rfl c hc
  | atan a _ =>
    intro c hc
    simp only [npComp, npCompS] at hc
    exact npNode_spec T ρ nodes m h hts low _ rfl c hc

/-- **The compiled code has the value of the expression**, the generators below `m` being the
values of the nodes. -/
theorem npComp_spec (ρ : UE → E) (nodes : List UE) :
    ∀ (m : ℕ), T.Tr m → (∀ i < m, ∀ s, nodes[i]? = some s → T.ts i = ρ s) →
      ∀ (e : UE) (c : Code (m + 1)), npComp ηs nodes m e = some c →
        evN Kc T.x T.ts m c = val T.x ρ e
  | 0, h, _, e, c, hc => npComp0_spec T ρ h e c hc
  | m + 1, h, hts, e, c, hc =>
    npCompS_spec T ρ nodes m h hts
      (npComp_spec ρ nodes m (fun i hi ↦ h i (by omega)) (fun i hi ↦ hts i (by omega))) e c hc

end Sem

/-! ### The towers truncated above a level -/

/-- The derivatives below `m`, zero above. -/
def npTr (f : (m : ℕ) → Code (m + 1)) (m : ℕ) (k : ℕ) : Code (k + 1) :=
  if k < m then f k else npZero k

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The tower truncated above `m`, from the derivatives of the generators below `m`. -/
def npTower (ηs : (m : ℕ) → Code (m + 1)) (m : ℕ) (x : E) (ts : ℕ → E)
    (hC : ∀ c : Kc, c′ = 0) (hx : x′ = 1)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (ht : ∀ i < m, (ts i)′ = evN Kc x ts i (ηs i)) : NestTower Kc E (npTr ηs m) where
  x := x
  ts := fun i ↦ if i < m then ts i else 0
  hC := hC
  hx := hx
  ht := fun i ↦ by
    by_cases hi : i < m
    · simp only [if_pos hi, npTr]
      rw [ht i hi]
      exact npEvN_congr x i ts _ (fun j hj ↦ by rw [if_pos (by omega)]) _
    · simp only [if_neg hi, npTr, map_zero]
      rw [npEvN_zero]
  hCall := hconst

/-! ### Correctness -/

/-- The generators of the decided tower are the values of the nodes, and the derivative of each is
the value of its code. -/
theorem npTower_ht (nodes : List UE) (e : UE) (hin : nodesIn e nodes = true)
    (hargs : npArgsOK (npLook (npEtaL nodes nodes.length)) nodes = true)
    (hcert : nestCert (npLook (npEtaL nodes nodes.length)) nodes.length = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ∀ m ≤ nodes.length, ∀ i < m, (((nodes[i]?).map ρ).getD 0)′ =
      evN Kc x (fun j ↦ ((nodes[j]?).map ρ).getD 0) i (npLook (npEtaL nodes nodes.length) i)
  | 0, _ => fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | m + 1, hm => by
    set ηs := npLook (npEtaL nodes nodes.length) with hηs
    set ts : ℕ → E := fun j ↦ ((nodes[j]?).map ρ).getD 0 with hts
    have IH := npTower_ht nodes e hin hargs hcert hC hconst x ρ hx hR m (by omega)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact IH i hi
    -- level `i = m`: the tower truncated above `m`
    let T := npTower (Kc := Kc) ηs i x ts hC hx hconst IH
    have hcT : nestCert (npTr ηs i) i = true := by
      rw [npNestCert_congr (g := ηs) i (fun k hk ↦ by simp [npTr, hk])]
      exact npNestCert_le hcert (by omega)
    have htr : T.Tr i := T.tr_of_ND (T.nd_of_nestCert i hcT)
    have hTts : ∀ j < i, ∀ s, nodes[j]? = some s → T.ts j = ρ s := fun j hj s hs ↦ by
      change (if j < i then ts j else 0) = ρ s
      rw [if_pos hj, hts]
      simp [hs]
    -- the node and its argument
    have hlt : i < nodes.length := by omega
    have hA := List.all_eq_true.mp hargs i (List.mem_range.mpr hlt)
    obtain ⟨s, hs⟩ : ∃ s, nodes[i]? = some s := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hsn : s ∈ e.nodes := (nodesIn_iff hin).2 s (List.mem_of_getElem? hs)
    rw [hs, Option.bind_some] at hA
    rcases hk : npArg s with _ | ⟨isA, a⟩
    · rw [hk] at hA; cases hA
    rw [hk] at hA
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hA
    have hgT : npComp (npTr ηs i) nodes i a = some g := by
      rw [npComp_congr nodes (g := ηs) i (fun k hk ↦ by simp [npTr, hk])]; exact hg
    have hgv : evN Kc x ts i g = val x ρ a := by
      rw [npEvN_congr x i ts T.ts (fun j hj ↦ by
        change ts j = if j < i then ts j else 0
        rw [if_pos hj])]
      exact npComp_spec T ρ nodes i htr hTts a g hgT
    have hO : opsQ ηs i = opsQ (npTr ηs i) i := npOpsQ_congr i (fun k hk ↦ by simp [npTr, hk])
    have hη : ηs i = npEtaOf (opsQ (npTr ηs i) i) isA g := by
      rw [hηs, npLook_fix nodes hlt, ← hηs, npEta, hs, Option.bind_some, hk]
      simp only
      rw [hg, hO]
    have hsem : ∀ q, evN Kc x ts i q = ((T.MP i htr).sem q : E) := fun q ↦ by
      rw [T.sem_MP]
      exact npEvN_congr x i ts T.ts (fun j hj ↦ by
        change ts j = if j < i then ts j else 0
        rw [if_pos hj]) q
    have hgs : ((T.MP i htr).sem g : E) = val x ρ a := by rw [← hsem]; exact hgv
    have htsi : ts i = ρ s := by rw [hts]; simp [hs]
    show (ts i)′ = evN Kc x ts i (ηs i)
    rw [htsi, hη, hsem]
    cases s with
    | log b =>
      simp only [npArg, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp only [npEtaOf, Bool.false_eq_true, if_false, (T.MP i htr).sem_mul,
        (T.MP i htr).sem_deriv, (T.MP i htr).sem_inv, IntermediateField.coe_mul,
        IntermediateField.coe_inv, NestTower.coe_deriv, hgs]
      rw [(hR.2.2.1 b hsn).1, div_eq_mul_inv]
    | atan b =>
      simp only [npArg, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp only [npEtaOf, if_true, (T.MP i htr).sem_mul, (T.MP i htr).sem_deriv,
        (T.MP i htr).sem_inv, (T.MP i htr).sem_add, (T.MP i htr).sem_one,
        IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_add,
        IntermediateField.coe_one, NestTower.coe_deriv, hgs]
      rw [(hR.2.2.2.1 b hsn).1, div_eq_mul_inv, sq]
    | _ => simp [npArg] at hk

/-- **`npDecideN` is correct**: in every differential field generated over its constants by `x`
and values realizing the nodes of `e`, the answer is the decision. -/
theorem npDecideN_spec (nodes : List UE) (e : UE) (ans : Bool) (h : npDecideN nodes e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold npDecideN at h
  simp only at h
  split_ifs at h with h0 hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hin, hargs⟩, hcert⟩ := hchk
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  set ηs := npLook (npEtaL nodes nodes.length) with hηs
  set ts : ℕ → E := fun j ↦ ((nodes[j]?).map ρ).getD 0 with hts
  have ht := npTower_ht nodes e hin hargs hcert hC hconst x ρ hx hR nodes.length le_rfl
  let T := npTower (Kc := Kc) ηs nodes.length x ts hC hx hconst ht
  have htr0 : npTr ηs nodes.length = ηs := funext fun k ↦ by
    by_cases hk : k < nodes.length
    · simp [npTr, hk]
    · simp only [npTr, if_neg hk, hηs]
      rw [npLook_ge nodes (by omega)]
  have hcT : nestCert (npTr ηs nodes.length) nodes.length = true := by rw [htr0]; exact hcert
  have hTts : ∀ j < nodes.length, ∀ s, nodes[j]? = some s → T.ts j = ρ s := fun j hj s hs ↦ by
    change (if j < nodes.length then ts j else 0) = ρ s
    rw [if_pos hj, hts]
    simp [hs]
  have hAT : npComp (npTr ηs nodes.length) nodes nodes.length e = some A := by rw [htr0]; exact hA
  have hgen : T.F nodes.length = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz := hG z
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact T.x_mem nodes.length
    · obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem ((nodesIn_iff hin).1 s hs)
      rw [← hTts j hj s (by rw [List.getElem?_eq_getElem hj, hjs])]
      exact T.F_mono (by omega : j + 1 ≤ nodes.length) (T.ts_mem j)
  have key := T.nestN_decides nodes.length hgen hcT A
  rw [T.sem_MP, npComp_spec T ρ nodes nodes.length
    (T.tr_of_ND (T.nd_of_nestCert nodes.length hcT)) hTts e A hAT] at key
  have he : elemN (npTr ηs nodes.length) nodes.length A = elemN ηs nodes.length A := by rw [htr0]
  rw [← he]
  exact key.symm

/-- **`npDecideN nodes` is correct**, in the shape of `uDecideS_spec`. -/
theorem npDecideN_ok (nodes : List UE) : UOK (npDecideN nodes) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  exact npDecideN_spec nodes e ans h hC hconst x ρ hx hR hG

/-! ### The route: the nodes in the order of the expression, after the readings -/

/-- `npDecideN` with the nodes of `e` in the order in which they occur (arguments first). -/
def npCore (e : UE) : Option Bool := npDecideN e.nodes.eraseDups e

theorem npCore_ok : UOK npCore := by
  intro e ans h
  exact npDecideN_ok e.nodes.eraseDups e ans h

/-- **The readings**: `e` as it is, then `v = exp x`, `u = log x` and the affine changes of
`twrRead`, then `w = root(x, k)` for each root `root(x, k)` of `e` (alone, then followed by the
readings of `twrRead`). -/
def npChain (e : UE) : Option Bool :=
  (((npCore e).orElse fun _ ↦ twrRead npCore e).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG npCore k e) (rpRootKs e)).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG (twrRead npCore) k e) (rpRootKs e)

/-- **`npChain` is correct**, in the shape of `uDecideS_spec`. -/
theorem npChain_ok : UOK npChain := by
  have h1 : UOK (fun e ↦ twFirst (fun k ↦ uDecideRtG npCore k e) (rpRootKs e)) :=
    twFirst_ok (fun k ↦ uDecideRtG npCore k) (fun k ↦ uDecideRtG_ok _ npCore_ok k) rpRootKs
  have h2 : UOK (fun e ↦ twFirst (fun k ↦ uDecideRtG (twrRead npCore) k e) (rpRootKs e)) :=
    twFirst_ok (fun k ↦ uDecideRtG (twrRead npCore) k)
      (fun k ↦ uDecideRtG_ok _ (twrRead_ok _ npCore_ok) k) rpRootKs
  exact ((npCore_ok.orElse (twrRead_ok _ npCore_ok)).orElse h1).orElse h2

/-- **The gate** (cheap, syntactic): an arctangent among the nodes, and only logarithms,
arctangents, exponentials and roots of `x` (the nodes the readings can turn into a tower of
logarithms and arctangents). -/
def npGate (e : UE) : Bool :=
  let ns := e.nodes
  ns.any (fun n ↦ match n with | .atan _ => true | _ => false) &&
    ns.all fun n ↦ match n with
      | .log _ => true
      | .atan _ => true
      | .exp _ => true
      | .root _ a => decide (a = .x)
      | _ => false

end Uni
