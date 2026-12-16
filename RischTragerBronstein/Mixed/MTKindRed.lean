import RischTragerBronstein.Mixed.MTFastR

/-!
# Mixed towers: reduced kinds, and the transfer of a realization to value-equal kinds

The kinds `ksOf` of the front end carry codes built by the unreducing operations `MO`: the
logarithmic derivatives `ηₘ = g′ / g` and the exponents `aₘ` are nested fractions with every
factor of every subexpression's denominator, and they enter every derivation of the tower
(`wKC`): the Risch-equation solvers one level down let the coefficients explode on them (a123).

* `redKinds Fc ks`: the kinds with their codes replaced by the checked fast reduction
  `redFastL` (`ev_redFastL`: same value in every realization with the transcendence below).
* `KindsEqv T ks'`: below the height, `ks'` has the constructors of the kinds of `T` and codes of
  the same values.
* **`MTower.reKind`**: a realization `T` of the tower with kinds `ks` is a realization of the tower
  with value-equal kinds `ks'`: the same curve, generators, height, constants. Its fields `F m`
  and its values `ev` are those of `T` (definitionally: `reKind_F`, `reKind_ev`).
* `MTower.reKind_validW`: a valid antiderivative witness for the new kinds is valid for `T`.
* `MTower.kindsEqv_redKinds`: with the transcendence of `T` below its height, `redKinds` are
  value-equal kinds.
* `memoTbl`, `memoFn`, `memoFn_memoTbl`: a table of the values of a dependent function below `n`,
  looked up at the call site (the kinds of the front end are closures that recompute their codes at
  every access); `memoFn (memoTbl n f) f = f`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT

/-! ### Memoization of dependent functions -/

section Memo

variable {β : ℕ → Type}

/-- The values `f 0, …, f (n − 1)`, as data. -/
def memoTbl (n : ℕ) (f : (m : ℕ) → β m) : Array (Sigma β) :=
  ((List.range n).map fun k ↦ (⟨k, f k⟩ : Sigma β)).toArray

/-- Look up `f m` in a table, `f m` itself when it is not there. -/
def memoFn (tbl : Array (Sigma β)) (f : (m : ℕ) → β m) (m : ℕ) : β m :=
  match tbl[m]? with
  | some p => if h : p.1 = m then h ▸ p.2 else f m
  | none => f m

lemma memoFn_memoTbl (n : ℕ) (f : (m : ℕ) → β m) : memoFn (memoTbl n f) f = f := by
  funext m
  unfold memoFn memoTbl
  by_cases hm : m < n
  · have e : ((List.range n).map fun k ↦ (⟨k, f k⟩ : Sigma β)).toArray[m]? =
        some ⟨m, f m⟩ := by
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hm, Option.map_some]
    rw [e]
    simp
  · have e : ((List.range n).map fun k ↦ (⟨k, f k⟩ : Sigma β)).toArray[m]? = none := by
      simp; omega
    rw [e]

end Memo

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- A kind with its code reduced. -/
def redKind (m : ℕ) : KindC m → KindC m
  | .prim η => .prim (redFastL Fc ks m η)
  | .exp a => .exp (redFastL Fc ks m a)

/-- **The reduced kinds.** -/
def redKinds (m : ℕ) : KindC m := redKind Fc ks m (ks m)

universe u

variable {Fc ks} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **Value-equal kinds**: below the height, the same constructors and codes of the same values. -/
def KindsEqv (ks' : (m : ℕ) → KindC m) : Prop :=
  ∀ m < T.n,
    (∃ η η', ks m = .prim η ∧ ks' m = .prim η' ∧ T.ev m η' = T.ev m η) ∨
    (∃ a a', ks m = .exp a ∧ ks' m = .exp a' ∧ T.ev m a' = T.ev m a)

/-- **The realization with value-equal kinds**: the same curve and generators. -/
def reKind (ks' : (m : ℕ) → KindC m) (h : T.KindsEqv ks') : MTower Fc ks' Cc L where
  S := T.S
  hC := T.hC
  hx := T.hx
  hSF := T.hSF
  n := T.n
  ts := T.ts
  hts := T.hts
  ht := fun m hm ↦ by
    have h0 := T.ht m hm
    rcases h m hm with ⟨η, η', hk, hk', he⟩ | ⟨a, a', hk, hk', he⟩
    · rw [hk] at h0
      rw [hk']
      exact h0.trans he.symm
    · rw [hk] at h0
      rw [hk']
      refine h0.trans ?_
      change (T.ev m a)′ * T.ts m = (T.ev m a')′ * T.ts m
      rw [he]
  hts0 := fun m hm a' hk' ↦ by
    rcases h m hm with ⟨η, η', hk, hk2, -⟩ | ⟨a, a2, hk, hk2, -⟩
    · rw [hk'] at hk2; cases hk2
    · exact T.hts0 m hm a hk
  hconst := T.hconst

variable {ks' : (m : ℕ) → KindC m} (h : T.KindsEqv ks')

@[simp] lemma reKind_n : (T.reKind ks' h).n = T.n := rfl

@[simp] lemma reKind_ts : (T.reKind ks' h).ts = T.ts := rfl

lemma reKind_ev (m : ℕ) (q : LC m) : (T.reKind ks' h).ev m q = T.ev m q := rfl

-- the fields `F m` of a realization and of its re-kinded copy agree by unfolding the recursion
-- (`smartUnfolding` off: the elaborator then unfolds `F` like the kernel)
set_option smartUnfolding false in
lemma reKind_F (m : ℕ) : (T.reKind ks' h).F m = T.F m := rfl

set_option smartUnfolding false in
lemma reKind_Tr (m : ℕ) : (T.reKind ks' h).Tr m ↔ T.Tr m := Iff.rfl

lemma toPoly_congr {α K : Type*} [Field K] [Differential K] {O O' : COps α} (M : CField α K O)
    (M' : CField α K O') (hs : ∀ a, M.sem a = M'.sem a) :
    ∀ p : GPoly α, GPoly.toPoly M p = GPoly.toPoly M' p
  | [] => rfl
  | a :: p => by rw [GPoly.toPoly_cons, GPoly.toPoly_cons, hs a, toPoly_congr M M' hs p]

set_option smartUnfolding false in
lemma reKind_sem (m : ℕ) (hm : T.Tr m) (q : LC m) :
    ((T.reKind ks' h).MP m hm).sem q = (T.MP m hm).sem q :=
  Subtype.ext ((T.reKind ks' h).sem_MP m hm q |>.trans (T.sem_MP m hm q).symm)

set_option smartUnfolding false in
lemma reKind_toPoly (m : ℕ) (hm : T.Tr m) (p : GPoly (LC m)) :
    GPoly.toPoly ((T.reKind ks' h).MP m hm) p = GPoly.toPoly (T.MP m hm) p :=
  toPoly_congr _ _ (T.reKind_sem h m hm) p

set_option smartUnfolding false in
lemma reKind_ηeK (m : ℕ) (hmn : m < T.n) (hm : T.Tr m) :
    (T.reKind ks' h).ηeK m hm (ks' m) = T.ηeK m hm (ks m) := by
  rcases h m hmn with ⟨η, η', hk, hk', he⟩ | ⟨a, a', hk, hk', he⟩
  · rw [hk, hk']
    exact Prod.ext
      (Subtype.ext (((T.reKind ks' h).sem_MP m hm η').trans (he.trans (T.sem_MP m hm η).symm)))
      rfl
  · rw [hk, hk']
    have e : ((T.reKind ks' h).MP m hm).sem a' = (T.MP m hm).sem a :=
      Subtype.ext (((T.reKind ks' h).sem_MP m hm a').trans (he.trans (T.sem_MP m hm a).symm))
    exact Prod.ext rfl (by simp only [ηeK]; rw [e]; rfl)

set_option smartUnfolding false in
/-- A valid level for the new kinds is a valid level for `T`. -/
lemma reKind_levelOK {m : ℕ} (hmn : m < T.n) {w : LevelW m} {q : LC (m + 1)} {c0 : LC m}
    (hl : (T.reKind ks' h).LevelOK m w q c0) : T.LevelOK m w q c0 := by
  intro hm
  have hl := hl hm
  simp only [T.reKind_toPoly h m hm, T.reKind_ηeK h m hmn hm] at hl
  exact hl

/-- **A valid witness for the new kinds is a valid witness for `T`.** -/
theorem reKind_validW : ∀ m, m ≤ T.n → ∀ (q : LC m) (w : ADW m),
    (T.reKind ks' h).ValidW m q w → T.ValidW m q w
  | 0, _, _, _, hv => hv
  | m + 1, hmn, q, w, hv => by
    obtain ⟨c0, hL, hV⟩ := hv
    exact ⟨c0, T.reKind_levelOK h (by omega) hL, reKind_validW m (by omega) c0 _ hV⟩

/-- **The reduced kinds are value-equal**, given the transcendence below the height. -/
theorem kindsEqv_redKinds (hTr : T.Tr T.n) : T.KindsEqv (redKinds Fc ks) := by
  intro m hm
  have hTm : T.Tr m := fun i hi ↦ hTr i (by omega)
  unfold redKinds
  cases hk : ks m with
  | prim η => exact Or.inl ⟨η, _, rfl, rfl, T.ev_redFastL m hTm η⟩
  | exp a => exact Or.inr ⟨a, _, rfl, rfl, T.ev_redFastL m hTm a⟩

end MTower

end Curves.MT
