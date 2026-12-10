import RischTragerBronstein.Mixed.Tan4HermRoute

/-!
# Two arguments in a denominator: several logarithms read at points (a119)

`(c₁ D₁′ D₂ + c₂ D₂′ D₁)/(D₁ D₂)`, one fraction: the candidate `∑ cᵢ log Dᵢ` over the factors
`Dᵢ` of the denominators with `τ₁` or `τ₂` (at most four), the constants `cᵢ` solving the linear
system of the values at as many points (`t4PtAt`, `gaussS`, not trusted); the candidate is checked
by `gCheck` over the model of the four levels (`t4_el`). *Elementary* only.

* `hDensL`, `t4CandsL`; `t4PairL`, `t4PairL_spec`; `t4DecideL` (the first order), `t4DecideL_ok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open CPoly GenAnti Differential.T4 UE Biquad

/-- **Gaussian elimination** (not trusted): rows `[a₁, …, aₙ, b]`, the solution of `A c = b`. -/
def gaussS {K : Type} [Field K] [DecidableEq K] : ℕ → List (List K) → Option (List K)
  | 0, _ => some []
  | n + 1, rows =>
    match rows.findIdx? (fun r ↦ r.headD 0 ≠ 0) with
    | none => none
    | some i =>
      let p := rows.getD i []
      let rest := (rows.eraseIdx i).map fun r ↦
        List.zipWith (fun a b ↦ a - r.headD 0 / p.headD 0 * b) r.tail p.tail
      (gaussS n rest).bind fun xs ↦
        some ((p.getLastD 0 - (List.zipWith (· * ·) p.tail.dropLast xs).sum) / p.headD 0 :: xs)

section Dec

variable [Fact (Irreducible (toPoly fIae))]

/-- `t4Pt` at the point `x = xv`, `v = vv`, `τ₁ = t1`, `τ₂ = t2` (not trusted). -/
def t4PtAt (a1T tb₁ tb₂ : ME) (xv vv t1 t2 : NFC.NF fIae) :
    (ℕ → NFC.NF fIae) × (ℕ → NFC.NF fIae) :=
  let ii := NFC.mk fIae [0, 1]
  let val : ℕ → NFC.NF fIae := fun n ↦
    if n = 0 then xv else if n = 1 then vv else if n = 2 then t1 else if n = 3 then ii else t2
  let a1d := (evD val (fun _ ↦ 1) a1T).2
  let der01 : ℕ → NFC.NF fIae := fun n ↦ if n = 0 then 1 else a1d * vv
  let r1d := (evD val der01 tb₁).2
  let r2d := (evD val der01 tb₂).2
  (val, fun n ↦ if n = 0 then 1 else if n = 1 then a1d * vv else if n = 2 then ii * r1d * t1
    else if n = 3 then 0 else ii * r2d * t2)

/-- Four points (not trusted). -/
def t4Pts (a1T tb₁ tb₂ : ME) : List ((ℕ → NFC.NF fIae) × (ℕ → NFC.NF fIae)) :=
  [t4PtAt a1T tb₁ tb₂ (NFC.mk fIae [3/7]) (NFC.mk fIae [5/3]) (NFC.mk fIae [2/3, 1/5])
      (NFC.mk fIae [3/4, 2/7]),
    t4PtAt a1T tb₁ tb₂ (NFC.mk fIae [5/11]) (NFC.mk fIae [7/4]) (NFC.mk fIae [3/5, 2/7])
      (NFC.mk fIae [2/5, 1/3]),
    t4PtAt a1T tb₁ tb₂ (NFC.mk fIae [2/9]) (NFC.mk fIae [4/7]) (NFC.mk fIae [1/3, -1/4])
      (NFC.mk fIae [5/6, 1/9]),
    t4PtAt a1T tb₁ tb₂ (NFC.mk fIae [7/5]) (NFC.mk fIae [3/8]) (NFC.mk fIae [-2/7, 3/5])
      (NFC.mk fIae [1/4, -3/8])]

/-- The factors of the denominators with `τ₁` or `τ₂`, not multiples of an atom. -/
def hDensL (tf : ME) : List ME :=
  (((t4InvArgs tf).flatMap meFactors).filter fun D ↦
    (meHas 4 D || meHas 2 D) && !meMono D).dedup

/-- **The candidate `∑ cᵢ log Dᵢ`** (not trusted): the `cᵢ` from the values at points. -/
def t4CandsL (a1T tb₁ tb₂ tf : ME) : List GAnti :=
  let Ds := hDensL tf
  let n := Ds.length
  if n = 0 || 4 < n then [] else
  let rows := ((t4Pts a1T tb₁ tb₂).take n).map fun pt ↦
    (Ds.map fun D ↦ let d := evD pt.1 pt.2 D; if d.1 = 0 then 0 else d.2 / d.1) ++
      [(evD pt.1 pt.2 tf).1]
  match gaussS n rows with
  | none => []
  | some cs =>
    [{ v := .cst 0, logs := (cs.zip Ds).filterMap fun p ↦
        if p.1 = 0 then none else some (cstMEr p.1, p.2), rs := [] }]

end Dec

/-- **Several logarithms**: the reading of `t4PairX`, then the candidate of `t4CandsL` checked by
`gCheck` (*elementary* only). -/
def t4PairL (a1 n₁ n₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (kArg n₂).bind fun r₂ ↦
    (rd2 (.exp a1) r₁).bind fun l₁ ↦ (rd2 (.exp a1) r₂).bind fun l₂ ↦
    (toME2 (.exp a1) r₁).bind fun tb₁ ↦ (toME2 (.exp a1) r₂).bind fun tb₂ ↦
    (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦
      if !CPoly.isZero (CPoly.deriv pq) &&
          indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) then
        let ok : GAnti → Bool := fun A ↦ gCheck (O4 iRf pq tb₁ tb₂) (at4 iRf pq tb₁) A tf
        if (t4CandsL ((toME2 (.exp a1) a1).getD (.cst 0)) tb₁ tb₂ tf).any ok then some true
        else none
      else none
  else none

/-- **The first order**: the reading of `t4Decide`, `t4PairL` with `τ₂ = n₂` on top. -/
def t4DecideL (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        t4PairL a1 n₁ n₂ e
      else none
    | _ => none
  | _ => none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the values of the nodes, then `t4_el` (the proof of `t4PairX_spec`)
theorem t4PairL_spec (a1 n₁ n₂ e : UE) (ans : Bool)
    (h : t4PairL a1 n₁ n₂ e = some ans)
    (hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂)
    (hκm : UT.kap ∈ e.nodes) (hbm : UE.exp a1 ∈ e.nodes) (h1m : n₁ ∈ e.nodes)
    (h2m : n₂ ∈ e.nodes) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [t4PairL, dif_neg hf] at h
    cases h
  rw [t4PairL, dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨pq, hpq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, hr₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l₁, hl₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l₂, hl₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tb₁, htb₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tb₂, htb₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tf, htf, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hok : (!CPoly.isZero (CPoly.deriv pq) &&
      indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂)) = true
  swap
  · rw [if_neg hok] at h
    cases h
  rw [if_pos hok] at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hdp, hcert⟩ := hok
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι iRf = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  have hd : ∀ w : E, (ρ UT.kap * w)′ = ρ UT.kap * w′ := fun w ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  -- the base
  obtain ⟨hvd, hv0⟩ := hR.2.1 a1 hbm
  have hav : UE.val x ρ a1 = aeval x (CPoly.toPoly pq) := polyOf_val x ρ a1 pq hpq
  have hv : (ρ (.exp a1))′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * ρ (.exp a1) := by
    rw [hvd, hav, deriv_aeval_rat x hx, CPoly.toPoly_deriv]
  have hpq0 : CPoly.toPoly (CPoly.deriv pq) ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff _).mpr h0] at hdp
    exact Bool.noConfusion hdp
  -- the two exponentials
  have hn₁ := kArg_spec n₁ r₁ hr₁
  have hn₂ := kArg_spec n₂ r₂ hr₂
  have htd : ∀ (n r : UE) (l : List (CPoly ℚ)), n = .exp (.mul UT.kap r) → n ∈ e.nodes →
      rd2 (.exp a1) r = some l → (ρ n)′ = ρ UT.kap *
        (evV (algebraMap ℚ E) x (ρ (.exp a1)) l)′ * ρ n ∧ ρ n ≠ 0 := by
    intro n r l hn hm hl
    subst hn
    obtain ⟨h1, h2⟩ := hR.2.1 _ hm
    refine ⟨?_, h2⟩
    rw [h1, ← rd2_val x ρ (.exp a1) r l hl]
    exact congrArg (· * ρ _) (hd _)
  obtain ⟨ht₁, ht₁0⟩ := htd n₁ r₁ l₁ hn₁ h1m hl₁
  obtain ⟨ht₂, ht₂0⟩ := htd n₂ r₂ l₂ hn₂ h2m hl₂
  have hb : ∀ (r : UE) (tb : ME) (l : List (CPoly ℚ)), toME2 (.exp a1) r = some tb →
      rd2 (.exp a1) r = some l → tb.ev (g2 x (ρ (.exp a1)) (ρ UT.kap)) =
        evV (algebraMap ℚ E) x (ρ (.exp a1)) l := fun r tb l h₁ h₂ ↦ by
    rw [toME2_val x ρ (.exp a1) _ rfl rfl r tb h₁, rd2_val x ρ (.exp a1) r l h₂]
  have hval : tf.ev (g4 x (ρ (.exp a1)) (ρ n₁) (ρ UT.kap) (ρ n₂)) = UE.val x ρ e :=
    toME4_val x ρ (.exp a1) n₁ n₂ _ rfl rfl rfl rfl rfl e tf htf
  -- the field
  have gen : ∀ z : E, z ∈ Subfield.closure (insert x (insert (ρ (.exp a1)) (insert (ρ n₁)
      (insert (ρ n₂) {c : E | c′ = 0})))) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl rfl)
    · rcases hnodes s hs with rfl | rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr hκ'))))
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hEl : ∀ A : GAnti, gCheck (O4 iRf pq tb₁ tb₂) (at4 iRf pq tb₁) A tf = true →
      HasElementaryIntegral (UE.val x ρ e) := fun A hA ↦ by
    rw [← hval]
    exact t4_el ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) A tf hA
  dsimp only at h
  split_ifs at h with hA1
  obtain rfl := Option.some.inj h
  obtain ⟨A, -, hA⟩ := List.any_eq_true.mp hA1
  exact ⟨fun _ ↦ hEl A hA, fun _ ↦ rfl⟩

/-- **`t4DecideL` is correct** (the shape of `uDecideS_spec`). -/
theorem t4DecideL_spec (e : UE) (ans : Bool) (h : t4DecideL e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold t4DecideL at h
  split at h
  · rename_i a1 _
    split at h
    · rename_i n₁ n₂ hns
      split at h
      swap
      · cases h
      rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        at hok
      obtain ⟨⟨hall, hκm⟩, hbm⟩ := hok
      have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂ := by
        intro s hs
        have := hall s hs
        tauto
      have hnsm : ∀ N ∈ xbNs a1 e, N ∈ e.nodes := fun N hN ↦ by
        rw [xbNs] at hN
        have h1 := (List.mem_filter.mp hN).1
        rw [expNodes, List.mem_dedup] at h1
        exact (List.mem_filter.mp h1).1
      have h1m : n₁ ∈ e.nodes := hnsm n₁ (by rw [hns]; simp)
      have h2m : n₂ ∈ e.nodes := hnsm n₂ (by rw [hns]; simp)
      exact t4PairL_spec a1 n₁ n₂ e ans h hnodes hκm hbm h1m h2m hC x ρ hx hR hG
    · cases h
  · cases h

end Spec

theorem t4DecideL_ok : UOK t4DecideL :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    t4DecideL_spec e₀ ans h hC x ρ hx hR hG

end Uni
