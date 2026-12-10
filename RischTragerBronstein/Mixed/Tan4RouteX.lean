import RischTragerBronstein.Mixed.Tan4Route

/-!
# Two arguments in a denominator: the constant read at a point, both orders (a112)

`t4Pair` (a110) tries eight small constants `c` in `c log D`, then the search `nFind4`, whose
Cramer solutions take about `4.5` s when the residue is constant: `5 D′/D` took `6` s, `D′/D` with
another constant would have needed the search. Here:

* `t4CandsN` (not trusted): for every denominator `D` of the tree with `τ₂`, `c = f D / D′` at one
  rational point of `ℚ(i)` (`evD`: values and derivatives in forward mode, with `x′ = 1`,
  `v′ = a₁′ v`, `τⱼ′ = i rⱼ′ τⱼ`), so that `f = c D′/D` is found with any `c ∈ ℚ(i)`;
* `t4PairX a₁ n₁ n₂ e`: the candidates of `t4CandsN` checked by `gCheck` (`t4_el`); then the search:
  *not elementary* when `nTest` certifies a non-constant residue (`t4_not`), *elementary* by the
  constant residue found by the search (`resCst`); `t4PairX_spec` (the proof of `t4Pair_spec`);
* `t4DecideX`: both orders of the two exponentials (`τ₂ = n₂` on top, then `τ₂ = n₁`), the
  second only when the first gives no answer and has no denominator with `τ₂` (`t4HasDen`: a
  constant residue at a factor with both exponentials is the same in both orders): a residue that is constant in one order can be
  non-constant in the other (`x/(2 + cos(eˣ)) + cos x`, whose denominator has no `exp(i x)`);
  `t4DecideX_spec`, `t4DecideX_ok : UOK t4DecideX`. Nothing new is needed for the second order:
  `t4Pair_spec` holds for either order of the two nodes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open CPoly GenAnti Differential.T4 UE Biquad

/-- A constant multiple of an atom (`c · τ`, the reading of `τ⁻¹`). -/
def meMono : ME → Bool
  | .atom _ => true
  | .mul (.cst _) a => meMono a
  | .mul a (.cst _) => meMono a
  | _ => false

section Dec

variable [Fact (Irreducible (toPoly fIae))]

/-- An element `a + b i` of `ℚ(i)` as a tree, `a` alone when `b = 0`. -/
def cstMEr (c : NFC.NF fIae) : ME :=
  if c.1.getD 1 0 = 0 then .cst (c.1.getD 0 0) else cstME c

/-- **Value and derivative of a tree at a point** (forward mode, not trusted). -/
def evD (val der : ℕ → NFC.NF fIae) : ME → NFC.NF fIae × NFC.NF fIae
  | .atom n => (val n, der n)
  | .cst q => (NFC.mk fIae [q], 0)
  | .add a b =>
    let p := evD val der a
    let q := evD val der b
    (p.1 + q.1, p.2 + q.2)
  | .mul a b =>
    let p := evD val der a
    let q := evD val der b
    (p.1 * q.1, p.1 * q.2 + p.2 * q.1)
  | .neg a =>
    let p := evD val der a
    (-p.1, -p.2)
  | .inv a =>
    let p := evD val der a
    if p.1 = 0 then (0, 0) else (p.1⁻¹, -(p.2 * (p.1 * p.1)⁻¹))

/-- **A point** (not trusted): `x = 3/7`, `v = 5/3`, `τ₁ = 2/3 + i/5`, `i`, `τ₂ = 3/4 + 2i/7`
(atoms `0`–`4`), with the derivatives `x′ = 1`, `v′ = a₁′ v`, `τⱼ′ = i rⱼ′ τⱼ`, `i′ = 0`. -/
def t4Pt (a1T tb₁ tb₂ : ME) : (ℕ → NFC.NF fIae) × (ℕ → NFC.NF fIae) :=
  let ii := NFC.mk fIae [0, 1]
  let xv := NFC.mk fIae [3/7]
  let vv := NFC.mk fIae [5/3]
  let t1 := NFC.mk fIae [2/3, 1/5]
  let t2 := NFC.mk fIae [3/4, 2/7]
  let val : ℕ → NFC.NF fIae := fun n ↦
    if n = 0 then xv else if n = 1 then vv else if n = 2 then t1 else if n = 3 then ii else t2
  let a1d := (evD val (fun _ ↦ 1) a1T).2
  let der01 : ℕ → NFC.NF fIae := fun n ↦ if n = 0 then 1 else a1d * vv
  let r1d := (evD val der01 tb₁).2
  let r2d := (evD val der01 tb₂).2
  (val, fun n ↦ if n = 0 then 1 else if n = 1 then a1d * vv else if n = 2 then ii * r1d * t1
    else if n = 3 then 0 else ii * r2d * t2)

/-- **The candidates `c log D` with `c` read at a point** (not trusted): for every denominator `D`
of the tree with `τ₂` (atom `4`), not a multiple of an atom, `c = f D / D′` at the point of
`t4Pt` (the constant when `f = c D′/D`). -/
def t4CandsN (a1T tb₁ tb₂ tf : ME) : List GAnti :=
  let pt := t4Pt a1T tb₁ tb₂
  let fv := (evD pt.1 pt.2 tf).1
  ((t4InvArgs tf).filter fun D ↦ meHas 4 D && !meMono D).dedup.filterMap fun D ↦
    let d := evD pt.1 pt.2 D
    if d.2 = 0 then none
    else some { v := .cst 0, logs := [(cstMEr (fv * d.1 * d.2⁻¹), D)], rs := [] }

end Dec

/-- **Two exponentials `exp(i r₁)`, `exp(i r₂)` over `ℚ(i)(x)(v)`, the search first**: *not
elementary* by a non-constant residue at a factor of the denominator in the second (`nTest`),
*elementary* by `c log D` with `c` read at a point (`t4CandsN`) or the constant residue found by
the search (`resCst`). -/
def t4PairX (a1 n₁ n₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (kArg n₂).bind fun r₂ ↦
    (rd2 (.exp a1) r₁).bind fun l₁ ↦ (rd2 (.exp a1) r₂).bind fun l₂ ↦
    (toME2 (.exp a1) r₁).bind fun tb₁ ↦ (toME2 (.exp a1) r₂).bind fun tb₂ ↦
    (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦
      if !CPoly.isZero (CPoly.deriv pq) &&
          indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) &&
          t4Small4 pq tb₁ tf then
        let ok : GAnti → Bool := fun A ↦ gCheck (O4 iRf pq tb₁ tb₂) (at4 iRf pq tb₁) A tf
        if (t4CandsN ((toME2 (.exp a1) a1).getD (.cst 0)) tb₁ tb₂ tf).any ok then some true
        else
          let cc := nFind4 iRf pq tb₁ tb₂ tf
          if nTest iRf pq tb₁ tb₂ tf cc then some false
          else if (t4Cands ((resCst pq tb₁ cc).toList.map cstMEr) tf).any ok then some true
          else none
      else none
  else none

/-- The cheap conditions of the order `n₁`, `n₂` pass and the tree has a denominator with `τ₂`
(atom `4`) that is not a multiple of an atom: then a constant residue in this order is also the
residue in the other order, which is not tried (not trusted). -/
def t4HasDen (a1 n₁ n₂ e : UE) : Bool :=
  t4Gate a1 n₁ n₂ e && ((toME4 (.exp a1) n₁ n₂ e).map fun tf ↦
    (t4InvArgs tf).any fun D ↦ meHas 4 D && !meMono D).getD false

/-- **Both orders**: the reading of `t4Decide`, `t4PairX` with `τ₂ = n₂` on top, then with
`τ₂ = n₁` (gated by `t4HasDen`). -/
def t4DecideX (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        (t4PairX a1 n₁ n₂ e).orElse fun _ ↦
          if t4HasDen a1 n₁ n₂ e then none else t4PairX a1 n₂ n₁ e
      else none
    | _ => none
  | _ => none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the values of the nodes, then `t4_not` / `t4_el` (the proof of `t4Pair_spec`)
theorem t4PairX_spec (a1 n₁ n₂ e : UE) (ans : Bool)
    (h : t4PairX a1 n₁ n₂ e = some ans)
    (hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂)
    (hκm : UT.kap ∈ e.nodes) (hbm : UE.exp a1 ∈ e.nodes) (h1m : n₁ ∈ e.nodes)
    (h2m : n₂ ∈ e.nodes) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [t4PairX, dif_neg hf] at h
    cases h
  rw [t4PairX, dif_pos hf] at h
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
      indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) && t4Small4 pq tb₁ tf) = true
  swap
  · rw [if_neg hok] at h
    cases h
  rw [if_pos hok] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hdp, hcert⟩, -⟩ := hok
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
  split_ifs at h with hA1 hN hA2
  · -- elementary, `c` read at a point
    obtain rfl := Option.some.inj h
    obtain ⟨A, -, hA⟩ := List.any_eq_true.mp hA1
    exact ⟨fun _ ↦ hEl A hA, fun _ ↦ rfl⟩
  · -- not elementary
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ Bool.noConfusion h0, fun hE ↦ ?_⟩
    rw [← hval] at hE
    exact absurd hE (t4_not ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) gen tf _ hN)
  · -- elementary, the residue
    obtain rfl := Option.some.inj h
    obtain ⟨A, -, hA⟩ := List.any_eq_true.mp hA2
    exact ⟨fun _ ↦ hEl A hA, fun _ ↦ rfl⟩

/-- **`t4DecideX` is correct** (the shape of `uDecideS_spec`). -/
theorem t4DecideX_spec (e : UE) (ans : Bool) (h : t4DecideX e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold t4DecideX at h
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
      rcases orElse_some_T h with h | h
      · exact t4PairX_spec a1 n₁ n₂ e ans h hnodes hκm hbm h1m h2m hC x ρ hx hR hG
      · split_ifs at h
        exact t4PairX_spec a1 n₂ n₁ e ans h (fun s hs ↦ by
            rcases hnodes s hs with h' | h' | h' | h' <;> tauto) hκm hbm h2m h1m hC x ρ hx hR hG
    · cases h
  · cases h

end Spec

theorem t4DecideX_ok : UOK t4DecideX :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    t4DecideX_spec e₀ ans h hC x ρ hx hR hG

end Uni
