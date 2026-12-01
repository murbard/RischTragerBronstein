import RischTragerBronstein.Mixed.UnifiedAsinEx
import RischTragerBronstein.Mixed.UnifiedSub

/-!
# A radical of a rational expression in the nodes, normalized (any decision function)

`y = root(n, a)` a node of `e` whose radicand has the normal form `a = P/(M Q)` of `AX.nfF`
(`M` a monomial in atoms known nonzero, `Q` a polynomial known nonzero, `P` a polynomial in `x`
and the nodes of `e`): `√(cos x)` read through `τ = exp(i x)` has the radicand
`(τ² + 1)/(2τ)`. The decision functions that reduce `yⁿ = p` only for a polynomial `p`
(`AX.radsOf`) do not see the relation. With `G`, `H` such that `Gⁿ = M Q H` (proposed by `ghOf`:
`G = M Q`, `H = (M Q)ⁿ⁻¹`, or smaller when `M` has high exponents or `Q` is a power; checked
exactly, `idOK`), `G` known nonzero (`AX.nzT`), and the new node `y' = root(n, P H)`,
`y = y'/G`:

* `e₁ = e + 0 · y'` is realized by the values of `e` and `y' ↦ y · G` (`(y G)ⁿ = P/(M Q) · M Q H`),
  generates the same field, has the same value (`rn_add`);
* `e₂ = repl y (y'/G) e₁` (`repl_core`: the replacement of the node `y` by a term of the same
  value) is realized, generates the same field, has the same value.

So any correct decision function `D` (`UOK`) decides `e` from `e₂` (`rnRun_ok`); `rnIter k`
normalizes up to `k` radicals.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RNG

open UE LD

/-- The monomial with the exponents `m`, the atoms from index `i` on. -/
def monUE (A : List UE) : List ℕ → ℕ → UE
  | [], _ => .cst 1
  | k :: ks, i => .mul (UE.pw (A.getD i (.cst 0)) k) (monUE A ks (i + 1))

/-- The polynomial `P` over the atoms `A`, as an expression. -/
def polUE (A : List UE) : Pol → UE
  | [] => .cst 0
  | t :: P => .add (.mul (.cst t.2) (monUE A t.1 0)) (polUE A P)

/-- `Gᵏ`. -/
def ppow (G : Pol) : ℕ → Pol
  | 0 => [([], 1)]
  | k + 1 => pmul (ppow G k) G

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (A : List UE)

lemma val_monUE : ∀ (m : List ℕ) (i : ℕ),
    UE.val x ρ (monUE A m i) = mev (fun j ↦ gA x ρ A (j + i)) m
  | [], i => by simp [monUE, mev, UE.val]
  | k :: m, i => by
    simp only [monUE, UE.val, UE.val_pw, mev, val_monUE m (i + 1)]
    have h : (fun j ↦ gA x ρ A (j + (i + 1))) = (fun j ↦ (fun j ↦ gA x ρ A (j + i)) (j + 1)) := by
      funext j
      congr 1
      omega
    rw [h]
    simp [gA]

lemma val_polUE : ∀ P : Pol, UE.val x ρ (polUE A P) = pev (gA x ρ A) P
  | [] => by simp [polUE, pev, UE.val]
  | t :: P => by
    simp only [polUE, UE.val, val_monUE, val_polUE P, pev, List.map_cons, List.sum_cons]
    simp

lemma pev_ppow (g : ℕ → E) (G : Pol) : ∀ k : ℕ, pev g (ppow G k) = pev g G ^ k
  | 0 => by simp [ppow, pev, mev]
  | k + 1 => by rw [ppow, pev_pmul, pev_ppow g G k, pow_succ]

end Val

lemma nodes_pw (s : UE) : ∀ (k : ℕ), ∀ r ∈ (UE.pw s k).nodes, r ∈ s.nodes
  | 0, r, h => by simp [UE.pw, UE.nodes] at h
  | k + 1, r, h => by
    simp only [UE.pw, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · exact nodes_pw s k r h
    · exact h

/-- **A compact context**: `0 · n` for every node `n` of `e`, without repetitions; the normal
forms of `AX` over its nodes (fewer repeated atoms than in `e`). -/
def ctx (e : UE) : UE := e.nodes.eraseDups.foldr (fun n acc ↦ .add (.mul (.cst 0) n) acc) (.cst 0)

/-- The atoms of the context. -/
def cA (e : UE) : List UE := UE.x :: (ctx e).nodes

/-- The nodes of the context are nodes of `e` (checked). -/
def ctxOK (e : UE) : Bool := (ctx e).nodes.all fun s ↦ decide (s ∈ e.nodes)

/-- **The plan** (the tool's choice of the radical): the first node `root(n, a)`, `n ≥ 2`, whose
radicand has a normal form `P/(M Q)` other than a polynomial. -/
def plan (e : UE) : Option (ℕ × UE × Pol × List ℕ × Pol) :=
  e.nodes.findSome? fun y ↦
    match y with
    | .root n a =>
      if n < 2 then none else
      match AX.nfF (AX.fList (ctx e) 2) (ctx e) a with
      | some (P, M, Q) => if M = [] ∧ Q = EX.pone then none else some (n, a, P, M, Q)
      | none => none
    | _ => none

/-- The exponents of `tᵏ` for the atom `i`. -/
def mAt (i k : ℕ) : List ℕ := if k = 0 then [] else List.replicate i 0 ++ [k]

/-- A polynomial in the atom `i`. -/
def cpToPol (i : ℕ) (r : CPoly ℚ) : Pol :=
  r.zipIdx.filterMap fun ck ↦ if ck.1 = 0 then none else some (mAt i ck.2, ck.1)

/-- The atom of a polynomial in one atom, and its coefficients. -/
def univ? (Q : Pol) : Option (ℕ × CPoly ℚ) := do
  let ts ← Q.mapM fun t ↦
    match (EXS.trim0 t.1).reverse with
    | [] => some (none, 0, t.2)
    | k :: rest => if rest.all (· == 0) then some (some rest.length, k, t.2) else none
  let is := (ts.filterMap (·.1)).eraseDups
  let i := is.headD 0
  if 1 < is.length then none else
  let deg := ts.foldl (fun m t ↦ max m t.2.1) 0
  pure (i, (List.range (deg + 1)).map fun k ↦
    (ts.filter (fun t ↦ t.2.1 = k)).foldl (fun c t ↦ c + t.2.2) 0)

/-- `⌈a/n⌉`. -/
def cdiv (a n : ℕ) : ℕ := (a + n - 1) / n

/-- **`G` and `H` with `Gⁿ = M Q H`** (untrusted, checked by `idOK`): `G` the monomial of the
exponents `⌈mᵢ/n⌉` times `rᶜ` when `Q = rʲ` is a power of a polynomial in one atom (`c = ⌈j/n⌉`),
else times `Q`. -/
def ghOf (n : ℕ) (M : List ℕ) (Q : Pol) : Pol × Pol :=
  let gM := M.map (cdiv · n)
  let hM := List.zipWith (fun g m ↦ n * g - m) gM M
  let gq : Pol × Pol :=
    match univ? Q with
    | some (i, q) =>
      match ((List.range 11).reverse.map (· + 2)).findSome?
          (fun j ↦ (polyRootN j q).map fun r ↦ (j, r)) with
      | some (j, r) =>
        (cpToPol i (brPow r (cdiv j n)), cpToPol i (brPow r (cdiv j n * n - j)))
      | none => (Q, ppow Q (n - 1))
    | none => (Q, ppow Q (n - 1))
  (pmul [(gM, 1)] gq.1, pmul [(hM, 1)] gq.2)

/-- The identity `Gⁿ = M Q H` (checked). -/
def idOK (n : ℕ) (M : List ℕ) (Q : Pol) : Bool :=
  decide (clean rl0 (ppow (ghOf n M Q).1 n ++ pneg (pmul (pmul [(M, 1)] Q) (ghOf n M Q).2)) = [])

/-- The new denominator `G` as an expression. -/
def denU (e : UE) (n : ℕ) (M : List ℕ) (Q : Pol) : UE := polUE (cA e) (ghOf n M Q).1

/-- The new node `root(n, P H)`. -/
def newY (e : UE) (n : ℕ) (P : Pol) (M : List ℕ) (Q : Pol) : UE :=
  .root n (.mul (polUE (cA e) P) (polUE (cA e) (ghOf n M Q).2))

/-- `e + 0 · y'`. -/
def e₁ (e y' : UE) : UE := .add e (.mul (.cst 0) y')

/-- **One normalization**, without the checks: the node, the term, the new expression. -/
def stepD (e : UE) : Option (UE × UE × UE) :=
  match plan e with
  | some (n, a, P, M, Q) =>
    let t : UE := .mul (newY e n P M Q) (.inv (denU e n M Q))
    some (.root n a, t, repl (.root n a) t (e₁ e (newY e n P M Q)))
  | none => none

/-- **One normalization**, with its checks. -/
def step (e : UE) : Option UE :=
  match plan e with
  | some (n, a, P, M, Q) =>
    let y' := newY e n P M Q
    let D := denU e n M Q
    let t : UE := .mul y' (.inv D)
    let f₁ := e₁ e y'
    let f₂ := repl (.root n a) t f₁
    if ctxOK e && idOK n M Q &&
        AX.nzT (ctx e) (fun j ↦ (AX.fList (ctx e) 2).getD j false) 1 (ghOf n M Q).1 &&
        decide (y' ∉ e.nodes) &&
        (polUE (cA e) P).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        (polUE (cA e) (ghOf n M Q).2).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        D.nodes.all (fun s ↦ decide (s ∈ e.nodes)) && replOK (.root n a) t f₂ f₁ then
      some f₂
    else none
  | none => none

/-- **The decision after one normalization** (or directly when there is none). -/
def rnRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  match step e with
  | some e' => D e'
  | none => D e

/-- Up to `k` normalizations. -/
def rnIter : ℕ → (UE → Option Bool) → UE → Option Bool
  | 0, D => D
  | k + 1, D => rnRun (rnIter k D)

universe u

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the five clauses of `Realizes`
/-- **The new node added**: `e + 0 · y'` with `y' ↦ y · D`. -/
theorem rn_add (e : UE) (n : ℕ) (a : UE) (P : Pol) (M : List ℕ) (Q : Pol)
    (hpl : plan e = some (n, a, P, M, Q)) (hctx : ∀ s ∈ (ctx e).nodes, s ∈ e.nodes)
    (hid : idOK n M Q = true)
    (hnz : AX.nzT (ctx e) (fun j ↦ (AX.fList (ctx e) 2).getD j false) 1 (ghOf n M Q).1 = true)
    (hy' : newY e n P M Q ∉ e.nodes)
    (hPn : ∀ s ∈ (polUE (cA e) P).nodes, s ∈ e.nodes)
    (hHn : ∀ s ∈ (polUE (cA e) (ghOf n M Q).2).nodes, s ∈ e.nodes)
    (hDn : ∀ s ∈ (denU e n M Q).nodes, s ∈ e.nodes)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    let ρ₁ := Function.update ρ (newY e n P M Q) (ρ (.root n a) * UE.val x ρ (denU e n M Q))
    Realizes x ρ₁ (e₁ e (newY e n P M Q)) ∧ Gen Kc x ρ₁ (e₁ e (newY e n P M Q)) ∧
      UE.val x ρ₁ (e₁ e (newY e n P M Q)) = UE.val x ρ e ∧
      UE.val x ρ₁ (denU e n M Q) ≠ 0 ∧ ρ₁ (.root n a) = ρ (.root n a) ∧
      ρ₁ (newY e n P M Q) = ρ (.root n a) * UE.val x ρ₁ (denU e n M Q) := by
  intro ρ₁
  classical
  set y' := newY e n P M Q with hy'def
  set A := cA e
  set fl := AX.fList (ctx e) 2
  have hRc : Realizes x ρ (ctx e) := realizes_mono hctx hR
  -- the plan
  obtain ⟨y, hyn, hfy⟩ := List.exists_of_findSome?_eq_some hpl
  have hya : y = .root n a ∧ 2 ≤ n ∧ AX.nfF fl (ctx e) a = some (P, M, Q) := by
    match y, hfy with
    | .root n' a', hfy =>
      simp only at hfy
      split_ifs at hfy with hn
      split at hfy
      · next P' M' Q' hnf =>
        split_ifs at hfy with hMQ
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := by simpa using hfy
        exact ⟨rfl, by omega, hnf⟩
      · cases hfy
  obtain ⟨rfl, hn2, hnf⟩ := hya
  -- the radicand
  have hfl := AX.fList_ok x ρ (ctx e) hRc hx 2
  obtain ⟨⟨hM, hQ⟩, hva⟩ := AX.nf4_val x ρ A (fun j ↦ fl.getD j false) _ _ hfl
    (AX.pev_clE x ρ (ctx e) hRc hx) _ (AX.smE_ok x ρ (ctx e) hRc hx _ hfl)
    (AX.nzT_ne x ρ (ctx e) hRc hx _ hfl 1) a (P, M, Q) hnf
  have hMne : mev (gA x ρ A) M ≠ 0 := mev_ne_zero M _ _ hfl hM
  -- agreement on the nodes of `e`
  have hag : ∀ s ∈ e.nodes, ρ₁ s = ρ s := fun s hs ↦ by
    have : s ≠ y' := fun h ↦ hy' (h ▸ hs)
    exact Function.update_of_ne this _ _
  have hvc : ∀ w : UE, (∀ s ∈ w.nodes, s ∈ e.nodes) → UE.val x ρ₁ w = UE.val x ρ w :=
    fun w hw ↦ val_congr x ρ₁ ρ w fun s hs ↦ hag s (hw s hs)
  have hDv : UE.val x ρ (denU e n M Q) = pev (gA x ρ A) (ghOf n M Q).1 := val_polUE x ρ A _
  have hD0 : UE.val x ρ (denU e n M Q) ≠ 0 := by
    rw [hDv]; exact AX.nzT_ne x ρ (ctx e) hRc hx _ hfl 1 _ hnz
  have hGn : pev (gA x ρ A) (ghOf n M Q).1 ^ n =
      mev (gA x ρ A) M * pev (gA x ρ A) Q * pev (gA x ρ A) (ghOf n M Q).2 := by
    simp only [idOK, decide_eq_true_eq] at hid
    have h0 := congrArg (pev (gA x ρ A)) hid
    rw [AX.pev_rl0, pev_nil, pev_append, pev_pneg, pev_pmul, pev_pmul, pev_single, pev_ppow] at h0
    simp only [Rat.cast_one, one_mul] at h0
    linear_combination h0
  have hD1 : UE.val x ρ₁ (denU e n M Q) = UE.val x ρ (denU e n M Q) := hvc _ hDn
  have hy'v : ρ₁ y' = ρ (.root n a) * UE.val x ρ (denU e n M Q) :=
    Function.update_self _ _ _
  -- the nodes of `e₁`
  have hsub : ∀ s ∈ (e₁ e y').nodes, s ∈ e.nodes ∨ s = y' := by
    intro s hs
    simp only [e₁, hy'def, newY, UE.nodes, List.mem_append, List.mem_singleton,
      List.not_mem_nil, false_or] at hs
    rcases hs with h | (h | h) | h
    · exact Or.inl h
    · exact Or.inl (hPn s h)
    · exact Or.inl (hHn s h)
    · exact Or.inr h
  have hnode : ∀ s ∈ e.nodes, ∀ r ∈ s.nodes, r ∈ e.nodes := fun s hs r hr ↦ nodes_sub e s hs r hr
  have hself : ∀ (b : UE) (s : UE), s ∈ e.nodes → (∀ r ∈ b.nodes, r ∈ s.nodes) →
      UE.val x ρ₁ b = UE.val x ρ b := fun b s hs hb ↦ hvc b fun r hr ↦ hnode s hs r (hb r hr)
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  refine ⟨⟨fun k b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun c hb hc Pq hP ↦ ?_⟩,
    fun z ↦ ?_, ?_, by rw [hD1]; exact hD0, hag _ hyn, by rw [hy'v, hD1]⟩
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRr k b h
    · rw [h, hy'v]
      simp only [hy'def, newY] at h
      obtain ⟨hk, hb'⟩ := UE.root.inj h
      rw [hb', hk, hvc _ (fun s hs ↦ by
        simp only [UE.nodes, List.mem_append] at hs
        rcases hs with h' | h'
        · exact hPn s h'
        · exact hHn s h')]
      simp only [UE.val, val_polUE]
      have hyn' := hRr n a hyn
      rw [mul_pow, hyn', hva, hDv, hGn]
      simp only [AX.ev]
      have hmq : mev (gA x ρ A) M * pev (gA x ρ A) Q ≠ 0 := mul_ne_zero hMne hQ
      field_simp
      rfl
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRe b h
    · simp [hy'def, newY] at h
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRl b h
    · simp [hy'def, newY] at h
  · rcases hsub _ hb with h | h
    · rw [hag _ h, hself b _ h (fun r hr ↦ by simp [UE.nodes, hr])]
      exact hRa b h
    · simp [hy'def, newY] at h
  · rcases hsub _ hb with h | h
    · rw [hag _ h]
      exact hRt c h hc Pq hP
    · simp [hy'def, newY] at h
  · refine adjoin.mono Kc _ _ ?_ (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨s, ?_, hag s hs⟩
      change s ∈ (e₁ e y').nodes
      simp only [e₁, UE.nodes, List.mem_append]
      exact Or.inl hs
  · simp only [e₁, UE.val, Rat.cast_zero, zero_mul, add_zero]
    exact hvc e fun s hs ↦ hs

/-- **`rnRun` is correct** for a correct decision function. -/
lemma rnRun_ok (D : UE → Option Bool) (hD : UOK D) : UOK (rnRun D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold rnRun at h
  split at h
  · next e' hst =>
    unfold step at hst
    split at hst
    · next n a P M Q hpl =>
      simp only at hst
      split_ifs at hst with hok
      obtain rfl := Option.some.inj hst
      simp only [ctxOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨hctx, hid⟩, hnz⟩, hy'⟩, hPn⟩, hHn⟩, hDn⟩, hrep⟩ := hok
      obtain ⟨hR₁, hG₁, hv₁, hD0, hya, hyv⟩ :=
        rn_add (Kc := K') e n a P M Q hpl hctx hid hnz hy' hPn hHn hDn x ρ hx hR hG
      obtain ⟨hR₂, hG₂, hv₂⟩ := repl_core _ _ _ _ hrep x _ hR₁ hG₁ (by
        simp only [UE.val]
        rw [show ∀ σ : UE → F', UE.val x σ (newY e n P M Q) = σ (newY e n P M Q) from
          fun _ ↦ rfl, hyv, hya]
        field_simp)
      have key := hD _ ans h K' F' hC hconst x _ hx hR₂ hG₂
      rw [hv₂, hv₁] at key
      exact key
    · cases hst
  · exact hD e ans h K' F' hC hconst x ρ hx hR hG

lemma rnIter_ok (D : UE → Option Bool) (hD : UOK D) : ∀ k, UOK (rnIter k D)
  | 0 => hD
  | k + 1 => rnRun_ok _ (rnIter_ok D hD k)

end RNG

end Uni
