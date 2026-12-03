import RischTragerBronstein.Mixed.AsinQKCore
import RischTragerBronstein.Mixed.UnifiedAsinS3
import RischTragerBronstein.Mixed.UnifiedSub
import RischTragerBronstein.Mixed.UnifiedAsinRS
import RischTragerBronstein.Mixed.UnifiedCstGen

/-!
# The square root of a logarithm split off (#1507)

`(4x + 3) asin(x/2)/(2(2x² + 3x + 1)√(log(2x² + 4x + 1))) + √(log(2x² + 3x + 1))/(2√(1 − x²/4))`: after the
real branch of the two forms of `√(1 − x²/4)` and the conic read on a line, the integrand is `U + W y`,
`y = √L₂`, `L₂ = log a₂`, with `U`, `W` in the field `N` of the other nodes (`θ`, `L₁ = log a₁`, `√L₁`).

* **`quadG_spec`**: `E = N(y)`, `y² ∈ N`, `y ∉ N`: `∫ (U + W y)` elementary over `E` makes `∫ U` elementary
  over `N` (`hasElementaryIntegral_quadratic_split`); a decision *not elementary* for `U` in `N` is one
  for `U + W y` in `E`.
* **`y ∉ N`** (`QKC.y_not_mem`): `θ`, `L₁`, `L₂` primitives with derivatives `Nᵢ/L` (`S3.cert_deriv`) and
  a nonzero `3 × 3` minor, the other nodes roots of expressions in `x, θ, L₁` or constants.
* **The split** (`ysplit`, untrusted): `e = U + W y` with `y² = L₂`, checked by a zero test (`zeroTK`);
  `U` decided by `uDecideS` in its own field, the other nodes put back (`zsum_spec`, `zOK`).
* `qkD`, `qkD₁ = asnDC (RNG.rnRun (dzRun qkD))`, `qkB` (the real branch of `brFind`): `qkB_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace QK

open UE CPoly

/-! ### The quadratic split in the field of the nodes -/

set_option maxHeartbeats 1600000 in
/-- **A decision *not elementary* for `U` in the field `N` of `e₀` is one for `U + W y`** when the field is
`N(y)`, `y² ∈ N`, `y ∉ N`. -/
theorem quadG_spec (U e₀ W : UE) (ans : Bool)
    (hD : ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ U)))
    (hans : ans = false) (hk : rootsPos e₀ = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e₀)
    (hU : ∀ n ∈ U.nodes, n ∈ e₀.nodes) (hW : ∀ n ∈ W.nodes, n ∈ e₀.nodes)
    (y a : E) (ha : a ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e₀.nodes}))) (hy : y ^ 2 = a)
    (hny : y ∉ adjoin Kc (insert x (ρ '' {s | s ∈ e₀.nodes})))
    (hgen : ∀ z : E, z ∈ adjoin Kc (insert y (insert x (ρ '' {s | s ∈ e₀.nodes})))) :
    ¬HasElementaryIntegral (UE.val x ρ U + UE.val x ρ W * y) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = insert x (ρ '' {s | s ∈ e₀.nodes}) := ⟨_, rfl⟩
  rw [← hS] at ha hgen hny
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hxN : x ∈ N := by rw [hN, hS]; exact subset_adjoin Kc _ (Or.inl rfl)
  have hnN : ∀ n ∈ e₀.nodes, ρ n ∈ N := fun n hn ↦ by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr ⟨n, hn, rfl⟩)
  have hx'N : x′ ∈ N := by rw [hx]; exact one_mem _
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with rfl | ⟨n, hn, rfl⟩
      · exact hx'N
      · exact node_deriv_mem N x ρ hxN hx'N e₀ hR hk hnN e₀ (fun _ hs ↦ hs) n hn)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨x', hx'def⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨ρN, hρN⟩ : ∃ ρN : UE → N, ∀ n ∈ e₀.nodes, ((ρN n : N) : E) = ρ n :=
    ⟨fun n ↦ if hn : ρ n ∈ N then ⟨ρ n, hn⟩ else 0, fun n hn ↦ by
      simp only [dif_pos (hnN n hn)]⟩
  have hvalN : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e₀.nodes) →
      ((UE.val x' ρN m : N) : E) = UE.val x ρ m := fun m hm ↦ by
    have := val_map (algebraMap N E) x' ρN ρ m fun s hs ↦ (hρN s (hm s hs)).symm
    rw [← hx'def]
    exact this.symm
  have hsubn : ∀ (n : UE), n ∈ e₀.nodes → ∀ s ∈ n.nodes, s ∈ e₀.nodes := fun n hn s hs ↦
    nodes_sub e₀ n hn s hs
  have harg : ∀ (c : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (c a).nodes) → c a ∈ e₀.nodes →
      ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun c a hc hn s hs ↦ hsubn _ hn s (hc s hs)
  have hx1 : x'′ = 1 := Subtype.ext (by
    show ((x' : N) : E)′ = 1
    rw [hx'def, hx])
  have hRN : Realizes x' ρN e₀ := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · apply Subtype.ext
      show ((ρN (.root k a) : N) : E) ^ k = ((UE.val x' ρN a : N) : E)
      rw [hρN _ hn, hvalN a (harg (UE.root k) a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)]
      exact hR.1 k a hn
    · have hva := hvalN a (harg UE.exp a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.1 a hn).2 ?_⟩
      · show ((ρN (.exp a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ * ((ρN (.exp a) : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.1 a hn).1
      · rw [← hρN _ hn, h0]
        rfl
    · have hva := hvalN a (harg UE.log a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.log a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ / ((UE.val x' ρN a : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.2.1 a hn).1
      · rw [← hva, h0]
        rfl
    · have hva := hvalN a (harg UE.atan a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.atan a) : N) : E)′ =
          ((UE.val x' ρN a : N) : E)′ / (1 + ((UE.val x' ρN a : N) : E) ^ 2)
        rw [hρN _ hn, hva]
        exact (hR.2.2.2.1 a hn).1
      · rw [← hva]
        exact congrArg (algebraMap N E) h0
    · intro h0
      apply hR.2.2.2.2 c hn hc P hP
      have h1 := congrArg (algebraMap N E) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      rw [← hρN _ hn]
      have hcomp : (algebraMap N E).comp (algebraMap ℚ N) = algebraMap ℚ E :=
        Subsingleton.elim _ _
      rw [hcomp] at h1
      exact h1
  have hGN : Gen Kc x' ρN e₀ := by
    intro z
    have himg : N.val '' (insert x' (ρN '' {s | s ∈ e₀.nodes})) = S := by
      have h1 : N.val x' = x := hx'def
      have h2 : (fun n ↦ N.val (ρN n)) '' {s | s ∈ e₀.nodes} = ρ '' {s | s ∈ e₀.nodes} :=
        Set.image_congr fun n hn ↦ hρN n hn
      rw [hS, Set.image_insert_eq, Set.image_image, h1, h2]
    have hz : (z : E) ∈ (adjoin Kc (insert x' (ρN '' {s | s ∈ e₀.nodes}))).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]
    exact hw
  have hconstN : ∀ z : N, z′ = 0 → z ∈ Set.range (algebraMap Kc N) := fun z hz ↦ by
    have hzE : (z : E)′ = 0 := congrArg Subtype.val hz
    obtain ⟨k, hk'⟩ := hconst (z : E) hzE
    exact ⟨k, Subtype.ext hk'⟩
  have key := hD Kc N hC hconstN x' ρN hx1 hRN hGN
  -- `E = N(y)`, `y ∉ N`
  have haN : a ∈ N := by rw [hN]; exact ha
  have hyN : y ^ 2 = algebraMap N E ⟨a, haN⟩ := hy
  have hnyN : y ∉ Set.range (algebraMap N E) := by
    rintro ⟨z, hz⟩
    apply hny
    rw [← hN, ← hz]
    exact z.2
  have hgenN : ∀ z : E, ∃ u v : N, z = algebraMap N E u + algebraMap N E v * y := fun z ↦
    quad_decomp_mem y hyN hnyN (Curves.MT.Front.gen_closure N y (insert y S) (by
      rintro s (rfl | hs)
      · exact Or.inr rfl
      · left; rw [hN]; exact subset_adjoin Kc _ hs) z (hgen z))
  intro hEl
  have hsplit := (hasElementaryIntegral_quadratic_split y hgenN hyN hnyN (UE.val x' ρN U)
    (UE.val x' ρN W)).mp (by
      have e1 : algebraMap N E (UE.val x' ρN U) = UE.val x ρ U := hvalN U hU
      have e2 : algebraMap N E (UE.val x' ρN W) = UE.val x ρ W := hvalN W hW
      rw [e1, e2]
      exact hEl)
  have := key.mpr hsplit.1
  rw [hans] at this
  cases this

/-! ### The split `e = U + W y` (untrusted) -/

def oadd : Option UE → Option UE → Option UE
  | none, b => b
  | a, none => a
  | some a, some b => some (.add a b)

def omul : Option UE → Option UE → Option UE
  | some a, some b => some (.mul a b)
  | _, _ => none

/-- `e = u + v y`, `y² = a` (`none` for `0`). -/
def ysplit (y a : UE) (e : UE) : Option (Option UE × Option UE) :=
  if e = y then some (none, some (.cst 1)) else
  match e with
  | .add p q => do
    let r ← ysplit y a p
    let s ← ysplit y a q
    pure (oadd r.1 s.1, oadd r.2 s.2)
  | .mul p q => do
    let r ← ysplit y a p
    let s ← ysplit y a q
    pure (oadd (omul r.1 s.1) (omul (omul r.2 s.2) (some a)),
      oadd (omul r.1 s.2) (omul r.2 s.1))
  | .neg p => do
    let r ← ysplit y a p
    pure (r.1.map .neg, r.2.map .neg)
  | .inv p => do
    let r ← ysplit y a p
    match r.1, r.2 with
    | some u, none => pure (some (.inv u), none)
    | none, some v => pure (none, some (.inv (.mul v a)))
    | some u, some v =>
      let D : UE := .add (.mul u u) (.neg (.mul (.mul v v) a))
      pure (some (.mul u (.inv D)), some (.neg (.mul v (.inv D))))
    | none, none => pure (some (.inv (.cst 0)), none)
  | .cst q => if q = 0 then some (none, none) else some (some (.cst q), none)
  | e => if y ∈ e.nodes then none else some (some e, none)

/-! ### The checks -/

/-- A node of `e₀`: one of the three primitives, a root of an expression in `x`, `n₁`, `n₂` and
constants, or a constant. -/
def nodeOK (g n1 n2 n3 : UE) (m : UE) : Bool :=
  decide (m = n1) || decide (m = n2) || decide (m = n3) || cstX m ||
  match m with
  | .root k b => decide (0 < k) && b.nodes.all fun s ↦ decide (s = n1) || decide (s = n2) ||
      (cstX s && decide (s ∈ g.nodes))
  | _ => false

/-- **The checks of the answer *not elementary*** (right-nested). -/
def qkCore (g a2 U W : UE) (d1 d2 d3 : Bool × UE × CPoly ℚ × CPoly ℚ) (L N1 N2 N3 : CPoly ℚ)
    (i : ℕ × ℕ × ℕ) : Bool :=
  let yN := UE.root 2 (UE.log a2)
  let n1 := primNode d1.1 d1.2.1
  let n2 := primNode d2.1 d2.2.1
  let n3 := primNode d3.1 d3.2.1
  let Rl := (g.nodes.filter fun n ↦ !decide (n = yN)).reverse
  let e₀ := UE.add U (zsum Rl)
  decide (yN ∈ g.nodes) &&
  (decide (n3 = UE.log a2) &&
  (RS.zeroTK 2 g (.add g (.neg (.add U (.mul W yN)))) &&
  (decide (yN ∉ U.nodes) &&
  (decide (yN ∉ W.nodes) &&
  (U.nodes.all (fun m ↦ decide (m ∈ g.nodes)) &&
  (W.nodes.all (fun m ↦ decide (m ∈ g.nodes)) &&
  (g.nodes.all (fun n ↦ decide (n = yN) || decide (yN ∉ n.nodes)) &&
  (e₀.nodes.all (nodeOK g n1 n2 n3) &&
  (e₀.nodes.all (fun m ↦ decide (m ∈ g.nodes)) &&
  (rootsPos e₀ &&
  (zOK U Rl &&
  (decide (n1 ∈ g.nodes) &&
  (decide (n2 ∈ g.nodes) &&
  (primChk d1.1 d1.2.1 d1.2.2.1 d1.2.2.2 &&
  (primChk d2.1 d2.2.1 d2.2.2.1 d2.2.2.2 &&
  (primChk d3.1 d3.2.1 d3.2.2.1 d3.2.2.2 &&
  (squarefreeCheck L &&
  (isZero (CPoly.sub (CPoly.mul N1 d1.2.2.2) (CPoly.mul d1.2.2.1 L)) &&
  (isZero (CPoly.sub (CPoly.mul N2 d2.2.2.2) (CPoly.mul d2.2.2.1 L)) &&
  (isZero (CPoly.sub (CPoly.mul N3 d3.2.2.2) (CPoly.mul d3.2.2.1 L)) &&
  (decide ((trim N1).length < (trim L).length) &&
  (decide ((trim N2).length < (trim L).length) &&
  (decide ((trim N3).length < (trim L).length) &&
  decide (S3.det3c N1 N2 N3 i.1 i.2.1 i.2.2 ≠ 0))))))))))))))))))))))))

/-! ### Correctness of the checks -/

/-- The root nodes. -/
def isRootN : UE → Bool
  | .root _ _ => true
  | _ => false

set_option maxHeartbeats 4000000 in
/-- **The answer *not elementary* is correct**: `quadG_spec`, `QKC.y_not_mem`. -/
theorem qkCore_spec (g a2 U W : UE) (d1 d2 d3 : Bool × UE × CPoly ℚ × CPoly ℚ)
    (L N1 N2 N3 : CPoly ℚ) (i : ℕ × ℕ × ℕ) (h : qkCore g a2 U W d1 d2 d3 L N1 N2 N3 i = true)
    (D : UE → Option Bool) (hDok : UOK D) (hDU : D U = some false)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ g) (hG : Gen Kc x ρ g) :
    ¬HasElementaryIntegral (UE.val x ρ g) := by
  classical
  unfold qkCore at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨hyg, hn3, hz, hyU, hyW, hUg, hWg, hgy, hnok, he0g, hrp, hzok, hn1, hn2, hp1, hp2, hp3,
    hsq, hx1, hx2, hx3, hl1, hl2, hl3, hdet⟩ := h
  set yN := UE.root 2 (UE.log a2) with hyN
  set Rl := (g.nodes.filter fun n ↦ !decide (n = yN)).reverse with hRl
  set e₀ := UE.add U (zsum Rl) with he₀
  set n1 := primNode d1.1 d1.2.1 with hn1def
  set n2 := primNode d2.1 d2.2.1 with hn2def
  set n3 := primNode d3.1 d3.2.1 with hn3def
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  -- `g = U + W y`
  have hv := RS.zeroTK_val x ρ 2 g _ hR hx hz
  simp only [UE.val] at hv
  rw [show UE.val x ρ yN = ρ yN from rfl] at hv
  have hval : UE.val x ρ g = UE.val x ρ U + UE.val x ρ W * ρ yN := by
    linear_combination hv
  rw [hval]
  -- the nodes
  have hRe0 : Realizes x ρ e₀ := realizes_mono (fun n hn ↦ he0g n hn) hR
  have hU0 : ∀ n ∈ U.nodes, n ∈ e₀.nodes := fun n hn ↦ by
    simp only [he₀, UE.nodes, List.mem_append]
    exact Or.inl hn
  have hRl0 : ∀ n ∈ g.nodes, n ≠ yN → n ∈ e₀.nodes := fun n hn hne ↦ by
    simp only [he₀, UE.nodes, List.mem_append]
    right
    refine nodes_zsum Rl n ?_ n (self_mem_nodesU g n hn)
    rw [hRl, List.mem_reverse, List.mem_filter]
    exact ⟨hn, by simpa using hne⟩
  have hW0 : ∀ n ∈ W.nodes, n ∈ e₀.nodes := fun n hn ↦
    hRl0 n (hWg n hn) (fun h ↦ hyW (h ▸ hn))
  have hlog : UE.log a2 ∈ g.nodes := nodes_sub g yN hyg (UE.log a2) (by simp [hyN, UE.nodes])
  have hlog0 : UE.log a2 ∈ e₀.nodes := hRl0 _ hlog (by simp [hyN])
  -- the decision for `U` in the field of `e₀`
  have hD := zsum_spec U false (fun K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    hDok U false hDU K' F' hC' hc' x' ρ' hx' hR' hG') Rl hzok
  have hy2 : ρ yN ^ 2 = ρ (UE.log a2) := hR.1 2 (UE.log a2) hyg
  -- constants
  have hcst : ∀ m ∈ g.nodes, cstX m = true → ρ m ∈ Set.range (algebraMap Kc E) := by
    intro m hm hcm
    refine hconst _ ?_
    rw [← UE.val_of_node x ρ g m hm]
    exact cstX_deriv x ρ g hR m hcm fun n hn ↦ nodes_sub g m hm n hn
  have hrangeM : ∀ (M : IntermediateField Kc E) (z : E), z ∈ Set.range (algebraMap Kc E) →
      z ∈ M := fun M z ⟨k, hk⟩ ↦ hk ▸ M.algebraMap_mem k
  -- the three primitives
  have hsqL := squarefreeCheck_sound hsq
  have hL0 : isZero L = false := by
    rcases hz0 : isZero L
    · rfl
    · exact absurd ((isZero_iff _).mp hz0) hsqL.ne_zero
  have hd1 : (ρ n1)′ = aeval x (toPoly N1) / aeval x (toPoly L) :=
    S3.cert_deriv hC x ρ hx g hR d1 L N1 hp1 hn1 hL0 hx1
  have hd2 : (ρ n2)′ = aeval x (toPoly N2) / aeval x (toPoly L) :=
    S3.cert_deriv hC x ρ hx g hR d2 L N2 hp2 hn2 hL0 hx2
  have hd3 : (ρ (UE.log a2))′ = aeval x (toPoly N3) / aeval x (toPoly L) := by
    rw [← hn3]
    exact S3.cert_deriv hC x ρ hx g hR d3 L N3 hp3
      (by rw [show primNode d3.1 d3.2.1 = UE.log a2 from hn3]; exact hlog) hL0 hx3
  -- the roots
  have hprim : ∀ (b : Bool) (u : UE), isRootN (primNode b u) = false := by
    intro b u; cases b <;> rfl
  set Rf : Finset E := ((e₀.nodes.filter isRootN).map ρ).toFinset with hRf
  set A : IntermediateField Kc E := adjoin Kc ({x, ρ n1, ρ n2} : Set E) with hA
  have hxA : x ∈ A := subset_adjoin Kc _ (by simp)
  have hRf : ∀ r ∈ Rf, ∃ n : ℕ, 0 < n ∧ r ^ n ∈ A := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    obtain ⟨hm, hmr⟩ := List.mem_filter.mp hm
    have hmg := he0g m hm
    have hok := hnok m hm
    unfold nodeOK at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with (((h1 | h1) | h1) | h1) | h1
    · rw [h1, hn1def, hprim] at hmr; cases hmr
    · rw [h1, hn2def, hprim] at hmr; cases hmr
    · rw [h1, hn3def, hprim] at hmr; cases hmr
    · exact ⟨1, one_pos, by rw [pow_one]; exact hrangeM A _ (hcst m hmg h1)⟩
    · cases m with
      | root k b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h1
        obtain ⟨hk, hb⟩ := h1
        refine ⟨k, hk, ?_⟩
        rw [hR.1 k b hmg]
        refine UE.val_mem_of_nodes x ρ A hxA b fun s hs ↦ ?_
        rcases hb s hs with (h2 | h2) | ⟨h2, h3⟩
        · rw [h2]; exact subset_adjoin Kc _ (by simp)
        · rw [h2]; exact subset_adjoin Kc _ (by simp)
        · exact hrangeM A _ (hcst s h3 h2)
      | _ => simp at h1
  -- `y ∉ N`
  have hny : ρ yN ∉ adjoin Kc (insert x (ρ '' {s | s ∈ e₀.nodes})) := by
    intro hyN'
    refine QKC.y_not_mem hC hconst x (ρ n1) (ρ n2) (ρ (UE.log a2)) hx (toPoly L) (toPoly N1)
      (toPoly N2) (toPoly N3) hsqL (degree_lt_of_trim_length_lt hl1)
      (degree_lt_of_trim_length_lt hl2) (degree_lt_of_trim_length_lt hl3) hd1 hd2 hd3
      i.1 i.2.1 i.2.2 (by rw [S3.det3c_eq]; exact hdet) Rf hRf (ρ yN) hy2 ?_
    refine adjoin_le_iff.mpr ?_ hyN'
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · have hmg := he0g m hm
      have hok := hnok m hm
      unfold nodeOK at hok
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with (((h1 | h1) | h1) | h1) | h1
      · rw [h1]; exact subset_adjoin Kc _ (by simp)
      · rw [h1]; exact subset_adjoin Kc _ (by simp)
      · rw [h1, hn3]; exact subset_adjoin Kc _ (by simp)
      · exact hrangeM _ _ (hcst m hmg h1)
      · have hmr : isRootN m = true := by
          cases m with
          | root k b => rfl
          | _ => simp at h1
        exact subset_adjoin Kc _ (Or.inr (List.mem_toFinset.mpr
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, hmr⟩))))
  refine quadG_spec U e₀ W false hD rfl hrp hC hconst x ρ hx hRe0 hU0 hW0 (ρ yN)
    (ρ (UE.log a2)) (subset_adjoin Kc _ (Or.inr ⟨_, hlog0, rfl⟩)) hy2 hny ?_
  intro z
  refine adjoin_le_iff.mpr ?_ (hG z)
  rintro w (rfl | ⟨m, hm, rfl⟩)
  · exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
  · by_cases hmy : m = yN
    · rw [hmy]; exact subset_adjoin Kc _ (Or.inl rfl)
    · exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨m, hRl0 m hm hmy, rfl⟩))

/-! ### The deciders -/

def isLogRoot : UE → Option UE
  | .root 2 (.log a) => some a
  | _ => none

/-- One square root `√(log a₂)`: the split, the certificate, `D` on `U`. -/
def qkTry (D : UE → Option Bool) (g a2 : UE) : Option Bool := do
  let yN := UE.root 2 (UE.log a2)
  let r ← ysplit yN (UE.log a2) g
  let U := r.1.getD (.cst 0)
  let W := r.2.getD (.cst 0)
  let prims := g.nodes.eraseDups.filter fun n ↦ match n with
    | .atan _ => true
    | .log b => decide (b ≠ a2) && !cstX n
    | _ => false
  if prims.length ≠ 2 then none else
  let n1 ← prims.head?
  let n2 ← prims.getLast?
  let d1 ← S3.primData n1
  let d2 ← S3.primData n2
  let d3 ← S3.primData (UE.log a2)
  let r1 := S3.lowest d1.2.2.1 d1.2.2.2
  let r2 := S3.lowest d2.2.2.1 d2.2.2.2
  let r3 := S3.lowest d3.2.2.1 d3.2.2.2
  let L := S3.lcmC (S3.lcmC r1.2 r2.2) r3.2
  let N1 := trim (CPoly.mul r1.1 (S3.quoC L r1.2))
  let N2 := trim (CPoly.mul r2.1 (S3.quoC L r2.2))
  let N3 := trim (CPoly.mul r3.1 (S3.quoC L r3.2))
  let i ← S3.minor N1 N2 N3 (trim L).length
  if qkCore g a2 U W d1 d2 d3 L N1 N2 N3 i then
    match D U with
    | some false => some false
    | _ => none
  else none

lemma qkTry_ok (D : UE → Option Bool) (hD : UOK D) (a2 : UE) : UOK (fun g ↦ qkTry D g a2) := by
  intro g ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  simp only [qkTry] at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hlen
  obtain ⟨n1, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n2, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d1, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d2, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d3, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  split at h
  · next hDU =>
    obtain rfl := (Option.some.inj h).symm
    simp only [Bool.false_eq_true, false_iff]
    exact qkCore_spec g a2 _ _ d1 d2 d3 _ _ _ _ i hc D hD hDU hC hconst x ρ hx hR hG
  · cases h

/-- **The square roots of logarithms**, each tried as `y`. -/
def qkD (D : UE → Option Bool) (g : UE) : Option Bool :=
  (g.nodes.eraseDups.filterMap isLogRoot).findSome? (qkTry D g)

lemma qkD_ok (D : UE → Option Bool) (hD : UOK D) : UOK (qkD D) := by
  intro g ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  obtain ⟨a2, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact qkTry_ok D hD a2 g ans h K' F' hC hconst x ρ hx hR hG

/-- `D` on `U`: `uDecideS` with the mode's search. -/
def qkU (srch : UE → (α : Type) → (UCert → Option α) → Option α) (U : UE) : Option Bool :=
  uDecideS (srch U) U

lemma qkU_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (qkU srch) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec _ e ans h hC hconst x ρ hx hR hG

/-- `qkD` after the conic on a line and the radicals normalized. -/
def qkD₁ (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  asnDC (RNG.rnRun (dzRun (qkD (qkU srch)))) e

lemma qkD₁_ok (srch : UE → (α : Type) → (UCert → Option α) → Option α) : UOK (qkD₁ srch) :=
  asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ (qkD_ok _ (qkU_ok srch))))

/-- **`qkD₁` after the real branch** of the plan of `brFind`, else directly. -/
def qkB (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun (qkD₁ srch) pl e
  | none => qkD₁ srch e

/-- **`qkB` is correct**, under `RealBranch` for the plan of `brFind`. -/
theorem qkB_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) (ans : Bool)
    (h : qkB srch e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB1 : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold qkB at h
  split at h
  next pl hpl => exact brRun_spec _ (qkD₁_ok srch) pl e ans h hC hconst x ρ hx hR hG (hB1 pl hpl)
  next => exact qkD₁_ok srch e ans h K' F' hC hconst x ρ hx hR hG

/-- **When to try `qkB`** (the tool's choice): two square roots of logarithms, an arcsine, no
exponential. -/
def qkGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide (2 ≤ (ns.filterMap isLogRoot).length) &&
  (ns.any fun n ↦ match n with
    | .atan a => a.nodes.any fun m ↦ match m with
      | .root 2 _ => true
      | _ => false
    | _ => false) &&
  !(ns.any fun n ↦ match n with
    | .exp _ => true
    | _ => false)

end QK

end Uni
