import RischTragerBronstein.Mixed.Tan4HermRoute
import RischTragerBronstein.Mixed.Tan4Pt
import RischTragerBronstein.Mixed.Tan4LogRoute

/-!
# Two arguments in a denominator: the residue read at a point (a119)

The route of a114 (`t4SumH`) with a first attempt whose *not elementary* side is the certificate
of `Tan4Pt` (`hTestP`: the Hermite chains, then the residue test of the last remainder read at
the point of `t4Pt` or at a second point, `t4_notP`), for every summand of shape `τ₂ᵏ sdᵐ`,
`1 ≤ m ≤ 2`, `1 ≤ deg sd ≤ 4` (simple poles included; `sd` a factor of a denominator or a whole
denominator); the *elementary* side as in a114 (`hTestE`, `t4_elH`) when some `m = 2`.

* `hShapeP`, `hDecP` (`hDecP_false` ⇒ `hTestP`, `hDecP_true` ⇒ `hTestE`); `t4PairP`,
  `t4PairP_spec`; `t4DecideP`, `t4DecideP_ok`;
* `dXP`: `t4DecideL` (several logarithms, `Tan4LogRoute`) and `t4DecideP` in the order of the
  multiplicities (`shOrd`), `dXH` only without a shape, nothing but `t4DecideL` for `m ≥ 3`;
  `t4SumP` (= `t4SumH` with `dXP`), `t4SumP_ok`; `tDecideT4P = runTrigN t4SumP`,
  `tDecideT4P_spec`, `tDecideT4P_tok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open CPoly GenAnti Differential.T4 UE Biquad GPoly T4S PtEv

section DecP

variable [Fact (Irreducible (toPoly fIae))]

/-- The candidates for `sd` (not trusted): the factors of the denominators with `τ₂`
(`hDens`), then the whole denominators with `τ₂`. -/
def hDensP (tf : ME) : List ME :=
  (hDens tf ++ ((t4InvArgs tf).filter fun D ↦ meHas 4 D && !meMono D)).dedup

/-- **The factor `sd` and the shapes of the summands** (not trusted): `1 ≤ deg sd ≤ 4`, every
summand of shape `τ₂ᵏ sdᵐ`, `1 ≤ m ≤ 4`. -/
def hShapeP (pq : CPoly ℚ) (tb₁ tf : ME) :
    Option (GPoly (GFrac (GFrac (GFrac (NFC.NF fIae)))) × List (ℕ × ℕ)) :=
  let O := O3 iRf pq tb₁
  (hDensP tf).firstM fun Dc ↦
    let n := trim O (rdC O (atP iRf pq tb₁) (cstP iRf pq tb₁) Dc).1
    let sd := n.drop (n.takeWhile O.isZero).length
    let ds := sd.length - 1
    if ds = 0 || 4 < ds then none
    else ((meAdds tf).mapM (hShape1 pq tb₁ sd)).bind fun sh ↦ some (sd, sh)

/-- **The residue at a point, then the elementary side of a114**: the steps of every summand
(`hFind`), the sum of the last remainders (`hPreT`), *not elementary* by `hTestP` (the point of
`t4Pt`), *elementary* by a candidate of `hECands` (some `m = 2`); nothing when some `m ≥ 3`. -/
def hDecP (a1T tb₁ tb₂ : ME) (pq : CPoly ℚ) (tf : ME) : Option Bool :=
  (hShapeP pq tb₁ tf).bind fun sh ↦
    if sh.2.any (fun p ↦ decide (3 ≤ p.2)) then none else
    let sd := sh.1
    let O := O3 iRf pq tb₁
    let w := w4 iRf pq tb₁ tb₂
    let K := hKof sh.2
    let ds := hDsOf pq tb₁ tb₂ tf sh
    let r := hPreT iRf pq tb₁ tb₂ tf sd K ds
    let pt := t4Pt a1T tb₁ tb₂
    if r.2.2 && (ptW iRf pq tb₁ tb₂ (pt.1 0) (pt.1 1) (pt.1 2) r.1 r.2.1 K sd ||
        ptW iRf pq tb₁ tb₂ (NFC.mk fIae [5/11]) (NFC.mk fIae [7/4]) (NFC.mk fIae [3/5, 2/7]) r.1
          r.2.1 K sd) then some false
    else if sh.2.any (fun p ↦ decide (2 ≤ p.2)) && r.2.2 && !isZero O sd &&
        (hECands a1T tb₁ tb₂ pq tf sd K r).any (fun c ↦
          O.isZero (O.deriv (c.1.comp O (at3 iRf pq))) &&
            remLogOK O w r.1 r.2.1 K sd (c.1.comp O (at3 iRf pq)) c.2.1 c.2.2) then some true
    else none

lemma hDecP_true (a1T tb₁ tb₂ : ME) (pq : CPoly ℚ) (tf : ME)
    (h : hDecP a1T tb₁ tb₂ pq tf = some true) :
    ∃ sd K ds c0 Pn Pd, hTestE iRf pq tb₁ tb₂ tf sd K ds c0 Pn Pd = true := by
  unfold hDecP at h
  obtain ⟨sh, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with h0 h1 h2 <;> try cases h
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨⟨-, hr⟩, hsd⟩, hany⟩ := h2
  obtain ⟨c, -, hc⟩ := List.any_eq_true.mp hany
  refine ⟨sh.1, hKof sh.2, hDsOf pq tb₁ tb₂ tf sh, c.1, c.2.1, c.2.2, ?_⟩
  simp only [hTestE, Bool.and_eq_true]
  simp only [Bool.and_eq_true] at hc
  exact ⟨⟨⟨hr, hsd⟩, hc.1⟩, hc.2⟩

lemma hDecP_false (a1T tb₁ tb₂ : ME) (pq : CPoly ℚ) (tf : ME)
    (h : hDecP a1T tb₁ tb₂ pq tf = some false) :
    ∃ ds sd K x0 v0 t0, hTestP iRf pq tb₁ tb₂ tf ds sd K x0 v0 t0 = true := by
  unfold hDecP at h
  obtain ⟨sh, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with h0 h1 h2 <;> try cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
  obtain ⟨hr, ha | hb⟩ := h1
  · exact ⟨hDsOf pq tb₁ tb₂ tf sh, sh.1, hKof sh.2, _, _, _, by
      simp only [hTestP, Bool.and_eq_true]; exact ⟨hr, ha⟩⟩
  · exact ⟨hDsOf pq tb₁ tb₂ tf sh, sh.1, hKof sh.2, _, _, _, by
      simp only [hTestP, Bool.and_eq_true]; exact ⟨hr, hb⟩⟩

/-- The shape exists for the order `n₁`, `n₂` (not trusted; then the other order is not tried). -/
def hHasP (a1 n₁ n₂ e : UE) : Bool :=
  ((polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (toME2 (.exp a1) r₁).bind fun tb₁ ↦
    (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦ hShapeP pq tb₁ tf).isSome

end DecP

/-- `hHasP` (with the irreducibility of `X² + 1`). -/
def hHasPT (a1 n₁ n₂ e : UE) : Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    hHasP a1 n₁ n₂ e
  else false

/-- **The residue at a point**: the reading of `t4PairX`, then `hDecP`. -/
def t4PairP (a1 n₁ n₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (kArg n₂).bind fun r₂ ↦
    (rd2 (.exp a1) r₁).bind fun l₁ ↦ (rd2 (.exp a1) r₂).bind fun l₂ ↦
    (toME2 (.exp a1) r₁).bind fun tb₁ ↦ (toME2 (.exp a1) r₂).bind fun tb₂ ↦
    (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦
      if !CPoly.isZero (CPoly.deriv pq) &&
          indOK (dVx (CPoly.deriv pq) 0 l₁) (dVx (CPoly.deriv pq) 0 l₂) then
        hDecP ((toME2 (.exp a1) a1).getD (.cst 0)) tb₁ tb₂ pq tf
      else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the values of the nodes, then `t4_notP` / `t4_elH`
theorem t4PairP_spec (a1 n₁ n₂ e : UE) (ans : Bool)
    (h : t4PairP a1 n₁ n₂ e = some ans)
    (hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s = n₁ ∨ s = n₂)
    (hκm : UT.kap ∈ e.nodes) (hbm : UE.exp a1 ∈ e.nodes) (h1m : n₁ ∈ e.nodes)
    (h2m : n₂ ∈ e.nodes) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [t4PairP, dif_neg hf] at h
    cases h
  rw [t4PairP, dif_pos hf] at h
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
  cases ans
  · refine ⟨fun h0 ↦ Bool.noConfusion h0, fun hE ↦ ?_⟩
    obtain ⟨ss, sd, K, x0, v0, t0, hN⟩ := hDecP_false _ _ _ _ _ h
    rw [← hval] at hE
    exact absurd hE (t4_notP ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) gen tf ss sd K x0 v0 t0 hN)
  · obtain ⟨sd, k, ss, c0, Pn, Pd, hT⟩ := hDecP_true _ _ _ _ _ h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [← hval]
    exact t4_elH ι hιc iRf x (ρ UT.kap) hx hιg hκ2 pq hpq0 (ρ (.exp a1)) hv0 hv l₁ l₂
      (ρ n₁) (ρ n₂) ht₁0 ht₂0 ht₁ ht₂ hcert tb₁ tb₂ (hb r₁ tb₁ l₁ htb₁ hl₁)
      (hb r₂ tb₂ l₂ htb₂ hl₂) tf sd k ss c0 Pn Pd hT

end Spec

/-- **Both orders**: `t4PairP` with `τ₂ = n₂` on top, then with `τ₂ = n₁` (only when the first
order has no shape). -/
def t4DecideP (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        (t4PairP a1 n₁ n₂ e).orElse fun _ ↦
          if hHasPT a1 n₁ n₂ e then none else t4PairP a1 n₂ n₁ e
      else none
    | _ => none
  | _ => none

section SpecP2

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`t4DecideP` is correct** (the shape of `uDecideS_spec`). -/
theorem t4DecideP_spec (e : UE) (ans : Bool) (h : t4DecideP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold t4DecideP at h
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
      · exact t4PairP_spec a1 n₁ n₂ e ans h hnodes hκm hbm h1m h2m hC x ρ hx hR hG
      · split_ifs at h
        exact t4PairP_spec a1 n₂ n₁ e ans h (fun s hs ↦ by
            rcases hnodes s hs with h' | h' | h' | h' <;> tauto) hκm hbm h2m h1m hC x ρ hx hR hG
    · cases h
  · cases h

end SpecP2

theorem t4DecideP_ok : UOK t4DecideP :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    t4DecideP_spec e₀ ans h hC x ρ hx hR hG

/-- The multiplicities of the shape of `hShapeP` in the order `n₁`, `n₂` (not trusted). -/
def hShP (a1 n₁ n₂ e : UE) : Option (List (ℕ × ℕ)) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (polyOf a1).bind fun pq ↦ (kArg n₁).bind fun r₁ ↦ (toME2 (.exp a1) r₁).bind fun tb₁ ↦
      (toME4 (.exp a1) n₁ n₂ e).bind fun tf ↦ (hShapeP pq tb₁ tf).map Prod.snd
  else none

/-- The shape of `hShapeP` in the first order, else in the second (not trusted). -/
def shOrd (e : UE) : Option (List (ℕ × ℕ)) :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] => (hShP a1 n₁ n₂ e).orElse fun _ ↦ hShP a1 n₂ n₁ e
    | _ => none
  | _ => none

/-- **A group with a denominator**: without a shape of `hShapeP`, the logarithms read at points
(`t4DecideL`), the residue at a point (`t4DecideP`), then `dXH`; with a shape (`t4DecideP` reads
the residue, so the search of `dXH` is not tried: a constant residue there is a constant residue
for the search too): a multiplicity `m ≥ 3`, only `t4DecideL` (the Hermite chains cost a
minute); `m = 2`, `t4DecideP` (with its elementary side), then `t4DecideL`; `m = 1`, `t4DecideL`,
then `t4DecideP`. -/
def dXP (e : UE) : Option Bool :=
  match shOrd e with
  | none => ((t4DecideL e).orElse fun _ ↦ t4DecideP e).orElse fun _ ↦ dXH e
  | some sh =>
    if sh.any (fun p ↦ decide (3 ≤ p.2)) then t4DecideL e
    else if sh.any (fun p ↦ decide (2 ≤ p.2)) then (t4DecideP e).orElse fun _ ↦ t4DecideL e
    else (t4DecideL e).orElse fun _ ↦ t4DecideP e

theorem dXP_ok : UOK dXP := by
  intro e ans h
  unfold dXP at h
  split at h
  · exact ((t4DecideL_ok.orElse t4DecideP_ok).orElse dXH_ok) e ans h
  · split_ifs at h
    · exact t4DecideL_ok e ans h
    · exact (t4DecideP_ok.orElse t4DecideL_ok) e ans h
    · exact (t4DecideL_ok.orElse t4DecideP_ok) e ans h

/-- **One part**: `dXP` with a denominator in the two exponentials, `t4Rest` without. -/
def partDecP (n₁ n₂ P : UE) : Option Bool :=
  if (dkeyH n₁ n₂ P).isEmpty then t4Rest P else dXP P

theorem partDecP_ok (n₁ n₂ : UE) : UOK (partDecP n₁ n₂) := by
  intro e ans h
  unfold partDecP at h
  split_ifs at h
  · exact t4Rest_ok e ans h
  · exact dXP_ok e ans h

/-- **Sums with two arguments in a denominator, repeated factors**: `t4Sum` with the key `dkeyH`
and the groups decided by `dXP` (`t4DecideX`, then Hermite reduction). -/
def t4SumP (e : UE) : Option Bool :=
  match baseNodes e with
  | [.exp a1] =>
    match xbNs a1 e with
    | [n₁, n₂] =>
      if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
            decide (s = n₁) || decide (s = n₂)) &&
          decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) then
        let gs := grpF (dkeyH n₁ n₂) (adds e).length (adds e)
        if gs.length ≤ 1 then dXP e
        else
          let rs := gs.map fun g ↦ partDecP n₁ n₂ (.add (sumT4 g) (zsum [UT.kap, UE.exp a1, n₁, n₂]))
          (rs.foldr comb2 (some true)).orElse fun _ ↦
            if rs.contains (some false) && wholeOKH n₁ n₂ e then dXP e else none
      else none
    | _ => none
  | _ => none

set_option maxHeartbeats 1600000 in
-- the parts: their nodes, their values, `combL_spec`
theorem t4SumP_ok : UOK t4SumP := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold t4SumP at h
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
      set pad := zsum [UT.kap, UE.exp a1, n₁, n₂] with hpad
      have hpadm : ∀ n ∈ [UT.kap, UE.exp a1, n₁, n₂], n ∈ e.nodes := by
        intro n hn
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> assumption
      set gs := grpF (dkeyH n₁ n₂) (adds e).length (adds e) with hgs
      have hparts : (gs.map fun g ↦ partDecP n₁ n₂ (.add (sumT4 g) pad)).foldr comb2 (some true) =
          some ans → (ans = true ↔ HasElementaryIntegral (UE.val x ρ e)) := by
        intro h
        have hsub : ∀ g ∈ gs, ∀ s ∈ (UE.add (sumT4 g) pad).nodes, s ∈ e.nodes := by
          intro g hg s hs
          rcases List.mem_append.mp hs with hs | hs
          · obtain ⟨t, ht, hst⟩ := sumT4_nodes g s hs
            exact adds_nodes e t (grpF_mem _ _ _ g hg t ht) s hst
          · obtain ⟨n, hn, hsn⟩ := zsum_nodes _ s hs
            exact nodes_closed e n (hpadm n hn) s hsn
        have hsup : ∀ g ∈ gs, ∀ s ∈ e.nodes, s ∈ (UE.add (sumT4 g) pad).nodes := by
          intro g _ s hs
          refine List.mem_append_right _ (mem_zsum_nodes _ s ?_ s (self_mem_nodesU e s hs))
          rcases hnodes s hs with rfl | rfl | rfl | rfl <;> simp
        set l : List (Option Bool × F') := gs.map fun g ↦
          (partDecP n₁ n₂ (.add (sumT4 g) pad), UE.val x ρ (sumT4 g)) with hl
        have hfst : l.map Prod.fst =
            gs.map fun g ↦ partDecP n₁ n₂ (.add (sumT4 g) pad) := by
          rw [hl, List.map_map]
          rfl
        have hsnd : (l.map Prod.snd).sum = UE.val x ρ e := by
          rw [hl, List.map_map, ← adds_val x ρ e,
            ← grpF_sum (UE.val x ρ) (dkeyH n₁ n₂) (adds e).length (adds e)]
          congr 1
          refine List.map_congr_left fun g _ ↦ ?_
          simp only [Function.comp_apply, sumT4_val]
        rw [← hfst] at h
        rw [← hsnd]
        refine combL_spec l ans h ?_
        intro p hp b hb
        rw [hl, List.mem_map] at hp
        obtain ⟨g, hg, rfl⟩ := hp
        have hv : UE.val x ρ (.add (sumT4 g) pad) = UE.val x ρ (sumT4 g) := by
          rw [UE.val, hpad, zsum_val, add_zero]
        rw [← hv]
        exact partDecP_ok n₁ n₂ _ b hb K' F' hC hconst x ρ hx
          (realizes_mono (hsub g hg) hR) (gen_sub hG (hsup g hg))
      dsimp only at h
      split_ifs at h with hlen hc
      · exact dXP_ok e ans h K' F' hC hconst x ρ hx hR hG
      · rcases orElse_some_T h with h | h
        · exact hparts h
        · exact dXP_ok e ans h K' F' hC hconst x ρ hx hR hG
      · rcases orElse_some_T h with h | h
        · exact hparts h
        · cases h
    · cases h
  · cases h

/-- `runTrigN` with `t4SumP`. -/
def tDecideT4P (bs : List UE) (e : UTN) : Option Bool := runTrigN t4SumP bs e

section SpecP

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Sines and cosines of two arguments in a denominator, repeated factors**: an answer of
`tDecideT4P` is the decision, in every differential field generated over its constants by `x`,
the values `S j`, `C j` of the sines and the cosines of the arguments `bⱼ`
(`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values of the other nodes. -/
theorem tDecideT4P_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideT4P bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : UE.Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec t4SumP t4SumP_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end SpecP

theorem tDecideT4P_tok : TOK tDecideT4P :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideT4P_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
