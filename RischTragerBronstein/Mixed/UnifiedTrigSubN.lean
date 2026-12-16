import RischTragerBronstein.Mixed.UnifiedTrigRtN
import RischTragerBronstein.Mixed.UnifiedSubst
import RischTragerBronstein.Mixed.UnifiedTrigDep
import RischTragerBronstein.Mixed.UnifiedExpPolyParam
import RischTragerBronstein.Mixed.UnifiedExpSumBase2
import RischTragerBronstein.Mixed.Tan4Split

/-!
# Sines and cosines of arguments of different kinds: a change of variable before the deciders

`sin(x) sin(√x)`, `cos(x) tan(√x)`, `cos(x)/sin(√x)`: the arguments `x` and `√x` are of
different kinds, and no decider of several arguments takes both. With `w = root(x, k)` as the
variable (`x = wᵏ`, `dx = k w^{k−1} dw`) the arguments become `w²`, `w` (polynomials) and the
deciders of several polynomial arguments (`tDecideN`, …) answer. Likewise `sin(log x) cos x`:
with `u = log x` (`x = eᵘ`, `dx = eᵘ du`) the arguments are `u` and `eᵘ`, the shape of
`tDecideEH`.

* `rtSigU k`: the reading of an expression of `UTN` in `w = root(x, k)` (`rtSigN` on the parts
  without sine and cosine and on the arguments); **`rtSubK_tok`**: for a decision function `T`
  correct in the sense of `TOK`, `rtSubK T k` (the factor `k w^{k−1}`, the arguments read) is
  correct in the sense of `TOK` — the same field and the same `Sⱼ`, `Cⱼ`, the derivation
  `k w^{k−1} d/dx` (`hasElementaryIntegral_rescale_iff`); the proof of `tDecideRtG_spec` for
  several arguments.
* `lgSubT T` (`u = log x`, `sigL`, the factor `exp u = x`); **`lgSubT_tok`**: the proof of
  `logSub_spec` for several arguments.
* `subTS`: `tDecideN`, `tDecideEH`, `tDecideXPP`, `tDecideXBC2`, `tDecideNA`, `tDecideEHA`,
  `tDecideT4R` in turn (`subTS_tok`); `tDecideSubR` (the roots `root(x, k)` of the expression,
  in turn) and `tDecideSubL`, correct in the sense of `TOK` (`tDecideSubR_tok`, `tDecideSubL_tok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-! ### The variable `w = root(x, k)` -/

/-- The reading of an expression with sines and cosines in `w = root(x, k)`. -/
def rtSigU (k : ℕ) : UTN → Option UTN
  | .u e => (rtSigN k e).map .u
  | .add a b => (rtSigU k a).bind fun a' ↦ (rtSigU k b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigU k a).bind fun a' ↦ (rtSigU k b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigU k a).map .neg
  | .inv a => (rtSigU k a).map .inv
  | .sinK j l => some (.sinK j l)
  | .cosK j l => some (.cosK j l)

lemma rtSigU_core (k : ℕ) : ∀ (e e' : UTN), rtSigU k e = some e' →
    rtSigN k e.core = some e'.core
  | .u m, e', h => by
    simp only [rtSigU] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hm
  | .add a b, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UTN.core, rtSigN, rtSigU_core k a a' ha, rtSigU_core k b b' hb]
  | .mul a b, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UTN.core, rtSigN, rtSigU_core k a a' ha, rtSigU_core k b b' hb]
  | .neg a, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigU_core k a a' ha
  | .inv a, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigU_core k a a' ha
  | .sinK j l, e', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j l, e', h => by
    obtain rfl := Option.some.inj h
    rfl

lemma rtSigU_idx (k n : ℕ) : ∀ (e e' : UTN), rtSigU k e = some e' →
    e'.idxOK n = e.idxOK n
  | .u m, e', h => by
    simp only [rtSigU] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | .add a b, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UTN.idxOK, rtSigU_idx k n a a' ha, rtSigU_idx k n b b' hb]
  | .mul a b, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UTN.idxOK, rtSigU_idx k n a a' ha, rtSigU_idx k n b b' hb]
  | .neg a, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigU_idx k n a a' ha
  | .inv a, e', h => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigU_idx k n a a' ha
  | .sinK j l, e', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j l, e', h => by
    obtain rfl := Option.some.inj h
    rfl

lemma rtSig_sumL (k : ℕ) : ∀ (bs bs' : List UE), bs.mapM (rtSigN k) = some bs' →
    rtSigN k (UTN.sumL bs) = some (UTN.sumL bs')
  | [], bs', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | b :: bs, bs', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp [UTN.sumL, rtSigN, hb, rtSig_sumL k bs r' hr]

lemma rtSig_len (k : ℕ) : ∀ (bs bs' : List UE), bs.mapM (rtSigN k) = some bs' →
    bs'.length = bs.length
  | [], bs', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | b :: bs, bs', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp [rtSig_len k bs r' hr]

lemma rtSig_arg (k : ℕ) : ∀ (bs bs' : List UE), bs.mapM (rtSigN k) = some bs' →
    ∀ j < bs.length, rtSigN k (UTN.arg bs j) = some (UTN.arg bs' j)
  | [], bs', h, j, hj => by simp at hj
  | b :: bs, bs', h, j, hj => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    cases j with
    | zero => exact hb
    | succ j =>
      exact rtSig_arg k bs r' hr j (by simpa using hj)

section Val

variable {E : Type*} [Field E] (k : ℕ) (x w : E) (ρ ρ' : UE → E)

lemma rtSigU_val (S C : ℕ → E) (hw : w ^ k = x) (hρ : ρ (.root k .x) = w) :
    ∀ (e e' : UTN), rtSigU k e = some e' →
      (∀ n ∈ e.core.nodes, n ≠ .root k .x → ∀ n', rtSigN k n = some n' → ρ' n' = ρ n) →
      e'.val w ρ' S C = e.val x ρ S C
  | .u m, e', h, hn => by
    simp only [rtSigU] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigN_val k x w ρ ρ' hw hρ m m' hm hn
  | .add a b, e', h, hn => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val,
      rtSigU_val S C hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigU_val S C hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, e', h, hn => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val,
      rtSigU_val S C hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigU_val S C hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, e', h, hn => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val, rtSigU_val S C hw hρ a a' ha hn]
  | .inv a, e', h, hn => by
    simp only [rtSigU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val, rtSigU_val S C hw hρ a a' ha hn]
  | .sinK j l, e', h, _ => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j l, e', h, _ => by
    obtain rfl := Option.some.inj h
    rfl

end Val

/-- **The decision with `w = root(x, k)` as the variable**, by a decision function `T` of
expressions with the sines and the cosines of several arguments: the arguments and the parts
read in `w`, the integrand multiplied by `k w^{k−1}`. -/
def rtSubK (T : List UE → UTN → Option Bool) (k : ℕ) (bs : List UE) (e : UTN) : Option Bool :=
  (bs.mapM (rtSigN k)).bind fun bs' ↦
    (rtSigU k e).bind fun e' ↦
      if rtOK k (e.shadow bs).nodes then T bs' (UTN.mul (.u (rtFac k)) e') else none

set_option maxHeartbeats 3200000 in
-- the same field, the derivation rescaled
/-- **`rtSubK T k` is correct** for `T` correct (`TOK`). -/
theorem rtSubK_tok (T : List UE → UTN → Option Bool) (hT : TOK T) (k : ℕ) :
    TOK (rtSubK T k) := by
  intro bs e ans h Kc E _ _ _ _ dE _ _ _ hC x ρ S C hx hR hS hCd hSC hG
  classical
  unfold rtSubK at h
  obtain ⟨bs', hbs', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [rtOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hk, hroot⟩, hinj⟩ := hchk
  obtain ⟨w, hwd⟩ : ∃ w : E, w = ρ (.root k .x) := ⟨_, rfl⟩
  have hw : w ^ k = x := by rw [hwd]; exact hR.1 k .x hroot
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx; exact zero_ne_one hx
  have hw0 : w ≠ 0 := fun h0 ↦ hx0 (by rw [← hw, h0, zero_pow (Nat.pos_iff_ne_zero.mp hk)])
  obtain ⟨c, hc⟩ : ∃ c : E, c = (k : E) * w ^ (k - 1) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)) (pow_ne_zero _ hw0)
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hw1 : (rescale dE c).deriv w = 1 := by
    have h1 : (w ^ k)′ = 1 := by rw [hw, hx]
    rw [Derivation.leibniz_pow] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    rw [hd, hc]
    linear_combination h1
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = rtRho k (e.shadow bs).nodes ρ := ⟨_, rfl⟩
  have hρn : ∀ n ∈ (e.shadow bs).nodes, n ≠ .root k .x → ∀ n', rtSigN k n = some n' →
      ρ' n' = ρ n := by
    rw [hρ']
    exact rtRho_spec k _ ρ hinj
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ (e.shadow bs).nodes) → ∀ m',
      rtSigN k m = some m' → UE.val w ρ' m' = UE.val x ρ m := fun m hm m' hs ↦
    rtSigN_val k x w ρ ρ' hw hwd.symm m m' hs fun n hn ↦ hρn n (hm n hn)
  have hlen := rtSig_len k bs bs' hbs'
  have hvb : ∀ j < bs.length, UE.val w ρ' (UTN.arg bs' j) = UE.val x ρ (UTN.arg bs j) :=
    fun j hj ↦ hvsub _ (fun s hs ↦ List.mem_append_left _
      (UTN.nodes_sumL bs _ (UTN.arg_mem bs j hj) s hs)) _ (rtSig_arg k bs bs' hbs' j hj)
  have hve : e'.val w ρ' S C = e.val x ρ S C :=
    rtSigU_val k x w ρ ρ' S C hw hwd.symm e e' he' fun n hn ↦
      hρn n (List.mem_append_right _ hn)
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) →
      f a ∈ (e.shadow bs).nodes →
      ∀ s ∈ a.nodes, s ∈ (e.shadow bs).nodes := fun f a hf hn s hs ↦
    nodes_sub _ _ hn s (hf s hs)
  have hsig : rtSigN k (e.shadow bs) = some (e'.shadow bs') := by
    simp [UTN.shadow, rtSigN, rtSig_sumL k bs bs' hbs', rtSigU_core k e e' he']
  obtain ⟨e'', he''⟩ : ∃ e'' : UTN, e'' = UTN.mul (.u (rtFac k)) e' := ⟨_, rfl⟩
  rw [← he''] at h
  have hsh : (e''.shadow bs').nodes = (e'.shadow bs').nodes := by
    rw [he'']
    simp [UTN.shadow, UTN.core, UE.nodes, rtFac, pw_x_nodes]
  have hback : ∀ n' ∈ (e''.shadow bs').nodes,
      ∃ n ∈ (e.shadow bs).nodes, n ≠ .root k .x ∧ rtSigN k n = some n' :=
    fun n' hn' ↦ by
      rw [hsh] at hn'
      exact rtSigN_nodes k _ _ hsig n' hn'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ' (e''.shadow bs') := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀, -⟩ := rtSigN_root hk hsn
      rw [hρn _ hn hnr _ hsn, hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀]
      exact hRr j a hn
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_exp hk hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_log hk hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_atan hk hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_log hk hsn
      obtain rfl := rtSigN_cst hk ha₀
      rw [hρn _ hn hnr _ hsn]
      exact hRt q hn hq P hP
  have key := @hT bs' e'' ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC w ρ' S C hw1 hR'
    (fun j hj ↦ by
      rw [hlen] at hj
      change c * (S j)′ = (rescale dE c).deriv (UE.val w ρ' (UTN.arg bs' j)) * C j
      rw [hvb j hj, hd, hS j hj]
      ring)
    (fun j hj ↦ by
      rw [hlen] at hj
      change c * (C j)′ = -((rescale dE c).deriv (UE.val w ρ' (UTN.arg bs' j)) * S j)
      rw [hvb j hj, hd, hCd j hj]
      ring)
    (fun j hj ↦ hSC j (by rwa [hlen] at hj))
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hwM : w ∈ adjoin Kc (insert w ((S '' {j | j < bs'.length} ∪
          C '' {j | j < bs'.length}) ∪ ρ' '' {s | s ∈ (e''.shadow bs').nodes})) :=
        subset_adjoin Kc _ (Set.mem_insert _ _)
      rintro v (rfl | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n, hn, rfl⟩)
      · rw [← hw]
        exact pow_mem hwM k
      · exact subset_adjoin Kc _ (Or.inr (Or.inl (Or.inl ⟨j, by
          show j < bs'.length
          rw [hlen]; exact hj, rfl⟩)))
      · exact subset_adjoin Kc _ (Or.inr (Or.inl (Or.inr ⟨j, by
          show j < bs'.length
          rw [hlen]; exact hj, rfl⟩)))
      · by_cases hnr : n = .root k .x
        · rw [hnr, ← hwd]
          exact hwM
        · obtain ⟨n', hsn, hn'⟩ := (rtSigN_nodes_fwd k _ _ hsig n hn).resolve_left hnr
          rw [← hρn n hn hnr n' hsn]
          exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', by rw [hsh]; exact hn', rfl⟩)))
  have hval : e''.val w ρ' S C = c * e.val x ρ S C := by
    rw [he'']
    simp only [UTN.val, UE.val, rtFac, val_pw, hve, hc]
    push_cast
    ring
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

/-- The orders `k` of the roots `root(x, k)` among the nodes. -/
def rootKs (ns : List UE) : List ℕ :=
  (ns.filterMap fun (n : UE) ↦
    match n with
    | .root k .x => some k
    | _ => none).eraseDups

/-- `rtSubK T k` for the orders `k` of the roots of `x` of the expression, in turn. -/
def rtSubX (T : List UE → UTN → Option Bool) (bs : List UE) (e : UTN) : Option Bool :=
  (rootKs (e.shadow bs).nodes).findSome? fun (k : ℕ) ↦ rtSubK T k bs e

theorem rtSubX_tok (T : List UE → UTN → Option Bool) (hT : TOK T) : TOK (rtSubX T) := by
  intro bs e ans h
  unfold rtSubX at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  exact rtSubK_tok T hT k bs e ans hk

/-! ### The variable `u = log x` -/

/-- `sigL` on the parts without sine and cosine. -/
def sigLU (e : UTN) : UTN := e.mapU sigL

lemma sigL_sumL : ∀ bs : List UE, sigL (UTN.sumL bs) = UTN.sumL (bs.map sigL)
  | [] => rfl
  | b :: bs => by
    change UE.add (sigL b) (sigL (UTN.sumL bs)) = UE.add (sigL b) (UTN.sumL (bs.map sigL))
    rw [sigL_sumL bs]

lemma sigL_core : ∀ e : UTN, sigL e.core = (sigLU e).core
  | .u _ => rfl
  | .add a c => by
    change UE.add (sigL a.core) (sigL c.core) = UE.add (sigLU a).core (sigLU c).core
    rw [sigL_core a, sigL_core c]
  | .mul a c => by
    change UE.mul (sigL a.core) (sigL c.core) = UE.mul (sigLU a).core (sigLU c).core
    rw [sigL_core a, sigL_core c]
  | .neg a => sigL_core a
  | .inv a => sigL_core a
  | .sinK _ _ => rfl
  | .cosK _ _ => rfl

lemma sigL_shadow (bs : List UE) (e : UTN) :
    sigL (e.shadow bs) = (sigLU e).shadow (bs.map sigL) := by
  change UE.add (sigL (UTN.sumL bs)) (sigL e.core) = UE.add (UTN.sumL (bs.map sigL)) _
  rw [sigL_sumL, sigL_core]

lemma idx_sigLU (n : ℕ) : ∀ e : UTN, (sigLU e).idxOK n = e.idxOK n
  | .u _ => rfl
  | .add a c => by simp [sigLU, UTN.mapU, UTN.idxOK] at *; rw [← sigLU, ← sigLU,
      idx_sigLU n a, idx_sigLU n c]
  | .mul a c => by simp [sigLU, UTN.mapU, UTN.idxOK] at *; rw [← sigLU, ← sigLU,
      idx_sigLU n a, idx_sigLU n c]
  | .neg a => idx_sigLU n a
  | .inv a => idx_sigLU n a
  | .sinK _ _ => rfl
  | .cosK _ _ => rfl

section ValL

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

/-- The value of the reading: `tauL ∘ sigL` is the identity on the parts. -/
lemma sigLU_val (S C : ℕ → E) : ∀ e : UTN, tauL (sigL e.core) = e.core →
    (sigLU e).val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) S C = e.val x ρ S C
  | .u m, h => by
    change UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) (sigL m) = UE.val x ρ m
    rw [val_tau x ρ, show tauL (sigL m) = m from h]
  | .add a c, h => by
    have h' : UE.add (tauL (sigL a.core)) (tauL (sigL c.core)) = UE.add a.core c.core := h
    obtain ⟨ha, hc⟩ := UE.add.inj h'
    simp only [sigLU, UTN.mapU, UTN.val] at *
    rw [← sigLU, ← sigLU, sigLU_val S C a ha, sigLU_val S C c hc]
  | .mul a c, h => by
    have h' : UE.mul (tauL (sigL a.core)) (tauL (sigL c.core)) = UE.mul a.core c.core := h
    obtain ⟨ha, hc⟩ := UE.mul.inj h'
    simp only [sigLU, UTN.mapU, UTN.val] at *
    rw [← sigLU, ← sigLU, sigLU_val S C a ha, sigLU_val S C c hc]
  | .neg a, h => by
    simp only [sigLU, UTN.mapU, UTN.val] at *
    rw [← sigLU, sigLU_val S C a h]
  | .inv a, h => by
    simp only [sigLU, UTN.mapU, UTN.val] at *
    rw [← sigLU, sigLU_val S C a h]
  | .sinK _ _, _ => rfl
  | .cosK _ _, _ => rfl

end ValL

/-- The arguments of the reading are read back. -/
lemma tau_sigL_args : ∀ bs : List UE, tauL (sigL (UTN.sumL bs)) = UTN.sumL bs →
    ∀ j < bs.length, tauL (sigL (UTN.arg bs j)) = UTN.arg bs j
  | [], _, j, hj => by simp at hj
  | b :: bs, h, j, hj => by
    have h' : UE.add (tauL (sigL b)) (tauL (sigL (UTN.sumL bs))) = UE.add b (UTN.sumL bs) := h
    obtain ⟨hb, hr⟩ := UE.add.inj h'
    cases j with
    | zero => exact hb
    | succ j => exact tau_sigL_args bs hr j (by simpa using hj)

lemma arg_map_sigL : ∀ (bs : List UE) (j : ℕ), UTN.arg (bs.map sigL) j = sigL (UTN.arg bs j)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, j + 1 => arg_map_sigL bs j

/-- **The decision with `u = log x` as the variable**: the arguments and the parts read by
`sigL`, the integrand multiplied by `exp u = x`. The reading must be faithful on the shadow and
`log x` must be a node (`logSubOK`). -/
def lgSubT (T : List UE → UTN → Option Bool) (bs : List UE) (e : UTN) : Option Bool :=
  if logSubOK (e.shadow bs) then
    T (bs.map sigL) (UTN.mul (.u (.exp .x)) (sigLU e))
  else none

set_option maxHeartbeats 3200000 in
-- the five clauses of `Realizes`, for the rescaled derivation
/-- The realization of the reading for the derivation `x d/dx` (the clauses of
`logSub_core`, without the hypothesis on the constants). -/
theorem logSub_realizes {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (hok : logSubOK e = true)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    x ≠ 0 ∧ (rescale dE x).deriv (ρ (.log .x)) = 1 ∧
      @Realizes E _ _ (rescale dE x) (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n))
        (logSubE e) := by
  simp only [logSubOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hts, hlog⟩ := hok
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  obtain ⟨hu', hx0⟩ := hRl .x hlog
  have hx0 : x ≠ 0 := hx0
  have hu1 : (ρ (.log .x))′ = 1 / x := by
    rw [hu']
    show x′ / x = 1 / x
    rw [hx]
  have hd : ∀ z : E, (rescale dE x).deriv z = x * z′ := fun z ↦ rfl
  have hB := val_tau x ρ
  have e1 : UE.val x ρ (tauL (.exp .x)) = x := by simp [tauL, UE.val]
  have hnodes : (tauL (logSubE e)).nodes = e.nodes := by
    simp [logSubE, tauL, hts, nodes]
  have hmem : ∀ n, n ∈ (logSubE e).nodes → n = .exp .x ∨ tauL n ∈ e.nodes := fun n hn ↦ by
    rw [← hnodes]
    exact UE.tau_nodes _ n hn
  refine ⟨hx0, ?_, ?_⟩
  · rw [hd, hu1]
    field_simp
  · refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · rcases hmem _ hn with h | h
      · cases h
      · have := hRr k (tauL a) h
        show ρ (.root k (tauL a)) ^ k = _
        rw [hB a]
        exact this
    · by_cases ha : a = .x
      · subst ha
        show (rescale dE x).deriv (UE.val x ρ (tauL (.exp .x))) =
            (rescale dE x).deriv (ρ (.log .x)) * UE.val x ρ (tauL (.exp .x)) ∧
          UE.val x ρ (tauL (.exp .x)) ≠ 0
        rw [e1, hd, hd, hx, hu1]
        refine ⟨?_, hx0⟩
        field_simp
      · rcases hmem _ hn with h | h
        · exact absurd (by injection h) ha
        · have e2 : tauL (.exp a) = .exp (tauL a) := by simp [tauL, ha]
          rw [e2] at h
          have := hRe (tauL a) h
          show (rescale dE x).deriv (UE.val x ρ (tauL (.exp a))) =
              (rescale dE x).deriv (UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a) *
                UE.val x ρ (tauL (.exp a)) ∧ UE.val x ρ (tauL (.exp a)) ≠ 0
          rw [e2, hB a, hd, hd]
          show x * (ρ (.exp (tauL a)))′ = x * (UE.val x ρ (tauL a))′ * ρ (.exp (tauL a)) ∧
            ρ (.exp (tauL a)) ≠ 0
          exact ⟨by rw [this.1]; ring, this.2⟩
    · rcases hmem _ hn with h | h
      · cases h
      · have := hRl (tauL a) h
        show (rescale dE x).deriv (ρ (.log (tauL a))) =
            (rescale dE x).deriv (UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a) /
              UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ∧
          UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ≠ 0
        rw [hB a, hd, hd]
        exact ⟨by rw [this.1]; ring, this.2⟩
    · rcases hmem _ hn with h | h
      · cases h
      · have := hRa (tauL a) h
        show (rescale dE x).deriv (ρ (.atan (tauL a))) =
            (rescale dE x).deriv (UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a) /
              (1 + UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ^ 2) ∧
          1 + UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ^ 2 ≠ 0
        rw [hB a, hd, hd]
        exact ⟨by rw [this.1]; ring, this.2⟩
    · rcases hmem _ hn with h | h
      · cases h
      · exact hRt c h hc P hP

set_option maxHeartbeats 3200000 in
-- the same field, the derivation `x d/dx`
/-- **`lgSubT T` is correct** for `T` correct (`TOK`). -/
theorem lgSubT_tok (T : List UE → UTN → Option Bool) (hT : TOK T) : TOK (lgSubT T) := by
  intro bs e ans h Kc E _ _ _ _ dE _ _ _ hC x ρ S C hx hR hS hCd hSC hG
  classical
  unfold lgSubT at h
  split_ifs at h with hok
  have hok' := hok
  simp only [logSubOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨hts, -⟩ := hok'
  obtain ⟨hx0, hu, hR'⟩ := logSub_realizes (Kc := Kc) (e.shadow bs) hok x ρ hx hR
  set u := ρ (.log .x) with hudef
  set ρ' : UE → E := fun n ↦ UE.val x ρ (tauL n) with hρ'def
  have hd : ∀ z : E, (rescale dE x).deriv z = x * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE x) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE x) (fun a ↦ by
      change x * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  -- the shadow of the reading
  have hsh0 : tauL (sigL (UTN.sumL bs)) = UTN.sumL bs ∧ tauL (sigL e.core) = e.core := by
    have h' : UE.add (tauL (sigL (UTN.sumL bs))) (tauL (sigL e.core)) =
        UE.add (UTN.sumL bs) e.core := hts
    exact UE.add.inj h'
  obtain ⟨e'', he''⟩ : ∃ e'' : UTN, e'' = UTN.mul (.u (.exp .x)) (sigLU e) := ⟨_, rfl⟩
  rw [← he''] at h
  have hnodes : ∀ n, n ∈ (e''.shadow (bs.map sigL)).nodes ↔ n ∈ (logSubE (e.shadow bs)).nodes := by
    intro n
    rw [he'', logSubE, sigL_shadow]
    simp only [UTN.shadow, UTN.core, UE.nodes, List.mem_append, List.mem_singleton,
      List.nil_append]
    tauto
  have hR'' : @Realizes E _ _ (rescale dE x) u ρ' (e''.shadow (bs.map sigL)) :=
    @realizes_mono E _ (rescale dE x) _ _ _ _ _ (fun n hn ↦ (hnodes n).mp hn) hR'
  have hvb : ∀ j < bs.length, UE.val u ρ' (UTN.arg (bs.map sigL) j) = UE.val x ρ (UTN.arg bs j) :=
    fun j hj ↦ by
      rw [arg_map_sigL, hudef, hρ'def, val_tau x ρ, tau_sigL_args bs hsh0.1 j hj]
  have hlen : (bs.map sigL).length = bs.length := List.length_map _
  have e1 : ρ' (.exp .x) = x := by simp [hρ'def, tauL, UE.val]
  have key := @hT (bs.map sigL) e'' ans h Kc E _ _ _ _ (rescale dE x) hDA _ _ hC u ρ' S C hu
    hR''
    (fun j hj ↦ by
      rw [hlen] at hj
      change x * (S j)′ = (rescale dE x).deriv (UE.val u ρ' (UTN.arg (bs.map sigL) j)) * C j
      rw [hvb j hj, hd, hS j hj]
      ring)
    (fun j hj ↦ by
      rw [hlen] at hj
      change x * (C j)′ = -((rescale dE x).deriv (UE.val u ρ' (UTN.arg (bs.map sigL) j)) * S j)
      rw [hvb j hj, hd, hCd j hj]
      ring)
    (fun j hj ↦ hSC j (by rwa [hlen] at hj))
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro v (rfl | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n, hn, rfl⟩)
      · rw [← e1]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨.exp .x, (hnodes _).mpr
          (by simp [logSubE, nodes]), rfl⟩))
      · exact subset_adjoin Kc _ (Or.inr (Or.inl (Or.inl ⟨j, by
          show j < (bs.map sigL).length
          rw [hlen]; exact hj, rfl⟩)))
      · exact subset_adjoin Kc _ (Or.inr (Or.inl (Or.inr ⟨j, by
          show j < (bs.map sigL).length
          rw [hlen]; exact hj, rfl⟩)))
      · have hn' : n ∈ (tauL (logSubE (e.shadow bs))).nodes := by
          have : (tauL (logSubE (e.shadow bs))).nodes = (e.shadow bs).nodes := by
            simp [logSubE, tauL, hts, nodes]
          rw [this]
          exact hn
        rcases UE.nodes_tau x ρ _ n hn' with rfl | ⟨n', hn'', hv⟩
        · exact subset_adjoin Kc _ (Or.inl rfl)
        · rw [← hv]
          exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', (hnodes n').mpr hn'', rfl⟩)))
  have hval : e''.val u ρ' S C = x * e.val x ρ S C := by
    rw [he'']
    simp only [UTN.val]
    rw [sigLU_val x ρ S C e hsh0.2]
    show UE.val x ρ (tauL (.exp .x)) * _ = _
    simp [tauL, UE.val]
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE x _ hx0

/-! ### The variable `v = exp x` -/

/-- `sigE` (`x ↦ log v`, `exp x ↦ v`) on the parts without sine and cosine. -/
def sigEU (e : UTN) : UTN := e.mapU UE.sigE

lemma sigE_sumL : ∀ bs : List UE, UE.sigE (UTN.sumL bs) = UTN.sumL (bs.map UE.sigE)
  | [] => rfl
  | b :: bs => by
    change UE.add (UE.sigE b) (UE.sigE (UTN.sumL bs)) =
      UE.add (UE.sigE b) (UTN.sumL (bs.map UE.sigE))
    rw [sigE_sumL bs]

lemma sigE_core : ∀ e : UTN, UE.sigE e.core = (sigEU e).core
  | .u _ => rfl
  | .add a c => by
    change UE.add (UE.sigE a.core) (UE.sigE c.core) = UE.add (sigEU a).core (sigEU c).core
    rw [sigE_core a, sigE_core c]
  | .mul a c => by
    change UE.mul (UE.sigE a.core) (UE.sigE c.core) = UE.mul (sigEU a).core (sigEU c).core
    rw [sigE_core a, sigE_core c]
  | .neg a => sigE_core a
  | .inv a => sigE_core a
  | .sinK _ _ => rfl
  | .cosK _ _ => rfl

lemma sigE_shadow (bs : List UE) (e : UTN) :
    UE.sigE (e.shadow bs) = (sigEU e).shadow (bs.map UE.sigE) := by
  change UE.add (UE.sigE (UTN.sumL bs)) (UE.sigE e.core) =
    UE.add (UTN.sumL (bs.map UE.sigE)) _
  rw [sigE_sumL, sigE_core]

section ValE

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma sigEU_val (S C : ℕ → E) : ∀ e : UTN, UE.tauE (UE.sigE e.core) = e.core →
    (sigEU e).val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) S C = e.val x ρ S C
  | .u m, h => by
    change UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) (UE.sigE m) = UE.val x ρ m
    rw [UE.valE_tau x ρ, show UE.tauE (UE.sigE m) = m from h]
  | .add a c, h => by
    have h' : UE.add (UE.tauE (UE.sigE a.core)) (UE.tauE (UE.sigE c.core)) =
        UE.add a.core c.core := h
    obtain ⟨ha, hc⟩ := UE.add.inj h'
    simp only [sigEU, UTN.mapU, UTN.val] at *
    rw [← sigEU, ← sigEU, sigEU_val S C a ha, sigEU_val S C c hc]
  | .mul a c, h => by
    have h' : UE.mul (UE.tauE (UE.sigE a.core)) (UE.tauE (UE.sigE c.core)) =
        UE.mul a.core c.core := h
    obtain ⟨ha, hc⟩ := UE.mul.inj h'
    simp only [sigEU, UTN.mapU, UTN.val] at *
    rw [← sigEU, ← sigEU, sigEU_val S C a ha, sigEU_val S C c hc]
  | .neg a, h => by
    simp only [sigEU, UTN.mapU, UTN.val] at *
    rw [← sigEU, sigEU_val S C a h]
  | .inv a, h => by
    simp only [sigEU, UTN.mapU, UTN.val] at *
    rw [← sigEU, sigEU_val S C a h]
  | .sinK _ _, _ => rfl
  | .cosK _ _, _ => rfl

end ValE

lemma tau_sigE_args : ∀ bs : List UE, UE.tauE (UE.sigE (UTN.sumL bs)) = UTN.sumL bs →
    ∀ j < bs.length, UE.tauE (UE.sigE (UTN.arg bs j)) = UTN.arg bs j
  | [], _, j, hj => by simp at hj
  | b :: bs, h, j, hj => by
    have h' : UE.add (UE.tauE (UE.sigE b)) (UE.tauE (UE.sigE (UTN.sumL bs))) =
        UE.add b (UTN.sumL bs) := h
    obtain ⟨hb, hr⟩ := UE.add.inj h'
    cases j with
    | zero => exact hb
    | succ j => exact tau_sigE_args bs hr j (by simpa using hj)

lemma arg_map_sigE : ∀ (bs : List UE) (j : ℕ),
    UTN.arg (bs.map UE.sigE) j = UE.sigE (UTN.arg bs j)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, j + 1 => arg_map_sigE bs j

/-- `0 · log v`: the node `log v` (the value `x`) kept in the field. -/
def exPad : UE := .mul (.cst 0) (.log .x)

/-- **The decision with `v = exp x` as the variable**: the arguments and the parts read by
`sigE`, the integrand divided by `v`, the node `log v = x` kept by a term `0 · log v`. The
reading must be faithful on the shadow and `exp x` must be a node. -/
def exSubT (T : List UE → UTN → Option Bool) (bs : List UE) (e : UTN) : Option Bool :=
  if decide (UE.tauE (UE.sigE (e.shadow bs)) = e.shadow bs) &&
      decide (UE.exp .x ∈ (e.shadow bs).nodes) then
    T (bs.map UE.sigE) (UTN.mul (.u (.inv .x)) (UTN.add (sigEU e) (.u exPad)))
  else none

set_option maxHeartbeats 3200000 in
-- the five clauses of `Realizes`, for the rescaled derivation
/-- The realization of the reading for the derivation `(1/v) d/dx`. -/
theorem expSub_realizes {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (hts : UE.tauE (UE.sigE e) = e) (hexp : UE.exp .x ∈ e.nodes)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ρ (.exp .x) ≠ 0 ∧ (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) = 1 ∧
      @Realizes E _ _ (rescale dE (ρ (.exp .x))⁻¹) (ρ (.exp .x))
        (fun n ↦ UE.val x ρ (UE.tauE n)) (.add (UE.sigE e) exPad) := by
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  obtain ⟨hv', hv0⟩ := hRe .x hexp
  have hv1 : (ρ (.exp .x))′ = ρ (.exp .x) := by
    rw [hv']
    show x′ * ρ (.exp .x) = ρ (.exp .x)
    rw [hx, one_mul]
  have hd : ∀ z : E, (rescale dE (ρ (.exp .x))⁻¹).deriv z = (ρ (.exp .x))⁻¹ * z′ :=
    fun z ↦ rfl
  have hB := UE.valE_tau x ρ
  have hu : (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) = 1 := by
    rw [hd, hv1, inv_mul_cancel₀ hv0]
  have hmem : ∀ n, n ∈ (UE.add (UE.sigE e) exPad).nodes →
      n = .log .x ∨ UE.tauE n ∈ e.nodes := fun n hn ↦ by
    simp only [exPad, UE.nodes, List.mem_append, List.nil_append, List.mem_singleton] at hn
    rcases hn with hn | hn
    · rcases UE.tauE_nodes _ n hn with h | h
      · exact Or.inl h
      · rw [hts] at h
        exact Or.inr h
    · exact Or.inl hn
  refine ⟨hv0, hu, fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
  · rcases hmem _ hn with h | h
    · cases h
    · have := hRr k (UE.tauE a) h
      show ρ (.root k (UE.tauE a)) ^ k = _
      rw [hB a]
      exact this
  · rcases hmem _ hn with h | h
    · cases h
    · have := hRe (UE.tauE a) h
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp (UE.tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) a) * ρ (.exp (UE.tauE a)) ∧
        ρ (.exp (UE.tauE a)) ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
  · by_cases ha : a = .x
    · subst ha
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (UE.val x ρ (UE.tauE (.log .x))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) / ρ (.exp .x) ∧ ρ (.exp .x) ≠ 0
      have e2 : UE.val x ρ (UE.tauE (.log .x)) = x := by simp [UE.tauE, UE.val]
      rw [e2, hu, hd, hx, mul_one]
      exact ⟨by rw [one_div], hv0⟩
    · rcases hmem _ hn with h | h
      · exact absurd (by injection h) ha
      · have e2 : UE.tauE (.log a) = .log (UE.tauE a) := by simp [UE.tauE, ha]
        rw [e2] at h
        have := hRl (UE.tauE a) h
        show (rescale dE (ρ (.exp .x))⁻¹).deriv (UE.val x ρ (UE.tauE (.log a))) =
            (rescale dE (ρ (.exp .x))⁻¹).deriv
              (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) a) /
            UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) a ∧
          UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) a ≠ 0
        rw [e2, hB a, hd, hd]
        show (ρ (.exp .x))⁻¹ * (ρ (.log (UE.tauE a)))′ =
            (ρ (.exp .x))⁻¹ * (UE.val x ρ (UE.tauE a))′ / UE.val x ρ (UE.tauE a) ∧
          UE.val x ρ (UE.tauE a) ≠ 0
        exact ⟨by rw [this.1]; ring, this.2⟩
  · rcases hmem _ hn with h | h
    · cases h
    · have := hRa (UE.tauE a) h
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.atan (UE.tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) a) /
          (1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) a ^ 2) ∧
        1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (UE.tauE n)) a ^ 2 ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
  · rcases hmem _ hn with h | h
    · cases h
    · have e2 : UE.tauE (.log (.cst c)) = .log (.cst c) := by simp [UE.tauE]
      rw [e2] at h
      have := hRt c h hc P hP
      show P.eval₂ (algebraMap ℚ E) (UE.val x ρ (UE.tauE (.log (.cst c)))) ≠ 0
      rw [e2]
      exact this

set_option maxHeartbeats 3200000 in
-- the same field, the derivation `(1/v) d/dx`
/-- **`exSubT T` is correct** for `T` correct (`TOK`). -/
theorem exSubT_tok (T : List UE → UTN → Option Bool) (hT : TOK T) : TOK (exSubT T) := by
  intro bs e ans h Kc E _ _ _ _ dE _ _ _ hC x ρ S C hx hR hS hCd hSC hG
  classical
  unfold exSubT at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hts, hexp⟩ := hok
  obtain ⟨hv0, hu, hR'⟩ := expSub_realizes (Kc := Kc) (e.shadow bs) hts hexp x ρ hx hR
  set v := ρ (.exp .x) with hvdef
  set ρ' : UE → E := fun n ↦ UE.val x ρ (UE.tauE n) with hρ'def
  have hc0 : v⁻¹ ≠ 0 := inv_ne_zero hv0
  have hd : ∀ z : E, (rescale dE v⁻¹).deriv z = v⁻¹ * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE v⁻¹) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE v⁻¹) (fun a ↦ by
      change v⁻¹ * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hsh0 : UE.tauE (UE.sigE (UTN.sumL bs)) = UTN.sumL bs ∧
      UE.tauE (UE.sigE e.core) = e.core := by
    have h' : UE.add (UE.tauE (UE.sigE (UTN.sumL bs))) (UE.tauE (UE.sigE e.core)) =
        UE.add (UTN.sumL bs) e.core := hts
    exact UE.add.inj h'
  obtain ⟨e'', he''⟩ : ∃ e'' : UTN,
      e'' = UTN.mul (.u (.inv .x)) (UTN.add (sigEU e) (.u exPad)) := ⟨_, rfl⟩
  rw [← he''] at h
  have hnodes : ∀ n, n ∈ (e''.shadow (bs.map UE.sigE)).nodes ↔
      n ∈ (UE.add (UE.sigE (e.shadow bs)) exPad).nodes := by
    intro n
    rw [he'', sigE_shadow]
    simp only [UTN.shadow, UTN.core, UE.nodes, exPad, List.mem_append, List.mem_singleton,
      List.nil_append]
    tauto
  have hR'' : @Realizes E _ _ (rescale dE v⁻¹) v ρ' (e''.shadow (bs.map UE.sigE)) :=
    @realizes_mono E _ (rescale dE v⁻¹) _ _ _ _ _ (fun n hn ↦ (hnodes n).mp hn) hR'
  have hvb : ∀ j < bs.length,
      UE.val v ρ' (UTN.arg (bs.map UE.sigE) j) = UE.val x ρ (UTN.arg bs j) := fun j hj ↦ by
    rw [arg_map_sigE, hvdef, hρ'def, UE.valE_tau x ρ, tau_sigE_args bs hsh0.1 j hj]
  have hlen : (bs.map UE.sigE).length = bs.length := List.length_map _
  have e1 : ρ' (.log .x) = x := by simp [hρ'def, UE.tauE, UE.val]
  have key := @hT (bs.map UE.sigE) e'' ans h Kc E _ _ _ _ (rescale dE v⁻¹) hDA _ _ hC v ρ' S C hu
    hR''
    (fun j hj ↦ by
      rw [hlen] at hj
      change v⁻¹ * (S j)′ =
        (rescale dE v⁻¹).deriv (UE.val v ρ' (UTN.arg (bs.map UE.sigE) j)) * C j
      rw [hvb j hj, hd, hS j hj]
      ring)
    (fun j hj ↦ by
      rw [hlen] at hj
      change v⁻¹ * (C j)′ =
        -((rescale dE v⁻¹).deriv (UE.val v ρ' (UTN.arg (bs.map UE.sigE) j)) * S j)
      rw [hvb j hj, hd, hCd j hj]
      ring)
    (fun j hj ↦ hSC j (by rwa [hlen] at hj))
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n, hn, rfl⟩)
      · rw [← e1]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨.log .x, (hnodes _).mpr
          (by simp [exPad, UE.nodes]), rfl⟩))
      · exact subset_adjoin Kc _ (Or.inr (Or.inl (Or.inl ⟨j, by
          show j < (bs.map UE.sigE).length
          rw [hlen]; exact hj, rfl⟩)))
      · exact subset_adjoin Kc _ (Or.inr (Or.inl (Or.inr ⟨j, by
          show j < (bs.map UE.sigE).length
          rw [hlen]; exact hj, rfl⟩)))
      · have hn' : n ∈ (UE.tauE (UE.sigE (e.shadow bs))).nodes := by rw [hts]; exact hn
        rcases UE.nodesE_tau x ρ _ n hn' with rfl | ⟨n', hn'', hv⟩
        · exact subset_adjoin Kc _ (Or.inl rfl)
        · rw [← hv]
          exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', (hnodes n').mpr
            (by simp only [UE.nodes, List.mem_append]; exact Or.inl hn''), rfl⟩)))
  have hval : e''.val v ρ' S C = v⁻¹ * e.val x ρ S C := by
    rw [he'']
    simp only [UTN.val]
    rw [sigEU_val x ρ S C e hsh0.2]
    simp [exPad, UE.val]
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE v⁻¹ _ hc0

/-! ### The deciders after the change of variable -/

theorem tDecideN_tok : TOK tDecideN :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideN_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

lemma TOK.orElse' {T₁ T₂ : List UE → UTN → Option Bool} (h₁ : TOK T₁) (h₂ : TOK T₂) :
    TOK (fun bs e ↦ (T₁ bs e).orElse fun _ ↦ T₂ bs e) := by
  intro bs e ans h
  dsimp only at h
  rcases h1 : T₁ bs e with _ | b
  · rw [h1] at h
    exact h₂ bs e ans h
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact h₁ bs e _ h1

lemma TOK.guard {T : List UE → UTN → Option Bool} (hT : TOK T) (g : List UE → UTN → Bool) :
    TOK (fun bs e ↦ if g bs e then T bs e else none) := by
  intro bs e ans h
  dsimp only at h
  split_ifs at h
  exact hT bs e ans h

/-- Does the expression contain a sine or a cosine? -/
def UTN.hasTrig : UTN → Bool
  | .u _ => false
  | .add a b => a.hasTrig || b.hasTrig
  | .mul a b => a.hasTrig || b.hasTrig
  | .neg a => a.hasTrig
  | .inv a => a.hasTrig
  | .sinK _ _ => true
  | .cosK _ _ => true

/-- A product of sines, cosines and parts without them (no sum with a sine or a cosine). -/
def UTN.monoTrig : UTN → Bool
  | .u _ => true
  | .add a b => !a.hasTrig && !b.hasTrig
  | .mul a b => a.monoTrig && b.monoTrig
  | .neg a => a.monoTrig
  | .inv a => a.monoTrig
  | .sinK _ _ => true
  | .cosK _ _ => true

/-- Every inverse is that of a product of sines, cosines and parts without them (`tan`,
`1/sin`): the gate of `tDecideN` after the change of variable (`1/(2 + sin w)` takes minutes). -/
def UTN.invMono : UTN → Bool
  | .u _ => true
  | .add a b => a.invMono && b.invMono
  | .mul a b => a.invMono && b.invMono
  | .neg a => a.invMono
  | .inv a => a.monoTrig && a.invMono
  | .sinK _ _ => true
  | .cosK _ _ => true

/-- **The deciders of several arguments, in turn** (after the change of variable). -/
def subTS (bs : List UE) (e : UTN) : Option Bool :=
  ((((((if e.invMono then tDecideN bs e else none).orElse fun _ ↦ tDecideEH bs e).orElse
    fun _ ↦ tDecideXPP bs e).orElse
    fun _ ↦ tDecideXBC2 bs e).orElse fun _ ↦ tDecideNA bs e).orElse fun _ ↦
      tDecideEHA bs e).orElse fun _ ↦ tDecideT4R bs e

theorem subTS_tok : TOK subTS :=
  ((((((TOK.guard tDecideN_tok fun _ e ↦ e.invMono).orElse' tDecideEH_tok).orElse' tDecideXPP_tok).orElse'
    tDecideXBC2_tok).orElse' tDecideNA_tok).orElse' tDecideEHA_tok).orElse' tDecideT4R_tok

/-- **Sines and cosines with a root of `x`**: the variable `w = root(x, k)`, then `subTS`. -/
def tDecideSubR (bs : List UE) (e : UTN) : Option Bool := rtSubX subTS bs e

/-- **Sines and cosines with `log x`**: the variable `u = log x`, then `subTS`. -/
def tDecideSubL (bs : List UE) (e : UTN) : Option Bool := lgSubT subTS bs e

/-- After `v = exp x`: the reading through `exp(i bⱼ)`, the term `0 · log v` removed
(`stripG`), then `aeDecideX` (`Tower.decide3` of the shapes `expArgExp`, `expArgPrim`). -/
def exTS (bs : List UE) (e : UTN) : Option Bool := runTrigN (stripG aeDecideX) bs e

theorem exTS_tok : TOK exTS :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    runTrigN_spec (stripG aeDecideX) (stripG_spec aeDecideX aeDecideX_ok) bs e ans h hC x ρ S C
      hx hR hS hCd hSC hG

/-- **Sines and cosines with `exp x`**: the variable `v = exp x`, then `exTS`. -/
def tDecideSubE (bs : List UE) (e : UTN) : Option Bool := exSubT exTS bs e

/-- **`tDecideSubE` is correct** (the statement of `TOK`). -/
theorem tDecideSubE_tok : TOK tDecideSubE := exSubT_tok exTS exTS_tok

/-- **`tDecideSubR` is correct**: in every differential field generated over its constants by
`x` (`x′ = 1`), the sines and cosines `Sⱼ`, `Cⱼ` of the arguments (`Sⱼ′ = bⱼ′ Cⱼ`,
`Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the values of the nodes. -/
theorem tDecideSubR_tok : TOK tDecideSubR := rtSubX_tok subTS subTS_tok

/-- **`tDecideSubL` is correct** (the statement of `TOK`). -/
theorem tDecideSubL_tok : TOK tDecideSubL := lgSubT_tok subTS subTS_tok

end Uni
