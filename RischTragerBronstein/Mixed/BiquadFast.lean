import RischTragerBronstein.Mixed.ConstMobSq
import RischTragerBronstein.Mixed.CurveRad

/-!
# Fast biquadratic rationalization & eigenpiece splitting decider (`BiquadFast`)

Rationalizes biquadratic integrands `R(x, √P(x), √Q(x))` (such as
`1 / (√(x² + 1) + √(x³ + 3))`) via `Biquad.norm4` into
`(n₀ + n₁ √a + n₂ √b + n₃ √(a b)) / d`, strips the always-elementary rational term `n₀ / d`, and
dispatches the three purely odd eigenpieces `n₁ √a / d`, `n₂ √b / d`, `n₃ g √c / d` (`a b = g² c`)
lazily (`and3L`, smallest-degree radicands first) through `uDecideORSq`:

* zero odd pieces (`nₖ = 0`) and genus-0 pieces (`deg = 1` via `linDecide`, `deg = 2` via
  `kum_genus0`, e.g. `√(x² + 1)`) return `some true` in `< 0.1 ms` with no parametrization or
  splitting field;
* rational/quadratic/higher pole orbits (including poles over `ℚ(i)`) on cubic, quartic, quintic,
  and sextic pieces are decided in milliseconds by `uDecideSGR0`, `uDecideSQ6Mu` (`MumChain`),
  `uDecideSHT` (`TraceCert`), `uDecideSHNFast` / `uDecideQ4NFast` (subfield torsion descent),
  `uDecideSHMC` / `uDecideQ4MC`, `uDecideS6X`, `uDecideSHMobSq`, `uDecideSHE`, and `uDecideQ4E`;
* rational and non-squarefree radicands (`aᵢ = Nᵢ/Dᵢ`, `Nᵢ Dᵢ^{nᵢ−1} = sᵢ^{nᵢ} rᵢ`) are normalized
  node-by-node across multi-radical expressions (`rnOneRun`, `normMultiRads`), and mixed-index
  pairs with a linear radicand (such as `1 / (√(x² + 1) + ∛(x + 2))`) are reduced in one step via
  `Prep.linRad` + `rawNOfUOK uDecideORSq`.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Multi-node radical normalization (`rnOneRun`, `normMultiRads`) -/

/-- Strict subnodes of any node `m ∈ e.nodes` are also in `e.nodes`. -/
lemma subnode_mem_nodes : ∀ (e m u : UE), m ∈ e.nodes → u ∈ m.nodes → u ∈ e.nodes
  | .x, _, _, hm, _ => by simp [UE.nodes] at hm
  | .cst _, _, _, hm, _ => by simp [UE.nodes] at hm
  | .add a b, m, u, hm, hu => by
    simp only [UE.nodes, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inl (subnode_mem_nodes a m u hm hu)
    · exact Or.inr (subnode_mem_nodes b m u hm hu)
  | .mul a b, m, u, hm, hu => by
    simp only [UE.nodes, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inl (subnode_mem_nodes a m u hm hu)
    · exact Or.inr (subnode_mem_nodes b m u hm hu)
  | .neg a, m, u, hm, hu => subnode_mem_nodes a m u hm hu
  | .inv a, m, u, hm, hu => subnode_mem_nodes a m u hm hu
  | .root n a, m, u, hm, hu => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hm ⊢
    rcases hm with hm | rfl
    · exact Or.inl (subnode_mem_nodes a m u hm hu)
    · simpa [UE.nodes] using hu
  | .exp a, m, u, hm, hu => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hm ⊢
    rcases hm with hm | rfl
    · exact Or.inl (subnode_mem_nodes a m u hm hu)
    · simpa [UE.nodes] using hu
  | .log a, m, u, hm, hu => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hm ⊢
    rcases hm with hm | rfl
    · exact Or.inl (subnode_mem_nodes a m u hm hu)
    · simpa [UE.nodes] using hu
  | .atan a, m, u, hm, hu => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at hm ⊢
    rcases hm with hm | rfl
    · exact Or.inl (subnode_mem_nodes a m u hm hu)
    · simpa [UE.nodes] using hu

/-- `UE.val` depends only on `ρ` restricted to `a.nodes`. -/
lemma val_congr_nodes {E : Type*} [Field E] (x : E) (ρ ρ' : UE → E) :
    ∀ (a : UE), (∀ u ∈ a.nodes, ρ' u = ρ u) → UE.val x ρ' a = UE.val x ρ a
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [UE.val,
      val_congr_nodes x ρ ρ' a (fun u hu ↦ h u (List.mem_append_left _ hu)),
      val_congr_nodes x ρ ρ' b (fun u hu ↦ h u (List.mem_append_right _ hu))]
  | .mul a b, h => by
    simp only [UE.val,
      val_congr_nodes x ρ ρ' a (fun u hu ↦ h u (List.mem_append_left _ hu)),
      val_congr_nodes x ρ ρ' b (fun u hu ↦ h u (List.mem_append_right _ hu))]
  | .neg a, h => by simp only [UE.val, val_congr_nodes x ρ ρ' a h]
  | .inv a, h => by simp only [UE.val, val_congr_nodes x ρ ρ' a h]
  | .root n a, h => h (.root n a) (by simp [UE.nodes])
  | .exp a, h => h (.exp a) (by simp [UE.nodes])
  | .log a, h => h (.log a) (by simp [UE.nodes])
  | .atan a, h => h (.atan a) (by simp [UE.nodes])

/-- Replace one radical node `UE.root n₀ a₀` by `t` inside `e`, leaving other nodes whose
arguments do not mention `UE.root n₀ a₀` unchanged. -/
def rnSub (n₀ : ℕ) (a₀ t : UE) : UE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add a b => (rnSub n₀ a₀ t a).bind fun a' ↦ (rnSub n₀ a₀ t b).map fun b' ↦ .add a' b'
  | .mul a b => (rnSub n₀ a₀ t a).bind fun a' ↦ (rnSub n₀ a₀ t b).map fun b' ↦ .mul a' b'
  | .neg a => (rnSub n₀ a₀ t a).map .neg
  | .inv a => (rnSub n₀ a₀ t a).map .inv
  | .root k a =>
    if k = n₀ ∧ a = a₀ then some t
    else if decide (UE.root n₀ a₀ ∉ a.nodes) then some (.root k a) else none
  | .exp a => if decide (UE.root n₀ a₀ ∉ a.nodes) then some (.exp a) else none
  | .log a => if decide (UE.root n₀ a₀ ∉ a.nodes) then some (.log a) else none
  | .atan a => if decide (UE.root n₀ a₀ ∉ a.nodes) then some (.atan a) else none

lemma rnSub_val {E : Type*} [Field E] (x : E) (ρ ρ' : UE → E) (n₀ : ℕ) (a₀ t : UE)
    (ht : UE.val x ρ' t = ρ (.root n₀ a₀)) :
    ∀ (m m' : UE), (∀ u ∈ m.nodes, u ≠ .root n₀ a₀ → ρ' u = ρ u) →
      rnSub n₀ a₀ t m = some m' → UE.val x ρ' m' = UE.val x ρ m
  | .x, m', _, h => by obtain rfl := Option.some.inj h; rfl
  | .cst q, m', _, h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, m', ho, h => by
    simp only [rnSub] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      rnSub_val x ρ ρ' n₀ a₀ t ht a a' (fun u hu ↦ ho u (List.mem_append_left _ hu)) ha,
      rnSub_val x ρ ρ' n₀ a₀ t ht b b' (fun u hu ↦ ho u (List.mem_append_right _ hu)) hb]
  | .mul a b, m', ho, h => by
    simp only [rnSub] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      rnSub_val x ρ ρ' n₀ a₀ t ht a a' (fun u hu ↦ ho u (List.mem_append_left _ hu)) ha,
      rnSub_val x ρ ρ' n₀ a₀ t ht b b' (fun u hu ↦ ho u (List.mem_append_right _ hu)) hb]
  | .neg a, m', ho, h => by
    simp only [rnSub] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rnSub_val x ρ ρ' n₀ a₀ t ht a a' ho ha]
  | .inv a, m', ho, h => by
    simp only [rnSub] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rnSub_val x ρ ρ' n₀ a₀ t ht a a' ho ha]
  | .root k a, m', ho, h => by
    simp only [rnSub] at h
    split_ifs at h with hk hny
    · obtain rfl := Option.some.inj h
      rw [ht, hk.1, hk.2]; rfl
    · obtain rfl := Option.some.inj h
      refine ho (.root k a) (by simp [UE.nodes]) ?_
      intro heq
      injection heq with h1 h2
      exact hk ⟨h1, h2⟩
  | .exp a, m', ho, h => by
    simp only [rnSub] at h
    split_ifs at h with hny
    obtain rfl := Option.some.inj h
    exact ho (.exp a) (by simp [UE.nodes]) (by simp)
  | .log a, m', ho, h => by
    simp only [rnSub] at h
    split_ifs at h with hny
    obtain rfl := Option.some.inj h
    exact ho (.log a) (by simp [UE.nodes]) (by simp)
  | .atan a, m', ho, h => by
    simp only [rnSub] at h
    split_ifs at h with hny
    obtain rfl := Option.some.inj h
    exact ho (.atan a) (by simp [UE.nodes]) (by simp)

/-- Normalize one radical node `y = root(a, n)` (`a = N/D`, `N sdⁿ = D r₀ snⁿ`) inside a
multi-node expression `e`, preserving all other nodes. -/
def rnOneRun (D : UE → Option Bool) (n : ℕ) (r₀ sn sd : CPoly ℚ) (a e : UE) : Option Bool :=
  let y := UE.root n a
  let y' := UE.root n (ofPolyU r₀)
  if y == y' then D e else
  (ratOf a).bind fun ND ↦
    (rnSub n a (rnT n r₀ sn sd) e).bind fun e' ↦
      if decide (0 < n) && !CPoly.isZero ND.2 && !CPoly.isZero sn && !CPoly.isZero sd &&
          CPoly.isZero (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
            (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) &&
          decide (y ∈ e.nodes) && decide (y' ∉ e.nodes) && decide (y' ∈ e'.nodes) &&
          e'.nodes.all (fun m ↦ decide (m = y' ∨ (m ∈ e.nodes ∧ m ≠ y))) &&
          e.nodes.all (fun m ↦ decide (m = y ∨ m ∈ e'.nodes)) then
        D e'
      else none

set_option maxHeartbeats 1600000 in
theorem rnOneRun_ok {D : UE → Option Bool} (hD : UOK D) (n : ℕ) (r₀ sn sd : CPoly ℚ) (a : UE) :
    UOK (rnOneRun D n r₀ sn sd a) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold rnOneRun at h
  dsimp only at h
  split_ifs at h with hsame
  · exact hD e ans h Kc E hC hconst x ρ hx hR hG
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hD0⟩, hsn0⟩, hsd0⟩, hid⟩, hymem⟩, hy'not⟩, hy'mem⟩, he'n⟩, hen⟩ := hchk
  set y := UE.root n a
  set y' := UE.root n (ofPolyU r₀)
  have hP : ∀ q : CPoly ℚ, CPoly.isZero q = false → P x q ≠ 0 := fun q hq ↦
    P_ne_zero hC x hx q hq
  have hA : UE.val x ρ a = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a ND hND
  set r : E := ρ y
  have hrn : r ^ n = P x ND.1 / P x ND.2 := by rw [← hA]; exact hR.1 n a hymem
  have hPD := hP _ hD0
  have hPsn := hP _ hsn0
  have hPsd := hP _ hsd0
  have hidP : P x ND.1 * P x sd ^ n = P x ND.2 * (P x r₀ * P x sn ^ n) := by
    have h0 := (CPoly.isZero_iff _).mp hid
    have : P x (CPoly.sub (CPoly.mul ND.1 (cpowN sd n))
        (CPoly.mul ND.2 (CPoly.mul r₀ (cpowN sn n)))) = 0 := by unfold P; rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_mul, P_cpowN, P_cpowN] at this
    exact sub_eq_zero.mp this
  set w : E := r * P x sd / P x sn
  have hwn : w ^ n = P x r₀ := by
    show (r * P x sd / P x sn) ^ n = _
    rw [div_pow, mul_pow, hrn]
    field_simp
    linear_combination hidP
  set ρ' : UE → E := fun m ↦ if m = y' then w else ρ m
  have hρ'y' : ρ' y' = w := if_pos rfl
  have hρ'o : ∀ u ∈ e.nodes, ρ' u = ρ u := fun u hu ↦
    if_neg (fun heq ↦ hy'not (heq ▸ hu))
  have hvP : ∀ q : CPoly ℚ, UE.val x ρ' (ofPolyU q) = P x q := fun q ↦ ofPolyU_val x ρ' q
  have ht : UE.val x ρ' (rnT n r₀ sn sd) = ρ y := by
    show ρ' y' * (UE.val x ρ' (ofPolyU sn) * (UE.val x ρ' (ofPolyU sd))⁻¹) = r
    rw [hρ'y', hvP, hvP]
    show (r * P x sd / P x sn) * (P x sn * (P x sd)⁻¹) = r
    field_simp
  have hval : UE.val x ρ' e' = UE.val x ρ e :=
    rnSub_val x ρ ρ' n a (rnT n r₀ sn sd) ht e e' (fun u hu _ ↦ hρ'o u hu) he'
  have hval_arg : ∀ m b, m ∈ e.nodes → (∀ u ∈ b.nodes, u ∈ m.nodes) →
      UE.val x ρ' b = UE.val x ρ b := fun m b hm hsub ↦
    val_congr_nodes x ρ ρ' b fun u hu ↦ hρ'o u (subnode_mem_nodes e m u hm (hsub u hu))
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hm' ↦ ?_, fun b hm' ↦ ?_, fun b hm' ↦ ?_, fun b hm' ↦ ?_,
      fun c hm' hc0 P0 hP0 ↦ ?_⟩
    · rcases he'n _ hm' with h1 | ⟨hmem, _⟩
      · injection h1 with hk1 hk2
        subst hk1 hk2
        change ρ' y' ^ k = UE.val x ρ' (ofPolyU r₀)
        rw [hρ'y', hvP]
        exact hwn
      · rw [hρ'o _ hmem,
          hval_arg (.root k b) b hmem (fun u hu ↦ by simp [UE.nodes, hu])]
        exact hR.1 k b hmem
    · rcases he'n _ hm' with h1 | ⟨hmem, _⟩
      · cases h1
      · rw [hρ'o _ hmem,
          hval_arg (.exp b) b hmem (fun u hu ↦ by simp [UE.nodes, hu])]
        exact hR.2.1 b hmem
    · rcases he'n _ hm' with h1 | ⟨hmem, _⟩
      · cases h1
      · rw [hρ'o _ hmem,
          hval_arg (.log b) b hmem (fun u hu ↦ by simp [UE.nodes, hu])]
        exact hR.2.2.1 b hmem
    · rcases he'n _ hm' with h1 | ⟨hmem, _⟩
      · cases h1
      · rw [hρ'o _ hmem,
          hval_arg (.atan b) b hmem (fun u hu ↦ by simp [UE.nodes, hu])]
        exact hR.2.2.2.1 b hmem
    · rcases he'n _ hm' with h1 | ⟨hmem, _⟩
      · cases h1
      · rw [hρ'o _ hmem]
        exact hR.2.2.2.2 c hmem hc0 P0 hP0
  have hG' : Gen Kc x ρ' e' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    set M' := adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes}))
    have hxM : x ∈ M' := subset_adjoin Kc _ (Or.inl rfl)
    have hwM : w ∈ M' := subset_adjoin Kc _ (Or.inr ⟨y', hy'mem, hρ'y'⟩)
    have hqM : ∀ q : CPoly ℚ, P x q ∈ M' := fun q ↦ CurveRad.P_mem M' x hxM q
    rintro v (rfl | ⟨m, hm, rfl⟩)
    · exact hxM
    · rcases hen m hm with rfl | hm'
      · have hrw : ρ y = w * P x sn / P x sd := by
          show r = (r * P x sd / P x sn) * P x sn / P x sd
          field_simp
        rw [hrw]
        exact div_mem (mul_mem hwM (hqM sn)) (hqM sd)
      · rw [← hρ'o m hm]
        exact subset_adjoin Kc _ (Or.inr ⟨m, hm', rfl⟩)
  have key := hD e' ans h Kc E hC hconst x ρ' hx hR' hG'
  rwa [hval] at key

/-- Find the first flat radical node `.root n a` (`a.nodes = []`) in `e` that is not yet in
trimmed power-free polynomial form `ofPolyU r₀`. -/
def nextUnnormRad (e : UE) : Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE) :=
  e.nodes.eraseDups.findSome? fun m ↦
    match m with
    | .root n a =>
      if n < 2 ∨ !a.nodes.isEmpty then none else
      (ratOf a).bind fun (N, Dn) ↦
        if isZero N ∨ isZero Dn then none else
        let M := CPoly.trim (CPoly.mul N (cpowN Dn (n - 1)))
        let sr := KS.rootSplit n M
        let r₀ := CPoly.trim sr.1
        let sn := CPoly.trim sr.2
        let sd := CPoly.trim Dn
        if r₀.length < 2 then none
        else if a == ofPolyU r₀ then none
        else some (n, r₀, sn, sd, a)
    | _ => none

/-- Normalize up to `fuel` flat radical nodes in `e` before calling `D`. -/
def normMultiRads : ℕ → (UE → Option Bool) → UE → Option Bool
  | 0, D, e => D e
  | fuel + 1, D, e =>
    match nextUnnormRad e with
    | none => D e
    | some (n, r₀, sn, sd, a) =>
      (rnOneRun (normMultiRads fuel D) n r₀ sn sd a e).orElse fun _ ↦ D e

theorem normMultiRads_ok : ∀ (fuel : ℕ) {D : UE → Option Bool}, UOK D → UOK (normMultiRads fuel D)
  | 0, _, hD => hD
  | fuel + 1, D, hD => by
    intro e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
    unfold normMultiRads at h
    split at h
    · exact hD e ans h K F hC hc x ρ hx hR hG
    · rcases orElse_some_T h with h | h
      · exact rnOneRun_ok (normMultiRads_ok fuel hD) _ _ _ _ _ e ans h K F hC hc x ρ hx hR hG
      · exact hD e ans h K F hC hc x ρ hx hR hG

/-! ### `UOK` → `RawSoundN.{0}` / `RawSound.{0}` bridges and eigenpiece wrappers -/

/-- Turn any `UOK` unified-expression decider `D` into a `RawSoundN.{0}` curve decider on
`yⁿ = p(x)` via `CurveRad.radDecideD`. -/
def rawNOfUOK (D : UE → Option Bool) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if 2 ≤ n then radDecideD D (kumC n p) n (ofPolyU p) none t else none

theorem rawSoundN_of_uok {D : UE → Option Bool} (hD : UOK D) : RawSoundN.{0} (rawNOfUOK D) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold rawNOfUOK at h
  split_ifs at h with hn2
  have hn0 : 0 < n := by omega
  have hyB : (((toB (kumC n p)).map (mapRingHom (algebraMap ℚ K))).map
      (aeval x).toRingHom).eval y = 0 := by
    rw [toB_kumC n hn0]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_mapRingHom, hy, sub_self]
  exact radDecideD_spec.{0} D hD (kumC n p) n (ofPolyU p) none t d h hC hconst x y hx hyB hgen

/-- Piece 1 wrapper (`biquadT1 z = n₁ y / d`): `0 ms` shortcut when `n₁ = 0`, else `D`. -/
def piece1R (D : UE → Option Bool) (z : B4) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (t = biquadT1 z) && isZero z.n1 then some true
  else rawNOfUOK D 2 p t

theorem rawSound_piece1R {D : UE → Option Bool} (hD : UOK D) (z : B4) :
    RawSound.{0} (piece1R D z) := by
  intro p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold piece1R at h
  split_ifs at h with hz0
  · obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz0
    obtain ⟨rfl, hn1⟩ := hz0
    have h0p : toPoly z.n1 = 0 := (isZero_iff _).mp hn1
    have hev : evRaw x y (biquadT1 z) = (0 : F)′ := by
      simp [biquadT1, evRaw, evRaw_polyE, h0p]
    rw [hev]
    exact ⟨fun _ ↦ hasElementaryIntegral_of_deriv 0, fun _ ↦ rfl⟩
  · exact rawSoundN_of_uok hD 2 p t d h hC hconst x y hx hy hgen

/-- Piece 2 wrapper (`biquadT2 z = (n₀ + n₂ y) / d`): strips the always-elementary rational term
`n₀ / d` (`hasElementaryIntegral_rational_in`), returning `some true` in `0 ms` when `n₂ = 0` and
running `D` on the purely odd `n₂ y / d` otherwise. -/
def piece2R (D : UE → Option Bool) (z : B4) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (t = biquadT2 z) && !isZero z.d then
    if isZero z.n2 then some true
    else rawNOfUOK D 2 p (EE.mul (EE.mul (polyE z.n2) EE.y) (EE.inv (polyE z.d)))
  else rawNOfUOK D 2 p t

theorem rawSound_piece2R {D : UE → Option Bool} (hD : UOK D) (z : B4) :
    RawSound.{0} (piece2R D z) := by
  intro p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold piece2R at h
  split_ifs at h with ht2 hn2
  · obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht2
    obtain ⟨rfl, hdz⟩ := ht2
    have h0p : toPoly z.n2 = 0 := (isZero_iff _).mp hn2
    have hD0 : (toPoly z.d).map (algebraMap ℚ K) ≠ 0 := by
      intro h0
      have h1 : toPoly z.d = 0 :=
        Polynomial.map_injective _ (algebraMap ℚ K).injective (by rw [h0, Polynomial.map_zero])
      rw [(isZero_iff _).mpr h1] at hdz; cases hdz
    have hrat : HasElementaryIntegral
        (aeval x ((toPoly z.n0).map (algebraMap ℚ K)) /
          aeval x ((toPoly z.d).map (algebraMap ℚ K))) := by
      have key := hasElementaryIntegral_rational_in hC x hx
        ((toPoly z.n0).map (algebraMap ℚ K)) ((toPoly z.d).map (algebraMap ℚ K)) hD0 (0 : F)
      simpa only [map_zero, zero_add] using key
    have hev : evRaw x y (biquadT2 z) =
        aeval x ((toPoly z.n0).map (algebraMap ℚ K)) /
          aeval x ((toPoly z.d).map (algebraMap ℚ K)) := by
      simp [biquadT2, evRaw, evRaw_polyE, h0p, aeval_map_algebraMap, div_eq_mul_inv]
    rw [hev]
    exact ⟨fun _ ↦ hrat, fun _ ↦ rfl⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht2
    obtain ⟨rfl, hdz⟩ := ht2
    have hD0 : (toPoly z.d).map (algebraMap ℚ K) ≠ 0 := by
      intro h0
      have h1 : toPoly z.d = 0 :=
        Polynomial.map_injective _ (algebraMap ℚ K).injective (by rw [h0, Polynomial.map_zero])
      rw [(isZero_iff _).mpr h1] at hdz; cases hdz
    have hrat : HasElementaryIntegral
        (aeval x ((toPoly z.n0).map (algebraMap ℚ K)) /
          aeval x ((toPoly z.d).map (algebraMap ℚ K))) := by
      have key := hasElementaryIntegral_rational_in hC x hx
        ((toPoly z.n0).map (algebraMap ℚ K)) ((toPoly z.d).map (algebraMap ℚ K)) hD0 (0 : F)
      simpa only [map_zero, zero_add] using key
    set oddT := EE.mul (EE.mul (polyE z.n2) EE.y) (EE.inv (polyE z.d))
    have hev : evRaw x y (biquadT2 z) =
        evRaw x y oddT +
          aeval x ((toPoly z.n0).map (algebraMap ℚ K)) /
            aeval x ((toPoly z.d).map (algebraMap ℚ K)) := by
      simp only [biquadT2, oddT, evRaw, evRaw_polyE, aeval_map_algebraMap, div_eq_mul_inv]
      ring
    rw [hev, hasElementaryIntegral_add_iff_left hrat]
    exact rawSoundN_of_uok hD 2 p oddT d h hC hconst x y hx hy hgen
  · exact rawSoundN_of_uok hD 2 p t d h hC hconst x y hx hy hgen

/-- Piece 3 wrapper (`biquadT3 g z = n₃ g y / d`): `0 ms` shortcut when `n₃ = 0`, else `D`. -/
def piece3R (D : UE → Option Bool) (g : CPoly ℚ) (z : B4) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (t = biquadT3 g z) && isZero z.n3 then some true
  else rawNOfUOK D 2 p t

theorem rawSound_piece3R {D : UE → Option Bool} (hD : UOK D) (g : CPoly ℚ) (z : B4) :
    RawSound.{0} (piece3R D g z) := by
  intro p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold piece3R at h
  split_ifs at h with hz0
  · obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz0
    obtain ⟨rfl, hn3⟩ := hz0
    have h0p : toPoly z.n3 = 0 := (isZero_iff _).mp hn3
    have hev : evRaw x y (biquadT3 g z) = (0 : F)′ := by
      simp [biquadT3, evRaw, evRaw_polyE, h0p]
    rw [hev]
    exact ⟨fun _ ↦ hasElementaryIntegral_of_deriv 0, fun _ ↦ rfl⟩
  · exact rawSoundN_of_uok hD 2 p t d h hC hconst x y hx hy hgen

/-! ### Fast biquadratic & linear-radical pair dispatch -/

/-- Run `biquadRunG` with `piece1R`, `piece2R`, `piece3R` on two polynomial square roots
`√a₁`, `√a₂`. -/
def runBiquadUOK (D : UE → Option Bool) (a₁ a₂ : UE) (e : UE) : Option Bool :=
  if nodesIn e [.root 2 a₁, .root 2 a₂] then
    (polyOf a₁).bind fun p1 ↦ (polyOf a₂).bind fun p2 ↦
      let a := CPoly.trim p1
      let b := CPoly.trim p2
      let sr := KS.rootSplit 2 (CPoly.trim (CPoly.mul a b))
      let cc := CPoly.trim sr.1
      let g := CPoly.trim sr.2
      (toME (.root 2 a₁) (.root 2 a₂) e).bind fun t ↦
        (norm4 a b t).bind fun z ↦
          biquadRunG (piece1R D z) (piece2R D z) (piece3R D g z) a b cc g t
  else none

theorem runBiquadUOK_ok {D : UE → Option Bool} (hD : UOK D) (a₁ a₂ : UE) :
    UOK (runBiquadUOK D a₁ a₂) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold runBiquadUOK at h
  split_ifs at h with hN
  obtain ⟨p1, hp1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p2, hp2, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hy₁ : ρ (.root 2 a₁) ^ 2 = aeval x (toPoly (trim p1)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₁ (hmem _ (by simp))).trans (polyOf_val x ρ a₁ p1 hp1)
  have hy₂ : ρ (.root 2 a₂) ^ 2 = aeval x (toPoly (trim p2)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₂ (hmem _ (by simp))).trans (polyOf_val x ρ a₂ p2 hp2)
  have hgen : ∀ w : E, w ∈ adjoin Kc ({x, ρ (.root 2 a₁), ρ (.root 2 a₂)} : Set E) :=
    gen_mono hG [.root 2 a₁, .root 2 a₂] hsub _ (Or.inl rfl) (fun s hs ↦ by
      rcases List.mem_pair.mp hs with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  have hv := toME_val x ρ (.root 2 a₁) (.root 2 a₂)
    (fun i ↦ if i = 0 then x else if i = 1 then ρ (.root 2 a₁) else ρ (.root 2 a₂))
    rfl rfl rfl e t ht
  rw [← hv]
  exact biquad_specG.{0} _ _ _ (rawSound_piece1R hD z) (rawSound_piece2R hD z)
    (rawSound_piece3R hD _ z) (trim p1) (trim p2) _ _ t ans h hC hconst x _ _ hx hy₁ hy₂ hgen _
    rfl rfl rfl

/-- Core 2-radical (and degenerate 0/1-radical) dispatch after `normMultiRads`. Orders two
square roots by increasing degree so lower-genus pieces short-circuit `and3L` first, and also
wires `Prep.linRad` when either radical in a pair `[.root k a₁, .root n a₂]` has a linear
radicand. -/
def biquadCore (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [] => runRat e
  | [.root _ _] => D e
  | [.root k₁ a₁, .root k₂ a₂] =>
    let linTry : Unit → Option Bool := fun _ ↦
      ((Prep.linRad k₁ a₁ k₂ a₂).run (rawNOfUOK D) e).orElse fun _ ↦
        (Prep.linRad k₂ a₂ k₁ a₁).run (rawNOfUOK D) e
    if k₁ = 2 ∧ k₂ = 2 then
      let deg1 := ((polyOf a₁).map fun p ↦ (CPoly.trim p).length).getD 999
      let deg2 := ((polyOf a₂).map fun p ↦ (CPoly.trim p).length).getD 999
      let bq := if deg1 ≤ deg2 then runBiquadUOK D a₁ a₂ e else runBiquadUOK D a₂ a₁ e
      bq.orElse linTry
    else linTry ()
  | _ => none

theorem biquadCore_ok {D : UE → Option Bool} (hD : UOK D) : UOK (biquadCore D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold biquadCore at h
  have hlin : ∀ k a n b, (Prep.linRad k a n b).run (rawNOfUOK D) e = some ans →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e)) := fun k a n b hl ↦
    Prep.run_spec (rawNOfUOK D) (rawSoundN_of_uok hD) (Prep.linRad k a n b) e ans hl hC hc x ρ hx
      hR hG
  split at h
  · exact runRat_spec e ans h hC x ρ hx
  · exact hD e ans h Kc E hC hc x ρ hx hR hG
  · dsimp only at h
    split_ifs at h with hk2
    · rcases orElse_some_T h with h | h
      · split_ifs at h
        · exact runBiquadUOK_ok hD _ _ e ans h Kc E hC hc x ρ hx hR hG
        · exact runBiquadUOK_ok hD _ _ e ans h Kc E hC hc x ρ hx hR hG
      · rcases orElse_some_T h with h | h
        · exact hlin _ _ _ _ h
        · exact hlin _ _ _ _ h
    · rcases orElse_some_T h with h | h
      · exact hlin _ _ _ _ h
      · exact hlin _ _ _ _ h
  · cases h

/-- **Fast biquadratic sum & rationalization decider (`uDecideBiquadFast`)**: normalizes rational
and non-squarefree radicands across multi-radical expressions (`normMultiRads 4`), rationalizes
`R(x, √P, √Q)` via `norm4`, strips `n₀ / d`, and decides the eigenpieces lazily via
`uDecideORSq` (plus `Prep.linRad` for linear-radicand pairs). -/
def uDecideBiquadFast : UE → Option Bool :=
  normMultiRads 4 (biquadCore uDecideORSq)

theorem uDecideBiquadFast_ok : UOK uDecideBiquadFast :=
  normMultiRads_ok 4 (biquadCore_ok uDecideORSq_ok)

theorem uDecideBiquadFast_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideBiquadFast e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideBiquadFast_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
