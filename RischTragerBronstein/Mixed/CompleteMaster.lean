import RischTragerBronstein.Mixed.CompleteTrigBridge
import RischTragerBronstein.Mixed.CompleteMore
import RischTragerBronstein.Mixed.CompleteRootG
import RischTragerBronstein.Mixed.CompleteDep
import RischTragerBronstein.Mixed.UnifiedAsinB

/-!
# Unified Master Completeness Theorem

This module unifies the library's total integration decision tracks into a single decidable class,
total `Bool` decision procedure, and completeness theorem over the combined integrand grammar:

* **`Complete`** (`uDecideC`: rational functions, independent `exp`/`log` towers over `ℚ(x)` and
  radical curves `yⁿ = p(x)`, single/biquadratic/multi-square-root algebraic curves, variable
  substitutions `g(eˣ)`, `g(log x)/x`, `g(atan x)/(1+x²)`, `u = log x`, `1/(x − r)`, coprime root
  merges);
* **`CompleteRoot` / `CompleteRootP` / `CompleteRootG`** (`decRT`, `decRTP`, `decRTG`: Kummer
  radicals `ⁿ√a` over transcendental `exp`/`log` towers, with or without simple poles and for
  arbitrary `gcd(j, n) ≥ 1`);
* **`Complete0` / `Complete0K`** (`uDecide0`, `kLDecide`, `kkDecide`: algebraic constants `ⁿ√c`,
  arctangents, two primitives, `ℚ(κ)(λ)` and `ℚ(κ₁, κ₂)`);
* **`CompleteMore`** (`conDecide`, `hexpDecide`, `aeDecide`, `pkDecide`, `xpDecideC`,
  `tDecideXPC`, and `decideCurveTower`: `asin`/`acos` conic primitives, hyperexponentials over
  primitives, `exp` over `exp`/primitives in `ℚ(i)`, algebraic constants beside primitive towers,
  sums of exponentials of polynomials, multi-angle trig, and arbitrary `exp`/`log` towers over
  certified geometrically irreducible plane curves `F(x, y) = 0`);
* **`CompleteTrigBridge`** (`liftTrigTE`, `model_trig_iff_trigB`, Euler's complex-exponential
  bridge lifting single-argument trig decisions directly onto `TE` alongside `u = tan(x/2)` and
  `t = tan x`);
* **`CompleteDep`** (`normDep`, `depOK`: verified dependent-exponential and dependent-radical
  normalization in the function semantics `RealizesF`, feeding into the full master `UE` decider).

Main exports:
* `MasterProblem` (`.uni`, `.trig`, `.trigB`, `.trigN`, `.curve`), `MasterProblem.Model`,
  `MasterProblem.ModelF`;
* `MasterProblem.cls`, `MasterProblem.run`, **`decideMaster_total`**, **`decideMaster`**,
  **`decideMaster_sound`**, **`decideMaster_complete`**, **`decideMaster_spec`**;
* `MasterProblem.clsE`, `MasterProblem.decideMasterE`, `MasterProblem.decideMasterE_spec` (exact
  `Realizes` node-equation semantics without `RealizesF`);
* Monotonicity & subsumption theorems embedding `Problem.cls`, `Problem.clsRG`, `Problem.clsD`, and
  `Problem0.clsK` into `MasterProblem.cls`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Sup

/-! ### Master unified-expression class and runner (`Realizes` and `RealizesF`) -/

/-- **Master class on `UE` in exact node-equation semantics (`Realizes`)**:
combines `Complete`, `CompleteRootG`, `Complete0`, `Complete0K`, and `CompleteMore`. -/
def uClassMasterE (e : UE) : Bool :=
  uClassC e || clsRT e || clsRTP e || clsRTG e ||
  uClass0 e || klClass e || kkClass e ||
  conClass e || hexpClass e || aeClass e || pkClass e || xpClass e

/-- **Master runner on `UE` in exact node-equation semantics (`Realizes`)**. -/
def uRunMasterE (e : UE) : Option Bool :=
  (((((((((((uDecideC e).orElse fun _ ↦ decRT e).orElse fun _ ↦ decRTP e).orElse
    fun _ ↦ decRTG e).orElse fun _ ↦ uDecide0 e).orElse fun _ ↦ kLDecide e).orElse
    fun _ ↦ kkDecide e).orElse fun _ ↦ conDecide e).orElse fun _ ↦ hexpDecide e).orElse
    fun _ ↦ aeDecide e).orElse fun _ ↦ pkDecide e).orElse fun _ ↦ xpDecideC e

theorem uRunMasterE_total (e : UE) (h : uClassMasterE e = true) :
    (uRunMasterE e).isSome = true := by
  unfold uClassMasterE at h
  unfold uRunMasterE
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
        (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (uDecideC_total e h)))))))))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
        (isSome_orElse_left (isSome_orElse_left (isSome_orElse_right (decRT_total e h)))))))))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
        (isSome_orElse_left (isSome_orElse_right (decRTP_total e h))))))))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
        (isSome_orElse_right (decRTG_total e h)))))))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
        (isSome_orElse_right (uDecide0_total e h))))))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_left (isSome_orElse_left (isSome_orElse_right (kLDecide_total e h)))))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_left (isSome_orElse_right (kkDecide_total e h))))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_right (conDecide_total e h)))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_left
      (isSome_orElse_right (hexpDecide_total e h))))
  · exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_right (aeDecide_total e h)))
  · exact isSome_orElse_left (isSome_orElse_right (pkDecide_total e h))
  · exact isSome_orElse_right (xpDecideC_total e h)

theorem uRunMasterE_ok : UOK uRunMasterE := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uRunMasterE at h
  rcases orElse_eq_some h with h | h
  · rcases orElse_eq_some h with h | h
    · rcases orElse_eq_some h with h | h
      · rcases orElse_eq_some h with h | h
        · rcases orElse_eq_some h with h | h
          · rcases orElse_eq_some h with h | h
            · rcases orElse_eq_some h with h | h
              · rcases orElse_eq_some h with h | h
                · rcases orElse_eq_some h with h | h
                  · rcases orElse_eq_some h with h | h
                    · rcases orElse_eq_some h with h | h
                      · exact uDecideC_spec e ans h hC hconst x ρ hx hR hG
                      · exact decRT_spec e ans h hC x ρ hx hR hG
                    · exact decRTP_spec e ans h hC x ρ hx hR hG
                  · exact decRTG_spec e ans h hC x ρ hx hR hG
                · exact uDecide0_spec e ans h hC hconst x ρ hx hR hG
              · exact kLDecide_spec e ans h hC x ρ hx hR hG
            · exact kkDecide_spec e ans h hC x ρ hx hR hG
          · exact conDecide_spec e ans h hC x ρ hx hR hG
        · exact hexpDecide_spec e ans h hC x ρ hx hR hG
      · exact aeDecide_spec e ans h hC x ρ hx hR hG
    · exact pkDecide_ok e ans h K' F' hC hconst x ρ hx hR hG
  · exact xpDecideC_spec e ans h hC hconst x ρ hx hR hG

theorem uRunMasterE_decidesTotal : DecidesTotal uClassMasterE uRunMasterE :=
  ⟨uRunMasterE_total, uRunMasterE_ok⟩

/-- **Master class on `UE` in function semantics (`RealizesF`)**: `uClassMasterE` or dependent
nodes normalized by `normDep` (`CompleteDep`) landing in `uClassMasterE`. -/
def uClassMaster (e : UE) : Bool :=
  uClassMasterE e || (depOK e && uClassMasterE (normDep e))

/-- **Master runner on `UE` in function semantics (`RealizesF`)**. -/
def uRunMaster (e : UE) : Option Bool :=
  (uRunMasterE e).orElse fun _ ↦ if depOK e then uRunMasterE (normDep e) else none

theorem uRunMaster_total (e : UE) (h : uClassMaster e = true) :
    (uRunMaster e).isSome = true := by
  simp only [uClassMaster, Bool.or_eq_true, Bool.and_eq_true] at h
  unfold uRunMaster
  rcases h with h | ⟨hd, h⟩
  · exact isSome_orElse_left (uRunMasterE_total e h)
  · refine isSome_orElse_right ?_
    rw [if_pos hd]
    exact uRunMasterE_total _ h

theorem uRunMaster_okF : UOKF uRunMaster := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hRF hG
  unfold uRunMaster at h
  rcases orElse_eq_some h with h | h
  · exact uRunMasterE_ok e ans h K' F' hC hconst x ρ hx hRF.1 hG
  · by_cases hd : depOK e = true
    · rw [if_pos hd] at h
      obtain ⟨ρ', hR', hG', hv'⟩ := normDep_spec e hd x ρ hRF hG
      rw [← hv']
      exact uRunMasterE_ok _ ans h K' F' hC hconst x ρ' hx hR' hG'
    · rw [if_neg hd] at h; cases h

/-! ### Master trigonometric classes and runners (`UT`, `TE`, `UTN`) -/

/-- **Master class on `UT` (argument `b`)**: `trigChk b u` and Euler reading in `uClassMasterE`. -/
def tClassMasterB (b : UE) (u : UT) : Bool :=
  trigChk b u && uClassMasterE (u.read b)

/-- **Master runner on `UT` (argument `b`)**: `tDecide`, `tDecideKL`, `tDecideKK`, `tDecideAE`,
`tDecidePK`, then `runTrigG uRunMasterE` covering every remaining `uClassMasterE` route. -/
def tRunMasterB (b : UE) (u : UT) : Option Bool :=
  (((((tDecide b u).orElse fun _ ↦ tDecideKL b u).orElse fun _ ↦ tDecideKK b u).orElse
    fun _ ↦ tDecideAE b u).orElse fun _ ↦ tDecidePK b u).orElse
    fun _ ↦ runTrigG uRunMasterE b u

theorem tRunMasterB_total (b : UE) (u : UT) (h : tClassMasterB b u = true) :
    (tRunMasterB b u).isSome = true := by
  simp only [tClassMasterB, Bool.and_eq_true] at h
  unfold tRunMasterB
  refine isSome_orElse_right ?_
  unfold runTrigG
  have h1 : (decide (UT.kap ∉ (u.shadow b).nodes) && decide (UT.tau b ∉ (u.shadow b).nodes) &&
      decide (UT.tau b ∈ (u.read b).nodes)) = true := h.1
  rw [if_pos h1]
  exact uRunMasterE_total _ h.2

theorem tRunMasterB_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (u : UT) (ans : Bool) (h : tRunMasterB b u = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (u.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (u.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (u.val x ρ S C) := by
  unfold tRunMasterB at h
  rcases orElse_eq_some h with h | h
  · rcases orElse_eq_some h with h | h
    · rcases orElse_eq_some h with h | h
      · rcases orElse_eq_some h with h | h
        · rcases orElse_eq_some h with h | h
          · exact tDecide_spec b u ans h hC x ρ S C hx hR hS hCd hSC hG
          · exact tDecideKL_spec b u ans h hC x ρ S C hx hR hS hCd hSC hG
        · exact tDecideKK_spec b u ans h hC x ρ S C hx hR hS hCd hSC hG
      · exact tDecideAE_spec b u ans h hC x ρ S C hx hR hS hCd hSC hG
    · exact tDecidePK_spec b u ans h hC x ρ S C hx hR hS hCd hSC hG
  · exact runTrigG_spec uRunMasterE uRunMasterE_ok b u ans h hC x ρ S C hx hR hS hCd hSC hG

/-- `u = tan(x/2)` on `TE` landing anywhere in `uClassMasterE`. -/
def clsHalfMaster (e : TE) : Bool :=
  match TE.sig e with
  | some e' => halfOK e e' && uClassMasterE (.mul dxdu e')
  | none => false

/-- `t = tan x` on `TE` landing anywhere in `uClassMasterE`. -/
def clsTanMaster (e : TE) : Bool :=
  match tanSig e with
  | some e' => tanOK e e' && uClassMasterE (tanE e')
  | none => false

/-- **Master class on `TE`**: `u = tan(x/2)`, `t = tan x`, or `CompleteTrigBridge` Euler reading
at `b = x` landing in `uClassMasterE`. -/
def tClassMasterTE (e : TE) : Bool :=
  clsHalfMaster e || clsTanMaster e || liftTrigCls (tClassMasterB .x) e

/-- **Master runner on `TE`**: `tDecideC`, then `hDecideG uRunMasterE`, `tDecTanG uRunMasterE`,
then `liftTrigTE (tRunMasterB .x)` via `CompleteTrigBridge`. -/
def tRunMasterTE (e : TE) : Option Bool :=
  (((tDecideC e).orElse fun _ ↦ hDecideG uRunMasterE e).orElse
    fun _ ↦ tDecTanG uRunMasterE e).orElse
    fun _ ↦ liftTrigTE (tRunMasterB .x) e

theorem tRunMasterTE_total (e : TE) (h : tClassMasterTE e = true) :
    (tRunMasterTE e).isSome = true := by
  simp only [tClassMasterTE, Bool.or_eq_true] at h
  unfold tRunMasterTE
  rcases h with (h | h) | h
  · refine isSome_orElse_left (isSome_orElse_left (isSome_orElse_right ?_))
    unfold clsHalfMaster at h
    unfold hDecideG
    rcases hd : TE.sig e with _ | e'
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only [Bool.and_eq_true] at h
      rw [Option.bind_some, if_pos h.1]
      exact uRunMasterE_total _ h.2
  · refine isSome_orElse_left (isSome_orElse_right ?_)
    unfold clsTanMaster at h
    unfold tDecTanG
    rcases hd : tanSig e with _ | e'
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only [Bool.and_eq_true] at h
      rw [Option.bind_some, if_pos h.1]
      exact uRunMasterE_total _ h.2
  · exact isSome_orElse_right (liftTrigTE_total (tRunMasterB_total .x) e h)

theorem tRunMasterTE_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : TE) (ans : Bool) (h : tRunMasterTE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : (Problem.trig e).Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  unfold tRunMasterTE at h
  rcases orElse_eq_some h with h | h
  · obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    rcases orElse_eq_some h with h | h
    · rcases orElse_eq_some h with h | h
      · exact tDecideC_spec e ans h hC hconst x S C ρ hx hS hCd hSC hR hG
      · exact hDecideG_spec uRunMasterE uRunMasterE_ok e ans h hC hconst x S C ρ hx hS hCd hSC hR hG
    · exact tDecTanG_spec uRunMasterE uRunMasterE_ok e ans h hC hconst x S C ρ hx hS hCd hSC hR hG
  · exact liftTrigTE_spec (tRunMasterB .x)
      (fun u ans h hC v hvB ↦ by
        obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hvB
        exact tRunMasterB_spec .x u ans h hC x ρ S C hx hR hS hCd hSC hG)
      e ans h hC v hv

/-! ### The combined master grammar `MasterProblem`, models, and unified completeness theorem -/

/-- **The combined master grammar of integration problems**:
* `.uni e`: rational, exponential, logarithmic, arctangent, algebraic-constant, and radical
  expressions (`UE`);
* `.trig e`: trigonometric expressions in `x`, `sin x`, `cos x` with arbitrary nodes (`TE`);
* `.trigB b u`: sines and cosines of multiples of an arbitrary unified argument `b` (`UT`);
* `.trigN bs u`: sines and cosines of multiple polynomial/unified arguments `bs` (`UTN`);
* `.curve F e`: arbitrary `exp`/`log` towers over a plane algebraic curve `F(x, y) = 0` (`EE`). -/
inductive MasterProblem : Type
  | uni (e : UE)
  | trig (e : TE)
  | trigB (b : UE) (u : UT)
  | trigN (bs : List UE) (u : UTN)
  | curve (F : Sup.BPoly ℚ) (e : EE)

namespace MasterProblem

/-- Embed `Problem` into `MasterProblem`. -/
def ofProblem : Problem → MasterProblem
  | .uni e => .uni e
  | .trig e => .trig e
  | .curve F e => .curve F e

/-- Embed `Problem0` into `MasterProblem`. -/
def ofProblem0 : Problem0 → MasterProblem
  | .of p => ofProblem p
  | .trigB b u => .trigB b u

/-- **Exact node-equation models (`Realizes`)** of a `MasterProblem` in a differential field `E`
over its constants `Kc`. For `.curve F e`, `ts : ℕ → E` realizes the `exp`/`log` tower nodes of
`e` above the curve `F(x, y) = 0`. -/
def Model (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] : MasterProblem → E → Prop
  | .uni e, v => (Problem.uni e).Model Kc E v
  | .trig e, v => (Problem.trig e).Model Kc E v
  | .trigB b u, v => (Problem0.trigB b u).Model Kc E v
  | .trigN bs u, v =>
    ∃ (x : E) (ρ : UE → E) (S C : ℕ → E), x′ = 1 ∧ UE.Realizes x ρ (u.shadow bs) ∧
      (∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j) ∧
      (∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j)) ∧
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) ∧
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (u.shadow bs).nodes}))) ∧
      v = u.val x ρ S C
  | .curve F e, v =>
    ∃ (x y : E) (ts : ℕ → E), x′ = 1 ∧
      (((toB F).map (Polynomial.mapRingHom (algebraMap ℚ Kc))).map
        (Polynomial.aeval x).toRingHom).eval y = 0 ∧
      (∀ i a, e.nodesOf[i]? = some (EE.exp a) →
        (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0) ∧
      (∀ i a, e.nodesOf[i]? = some (EE.log a) →
        (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a) ∧
      (∀ z : E, z ∈ adjoin Kc (insert x (insert y (ts '' Set.Iio e.nodesOf.length)))) ∧
      v = evNy x y ts e.nodesOf e

/-- **Function-semantics models (`RealizesF`)** of a `MasterProblem`: as `Model`, with `RealizesF`
(`ExpRel` and `RootRel`) on `.uni e`. -/
def ModelF (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] : MasterProblem → E → Prop
  | .uni e, v => (Problem.uni e).ModelF Kc E v
  | p, v => p.Model Kc E v

lemma ModelF.model {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    [CharZero Kc] [CharZero E] {p : MasterProblem} {v : E} (h : p.ModelF Kc E v) :
    p.Model Kc E v := by
  cases p with
  | uni e =>
    rcases h with ⟨x, ρ, hx, hRF, hG, hv⟩
    exact ⟨x, ρ, hx, hRF.1, hG, hv⟩
  | _ => exact h

/-- Every rational curve model `(Problem.curve F e).Model` (`e.nf && e.nodesOf.isEmpty`) is a
curve-tower `MasterProblem.Model`. -/
lemma model_of_problem_curve {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    [CharZero Kc] [CharZero E] {F : Sup.BPoly ℚ} {e : EE} (hnf : e.nf = true)
    (hem : e.nodesOf.isEmpty = true) {v : E} (hv : (Problem.curve F e).Model Kc E v) :
    (MasterProblem.curve F e).Model Kc E v := by
  obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
  have hnil : e.nodesOf = [] := List.isEmpty_iff.mp hem
  refine ⟨x, y, fun _ ↦ 0, hx, hy,
    fun i a h ↦ by rw [hnil] at h; simp at h,
    fun i a h ↦ by rw [hnil] at h; simp at h, ?_,
    (evNy_eq_evRaw x y (fun _ ↦ 0) e.nodesOf e hnf).symm⟩
  intro z
  rw [hnil]
  have hI0 : (Set.Iio 0 : Set ℕ) = ∅ := by ext k; simp
  rw [List.length_nil, hI0, Set.image_empty]
  have hset : (insert x (insert y (∅ : Set E))) = ({x, y} : Set E) := by ext w; simp
  rw [hset]
  have hz : z ∈ Kc⟮x⟯⟮y⟯ := hgen z
  have hle : (Kc⟮x⟯⟮y⟯).restrictScalars Kc ≤ adjoin Kc ({x, y} : Set E) := by
    intro w hw
    have hxM : x ∈ adjoin Kc ({x, y} : Set E) := subset_adjoin Kc _ (Or.inl rfl)
    have hyM : y ∈ adjoin Kc ({x, y} : Set E) := subset_adjoin Kc _ (Or.inr rfl)
    let M : IntermediateField Kc⟮x⟯ E :=
      ((adjoin Kc ({x, y} : Set E)).toSubfield).toIntermediateField fun ⟨a, ha⟩ ↦
        (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxM)) ha
    have hle' : Kc⟮x⟯⟮y⟯ ≤ M := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyM)
    exact hle' hw
  exact hle hz

/-- **Exact-semantics master class (`Realizes` only).** -/
def clsE : MasterProblem → Bool
  | .uni e => uClassMasterE e
  | .trig e => tClassMasterTE e
  | .trigB b u => tClassMasterB b u
  | .trigN bs u => tClassXP bs u
  | .curve F e => clsCurveTower F e

/-- **Exact-semantics master runner.** -/
def runE : MasterProblem → Option Bool
  | .uni e => uRunMasterE e
  | .trig e => tRunMasterTE e
  | .trigB b u => tRunMasterB b u
  | .trigN bs u => tDecideXPC bs u
  | .curve F e => decideCurveTower F e

theorem runE_total (p : MasterProblem) (h : p.clsE = true) : p.runE.isSome = true := by
  cases p with
  | uni e => exact uRunMasterE_total e h
  | trig e => exact tRunMasterTE_total e h
  | trigB b u => exact tRunMasterB_total b u h
  | trigN bs u => exact tDecideXPC_total bs u h
  | curve F e => exact decideCurveTower_total F e h

/-- **Exact-semantics total decision (`Realizes` only, no `RealizesF`).** -/
def decideMasterE (p : MasterProblem) (h : p.clsE = true) : Bool :=
  p.runE.get (p.runE_total h)

theorem runE_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (ans : Bool) (hs : p.runE = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    exact uRunMasterE_ok e ans hs Kc E hC hconst x ρ hx hR hG
  | trig e =>
    exact tRunMasterTE_spec e ans hs hC hconst v hv
  | trigB b u =>
    obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
    exact tRunMasterB_spec b u ans hs hC x ρ S C hx hR hS hCd hSC hG
  | trigN bs u =>
    obtain ⟨x, ρ, S, C, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
    exact tDecideXPC_spec bs u ans hs hC x ρ S C hx hR hS hCd hSC hG
  | curve F e =>
    obtain ⟨x, y, ts, hx, hy, hexp, hlog, hgen, rfl⟩ := hv
    exact decideCurveTower_spec F e ans hs hC hconst x y ts hx hy hexp hlog hgen

theorem decideMasterE_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : p.clsE = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideMasterE h = true ↔ HasElementaryIntegral v :=
  runE_spec p _ (Option.some_get _).symm hC hconst v hv

/-- **Unified master class** (uniting `Complete0K`, `CompleteRootG`, `CompleteDep`,
`CompleteTrigBridge`, and `CompleteMore`). -/
def cls : MasterProblem → Bool
  | .uni e => uClassMaster e
  | p => p.clsE

/-- **Unified master runner.** -/
def run : MasterProblem → Option Bool
  | .uni e => uRunMaster e
  | p => p.runE

lemma cls_of_clsE (p : MasterProblem) (h : p.clsE = true) : p.cls = true := by
  cases p with
  | uni e => simp only [cls, uClassMaster, Bool.or_eq_true]; exact Or.inl h
  | _ => exact h

end MasterProblem

/-! ### Top-level unified master decidability & completeness theorems -/

/-- **Master totality theorem**: `MasterProblem.run` never returns `none` on `MasterProblem.cls`. -/
theorem decideMaster_total (p : MasterProblem) (h : p.cls = true) : p.run.isSome = true := by
  cases p with
  | uni e => exact uRunMaster_total e h
  | trig e => exact tRunMasterTE_total e h
  | trigB b u => exact tRunMasterB_total b u h
  | trigN bs u => exact tDecideXPC_total bs u h
  | curve F e => exact decideCurveTower_total F e h

/-- **Unified master total decision** (`Bool`, no bound, no certificate, no search, no `Option`). -/
def decideMaster (p : MasterProblem) (h : p.cls = true) : Bool :=
  p.run.get (decideMaster_total p h)

/-- **Master soundness & completeness (`↔`)**: in every `ModelF`, `decideMaster p h = true` iff
`v` has an elementary integral. -/
theorem decideMaster_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.ModelF Kc E v) :
    decideMaster p h = true ↔ HasElementaryIntegral v := by
  have hs : p.run = some (decideMaster p h) := (Option.some_get _).symm
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hRF, hG, rfl⟩ := hv
    exact uRunMaster_okF e _ hs Kc E hC hconst x ρ hx hRF hG
  | trig e => exact MasterProblem.runE_spec (.trig e) _ hs hC hconst v hv
  | trigB b u => exact MasterProblem.runE_spec (.trigB b u) _ hs hC hconst v hv
  | trigN bs u => exact MasterProblem.runE_spec (.trigN bs u) _ hs hC hconst v hv
  | curve F e => exact MasterProblem.runE_spec (.curve F e) _ hs hC hconst v hv

/-- **Master soundness (`→`)**: if `decideMaster p h = true`, then `v` has an elementary
integral. -/
theorem decideMaster_sound {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.ModelF Kc E v) (hd : decideMaster p h = true) :
    HasElementaryIntegral v :=
  (decideMaster_spec p h hC hconst v hv).mp hd

/-- **Master completeness (`←`)**: if `v` has an elementary integral, then
`decideMaster p h = true`. -/
theorem decideMaster_complete {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.ModelF Kc E v) (hint : HasElementaryIntegral v) :
    decideMaster p h = true :=
  (decideMaster_spec p h hC hconst v hv).mpr hint

instance : DecidablePred fun p : MasterProblem ↦ p.cls = true := fun _ ↦ inferInstance
instance : DecidablePred fun p : MasterProblem ↦ p.clsE = true := fun _ ↦ inferInstance

/-! ### Subsumption of `Complete`, `CompleteRootG`, `CompleteDep`, and `Complete0K` -/

lemma uClassMasterE_of_uClass (e : UE) (h : uClass e = true) : uClassMasterE e = true := by
  have hc : uClassC e = true := by simp [uClassC, h]
  simp [uClassMasterE, hc]

lemma tClassMasterTE_of_tClassC (e : TE) (h : tClassC e = true) : tClassMasterTE e = true := by
  simp only [tClassC, Bool.or_eq_true] at h
  rcases h with h | h
  · have h' : clsHalfMaster e = true := by
      unfold clsHalf at h; unfold clsHalfMaster
      rcases hs : TE.sig e with _ | e'
      · rw [hs] at h; cases h
      · rw [hs] at h; simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, uClassMasterE_of_uClass _ h.2⟩
    simp [tClassMasterTE, h']
  · have h' : clsTanMaster e = true := by
      unfold clsTan at h; unfold clsTanMaster
      rcases hs : tanSig e with _ | e'
      · rw [hs] at h; cases h
      · rw [hs] at h; simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, uClassMasterE_of_uClass _ h.2⟩
    simp [tClassMasterTE, h']

/-- `CompleteRootG` (`Problem.clsRG`) is contained in `MasterProblem.cls`. -/
theorem cls_of_problem_clsRG (p : Problem) (h : p.clsRG = true) :
    (MasterProblem.ofProblem p).cls = true := by
  apply MasterProblem.cls_of_clsE
  cases p with
  | uni e =>
    simp only [Problem.clsRG, Bool.or_eq_true] at h
    simp only [MasterProblem.ofProblem, MasterProblem.clsE, uClassMasterE, Bool.or_eq_true]
    rcases h with ((h | h) | h) | h
    · left; left; left; left; left; left; left; left; left; left; left; exact h
    · left; left; left; left; left; left; left; left; left; left; right; exact h
    · left; left; left; left; left; left; left; left; left; right; exact h
    · left; left; left; left; left; left; left; left; right; exact h
  | trig e => exact tClassMasterTE_of_tClassC e h
  | curve F e => exact clsCurveTower_of_clsCurve F e h

/-- `CompleteDep` (`Problem.clsD`) is contained in `MasterProblem.cls`. -/
theorem cls_of_problem_clsD (p : Problem) (h : p.clsD = true) :
    (MasterProblem.ofProblem p).cls = true := by
  cases p with
  | uni e =>
    have subR : ∀ w : UE, (Problem.uni w).clsR = true → uClassMasterE w = true := fun w hw ↦ by
      simp only [Problem.clsR, Bool.or_eq_true] at hw
      simp only [uClassMasterE, Bool.or_eq_true]
      rcases hw with hw | hw
      · left; left; left; left; left; left; left; left; left; left; left; exact hw
      · left; left; left; left; left; left; left; left; left; left; right; exact hw
    simp only [Problem.clsD, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [MasterProblem.ofProblem, MasterProblem.cls, uClassMaster, Bool.or_eq_true,
      Bool.and_eq_true]
    rcases h with h | ⟨hd, h⟩
    · exact Or.inl (subR e h)
    · exact Or.inr ⟨hd, subR _ h⟩
  | trig e => exact MasterProblem.cls_of_clsE _ (tClassMasterTE_of_tClassC e h)
  | curve F e => exact MasterProblem.cls_of_clsE _ (clsCurveTower_of_clsCurve F e h)

/-- `Complete0K` (`Problem0.clsK`) is contained in `MasterProblem.cls`. -/
theorem cls_of_problem0_clsK (p : Problem0) (h : p.clsK = true) :
    (MasterProblem.ofProblem0 p).cls = true := by
  apply MasterProblem.cls_of_clsE
  cases p with
  | of q =>
    simp only [Problem0.clsK, Problem0.cls, Bool.or_eq_true] at h
    cases q with
    | uni e =>
      simp only [Problem.cls, Problem0.cls0X, Problem0.clsKX, Bool.or_eq_true] at h
      simp only [MasterProblem.ofProblem0, MasterProblem.ofProblem, MasterProblem.clsE,
        uClassMasterE, Bool.or_eq_true]
      rcases h with (h | h) | (h | h)
      · left; left; left; left; left; left; left; left; left; left; left; exact h
      · left; left; left; left; left; left; left; right; exact h
      · left; left; left; left; left; left; right; exact h
      · left; left; left; left; left; right; exact h
    | trig e =>
      simp only [Problem.cls, Problem0.cls0X, Problem0.clsKX, Bool.false_eq_true, or_false] at h
      exact tClassMasterTE_of_tClassC e h
    | curve F e =>
      simp only [Problem.cls, Problem0.cls0X, Problem0.clsKX, Bool.false_eq_true, or_false] at h
      exact clsCurveTower_of_clsCurve F e h
  | trigB b u =>
    simp only [Problem0.clsK, Problem0.cls, Problem0.clsKX, tClass0, tClassKL, tClassKK,
      Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [MasterProblem.ofProblem0, MasterProblem.clsE, tClassMasterB, Bool.and_eq_true]
    rcases h with ⟨h1, h2⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨h1, ?_⟩
      simp only [uClassMasterE, Bool.or_eq_true]
      left; left; left; left; left; left; left; right; exact h2
    · refine ⟨h1, ?_⟩
      simp only [uClassMasterE, Bool.or_eq_true]
      left; left; left; left; left; left; right; exact h2
    · refine ⟨h1, ?_⟩
      simp only [uClassMasterE, Bool.or_eq_true]
      left; left; left; left; left; right; exact h2

end Uni
