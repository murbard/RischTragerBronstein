import RischTragerBronstein.Mixed.GCheckHom
import RischTragerBronstein.Mixed.GermEq183

/-!
# The antiderivative check, for the functions themselves (a276)

`gCheck_spec_hom` (`Mixed/GCheckHom.lean`) in the field `Mer z₀` of germs of meromorphic
functions at a point `z₀` (`Transcendence/GermField.lean`), read back as a statement on
functions.

* `AntiSpec.pointwise`: an antiderivative identity between germs is an identity between the
  functions on a punctured neighbourhood of `z₀` (`ME.pv`: the function of an expression in
  given atom functions; the derivative of a logarithm `c log u` is written `c u′/u`).
* `tdClev d`, `tdσ d`: a tower given as a list of generators (head = the last one added), each
  the exponential, the logarithm, the arctangent of an expression `a` in the generators before
  it, or `tan(a/2)` (read as `(E - 1)/(i (E + 1))`, `E = exp(i a)`, `i = (-1)^(1/2)`), or
  `log q` for a rational `q`; its description (`CLev`) and the expression (`UE`) of each atom.
* `TDGood z₀ ov d`: `z₀` is a good point of each generator (`Uni.RM.Good`) and no denominator of
  a generator (`TG.densU`: those of its argument; `exp(i a) + 1` for `tan(a/2)`) vanishes
  identically near `z₀`.
* **`towerAnti_real`**: if `gCheck` accepts the candidate in the description `tdClev d`, at
  every good point `z₀` near which no visible denominator (`GAnti.dens`) vanishes identically,
  the function of the integrand is, on a punctured neighbourhood of `z₀`, the derivative of the
  candidate. The generators may be dependent (`exp(log(x)/2)` over `log(x)`): nothing is
  assumed on them beyond their definition as functions.

No axiom beyond the three standard ones (the equations of the nodes are `Uni.GE.real4_M`).
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace GenAnti

open CPoly Uni Uni.RM Uni.GE

/-- The function of an expression, from the functions of its atoms. -/
def ME.pv (f : ℕ → ℂ → ℂ) : ME → ℂ → ℂ
  | .atom i => f i
  | .cst q => fun _ ↦ (q : ℂ)
  | .add a b => fun z ↦ ME.pv f a z + ME.pv f b z
  | .mul a b => fun z ↦ ME.pv f a z * ME.pv f b z
  | .neg a => fun z ↦ -ME.pv f a z
  | .inv a => fun z ↦ (ME.pv f a z)⁻¹

/-- The arguments of the inverses of an expression. -/
def ME.dens : ME → List ME
  | .atom _ => []
  | .cst _ => []
  | .add a b => ME.dens a ++ ME.dens b
  | .mul a b => ME.dens a ++ ME.dens b
  | .neg a => ME.dens a
  | .inv a => a :: ME.dens a

/-- **The visible denominators** of an integrand and a candidate: the arguments of their
inverses, the arguments of the logarithms, the values `s(U)` of the root sums. -/
def GAnti.dens (A : GAnti) (e : ME) : List ME :=
  e.dens ++ A.v.dens ++ A.logs.flatMap (fun cu ↦ cu.1.dens ++ cu.2.dens ++ [cu.2]) ++
    A.rs.flatMap (fun t ↦ t.1.dens ++ t.2.2.2.dens ++ [ME.polyAt t.2.2.2 t.2.2.1])

variable {z₀ : ℂ}

/-- The germ `a` is the germ of the function `f`. -/
def Rep (a : Mer z₀) (f : ℂ → ℂ) : Prop := ∃ hf : MeromorphicAt f z₀, a = mk f hf

namespace Rep

variable {a b : Mer z₀} {f g : ℂ → ℂ}

lemma add (ha : Rep a f) (hb : Rep b g) : Rep (a + b) (fun z ↦ f z + g z) := by
  obtain ⟨hf, rfl⟩ := ha
  obtain ⟨hg, rfl⟩ := hb
  exact ⟨hf.add hg, rfl⟩

lemma mul (ha : Rep a f) (hb : Rep b g) : Rep (a * b) (fun z ↦ f z * g z) := by
  obtain ⟨hf, rfl⟩ := ha
  obtain ⟨hg, rfl⟩ := hb
  exact ⟨hf.mul hg, rfl⟩

lemma neg (ha : Rep a f) : Rep (-a) (fun z ↦ -f z) := by
  obtain ⟨hf, rfl⟩ := ha
  exact ⟨hf.neg, rfl⟩

lemma inv (ha : Rep a f) : Rep a⁻¹ (fun z ↦ (f z)⁻¹) := by
  obtain ⟨hf, rfl⟩ := ha
  exact ⟨hf.inv, rfl⟩

lemma div (ha : Rep a f) (hb : Rep b g) : Rep (a / b) (fun z ↦ f z / g z) := by
  have h := ha.mul hb.inv
  rw [← div_eq_mul_inv] at h
  have e : (fun z ↦ f z * (g z)⁻¹) = fun z ↦ f z / g z := by
    funext z
    rw [div_eq_mul_inv]
  rwa [e] at h

lemma deriv (ha : Rep a f) : Rep a′ (_root_.deriv f) := by
  obtain ⟨hf, rfl⟩ := ha
  exact ⟨hf.deriv, rfl⟩

lemma ratCast (q : ℚ) : Rep (q : Mer z₀) (fun _ ↦ (q : ℂ)) :=
  ⟨MeromorphicAt.const _ z₀, ratCast_eq q⟩

lemma zero : Rep (0 : Mer z₀) (fun _ ↦ 0) := ⟨MeromorphicAt.const 0 z₀, mk_zero⟩

lemma eq (ha : Rep a f) (hb : Rep a g) : f =ᶠ[𝓝[≠] z₀] g := by
  obtain ⟨hf, rfl⟩ := ha
  obtain ⟨hg, h⟩ := hb
  exact (mk_eq_mk hf hg).mp h

lemma ne_zero_iff (ha : Rep a f) : a ≠ 0 ↔ ¬ f =ᶠ[𝓝[≠] z₀] 0 := by
  obtain ⟨hf, rfl⟩ := ha
  exact mk_ne_zero_iff f hf

lemma listSum {ι : Type*} (l : List ι) (F : ι → Mer z₀) (φ : ι → ℂ → ℂ)
    (h : ∀ i ∈ l, Rep (F i) (φ i)) : Rep (l.map F).sum (fun z ↦ (l.map fun i ↦ φ i z).sum) := by
  induction l with
  | nil => exact zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

/-- A polynomial over `ℚ` at a germ. -/
lemma aevalQ (ha : Rep a f) : ∀ q : CPoly ℚ,
    Rep (aeval a (toPoly q)) (fun z ↦ aeval (f z) (toPoly q))
  | [] => by
    simp only [toPoly_nil, map_zero]
    exact zero
  | c :: cs => by
    simp only [toPoly_cons, map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
    exact (ratCast c).add (ha.mul (aevalQ ha cs))

end Rep

/-- **The value of an expression in the germs is the germ of its function.** -/
lemma rep_ev (f : ℕ → ℂ → ℂ) (hf : ∀ i, MeromorphicAt (f i) z₀) :
    ∀ a : ME, Rep (a.ev fun i ↦ mk (f i) (hf i)) (a.pv f)
  | .atom i => ⟨hf i, rfl⟩
  | .cst q => Rep.ratCast q
  | .add a b => (rep_ev f hf a).add (rep_ev f hf b)
  | .mul a b => (rep_ev f hf a).mul (rep_ev f hf b)
  | .neg a => (rep_ev f hf a).neg
  | .inv a => (rep_ev f hf a).inv

/-- **An antiderivative identity between germs is an identity between the functions** on a
punctured neighbourhood of the point; the coefficients of the logarithms have derivative zero
there. -/
theorem AntiSpec.pointwise (f : ℕ → ℂ → ℂ) (hf : ∀ i, MeromorphicAt (f i) z₀) {A : GAnti}
    {e : ME} (h : AntiSpec (fun i ↦ mk (f i) (hf i)) A e) :
    (∀ᶠ z in 𝓝[≠] z₀, e.pv f z = deriv (A.v.pv f) z +
        (A.logs.map fun cu ↦ cu.1.pv f z * (deriv (cu.2.pv f) z / cu.2.pv f z)).sum +
        (A.rs.map fun t ↦ t.1.pv f z * (deriv (t.2.2.2.pv f) z *
          (aeval (t.2.2.2.pv f z) (toPoly t.2.1) /
            aeval (t.2.2.2.pv f z) (toPoly t.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (cu.1.pv f) =ᶠ[𝓝[≠] z₀] 0) ∧
      ∀ t ∈ A.rs, deriv (t.1.pv f) =ᶠ[𝓝[≠] z₀] 0 := by
  have hr := rep_ev f hf
  refine ⟨?_, fun cu hcu ↦ ?_, fun t ht ↦ ?_⟩
  · have hL := hr e
    rw [h.1] at hL
    have hR := ((hr A.v).deriv.add (Rep.listSum A.logs _ _ fun cu _ ↦
        (hr cu.1).mul ((hr cu.2).deriv.div (hr cu.2)))).add
      (Rep.listSum A.rs _ _ fun t _ ↦ (hr t.1).mul ((hr t.2.2.2).deriv.mul
        (((hr t.2.2.2).aevalQ t.2.1).div ((hr t.2.2.2).aevalQ t.2.2.1))))
    exact hL.eq hR
  · have h1 := (hr cu.1).deriv
    rw [(h.2.1 cu hcu).1] at h1
    exact h1.eq Rep.zero
  · have h1 := (hr t.1).deriv
    rw [(h.2.2 t ht).1] at h1
    exact h1.eq Rep.zero

/-- Denominators that do not vanish identically near `z₀` are non-zero germs. -/
lemma good_of_dens (f : ℕ → ℂ → ℂ) (hf : ∀ i, MeromorphicAt (f i) z₀) :
    ∀ a : ME, (∀ D ∈ a.dens, ¬ D.pv f =ᶠ[𝓝[≠] z₀] 0) → a.Good fun i ↦ mk (f i) (hf i)
  | .atom _, _ => trivial
  | .cst _, _ => trivial
  | .add a b, h => ⟨good_of_dens f hf a fun D hD ↦ h D (List.mem_append_left _ hD),
      good_of_dens f hf b fun D hD ↦ h D (List.mem_append_right _ hD)⟩
  | .mul a b, h => ⟨good_of_dens f hf a fun D hD ↦ h D (List.mem_append_left _ hD),
      good_of_dens f hf b fun D hD ↦ h D (List.mem_append_right _ hD)⟩
  | .neg a, h => good_of_dens f hf a h
  | .inv a, h => ⟨good_of_dens f hf a fun D hD ↦ h D (List.mem_cons_of_mem _ hD),
      (rep_ev f hf a).ne_zero_iff.mpr (h a List.mem_cons_self)⟩

lemma gantiGood_of_dens (f : ℕ → ℂ → ℂ) (hf : ∀ i, MeromorphicAt (f i) z₀) (A : GAnti) (e : ME)
    (h : ∀ D ∈ A.dens e, ¬ D.pv f =ᶠ[𝓝[≠] z₀] 0) : A.Good (fun i ↦ mk (f i) (hf i)) e := by
  have hg := good_of_dens f hf
  simp only [GAnti.dens, List.mem_append, List.mem_flatMap] at h
  refine ⟨hg e fun D hD ↦ h D (Or.inl (Or.inl (Or.inl hD))),
    hg A.v fun D hD ↦ h D (Or.inl (Or.inl (Or.inr hD))), fun cu hcu ↦ ⟨?_, ?_, ?_⟩,
    fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hg _ fun D hD ↦ h D (Or.inl (Or.inr ⟨cu, hcu, Or.inl (Or.inl hD)⟩))
  · exact hg _ fun D hD ↦ h D (Or.inl (Or.inr ⟨cu, hcu, Or.inl (Or.inr hD)⟩))
  · exact (rep_ev f hf cu.2).ne_zero_iff.mpr
      (h _ (Or.inl (Or.inr ⟨cu, hcu, Or.inr (List.mem_singleton_self _)⟩)))
  · exact hg _ fun D hD ↦ h D (Or.inr ⟨t, ht, Or.inl (Or.inl hD)⟩)
  · exact hg _ fun D hD ↦ h D (Or.inr ⟨t, ht, Or.inl (Or.inr hD)⟩)
  · rw [← ev_polyAt]
    exact (rep_ev f hf _).ne_zero_iff.mpr
      (h _ (Or.inr ⟨t, ht, Or.inr (List.mem_singleton_self _)⟩))

/-! ### Towers of exponentials, logarithms and arctangents, as functions -/

/-- A generator: `log q` (a constant), or the exponential, logarithm, arctangent of an
expression in the generators before it. -/
inductive TG where
  | const (q : ℚ)
  | exp (a : ME)
  | log (a : ME)
  | atan (a : ME)
  | tan (a : ME)
  deriving Repr, Inhabited

/-- An expression in the atoms, the atoms replaced by their expressions. -/
def ME.toUE (σ : ℕ → UE) : ME → UE
  | .atom i => σ i
  | .cst q => .cst q
  | .add a b => .add (ME.toUE σ a) (ME.toUE σ b)
  | .mul a b => .mul (ME.toUE σ a) (ME.toUE σ b)
  | .neg a => .neg (ME.toUE σ a)
  | .inv a => .inv (ME.toUE σ a)

/-- `i`, as the node `(-1)^(1/2)`. -/
def uI : UE := .root 2 (.cst (-1))

/-- `exp(i a)`. -/
def tanE (σ : ℕ → UE) (a : ME) : UE := .exp (.mul uI (a.toUE σ))

/-- The expression of a generator; `tan(a/2)` is `(E - 1)/(i (E + 1))` with `E = exp(i a)`,
`i = (-1)^(1/2)`. -/
def TG.node (σ : ℕ → UE) : TG → UE
  | .const q => .log (.cst q)
  | .exp a => .exp (a.toUE σ)
  | .log a => .log (a.toUE σ)
  | .atan a => .atan (a.toUE σ)
  | .tan a => .mul (.add (tanE σ a) (.cst (-1))) (.inv (.mul uI (.add (tanE σ a) (.cst 1))))

/-- The denominators of a generator: those of its argument, and `exp(i a) + 1` for
`tan(a/2)`. -/
def TG.densU (σ : ℕ → UE) : TG → List UE
  | .const _ => []
  | .exp a => a.dens.map (ME.toUE σ)
  | .log a => a.dens.map (ME.toUE σ)
  | .atan a => a.dens.map (ME.toUE σ)
  | .tan a => a.dens.map (ME.toUE σ) ++ [.add (tanE σ a) (.cst 1)]

/-- One generator more, in the description. -/
def TG.clev (k : ℕ) : TG → CLev → CLev
  | .const _, c => cConst k c
  | .exp a, c => cExp k a c
  | .log a, c => cPrim k false a c
  | .atan a, c => cPrim k true a c
  | .tan a, c => cTan k a c

/-- **The description of a tower** (head of the list = the last generator added). -/
def tdClev : List (ℕ × TG) → CLev
  | [] => cBase
  | kg :: d => kg.2.clev kg.1 (tdClev d)

/-- **The expressions of the atoms** of a tower: `x` until a generator takes the index. -/
def tdσ : List (ℕ × TG) → ℕ → UE
  | [] => fun _ ↦ .x
  | kg :: d => fun i ↦ if i = kg.1 then kg.2.node (tdσ d) else tdσ d i

variable {ov : UE → Option ℂ}

/-- **`z₀` is a good point of the tower**: of each generator (`Uni.RM.Good`: the arguments are
analytic there, off the cuts of `log` and `arctan`), and no denominator of an argument of a
generator vanishes identically near `z₀`. -/
def TDGood (z₀ : ℂ) (ov : UE → Option ℂ) : List (ℕ × TG) → Prop
  | [] => True
  | kg :: d => TDGood z₀ ov d ∧ Good z₀ ov (kg.2.node (tdσ d)) ∧
      ∀ D ∈ kg.2.densU (tdσ d), ¬ fv ov D =ᶠ[𝓝[≠] z₀] 0

lemma pv_toUE (σ : ℕ → UE) : ∀ a : ME, a.pv (fun i ↦ fv ov (σ i)) = fv ov (a.toUE σ)
  | .atom _ => rfl
  | .cst _ => rfl
  | .add a b => by
    funext z
    simp only [ME.pv, ME.toUE, fv, pv_toUE σ a, pv_toUE σ b, Pi.add_apply]
  | .mul a b => by
    funext z
    simp only [ME.pv, ME.toUE, fv, pv_toUE σ a, pv_toUE σ b, Pi.mul_apply]
  | .neg a => by
    funext z
    simp only [ME.pv, ME.toUE, fv, pv_toUE σ a, Pi.neg_apply]
  | .inv a => by
    funext z
    simp only [ME.pv, ME.toUE, fv, pv_toUE σ a, Pi.inv_apply]

lemma good_toUE {σ : ℕ → UE} (hσ : ∀ i, Good z₀ ov (σ i)) : ∀ a : ME, Good z₀ ov (a.toUE σ)
  | .atom i => hσ i
  | .cst _ => trivial
  | .add a b => ⟨good_toUE hσ a, good_toUE hσ b⟩
  | .mul a b => ⟨good_toUE hσ a, good_toUE hσ b⟩
  | .neg a => good_toUE hσ a
  | .inv a => good_toUE hσ a

lemma val_toUE {E : Type*} [Field E] [Differential E] [CharZero E] (x : E) (ρ : UE → E)
    (σ : ℕ → UE) : ∀ a : ME, UE.val x ρ (a.toUE σ) = a.ev fun i ↦ UE.val x ρ (σ i)
  | .atom _ => rfl
  | .cst _ => rfl
  | .add a b => by simp only [ME.toUE, UE.val, ME.ev, val_toUE x ρ σ a, val_toUE x ρ σ b]
  | .mul a b => by simp only [ME.toUE, UE.val, ME.ev, val_toUE x ρ σ a, val_toUE x ρ σ b]
  | .neg a => by simp only [ME.toUE, UE.val, ME.ev, val_toUE x ρ σ a]
  | .inv a => by simp only [ME.toUE, UE.val, ME.ev, val_toUE x ρ σ a]

lemma tdσ_good : ∀ (d : List (ℕ × TG)), TDGood z₀ ov d → ∀ i, Good z₀ ov (tdσ d i)
  | [], _, _ => trivial
  | kg :: d, h, i => by
    change Good z₀ ov (if i = kg.1 then kg.2.node (tdσ d) else tdσ d i)
    split_ifs
    · exact h.2.1
    · exact tdσ_good d h.1 i

/-- The germs of the atoms, as values of their expressions. -/
lemma val_atom {σ : ℕ → UE} (hσ : ∀ i, Good z₀ ov (σ i)) :
    (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (σ i)) = fun i ↦ mk (fv ov (σ i)) (mer _ (hσ i)) :=
  funext fun i ↦ val_M (σ i) (hσ i)

lemma good_me {σ : ℕ → UE} (hσ : ∀ i, Good z₀ ov (σ i)) (a : ME)
    (h : ∀ D ∈ a.dens, ¬ fv ov (D.toUE σ) =ᶠ[𝓝[≠] z₀] 0) :
    a.Good fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (σ i) := by
  rw [val_atom hσ]
  refine good_of_dens _ _ a fun D hD ↦ ?_
  rw [pv_toUE]
  exact h D hD

/-- The derivative of `(E - 1)/(i (E + 1))`, `E′ = (i A)′ E`, `i² = -1`: that of `tan(A/2)`. -/
lemma tan_deriv {F : Type*} [Field F] [Differential F] [CharZero F] (I E A : F) (hI : I ^ 2 = -1)
    (hE : E′ = (I * A)′ * E) (h1 : E + 1 ≠ 0) :
    ((E + -1) * (I * (E + 1))⁻¹)′ = A′ * (1 + ((E + -1) * (I * (E + 1))⁻¹) ^ 2) / 2 := by
  have hI0 : I ≠ 0 := by
    rintro rfl
    norm_num at hI
  have hI' : I′ = 0 := by
    have h2 : (I * I)′ = 0 := by
      rw [← sq, hI]
      simp
    rw [Derivation.leibniz] at h2
    simp only [smul_eq_mul] at h2
    have h3 : 2 * I * I′ = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hI0)
    · exact h
  have hE' : E′ = I * A′ * E := by
    rw [hE, Derivation.leibniz, hI']
    simp only [smul_eq_mul, mul_zero, add_zero]
  have hsq : ((E + -1) / (I * (E + 1))) ^ 2 = -(E + -1) ^ 2 / (E + 1) ^ 2 := by
    rw [div_pow, mul_pow, hI]
    field_simp
  have hL : ((E + -1) / (I * (E + 1)))′ = 2 * A′ * E / (E + 1) ^ 2 := by
    rw [Derivation.leibniz_div, Derivation.leibniz, map_add, map_add, map_neg,
      Derivation.map_one_eq_zero, hI', hE']
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [← div_eq_mul_inv, hL, hsq]
  field_simp
  ring

/-- **The functions of the generators satisfy the equations of the description**, at a good
point. -/
theorem td_tow : ∀ (d : List (ℕ × TG)), TDGood z₀ ov d →
    Tow (tdClev d) fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (tdσ d i)
  | [], _ => Tow.base (xM z₀) xM_deriv
  | (k, tg) :: d, h => by
    have ih := td_tow d h.1
    have hσ := tdσ_good d h.1
    have e : (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (tdσ ((k, tg) :: d) i)) = fun i ↦
        if i = k then UE.val (xM z₀) (ρM z₀ ov) (tg.node (tdσ d))
        else UE.val (xM z₀) (ρM z₀ ov) (tdσ d i) := by
      funext i
      simp only [tdσ]
      split_ifs <;> rfl
    rw [e]
    have hR := real4_M _ h.2.1
    cases tg with
    | const q =>
      have h3 := (hR.2.2.1 (.cst q) (by simp [TG.node, UE.nodes])).1
      refine Tow.const k _ ih ?_
      change (ρM z₀ ov (.log (.cst q)))′ = 0
      rw [h3]
      change ((q : Mer z₀))′ / _ = 0
      rw [deriv_ratCast', zero_div]
    | exp a =>
      have h2 := (hR.2.1 (a.toUE (tdσ d)) (by simp [TG.node, UE.nodes])).1
      rw [val_toUE] at h2
      exact Tow.exp k a _ ih (good_me hσ a fun D hD ↦ h.2.2 _ (List.mem_map_of_mem hD)) h2
    | log a =>
      obtain ⟨h3, h3'⟩ := hR.2.2.1 (a.toUE (tdσ d)) (by simp [TG.node, UE.nodes])
      rw [val_toUE] at h3 h3'
      exact Tow.log k a _ ih (good_me hσ a fun D hD ↦ h.2.2 _ (List.mem_map_of_mem hD)) h3' h3
    | atan a =>
      obtain ⟨h4, h4'⟩ := hR.2.2.2.1 (a.toUE (tdσ d)) (by simp [TG.node, UE.nodes])
      rw [val_toUE] at h4 h4'
      exact Tow.atan k a _ ih (good_me hσ a fun D hD ↦ h.2.2 _ (List.mem_map_of_mem hD)) h4' h4
    | tan a =>
      have hI := hR.1 2 (.cst (-1)) (by simp [TG.node, tanE, uI, UE.nodes])
      have hE := (hR.2.1 (.mul uI (a.toUE (tdσ d))) (by simp [TG.node, tanE, uI, UE.nodes])).1
      have hgE : Good z₀ ov (.add (tanE (tdσ d) a) (.cst 1)) := ⟨h.2.1.1.1, trivial⟩
      have h1 : UE.val (xM z₀) (ρM z₀ ov) (.add (tanE (tdσ d) a) (.cst 1)) ≠ 0 := by
        rw [val_M _ hgE]
        exact (mk_ne_zero_iff _ _).mpr
          (h.2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)))
      simp only [UE.val, tanE, uI, val_toUE, Rat.cast_neg, Rat.cast_one] at hI hE h1
      have hv := tan_deriv _ _ _ hI hE h1
      refine Tow.tan k a _ ih
        (good_me hσ a fun D hD ↦ h.2.2 _ (List.mem_append_left _ (List.mem_map_of_mem hD))) ?_
      simp only [TG.node, UE.val, tanE, uI, Rat.cast_neg, Rat.cast_one]
      exact hv

/-- **The checked candidate is an antiderivative of the function typed**, near every good point
where no visible denominator vanishes identically: on a punctured neighbourhood of `z₀`,

  `f(z) = v′(z) + ∑ cᵢ(z) uᵢ′(z)/uᵢ(z) + ∑ₖ mₖ(z) Uₖ′(z) rₖ(Uₖ(z))/sₖ(Uₖ(z))`,

the `cᵢ`, `mₖ` having derivative zero there (`fv ov (a.toUE (tdσ d))` is the function of the
expression `a` of the tower `d`). The generators may be algebraically dependent. -/
theorem towerAnti_real (d : List (ℕ × TG)) (A : GAnti) (e : ME)
    (h : gCheck (tdClev d).O (tdClev d).atom A e = true) (hd : TDGood z₀ ov d)
    (hden : ∀ D ∈ A.dens e, ¬ fv ov (D.toUE (tdσ d)) =ᶠ[𝓝[≠] z₀] 0) :
    (∀ᶠ z in 𝓝[≠] z₀, fv ov (e.toUE (tdσ d)) z = deriv (fv ov (A.v.toUE (tdσ d))) z +
        (A.logs.map fun cu ↦ fv ov (cu.1.toUE (tdσ d)) z *
          (deriv (fv ov (cu.2.toUE (tdσ d))) z / fv ov (cu.2.toUE (tdσ d)) z)).sum +
        (A.rs.map fun t ↦ fv ov (t.1.toUE (tdσ d)) z *
          (deriv (fv ov (t.2.2.2.toUE (tdσ d))) z *
            (aeval (fv ov (t.2.2.2.toUE (tdσ d)) z) (toPoly t.2.1) /
              aeval (fv ov (t.2.2.2.toUE (tdσ d)) z) (toPoly t.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ov (cu.1.toUE (tdσ d))) =ᶠ[𝓝[≠] z₀] 0) ∧
      ∀ t ∈ A.rs, deriv (fv ov (t.1.toUE (tdσ d))) =ᶠ[𝓝[≠] z₀] 0 := by
  have hσ := tdσ_good d hd
  have hT := td_tow d hd
  rw [val_atom hσ] at hT
  have hG : A.Good (fun i ↦ mk (fv ov (tdσ d i)) (mer _ (hσ i))) e :=
    gantiGood_of_dens _ _ A e fun D hD ↦ by
      rw [pv_toUE]
      exact hden D hD
  have key := (gCheck_spec_hom hT A e h hG).pointwise
  simp only [pv_toUE] at key
  exact key

/-- A denominator that is continuous and non-zero at `z₀` does not vanish identically near
`z₀`: the condition of `towerAnti_real` can be checked by one evaluation. -/
lemma not_eventually_zero_of_ne {f : ℂ → ℂ} (hc : ContinuousAt f z₀) (h : f z₀ ≠ 0) :
    ¬ f =ᶠ[𝓝[≠] z₀] 0 := by
  intro h0
  obtain ⟨z, hz, hz0⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (hc.eventually_ne h)).and h0).exists
  exact hz hz0

end GenAnti
