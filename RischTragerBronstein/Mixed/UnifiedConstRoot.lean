import RischTragerBronstein.Mixed.UnifiedPseudoEll
import RischTragerBronstein.Mixed.UnifiedCheb

/-!
# A root over `exp x` with constant coefficients, a pseudo-elliptic part split off

`∫ g(eˣ) dx` with `g` rational in `v` and one radical `yⁿ = B(v)` (`B ∈ ℚ[v]`) is `∫ g(v)/v dv`
(`uDecideE0G`), an integral on a curve over `ℚ`. The default mode decides it there by the
number-field front end with poles (`kumSupPts`): `∛(5e²ˣ + 2eˣ + 1)` in 0.5 s. The reference
decision reads it in the tower `x, eˣ, θ` first (`depDecide`), and its torsion oracle over the
tower does not end within a minute. Here:

* `searchRN`: the certificates of the library's search on the curve (`kumSearchAns`, the search
  of `uSearch`), with their witnesses (**`rawSoundN_searchRN`**);
* `splitRN prop R`: an antiderivative candidate `A` for a part `t − s` of the integrand, checked
  as the certificate `antiR`, and the decision `R` of the rest `s`
  (**`rawSoundN_splitRN`**: `∫ t` is elementary iff `∫ s` is);
* `KF.splitCand`: the pseudo-elliptic part (`PS`, a95) split off: `p` with `B − pⁿ` supported on
  the poles, and constants `mⱼ` such that the rest `Rⱼ − mⱼ Gⱼ` of each component has no pole
  other than `v = 0` (untrusted);
* `Uni.uDecideKF`, **`uDecideKF_spec`**; `Uni.uDecideKFE` (`g(eˣ)` as `g(v)/v`),
  **`uDecideKFE_spec`**; `Uni.uDecideKFME`: `uDecideMob` first on a radical of a Möbius
  transformation of `v` (`∛(eˣ − 1)/(eˣ + 1)`: 1 ms, where the search takes 5 s), then
  `uDecideKF` (**`uDecideKFME_spec`**).

The twin `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1)) + ∛(5e²ˣ+2eˣ+1)`: the first term is
the pseudo-elliptic part (`p = 1 + v`), the rest `∛(5v²+2v+1)/v` is decided by the search.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

/-! ### The library's certificate search on the curve -/

/-- **The certificates of the library's search** (`KS.searchKS`, the search of the tool's
`uSearch` and of `kumDecideTotalS`, filtered by `KumCert.propose`), run by `certRN`: the first
answer, with its witness (`kumSearchAns`). No total decision after it. -/
def searchRN (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    (kumSearchAns n p t).map Subtype.val
  else none

theorem rawSoundN_searchRN : RawSoundN.{u} searchRN := by
  intro n p t d h
  unfold searchRN at h
  split_ifs at h with hok
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, hc⟩ := b.2
  refine rawSoundN_cert c n p t b.1 ?_
  unfold certRN
  simp only [hok, ↓reduceIte]
  exact hc

/-! ### A checked part split off -/

/-- **A part `t − s` with a checked antiderivative, then the decision of `s`.** -/
def splitRN (prop : ℕ → CPoly ℚ → EE → Option (KAntiR × EE))
    (R : ℕ → CPoly ℚ → EE → Option Bool) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  (prop n p t).bind fun As ↦
    if certRN (.antiR As.1) n p (EE.add t (EE.neg As.2)) = some true then R n p As.2 else none

/-- **`splitRN` is sound** when `R` is: `∫ (t − s)` is elementary, so `∫ t` is iff `∫ s` is. -/
theorem rawSoundN_splitRN (prop : ℕ → CPoly ℚ → EE → Option (KAntiR × EE))
    (R : ℕ → CPoly ℚ → EE → Option Bool) (hR : RawSoundN.{u} R) :
    RawSoundN.{u} (splitRN prop R) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold splitRN at h
  obtain ⟨As, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  have h1 := (rawSoundN_cert (.antiR As.1) n p _ true hc hC hconst x y hx hy hgen).mp rfl
  have h2 := hR n p As.2 d h hC hconst x y hx hy hgen
  simp only [evRaw] at h1
  rw [h2]
  constructor
  · intro hs
    have h3 := h1.add hs
    rwa [show evRaw x y t + -evRaw x y As.2 + evRaw x y As.2 = evRaw x y t by ring] at h3
  · intro ht
    have h3 := ht.sub h1
    rwa [show evRaw x y t - (evRaw x y t + -evRaw x y As.2) = evRaw x y As.2 by ring] at h3

namespace KF

open KS

/-- `r` as a tree in `x`. -/
def rfE (r : KS.RF) : EE := EE.mul (polyE r.num) (EE.inv (polyE r.den))

/-- `yʲ`. -/
def yPow : ℕ → EE
  | 0 => EE.cst 1
  | k + 1 => EE.mul (yPow k) EE.y

/-- `p` without its factors `x`. -/
def stripX : ℕ → CPoly ℚ → CPoly ℚ
  | 0, p => p
  | k + 1, p =>
    let p := trim p
    match p with
    | 0 :: q => stripX k q
    | _ => p

/-- **`R − m G` with no pole other than `0`**: the constant `m` and the rest (untrusted). -/
def splitM (R G : KS.RF) : Option (ℚ × KS.RF) := do
  let L := trim (KS.qdiv (CPoly.mul R.den G.den) (KS.qgcd R.den G.den))
  let L0 := stripX L.length L
  if L0.length ≤ 1 then none
  let f1 := trim (CPoly.divMod (CPoly.mul R.num (KS.qdiv L R.den)) L0).2
  let f2 := trim (CPoly.divMod (CPoly.mul G.num (KS.qdiv L G.den)) L0).2
  if f2.isEmpty then none
  let m : ℚ := if f1.isEmpty then 0 else CPoly.lead f1 / CPoly.lead f2
  if !(trim (CPoly.sub f1 (CPoly.smul m f2))).isEmpty then none
  let S := KS.RF.sub R (KS.RF.mul (KS.RF.ofPoly [m]) G)
  if (stripX S.den.length S.den).length > 1 then none
  pure (m, S)

/-- The moments `[m₁, …, m_{n−1}]` and the rests `Sⱼ` (`j = 0, …, n − 1`, `S₀ = R₀`) for `p`, when
each component `Rⱼ − mⱼ Gⱼ` has no pole other than `0` and not every `mⱼ` is zero. -/
def momentsS (n : ℕ) (B p : CPoly ℚ) (v : KS.RVec) : Option (List ℚ × List KS.RF) := do
  let N := trim (CPoly.sub B (PS.pw p n))
  if N.isEmpty ∨ (trim p).isEmpty then none
  -- `(m_k, S_{n−k})` for `k = 1, …, n − 1`
  let mr ← (List.range (n - 1)).mapM fun k0 ↦ do
    let j := n - (k0 + 1)
    let R := KS.rvGet v j
    if R.isZ then pure ((0 : ℚ), KS.RF.zero)
    else
      let G := PS.gComp n B p j
      if G.isZ then none
      splitM R G
  let ms := mr.map (·.1)
  if ms.all (· = 0) then none
  -- the rests by component index
  let rests := (List.range n).map fun j ↦
    if j = 0 then KS.rvGet v 0 else (mr.getD (n - j - 1) (0, KS.RF.zero)).2
  pure (ms, rests)

/-- **The search for `p`** of `PS.findP`, with `momentsS` in place of the constant ratios. -/
def findPS (n : ℕ) (B : CPoly ℚ) (v : KS.RVec) : Option (CPoly ℚ × List ℚ × List KS.RF) :=
  let B := trim B
  let D := B.length - 1
  let pts := (PS.polePts n B v).take 4
  if pts.isEmpty then none else
  let dmax := (D + n - 1) / n + 1
  let binf : List ℚ := PS.branches n (lead B)
  let revB : CPoly ℚ := B.reverse
  (List.range (dmax + 1)).findSome? fun d ↦
    let top := max D (n * d)
    let infOpts : List ℕ :=
      if n * d = D ∧ !binf.isEmpty then (List.range (D + 1)) else [0]
    infOpts.findSome? fun kinf ↦
      if top < kinf + pts.length then none else
      let K := top - kinf
      if K > 12 then none else
      (PS.comps pts.length K).findSome? fun ks ↦
        let brs : List (List ℚ) :=
          (pts.zipIdx.map fun (ab : (ℚ × List ℚ) × ℕ) ↦
            if ab.2 = 0 ∧ kinf = 0 then ab.1.2.take 1 else ab.1.2) ++
          (if kinf = 0 then [] else [if n % 2 = 0 then binf.take 1 else binf])
        (PS.choices brs).findSome? fun ch ↦
          let rowsF := (List.zip pts (List.zip ks ch)).flatMap
            fun (t : (ℚ × List ℚ) × ℕ × ℚ) ↦
              PS.rowsAt d t.1.1 (PS.rootSeries n (PS.taylorAt B t.1.1) t.2.2 t.2.1) t.2.1
          let rowsI := if kinf = 0 then [] else
            PS.rowsInf d (PS.rootSeries n (revB.take (kinf + 1)) (ch.getLastD 0) kinf) kinf
          match KX.solveLin (d + 1) (rowsF ++ rowsI) with
          | none => none
          | some cs =>
            let p := trim cs
            if p.isEmpty then none else
            (momentsS n B p v).map fun mr ↦ (p, mr.1, mr.2)

/-- **The split**: the candidate `∑_{aⁿ=1} R(a)/(n a^{n−1}) log(y/p − a)` for `∑ mⱼ Gⱼ yʲ`, and
the rest `∑ⱼ Sⱼ yʲ` (with `S₀ = R₀`). Untrusted: the candidate is checked by `antiCheckR` on
`t − s`. -/
def splitCand (n : ℕ) (B : CPoly ℚ) (t : EE) : Option (KAntiR × EE) := do
  if n < 2 ∨ n > 6 then none
  if (trim B).length > 9 then none
  let v ← KS.PE.canon n B (KS.eeToPE n B t)
  if (v.drop 1).all KS.RF.isZ then none
  let (p, ms, rests) ← findPS n B v
  let Ra : CPoly ℚ := trim ((List.range n).map fun i ↦ if i + 1 < n then ms.getD (n - 2 - i) 0
    else 0)
  let P : CPoly ℚ := (-1 : ℚ) :: (List.replicate (n - 1) 0 ++ [1])
  let U : EE := EE.mul EE.y (EE.inv (polyE p))
  let s : EE := (rests.zipIdx.filter fun (rj : KS.RF × ℕ) ↦ !rj.1.isZ).foldl
    (fun (acc : EE) (rj : KS.RF × ℕ) ↦ EE.add acc (EE.mul (rfE rj.1) (yPow rj.2))) (EE.cst 0)
  pure (⟨EE.cst 0, [], [(Ra, P, U)]⟩, s)

end KF

/-- **The decision on the curve**: the split when a pseudo-elliptic part is found (then the
rest by the library's search), else the library's search. -/
def kfRN (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  match KF.splitCand n p t with
  | some _ => splitRN KF.splitCand searchRN n p t
  | none => searchRN n p t

theorem rawSoundN_kfRN : RawSoundN.{u} kfRN := by
  intro n p t d h
  unfold kfRN at h
  split at h
  · exact rawSoundN_splitRN _ _ rawSoundN_searchRN n p t d h
  · exact rawSoundN_searchRN n p t d h

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **One radical of a polynomial, `kfRN` on its curve.** -/
def uDecideKF (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run kfRN e
  | _ => none

universe u

/-- **`uDecideKF` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKF_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideKF e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKF at h
  split at h
  · exact Prep.run_spec _ rawSoundN_kfRN _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **`g(exp x)` as `g(v)/v`, then `uDecideKF`.** -/
def uDecideKFE (e : UE) : Option Bool := uDecideE0G uDecideKF e

/-- **`uDecideKFE` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKFE_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideKFE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideKF
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideKF_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

/-- **`uDecideMob` first on a radical of a Möbius transformation, then `uDecideKF`.** -/
def uDecideKFM (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (if mobAlgEarly e then uDecideMob search cert e else none).orElse fun _ ↦ uDecideKF e

/-- **`uDecideKFM` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKFM_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideKFM search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideKFM at h
  rcases h1 : (if mobAlgEarly e then uDecideMob search cert e else none) with _ | b
  · rw [h1] at h
    exact uDecideKF_spec e ans h hC hconst x ρ hx hR hG
  · rw [h1] at h
    have h' : some b = some ans := h
    obtain rfl := Option.some.inj h'
    by_cases hm : mobAlgEarly e = true
    · simp only [hm, ↓reduceIte] at h1
      exact uDecideMob_spec search cert e b h1 hC hconst x ρ hx hR hG
    · simp only [hm] at h1
      cases h1

/-- **`g(exp x)` as `g(v)/v`, then `uDecideKFM`.** -/
def uDecideKFME (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  uDecideE0G (uDecideKFM search cert) e

/-- **`uDecideKFME` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKFME_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideKFME search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec (uDecideKFM search cert)
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideKFM_spec search cert e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
