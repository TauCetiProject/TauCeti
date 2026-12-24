/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Topology.MetricSpace.Arclength.Basic
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.PathComponent
import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Loop length and Lipschitz representatives

This file defines the length of a free loop as the total variation of its unit-interval
representative and proves that a closed path of finite length is joined, in the free loop space,
to an `L`-Lipschitz closed path in the same free homotopy class, where `L` is the length of the
original path. The construction uses the cumulative variation function of the path and its
arclength factorization through a `1`-Lipschitz map
(`BoundedVariationOn.exists_arclength_factorization` with `a = 0`, `b = 1`), which is then rescaled
to the unit interval.

## Main definitions

* `TauCeti.freeLoopLength`: length of a free loop `C(Circle, M) → ℝ≥0∞` as the total variation of
  its unit-interval representative.

## Main results

* `TauCeti.exists_lipschitzOnWith_joined_closedUnitPath_of_eVariationOn_lt_top`: a closed path of
  finite length `L` is joined, in the free loop space, to an `L`-Lipschitz closed path in the same
  free homotopy class whose length is at most `L`.
* `TauCeti.freeLoopLength_circleMapHomeomorphClosedUnitPath_symm`: the length of the free loop
  `circleMapHomeomorphClosedUnitPath.symm ⟨p, hp⟩` is the total variation of that path.
* `TauCeti.freeLoopLength_def`: the length of a free loop is the total variation of its
  unit-interval representative.
## References

* D. Burago, Y. Burago and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, American Mathematical Society, 2001, §2.5 (arclength parametrization of
  rectifiable curves).
-/

public section

open Set Metric Function
open scoped ENNReal NNReal unitInterval Topology

namespace TauCeti

section Length

variable {M : Type*} [PseudoEMetricSpace M]

/-- The length of a free loop `γ : C(Circle, M)`, as the total variation of the closed path
`γ ∘ unitToCircle : I → M`. -/
noncomputable def freeLoopLength (γ : C(Circle, M)) : ℝ≥0∞ :=
  eVariationOn (γ.comp unitToCircle) univ

/-- The length of a free loop is the total variation of its unit-interval representative. -/
lemma freeLoopLength_def (γ : C(Circle, M)) :
    freeLoopLength γ = eVariationOn (γ.comp unitToCircle) univ :=
  -- Definitional equality: the definition is not globally exposed.
  by rfl

/-- The length of the free loop associated with a closed unit-interval path is the total
variation of that path. -/
@[simp] theorem freeLoopLength_circleMapHomeomorphClosedUnitPath_symm (p : C(I, M))
    (hp : p 0 = p 1) :
    freeLoopLength (circleMapHomeomorphClosedUnitPath.symm ⟨p, hp⟩) = eVariationOn p univ := by
  rw [freeLoopLength_def]
  congr 1
  ext t
  exact circleMapHomeomorphClosedUnitPath_symm_unitToCircle ⟨p, hp⟩ t

end Length

section Metric

variable {M : Type*} [MetricSpace M]

/-- Given a `1`-Lipschitz factor of a closed path through its cumulative variation, scaling the
factor by the length yields an `L`-Lipschitz closed path. -/
private lemma exists_lipschitz_reparam_of_factor {p : C(I, M)} (hp : p 0 = p 1)
    {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal))
    (hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t) :
    ∃ q : C(I, M), ∃ _hq : q 0 = q 1,
      LipschitzOnWith (eVariationOn p univ).toNNReal q univ ∧
      (∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) := by
  let L : ℝ := (eVariationOn p univ).toReal
  have hLnonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hg0 : g 0 = p 0 := by simpa [variationOnFromTo.self] using hgEq 0
  have hgL : g L = p 1 := by
    simpa [L, variationOnFromTo_unitInterval_one] using hgEq 1
  let qfun : I → M := fun t => g (L * (t : ℝ))
  have hq_lip : LipschitzWith L.toNNReal qfun :=
    lipschitzWith_comp_mul_unitInterval hLnonneg hgLip
  let q : C(I, M) := ⟨qfun, hq_lip.continuous⟩
  have hq_closed : q 0 = q 1 := by
    -- `q` is `qfun` packaged as a continuous map; unfold the packaging.
    change g (L * ((0 : I) : ℝ)) = g (L * ((1 : I) : ℝ))
    rw [Set.Icc.coe_zero, mul_zero, Set.Icc.coe_one, mul_one, hg0, hgL, hp]
  have hLnn : L.toNNReal = (eVariationOn p univ).toNNReal := ENNReal.toNNReal_toReal_eq _
  refine ⟨q, hq_closed, ?_, ?_⟩
  · rw [← hLnn]
    exact hq_lip.lipschitzOnWith
  intro t
  -- Definitional equality: `q` is `qfun` packaged as a continuous map.
  rfl

/-- Let `L` be the length of `p`. The map sending `(s, t) : I × I` to `g` applied to the affine
interpolation in `[0, L]` between the parameters `L * t` and `variationOnFromTo p univ 0 t` is
jointly continuous. -/
private lemma continuous_homotopyFun {p : C(I, M)} (hfin : eVariationOn p univ < ⊤)
    {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal)) :
    Continuous fun z : I × I =>
      g ((1 - (z.1 : ℝ)) * ((eVariationOn p univ).toReal * (z.2 : ℝ)) +
        (z.1 : ℝ) * variationOnFromTo p univ 0 z.2) := by
  have hAcont : Continuous fun z : I × I =>
      (1 - (z.1 : ℝ)) * ((eVariationOn p univ).toReal * (z.2 : ℝ)) +
        (z.1 : ℝ) * variationOnFromTo p univ 0 z.2 := by
    have hbv : BoundedVariationOn p univ := hfin.ne
    have : Continuous (variationOnFromTo p univ 0) :=
      continuous_iff_continuousAt.2 fun x =>
        (hbv.continuousAt_variationOnFromTo_iff 0 x).2 p.continuous.continuousAt
    fun_prop
  have hAmaps : ∀ z : I × I,
      (1 - (z.1 : ℝ)) * ((eVariationOn p univ).toReal * (z.2 : ℝ)) +
        (z.1 : ℝ) * variationOnFromTo p univ 0 z.2 ∈
          Icc 0 (eVariationOn p univ).toReal := by
    rintro ⟨s, t⟩
    have hs0 : 0 ≤ (s : ℝ) := unitInterval.nonneg s
    have hs1 : (s : ℝ) ≤ 1 := unitInterval.le_one s
    have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
    have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
    have hLnonneg : 0 ≤ (eVariationOn p univ).toReal := ENNReal.toReal_nonneg
    have hvt : variationOnFromTo p univ 0 t ∈ Icc 0 (eVariationOn p univ).toReal :=
      variationOnFromTo_unitInterval_mem_Icc hfin t
    have hLt0 : 0 ≤ (eVariationOn p univ).toReal * (t : ℝ) := mul_nonneg hLnonneg ht0
    have hLt1 : (eVariationOn p univ).toReal * (t : ℝ) ≤ (eVariationOn p univ).toReal := by
      nlinarith [hLnonneg, ht0, ht1]
    constructor <;> nlinarith [hLt0, hLt1, hvt.1, hvt.2, hs0, hs1]
  have h := hgLip.continuousOn.comp_continuous hAcont hAmaps
  simpa [Function.comp_def] using h

/-- The path obtained by scaling an arclength factor is homotopic to the original closed path
through closed paths. -/
private lemma homotopicWith_of_factor {p : C(I, M)} (hp : p 0 = p 1)
    (hfin : eVariationOn p univ < ⊤) {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal))
    (hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t)
    (q : C(I, M))
    (hq_eq : ∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) :
    q.HomotopicWith p (fun r : C(I, M) => r 0 = r 1) := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_unitInterval_one
  have hg0 : g 0 = p 0 := by simpa [variationOnFromTo.self] using hgEq 0
  have hgL : g (eVariationOn p univ).toReal = p 1 := by
    simpa [variationOnFromTo_unitInterval_one] using hgEq 1
  let Hfun : I × I → M :=
    fun z => g ((1 - (z.1 : ℝ)) * (L * (z.2 : ℝ)) + (z.1 : ℝ) * v z.2)
  have hHcont : Continuous Hfun := continuous_homotopyFun hfin hgLip
  have hH0 : ∀ s : I, Hfun (s, 0) = p 0 := by
    intro s
    -- Unfold the `let Hfun` at `z.2 = 0`.
    change g ((1 - (s : ℝ)) * (L * ((0 : I) : ℝ)) + (s : ℝ) * v 0) = p 0
    have hzero : (1 - (s : ℝ)) * (L * ((0 : I) : ℝ)) + (s : ℝ) * v 0 = 0 := by
      rw [hv0, Set.Icc.coe_zero]
      ring
    rw [hzero, hg0]
  have hH1 : ∀ s : I, Hfun (s, 1) = p 1 := by
    intro s
    -- Unfold the `let Hfun` at `z.2 = 1`.
    change g ((1 - (s : ℝ)) * (L * ((1 : I) : ℝ)) + (s : ℝ) * v 1) = p 1
    have hone : (1 - (s : ℝ)) * (L * ((1 : I) : ℝ)) + (s : ℝ) * v 1 = L := by
      rw [hv1, Set.Icc.coe_one]
      ring
    rw [hone, hgL]
  have hH_zero : ∀ t : I, Hfun (0, t) = q t := by
    intro t
    -- Unfold the `let Hfun` at `z.1 = 0`.
    change g ((1 - ((0 : I) : ℝ)) * (L * (t : ℝ)) + ((0 : I) : ℝ) * v t) = q t
    rw [hq_eq t]
    simp [L]
  have hH_one : ∀ t : I, Hfun (1, t) = p t := by
    intro t
    -- Unfold the `let Hfun` at `z.1 = 1`.
    change g ((1 - ((1 : I) : ℝ)) * (L * (t : ℝ)) + ((1 : I) : ℝ) * v t) = p t
    simpa using hgEq t
  refine ⟨{
    toFun := Hfun
    continuous_toFun := hHcont
    map_zero_left := hH_zero
    map_one_left := hH_one
    prop' := fun s => by
      -- Unfold the `let Hfun` at the endpoints `z.2 = 0` and `z.2 = 1`.
      change Hfun (s, 0) = Hfun (s, 1)
      rw [hH0 s, hH1 s, hp] }⟩

/-- **Lipschitz representative of a rectifiable closed path.** A closed unit-interval path `p` of
finite total variation `L` is joined in the free loop space to a closed path in the same free
homotopy class which is `L`-Lipschitz and has total variation at most `L`. -/
theorem exists_lipschitzOnWith_joined_closedUnitPath_of_eVariationOn_lt_top {p : C(I, M)}
    (hp : p 0 = p 1) (hfin : eVariationOn p univ < ⊤) :
    ∃ q : C(I, M), ∃ hq : q 0 = q 1,
      eVariationOn q univ ≤ eVariationOn p univ ∧
      LipschitzOnWith (eVariationOn p univ).toNNReal q univ ∧
      Joined (circleMapHomeomorphClosedUnitPath.symm ⟨q, hq⟩)
        (circleMapHomeomorphClosedUnitPath.symm ⟨p, hp⟩) := by
  -- Apply the general arclength factorization theorem on the unit interval `[0, 1]`.
  have hbv : BoundedVariationOn p (Icc (0 : I) 1) := by
    rw [← unitInterval.univ_eq_Icc]
    exact hfin.ne
  obtain ⟨g, hgLip', hgEqOn, -⟩ :=
    BoundedVariationOn.exists_arclength_factorization hbv p.continuous.continuousOn (by simp)
  have hE : (eVariationOn p (Icc (0 : I) 1)).toReal = (eVariationOn p univ).toReal := by
    rw [unitInterval.univ_eq_Icc]
  have hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal) := by
    simpa only [hE] using hgLip'
  have hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t := by
    intro t
    have h := hgEqOn ⟨unitInterval.nonneg' (t := t), unitInterval.le_one' (t := t)⟩
    rwa [← unitInterval.univ_eq_Icc] at h
  obtain ⟨q, hq_closed, hq_lip, hq_eq⟩ :=
    exists_lipschitz_reparam_of_factor hp hgLip hgEq
  have hhom := homotopicWith_of_factor hp hfin hgLip hgEq q hq_eq
  have hjoined : Joined (circleMapHomeomorphClosedUnitPath.symm ⟨q, hq_closed⟩)
      (circleMapHomeomorphClosedUnitPath.symm ⟨p, hp⟩) :=
    (circleMapHomeomorphClosedUnitPath.symm.joined_iff).mpr
      ((ContinuousMap.homotopicWith_iff_joined (P := fun r : C(I, M) => r 0 = r 1)
        hq_closed hp).mp hhom)
  refine ⟨q, hq_closed, ?_, hq_lip, hjoined⟩
  have hle : eVariationOn q univ ≤ ((eVariationOn p univ).toNNReal : ℝ≥0∞) :=
    LipschitzOnWith.eVariationOn_unitInterval_le (f := q) hq_lip
  have hLnn : ((eVariationOn p univ).toNNReal : ℝ≥0∞) = eVariationOn p univ :=
    ENNReal.coe_toNNReal (ne_of_lt hfin)
  rwa [hLnn] at hle

end Metric

end TauCeti
