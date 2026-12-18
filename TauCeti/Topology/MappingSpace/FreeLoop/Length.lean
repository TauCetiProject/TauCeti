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

/-!
# Loop length and arclength parametrization

This file defines the length of a free loop as the total variation of its unit-interval
representative and proves that a closed path of finite length is joined, in the free loop space,
to an `L`-Lipschitz closed path in the same free homotopy class, where `L` is the length of the
original path. The construction uses the cumulative variation function of the path and the
factorization of a bounded-variation curve through its cumulative variation
(`LocallyBoundedVariationOn.exists_lipschitzOnWith_comp_variationOnFromTo_eqOn`).

## Main definitions

* `TauCeti.freeLoopLength`: length of a free loop `C(Circle, M) → ℝ≥0∞` as the total variation of
  its unit-interval representative.
* The topology-only `TauCeti.mkLoop` API lives in `TauCeti.Topology.MappingSpace.FreeLoop.Basic`.

## Main results

* `TauCeti.exists_lipschitzOnWith_joined_mkLoop_of_eVariationOn_lt_top`: a closed path of finite
  length `L` is joined, in the free loop space, to an `L`-Lipschitz closed path in the same free
  homotopy class whose length is at most `L`.
* `TauCeti.freeLoopLength_mkLoop`: the length of the free loop associated with a closed path is
  the total variation of that path.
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
@[simp] theorem freeLoopLength_mkLoop (p : C(I, M)) (hp : p 0 = p 1) :
    freeLoopLength (mkLoop p hp) = eVariationOn p univ := by
  rw [freeLoopLength_def, mkLoop_comp_unitToCircle]

end Length

section Metric

variable {M : Type*} [MetricSpace M]

/-- The cumulative variation of a finite-length unit-interval path is continuous. -/
private theorem continuous_variationOnFromTo_unitInterval {p : C(I, M)}
    (hfin : eVariationOn p univ < ⊤) : Continuous (variationOnFromTo p univ 0) := by
  have hbv : BoundedVariationOn p (Icc (0 : I) 1) := by
    rw [← unitInterval.univ_eq_Icc]
    exact ne_of_lt hfin
  have hcont : ContinuousOn (variationOnFromTo p (Icc (0 : I) 1) 0) (Icc (0 : I) 1) :=
    BoundedVariationOn.continuousOn_variationOnFromTo_Icc hbv p.continuous.continuousOn (by simp)
  have hcont' : ContinuousOn (variationOnFromTo p univ 0) univ := by
    simpa only [← unitInterval.univ_eq_Icc] using hcont
  simpa only [continuousOn_univ] using hcont'

/-- A finite-length unit-interval path factors through its cumulative variation by a `1`-Lipschitz
map, with the endpoint values of the path. -/
private theorem exists_lipschitzOnWith_one_comp_variationOnFromTo_eq_unitInterval {p : C(I, M)}
    (hfin : eVariationOn p univ < ⊤) :
    ∃ g : ℝ → M,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal) ∧
      g 0 = p 0 ∧ g (eVariationOn p univ).toReal = p 1 ∧
      ∀ t : I, g (variationOnFromTo p univ 0 t) = p t := by
  have hbv : BoundedVariationOn p (Icc (0 : I) 1) := by
    rw [← unitInterval.univ_eq_Icc]
    exact ne_of_lt hfin
  obtain ⟨g, hgLip, hgEq, -⟩ :=
    BoundedVariationOn.exists_arclength_factorization hbv p.continuous.continuousOn (by simp)
  have h0 : variationOnFromTo p (Icc (0 : I) 1) 0 0 = 0 := variationOnFromTo.self p _ 0
  have h1 : variationOnFromTo p (Icc (0 : I) 1) 0 1 = (eVariationOn p univ).toReal := by
    rw [variationOnFromTo.eq_of_le p _ (by simp), inter_self, ← unitInterval.univ_eq_Icc]
  have hgLip' : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal) := by
    simpa only [← unitInterval.univ_eq_Icc] using hgLip
  have h0mem : (0 : I) ∈ Icc (0 : I) 1 := left_mem_Icc.mpr (by simp)
  have h1mem : (1 : I) ∈ Icc (0 : I) 1 := right_mem_Icc.mpr (by simp)
  have hg0 : g 0 = p 0 := by
    simpa [h0] using hgEq h0mem
  have hgL : g (eVariationOn p univ).toReal = p 1 := by
    simpa [h1] using hgEq h1mem
  refine ⟨g, hgLip', hg0, hgL, ?_⟩
  intro t
  have h := hgEq ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
  rw [← unitInterval.univ_eq_Icc] at h
  exact h

/-- Given a `1`-Lipschitz factor of a closed path through its cumulative variation, scaling the
factor by the length yields an `L`-Lipschitz closed path. -/
private lemma exists_lipschitz_reparam_of_factor {p : C(I, M)} (hp : p 0 = p 1)
    {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal))
    (hg0 : g 0 = p 0) (hgL : g (eVariationOn p univ).toReal = p 1) :
    ∃ q : C(I, M), ∃ _hq : q 0 = q 1,
      LipschitzOnWith (eVariationOn p univ).toNNReal q univ ∧
      (∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) := by
  let L : ℝ := (eVariationOn p univ).toReal
  let Lnn : ℝ≥0 := (eVariationOn p univ).toNNReal
  have hLnonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hLnn : (Lnn : ℝ) = L := ENNReal.coe_toNNReal_eq_toReal _
  let qfun : I → M := fun t => g (L * (t : ℝ))
  have hq_lip : LipschitzOnWith Lnn qfun univ := by
    have hscale : LipschitzOnWith Lnn (fun t : I => L * (t : ℝ)) univ := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s _ t _
      have hdist : dist (L * (s : ℝ)) (L * (t : ℝ)) = L * dist (s : ℝ) (t : ℝ) := by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hLnonneg]
      rw [hdist, Subtype.dist_eq, hLnn]
    have hmaps : MapsTo (fun t : I => L * (t : ℝ)) univ (Icc 0 L) := by
      intro t _
      constructor
      · nlinarith [unitInterval.nonneg t, hLnonneg]
      · nlinarith [unitInterval.le_one t, hLnonneg]
    have hcomp := hgLip.comp hscale hmaps
    simpa only [qfun, Function.comp_def, one_mul] using hcomp
  have hq_cont : Continuous qfun := by
    rw [← continuousOn_univ]
    exact hq_lip.continuousOn
  let q : C(I, M) := ⟨qfun, hq_cont⟩
  have hq_closed : q 0 = q 1 := by
    -- `q` is `qfun` packaged as a continuous map; unfold the packaging.
    change g (L * ((0 : I) : ℝ)) = g (L * ((1 : I) : ℝ))
    rw [Set.Icc.coe_zero, mul_zero, Set.Icc.coe_one, mul_one, hg0, hgL, hp]
  refine ⟨q, hq_closed, hq_lip, ?_⟩
  intro t
  -- Definitional equality: `q` is `qfun` packaged as a continuous map.
  rfl

/-- The affine interpolation between the scaled factor and the original path, read through the
cumulative variation factor, is continuous. -/
private lemma continuous_homotopyFun {p : C(I, M)} (hfin : eVariationOn p univ < ⊤)
    {g : ℝ → M}
    (hgLip : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal)) :
    Continuous fun z : I × I =>
      g ((1 - (z.1 : ℝ)) * ((eVariationOn p univ).toReal * (z.2 : ℝ)) +
        (z.1 : ℝ) * variationOnFromTo p univ 0 z.2) := by
  have hAcont : Continuous fun z : I × I =>
      (1 - (z.1 : ℝ)) * ((eVariationOn p univ).toReal * (z.2 : ℝ)) +
        (z.1 : ℝ) * variationOnFromTo p univ 0 z.2 := by
    have : Continuous (variationOnFromTo p univ 0) := continuous_variationOnFromTo_unitInterval hfin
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
    (hg0 : g 0 = p 0) (hgL : g (eVariationOn p univ).toReal = p 1)
    (hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t)
    (q : C(I, M))
    (hq_eq : ∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) :
    q.HomotopicWith p (fun r : C(I, M) => r 0 = r 1) := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_unitInterval_one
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

/-- **Arclength parametrization.** A closed unit-interval path `p` of finite total variation `L`
is joined in the free loop space to a closed path in the same free homotopy class which is
`L`-Lipschitz and has total variation at most `L`. -/
theorem exists_lipschitzOnWith_joined_mkLoop_of_eVariationOn_lt_top {p : C(I, M)}
    (hp : p 0 = p 1) (hfin : eVariationOn p univ < ⊤) :
    ∃ q : C(I, M), ∃ hq : q 0 = q 1,
      eVariationOn q univ ≤ eVariationOn p univ ∧
      LipschitzOnWith (eVariationOn p univ).toNNReal q univ ∧
      Joined (mkLoop q hq) (mkLoop p hp) := by
  obtain ⟨g, hgLip, hg0, hgL, hgEq⟩ :=
    exists_lipschitzOnWith_one_comp_variationOnFromTo_eq_unitInterval hfin
  obtain ⟨q, hq_closed, hq_lip, hq_eq⟩ :=
    exists_lipschitz_reparam_of_factor hp hgLip hg0 hgL
  have hhom := homotopicWith_of_factor hp hfin hgLip hg0 hgL hgEq q hq_eq
  have hjoined : Joined (mkLoop q hq_closed) (mkLoop p hp) := by
    have h := (Path.joined_toCircle_iff_homotopicWith
      ({ toContinuousMap := q, source' := rfl, target' := hq_closed.symm } : Path (q 0) (q 0))
      ({ toContinuousMap := p, source' := rfl, target' := hp.symm } : Path (p 0) (p 0))).mpr hhom
    rwa [pathToCircle_eq_mkLoop hq_closed, pathToCircle_eq_mkLoop hp] at h
  refine ⟨q, hq_closed, ?_, hq_lip, hjoined⟩
  have hle : eVariationOn q univ ≤ ((eVariationOn p univ).toNNReal : ℝ≥0∞) :=
    LipschitzOnWith.eVariationOn_unitInterval_le (f := q) hq_lip
  have hLnn : ((eVariationOn p univ).toNNReal : ℝ≥0∞) = eVariationOn p univ :=
    ENNReal.coe_toNNReal (ne_of_lt hfin)
  rwa [hLnn] at hle

end Metric

end TauCeti
