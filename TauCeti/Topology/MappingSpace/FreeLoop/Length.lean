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

/-- A path homotopy between two closed paths with common endpoints induces a homotopy in the free
loop space. -/
private lemma homotopicWith_of_pathHomotopy {p q : C(I, M)} {hp : p 0 = p 1}
    {hq0 : q 0 = p 0} {hq1 : q 1 = p 1}
    (H : Path.Homotopy (Path.mk q hq0 hq1) (Path.mk p rfl rfl)) :
    q.HomotopicWith p (fun r : C(I, M) => r 0 = r 1) :=
  ⟨{
    toFun := fun z => H z
    continuous_toFun := H.continuous
    map_zero_left := fun t => H.map_zero_left t
    map_one_left := fun t => H.map_one_left t
    prop' := fun s => (H.source s).trans (hp.trans (H.target s).symm) }⟩

/-- On the unit interval, the cumulative variation of a finite-length path at `t` lies between `0`
and the length. -/
private lemma variationOnFromTo_unitInterval_mem_Icc {p : C(I, M)}
    (hfin : eVariationOn p univ < ⊤) (t : I) :
    variationOnFromTo p univ 0 t ∈ Icc 0 (eVariationOn p univ).toReal := by
  have hbv : BoundedVariationOn p (Icc (0 : I) 1) := by
    rw [← unitInterval.univ_eq_Icc]
    exact hfin.ne
  have ht : t ∈ Icc (0 : I) 1 :=
    ⟨unitInterval.nonneg' (t := t), unitInterval.le_one' (t := t)⟩
  have h := variationOnFromTo.mem_Icc hbv ht
  rwa [← unitInterval.univ_eq_Icc] at h

/-- A path of zero total variation is constant, so every factor through its cumulative variation
equals it. -/
private lemma eq_of_factor_of_toReal_eq_zero {p q : C(I, M)} {g : ℝ → M}
    (hfin : eVariationOn p univ < ⊤) (hL : (eVariationOn p univ).toReal = 0)
    (hg0 : g 0 = p 0)
    (hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t)
    (hq_eq : ∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) :
    q = p := by
  have hvt : ∀ t : I, variationOnFromTo p univ 0 t = 0 := by
    intro t
    have hmem : variationOnFromTo p univ 0 t ∈ Icc 0 (eVariationOn p univ).toReal :=
      variationOnFromTo_unitInterval_mem_Icc hfin t
    rw [hL] at hmem
    exact le_antisymm hmem.2 hmem.1
  ext t
  calc q t = g ((eVariationOn p univ).toReal * (t : ℝ)) := hq_eq t
    _ = g 0 := by rw [hL, zero_mul]
    _ = p 0 := hg0
    _ = g (variationOnFromTo p univ 0 t) := by rw [hvt t, hg0]
    _ = p t := hgEq t

/-- For a finite-length path on the unit interval, rescaling cumulative variation by its total
variation gives a continuous self-map of the unit interval fixing the endpoints. -/
private lemma exists_normalized_arclength_clock {p : C(I, M)}
    (hfin : eVariationOn p univ < ⊤) (hL0 : eVariationOn p univ ≠ 0) :
    ∃ f : I → I, Continuous f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      ∀ t : I, ((f t : I) : ℝ) = variationOnFromTo p univ 0 t / (eVariationOn p univ).toReal := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  have hLpos : 0 < L := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ?_)
    change (eVariationOn p univ).toReal ≠ 0
    rw [ne_eq, ENNReal.toReal_eq_zero_iff]
    exact not_or.mpr ⟨hL0, hfin.ne⟩
  have hv_cont : Continuous v := by
    have hbv : BoundedVariationOn p univ := hfin.ne
    exact continuous_iff_continuousAt.2 fun x =>
      (hbv.continuousAt_variationOnFromTo_iff 0 x).2 p.continuous.continuousAt
  have hfv : ∀ t : I, v t / L ∈ Icc (0 : ℝ) 1 := fun t => by
    have hmem := variationOnFromTo_unitInterval_mem_Icc hfin t
    exact ⟨div_nonneg hmem.1 hLpos.le, (div_le_one hLpos).2 hmem.2⟩
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_unitInterval_one
  refine ⟨fun t => ⟨v t / L, hfv t⟩, ?_, ?_, ?_, fun _ => rfl⟩
  · exact Continuous.subtype_mk (hv_cont.div_const L) hfv
  · exact Subtype.ext (by simp [v, hv0])
  · exact Subtype.ext (by simp [v, L, hv1, hLpos.ne'])

/-- The path obtained by scaling an arclength factor is homotopic to the original closed path
through closed paths, by Mathlib's straight-line reparametrization homotopy
`Path.Homotopy.reparam`. -/
private lemma homotopicWith_of_factor {p : C(I, M)} (hp : p 0 = p 1)
    (hfin : eVariationOn p univ < ⊤) {g : ℝ → M}
    (hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t)
    (q : C(I, M))
    (hq_eq : ∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) :
    q.HomotopicWith p (fun r : C(I, M) => r 0 = r 1) := by
  let L : ℝ := (eVariationOn p univ).toReal
  have hg0 : g 0 = p 0 := by simpa [variationOnFromTo.self] using hgEq 0
  by_cases hL : L = 0
  · rw [eq_of_factor_of_toReal_eq_zero hfin hL hg0 hgEq hq_eq]
    exact ContinuousMap.HomotopicWith.refl p hp
  · have hL0 : eVariationOn p univ ≠ 0 := by
      intro h0
      exact hL (by simp [L, h0])
    obtain ⟨f, hf_cont, hf0, hf1, hf_coe⟩ := exists_normalized_arclength_clock hfin hL0
    have hv1 : variationOnFromTo p univ 0 1 = L := variationOnFromTo_unitInterval_one
    have hgL : g L = p 1 := by
      rw [← hv1]
      exact hgEq 1
    have hq0 : q 0 = p 0 := by
      rw [hq_eq 0, Set.Icc.coe_zero, mul_zero, hg0]
    have hq1 : q 1 = p 1 := by
      rw [hq_eq 1, Set.Icc.coe_one, mul_one, hgL]
    have hQreparam : (Path.mk q hq0 hq1).reparam f hf_cont hf0 hf1 = Path.mk p rfl rfl := by
      refine Path.ext ?_
      funext t
      simp only [Path.coe_reparam, Path.coe_mk', Function.comp_apply]
      rw [hq_eq (f t), hf_coe t, mul_div_cancel₀ (variationOnFromTo p univ 0 t) hL, hgEq t]
    exact homotopicWith_of_pathHomotopy (hp := hp)
      ((Path.Homotopy.reparam (Path.mk q hq0 hq1) f hf_cont hf0 hf1).cast rfl hQreparam)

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
  have hhom := homotopicWith_of_factor hp hfin hgEq q hq_eq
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
