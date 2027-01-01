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
public import TauCeti.Topology.MappingSpace.FreeLoop.PeriodicLift
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.PathComponent
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Homotopy.Homotopic.With
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Topology.Piecewise

/-!
# Loop length and Lipschitz representatives

This file defines the length of a free loop as the total variation of its unit-interval
representative and proves that a closed path of finite length is joined, in the free loop space,
to an `L`-Lipschitz closed path in the same free homotopy class, where `L` is the length of the
original path. The construction uses the cumulative variation function of the path and its
arclength factorization through a `1`-Lipschitz map
(`BoundedVariationOn.exists_arclength_factorization` with `a = 0`, `b = 1`), which is then rescaled
to the unit interval.
The reparametrisation homotopy is converted to a homotopy through closed paths by
`Path.Homotopic.homotopicWith`.

The periodic-lift API from `TauCeti.Topology.MappingSpace.FreeLoop.PeriodicLift` identifies the
length of a loop with the total variation of its periodic lift on `[0, 1]`
(`TauCeti.freeLoopLength_eq_eVariationOn_loopLift`). It also records integer-shift and rotation
invariance of the variation, the constant-speed formula on intervals of length at most `1`, the
variation comparison along a free homotopy, and the transfer between the unit-interval and
periodic-lift forms of the constant-speed hypothesis
(`TauCeti.eVariationOn_loopLift_Icc_eq_comp_unitToCircle_iff`). Rotation preserves free-loop
length, zero free-loop length forces a constant loop, and noncontractible loops have positive
length.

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
* `TauCeti.freeLoopLength_eq_eVariationOn_loopLift`: the same length read on the periodic lift.
* `TauCeti.eVariationOn_loopLift_Icc_eq_of_subinterval`: on any interval of length at most `1`,
  the variation of the periodic lift is the constant-speed formula propagated from `[0, 1]`.
* `TauCeti.eVariationOn_Icc_eq_edist_of_joined`: if replacing a subarc by an arc of
  distance-variation yields a freely homotopic loop, the replaced subarc has variation equal to
  the distance between its endpoints.
* `TauCeti.freeLoopLength_rotateLoop`, `TauCeti.freeLoopLength_rotateLoop_le_of_joined`:
  rotation preserves free-loop length and minimality in the free homotopy class.
* `TauCeti.eq_const_of_freeLoopLength_eq_zero`,
  `TauCeti.freeLoopLength_pos_of_notMem_contractibleLoops`: zero length forces a constant loop,
  so a noncontractible loop has positive length.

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

variable {M : Type*} [TopologicalSpace M] [WeakPseudoEMetricSpace M]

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
    (hgEq : ∀ t : I, g (variationOnFromTo p univ 0 t) = p t)
    (hq_eq : ∀ t : I, q t = g ((eVariationOn p univ).toReal * (t : ℝ))) :
    q = p := by
  have hg0 : g 0 = p 0 := by simpa [variationOnFromTo.self] using hgEq 0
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
  have hLpos : 0 < L := ENNReal.toReal_pos hL0 hfin.ne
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
  · rw [eq_of_factor_of_toReal_eq_zero hfin hL hgEq hq_eq]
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
    exact Path.Homotopic.homotopicWith hp ⟨
      (Path.Homotopy.reparam (Path.mk q hq0 hq1) f hf_cont hf0 hf1).cast rfl hQreparam⟩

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

section PeriodicLiftAPI

variable {M : Type*} [PseudoEMetricSpace M]

/-- The free-loop length is the total variation of the periodic lift on `[0, 1]`. -/
theorem freeLoopLength_eq_eVariationOn_loopLift (γ : C(Circle, M)) :
    freeLoopLength γ = eVariationOn (loopLift γ) (Icc 0 1) := by
  rw [TauCeti.freeLoopLength_def]
  have hcomp : (γ.comp TauCeti.unitToCircle : unitInterval → M) =
      loopLift γ ∘ Subtype.val := by
    funext t
    exact (loopLift_apply_unitInterval γ t).symm
  rw [hcomp, TauCeti.eVariationOn_comp_subtypeVal_unitInterval]

/-- On a subinterval `[a,b] ⊆ [0,1]`, the variation of the periodic lift is the variation of the
closed unit-interval path. -/
lemma eVariationOn_loopLift_Icc_of_mem (γ : C(Circle, M)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    eVariationOn (loopLift γ) (Icc a b) =
      eVariationOn (γ.comp TauCeti.unitToCircle)
        (Icc (⟨a, ha⟩ : unitInterval) (⟨b, hb⟩ : unitInterval)) := by
  let aI : unitInterval := ⟨a, ha⟩
  let bI : unitInterval := ⟨b, hb⟩
  have h := eVariationOn.comp_eq_of_monotoneOn (f := loopLift γ) (t := Icc aI bI)
    (φ := (Subtype.val : unitInterval → ℝ))
    ((Subtype.val_monotone _).monotoneOn (Icc aI bI))
  have himg : (Subtype.val : unitInterval → ℝ) '' Icc aI bI = Icc a b := by
    simpa only [aI, bI] using Set.image_subtypeVal_Icc aI bI
  rw [himg] at h
  have hcomp : (loopLift γ ∘ Subtype.val : unitInterval → M) =
      γ.comp TauCeti.unitToCircle := by
    funext t
    exact loopLift_apply_unitInterval γ t
  rw [hcomp] at h
  exact h.symm

/-- The constant-speed hypothesis transfers between the unit-interval representative of a loop and
its periodic lift on `[0, 1]`. -/
lemma eVariationOn_loopLift_Icc_eq_comp_unitToCircle_iff {γ : C(Circle, M)} {L : ℝ} :
    (∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) ↔
    (∀ s t : unitInterval, s ≤ t →
      eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) := by
  constructor
  · intro h s t hst
    rw [← eVariationOn_loopLift_Icc_of_mem γ s.property t.property]
    exact h s t hst
  · intro h s t hst
    rw [eVariationOn_loopLift_Icc_of_mem γ s.property t.property]
    exact h s t hst

/-- Shift invariance of the variation of the periodic lift under integer translations. -/
lemma eVariationOn_loopLift_Icc_add_int (γ : C(Circle, M)) (n : ℤ) (a b : ℝ) :
    eVariationOn (loopLift γ) (Icc (a + (n : ℝ)) (b + (n : ℝ))) =
      eVariationOn (loopLift γ) (Icc a b) := by
  simpa using (loopLift_periodic γ).eVariationOn_Icc_add_int_mul n a b

/-- The variation of the periodic lift of a rotated loop is the variation of the original lift on
the translated interval. -/
lemma eVariationOn_loopLift_rotateLoop_Icc (γ : C(Circle, M)) (θ a b : ℝ) :
    eVariationOn (loopLift (rotateLoop θ γ)) (Icc a b) =
      eVariationOn (loopLift γ) (Icc (a + θ) (b + θ)) := by
  have hfun : loopLift (rotateLoop θ γ) = fun u : ℝ ↦ loopLift γ (u + θ) := by
    funext u
    exact loopLift_rotateLoop θ γ u
  rw [hfun]
  have h := eVariationOn.comp_eq_of_monotoneOn (f := loopLift γ) (t := Icc a b)
    (φ := fun u : ℝ ↦ u + θ) (by intro x _ y _ hxy; linarith)
  have himg : (fun u : ℝ ↦ u + θ) '' Icc a b = Icc (a + θ) (b + θ) := by
    simpa only using Set.image_add_const_Icc (a := θ) (b := a) (c := b)
  rwa [himg] at h

/-- The constant-speed hypothesis on `[0, 1]` is Mathlib's `HasConstantSpeedOnWith` for the
nonnegative speed `l` representing `L`. -/
private lemma hasConstantSpeedOnWith_loopLift_Icc_zero (γ : C(Circle, M)) {L : ℝ} {l : ℝ≥0}
    (hl : (l : ℝ) = L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    HasConstantSpeedOnWith (loopLift γ) (Icc (0 : ℝ) 1) l := by
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  rw [Set.Icc_inter_Icc, max_eq_right hx.1, min_eq_right hy.2]
  rw [hl]
  exact hvar ⟨x, hx⟩ ⟨y, hy⟩ hxy

/-- Integer translation invariance of the variation transfers constant speed on `[0, 1]` to
constant speed on every unit interval `[k, k + 1]`. -/
private lemma hasConstantSpeedOnWith_loopLift_Icc_add_int (γ : C(Circle, M)) {L : ℝ} {l : ℝ≥0}
    (hl : (l : ℝ) = L)
    (hbase : HasConstantSpeedOnWith (loopLift γ) (Icc (0 : ℝ) 1) l) (k : ℤ) :
    HasConstantSpeedOnWith (loopLift γ) (Icc (k : ℝ) ((k : ℝ) + 1)) l := by
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  have hx' : x - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hy' : y - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hy.1, hy.2]
  have hxy' : x - (k : ℝ) ≤ y - (k : ℝ) := by linarith
  have h := (hasConstantSpeedOnWith_iff_ordered.mp hbase) hx' hy' hxy'
  rw [Set.Icc_inter_Icc, max_eq_right hx'.1, min_eq_right hy'.2] at h
  have hsub : Icc (k : ℝ) ((k : ℝ) + 1) ∩ Icc x y = Icc x y :=
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc hx.1 hy.2)
  rw [hsub]
  have hshift := eVariationOn_loopLift_Icc_add_int γ (-k) x y
  have hx_eq : x + ((-k : ℤ) : ℝ) = x - (k : ℝ) := by push_cast; ring
  have hy_eq : y + ((-k : ℤ) : ℝ) = y - (k : ℝ) := by push_cast; ring
  rw [hx_eq, hy_eq] at hshift
  rw [← hshift, h]
  congr 1
  rw [hl]
  ring

/-- The variation of the periodic lift on an arbitrary interval of length at most `1` is
determined by the constant-speed formula on subintervals of `[0, 1]`. -/
lemma eVariationOn_loopLift_Icc_eq_of_subinterval (γ : C(Circle, M)) {L : ℝ} (hL : 0 ≤ L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1) :
    eVariationOn (loopLift γ) (Icc a b) = ENNReal.ofReal (L * (b - a)) := by
  let k : ℤ := ⌊a⌋
  have hk_le : (k : ℝ) ≤ a := Int.floor_le a
  have hk_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  let l : ℝ≥0 := ⟨L, hL⟩
  have hl : (l : ℝ) = L := rfl
  have hbase : HasConstantSpeedOnWith (loopLift γ) (Icc (0 : ℝ) 1) l :=
    hasConstantSpeedOnWith_loopLift_Icc_zero γ hl hvar
  have hI : HasConstantSpeedOnWith (loopLift γ) (Icc (k : ℝ) ((k : ℝ) + 2)) l := by
    have hk := hasConstantSpeedOnWith_loopLift_Icc_add_int γ hl hbase k
    have hk1 : HasConstantSpeedOnWith (loopLift γ)
        (Icc ((k : ℝ) + 1) (((k : ℝ) + 1) + 1)) l := by
      simpa only [Int.cast_add, Int.cast_one] using
        hasConstantSpeedOnWith_loopLift_Icc_add_int γ hl hbase (k + 1)
    have h := hk.Icc_Icc hk1
    have h' : Icc (k : ℝ) (((k : ℝ) + 1) + 1) = Icc (k : ℝ) ((k : ℝ) + 2) := by
      congr 1
      ring
    rwa [h'] at h
  have ha_mem : a ∈ Icc (k : ℝ) ((k : ℝ) + 2) := by
    constructor <;> linarith [hk_le, hk_lt]
  have hb_mem : b ∈ Icc (k : ℝ) ((k : ℝ) + 2) := by
    constructor <;> linarith [hk_le, hk_lt, hba]
  have h := (hasConstantSpeedOnWith_iff_ordered.mp hI) ha_mem hb_mem hab
  have hsub : Icc (k : ℝ) ((k : ℝ) + 2) ∩ Icc a b = Icc a b :=
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by linarith [hk_le]) (by linarith [hk_lt, hba]))
  rw [hsub] at h
  rwa [hl] at h

/-- Rotating a loop preserves the constant-speed variation formula on subintervals of `[0, 1]`. -/
lemma eVariationOn_loopLift_rotateLoop_Icc_eq_ofReal_mul_sub (γ : C(Circle, M)) (θ : ℝ) {L : ℝ}
    (hL : 0 ≤ L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift (rotateLoop θ γ)) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) := by
  intro s t hst
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  rw [eVariationOn_loopLift_rotateLoop_Icc]
  have hgen := eVariationOn_loopLift_Icc_eq_of_subinterval γ hL hvar
    (a := (s : ℝ) + θ) (b := (t : ℝ) + θ)
    (by linarith [hstR])
    (by
      have hs0 : (0 : ℝ) ≤ s := s.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      linarith)
  rw [hgen]
  congr 1
  ring_nf

/-- Rotating the base parameter of a loop preserves its free-loop length. -/
@[simp]
theorem freeLoopLength_rotateLoop (θ : ℝ) (γ : C(Circle, M)) :
    freeLoopLength (rotateLoop θ γ) = freeLoopLength γ := by
  rw [freeLoopLength_eq_eVariationOn_loopLift, freeLoopLength_eq_eVariationOn_loopLift,
    eVariationOn_loopLift_rotateLoop_Icc, zero_add, add_comm (1 : ℝ) θ]
  exact (loopLift_periodic γ).eVariationOn_Icc_add θ

/-- If the variation on every subinterval of `[0, 1]` is `L * (t - s)`, then the free-loop length
is `L`. -/
lemma freeLoopLength_eq_of_eVariationOn_Icc_eq {γ : C(Circle, M)} {L : ℝ}
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    freeLoopLength γ = ENNReal.ofReal L := by
  rw [freeLoopLength_eq_eVariationOn_loopLift]
  have h := hvar 0 1 (by simp)
  simpa using h

/-- If `γ` minimizes the free-loop length in its free homotopy class, then so does every
rotation of `γ`. -/
theorem freeLoopLength_rotateLoop_le_of_joined (θ : ℝ) {γ : C(Circle, M)}
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ) :
    ∀ δ : C(Circle, M), Joined (rotateLoop θ γ) δ →
      freeLoopLength (rotateLoop θ γ) ≤ freeLoopLength δ := by
  intro δ hδ
  have hjoin : Joined γ δ := (joined_rotateLoop θ γ).trans hδ
  have h := hmin δ hjoin
  rwa [freeLoopLength_rotateLoop θ γ]

end PeriodicLiftAPI

section PeriodicLiftEMetric

variable {M : Type*} [EMetricSpace M]

/-- A free loop of zero length is constant. -/
theorem eq_const_of_freeLoopLength_eq_zero {γ : C(Circle, M)}
    (hzero : freeLoopLength γ = 0) :
    γ = ContinuousMap.const Circle (γ 1) := by
  rw [TauCeti.freeLoopLength_def] at hzero
  have hval : ∀ s t : unitInterval,
      γ (TauCeti.unitToCircle s) = γ (TauCeti.unitToCircle t) := by
    intro s t
    have h := (eVariationOn.eq_zero_iff (γ.comp TauCeti.unitToCircle)).1 hzero s (mem_univ s) t
      (mem_univ t)
    rw [edist_eq_zero] at h
    exact h
  apply ContinuousMap.ext_unitToCircle
  intro t
  rw [ContinuousMap.const_apply]
  simpa [TauCeti.unitToCircle_one] using hval t 1

/-- A noncontractible free loop has positive length. -/
theorem freeLoopLength_pos_of_notMem_contractibleLoops {γ : C(Circle, M)}
    (hnc : γ ∉ TauCeti.contractibleLoops M) : 0 < freeLoopLength γ := by
  by_contra hle
  have hzero : freeLoopLength γ = 0 := le_antisymm (not_lt.mp hle) zero_le
  have heq : γ = ContinuousMap.const Circle (γ 1) := eq_const_of_freeLoopLength_eq_zero hzero
  have hnc' : ContinuousMap.const Circle (γ 1) ∉ TauCeti.contractibleLoops M := by
    rwa [heq] at hnc
  exact hnc' (TauCeti.const_mem_contractibleLoops (γ 1))

end PeriodicLiftEMetric

section VariationComparison

variable {M : Type*} [PseudoEMetricSpace M]

/-- The piecewise replacement path has the same variation as the periodic lift on `[0, a]` and
`[b, 1]`, and as `g` on `[a, b]`. -/
private lemma eVariationOn_piecewise_eq {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (hab : a < b)
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b) :
    eVariationOn (Set.piecewise (Icc a b) g (loopLift γ)) (Icc 0 a) =
        eVariationOn (loopLift γ) (Icc 0 a) ∧
      eVariationOn (Set.piecewise (Icc a b) g (loopLift γ)) (Icc b 1) =
        eVariationOn (loopLift γ) (Icc b 1) ∧
      eVariationOn (Set.piecewise (Icc a b) g (loopLift γ)) (Icc a b) =
        eVariationOn g (Icc a b) := by
  let δR : ℝ → M := Set.piecewise (Icc a b) g (loopLift γ)
  have hleft : eVariationOn δR (Icc 0 a) = eVariationOn (loopLift γ) (Icc 0 a) := by
    apply eVariationOn.congr
    intro t ht
    by_cases h : t ∈ Icc a b
    · have hta : t = a := le_antisymm ht.2 h.1
      rw [hta]
      have hmem : a ∈ Icc a b := left_mem_Icc.2 hab.le
      simp [δR, hmem, hg_a]
    · simp [δR, h]
  have hright : eVariationOn δR (Icc b 1) = eVariationOn (loopLift γ) (Icc b 1) := by
    apply eVariationOn.congr
    intro t ht
    by_cases h : t ∈ Icc a b
    · have htb : t = b := le_antisymm h.2 ht.1
      rw [htb]
      have hmem : b ∈ Icc a b := right_mem_Icc.2 hab.le
      simp [δR, hmem, hg_b]
    · simp [δR, h]
  have hmid : eVariationOn δR (Icc a b) = eVariationOn g (Icc a b) := by
    apply eVariationOn.congr
    intro t ht
    simp [δR, ht]
  exact ⟨hleft, hright, hmid⟩

/-- **Replacement of a subarc by an arc of distance-variation.** If `γ` is a finite-length
minimizer in its free homotopy class, and replacing its subarc on `[a, b]` by an arc `g` of
variation `edist (loopLift γ a) (loopLift γ b)` gives a loop freely homotopic to `γ`, then that
subarc has variation equal to the distance between its endpoints. -/
lemma eVariationOn_Icc_eq_edist_of_joined {γ δ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b)
    (hg_len : eVariationOn g (Icc a b) = edist (loopLift γ a) (loopLift γ b))
    (hjoin : Joined γ δ)
    (hδR_eq : EqOn (loopLift δ) (Set.piecewise (Icc a b) g (loopLift γ)) (Icc 0 1)) :
    eVariationOn (loopLift γ) (Icc a b) = edist (loopLift γ a) (loopLift γ b) := by
  let δR : ℝ → M := Set.piecewise (Icc a b) g (loopLift γ)
  have hδR_eq' : EqOn (loopLift δ) δR (Icc 0 1) := hδR_eq
  have hsplit : ∀ f : ℝ → M,
      eVariationOn f (Icc (0 : ℝ) 1) =
        eVariationOn f (Icc 0 a) + eVariationOn f (Icc a b) + eVariationOn f (Icc b 1) :=
    fun f ↦ (eVariationOn.Icc_add_Icc_add_Icc (f := f) (a := (0 : ℝ)) (s := a) (t := b)
      (b := 1) ha hab.le hb).symm
  rcases eVariationOn_piecewise_eq hab hg_a hg_b with
    ⟨hpiece_left, hpiece_right, hpiece_mid⟩
  have hle : eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) ≤
      eVariationOn (loopLift δ) (Icc (0 : ℝ) 1) := by
    have := hmin δ hjoin
    rwa [freeLoopLength_eq_eVariationOn_loopLift γ,
      freeLoopLength_eq_eVariationOn_loopLift δ] at this
  have hle' : eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) ≤
      eVariationOn δR (Icc (0 : ℝ) 1) := by
    rwa [eVariationOn.congr hδR_eq'] at hle
  have hfin' : eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) < ⊤ := by
    simpa [freeLoopLength_eq_eVariationOn_loopLift γ] using hfin
  rw [hsplit (loopLift γ), hsplit δR, hpiece_left, hpiece_right, hpiece_mid, hg_len] at hle'
  have hAfin : eVariationOn (loopLift γ) (Icc 0 a) < ⊤ :=
    lt_of_le_of_lt (eVariationOn.mono (loopLift γ)
      (Icc_subset_Icc le_rfl (hab.le.trans hb))) hfin'
  have hBfin : eVariationOn (loopLift γ) (Icc b 1) < ⊤ :=
    lt_of_le_of_lt (eVariationOn.mono (loopLift γ)
      (Icc_subset_Icc (ha.trans hab.le) le_rfl)) hfin'
  have hAM : eVariationOn (loopLift γ) (Icc 0 a) +
      eVariationOn (loopLift γ) (Icc a b) ≤
      eVariationOn (loopLift γ) (Icc 0 a) + edist (loopLift γ a) (loopLift γ b) := by
    apply (ENNReal.add_le_add_iff_right hBfin.ne).1
    simpa only [add_assoc] using hle'
  have hME : eVariationOn (loopLift γ) (Icc a b) ≤ edist (loopLift γ a) (loopLift γ b) :=
    (ENNReal.add_le_add_iff_left hAfin.ne).1 hAM
  have hEM : edist (loopLift γ a) (loopLift γ b) ≤ eVariationOn (loopLift γ) (Icc a b) :=
    eVariationOn.edist_le (loopLift γ) (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  exact le_antisymm hME hEM

end VariationComparison

end TauCeti
