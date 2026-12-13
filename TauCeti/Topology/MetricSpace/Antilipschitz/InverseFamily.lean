/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Antilipschitz.Basic

/-!
# Continuity of right inverses of a family of antilipschitz maps

A uniform inverse Lipschitz bound in the parameter gives joint continuity of a selected
right inverse on any covered subset of the base-value product. Only the base dependence at
each fixed parameter needs to be continuous on the base set.

Signed increment bounds on a real subset provide the fibrewise antilipschitz estimate via
`TauCeti.antilipschitzWith_domRestrict_of_sub_le_mul_sub` in
`TauCeti.Topology.MetricSpace.Antilipschitz.Basic`.
-/

public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace TauCeti

/-- Suppose each fixed-parameter map `x ↦ v t x`, for `t ∈ I`, is continuous on `S`, and
`t ↦ v t x` is uniformly antilipschitz on `I` for every `x ∈ S`. A selected right inverse
`T` taking values in `I` on a covered set `D ⊆ X × Y`, whose first projection lies in `S`,
is continuous on `D`. Taking `D = S ×ˢ H` gives continuity on a common product of values.

The proof uses the uniform antilipschitz estimate also used in
`TauCeti.tendsto_symm_of_approximatesLinearOn`, without requiring linear approximation or
partial homeomorphisms. -/
theorem continuousOn_rightInvOn_family_of_antilipschitzWith
    {X A Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace A] [PseudoEMetricSpace Y]
    {S : Set X} {I : Set A} {D : Set (X × Y)} {v : A → X → Y} {T : X × Y → A} {K : ℝ≥0}
    (hc : ∀ t ∈ I, ContinuousOn (v t) S)
    (hsep : ∀ x ∈ S, AntilipschitzWith K (I.domRestrict (fun t ↦ v t x)))
    (hD : MapsTo Prod.fst D S)
    (hT : ∀ z ∈ D, T z ∈ I ∧ v (T z) z.1 = z.2) : ContinuousOn T D := by
  intro z hz
  have hleaf : ContinuousWithinAt (fun w : X × Y ↦ v (T z) w.1) D z :=
    ((hc _ (hT z hz).1).comp continuousOn_fst hD) z hz
  have hlim : Tendsto (fun w : X × Y ↦ (K : ℝ≥0∞) * edist w.2 (v (T z) w.1))
      (𝓝[D] z) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞))
      (continuous_snd.continuousWithinAt.edist hleaf) (Or.inr ENNReal.coe_ne_top)
    simpa only [(hT z hz).2, edist_self, mul_zero] using h
  apply tendsto_iff_edist_tendsto_0.mpr
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ ↦ zero_le) ?_
  refine eventually_nhdsWithin_of_forall fun w hw ↦ ?_
  have h := hsep w.1 (hD hw) ⟨_, (hT w hw).1⟩ ⟨_, (hT z hz).1⟩
  simpa only [Subtype.edist_eq, domRestrict_apply, (hT w hw).2] using h

end TauCeti
