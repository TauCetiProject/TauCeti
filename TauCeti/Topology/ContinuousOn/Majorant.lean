/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.Order.Field

/-!
# Continuous majorants near a closed exceptional set

A real function continuous off a closed set and bounded above by `M` admits continuous
majorants between it and `M`. The majorant can agree with the function outside any prescribed
open neighbourhood of the exceptional set, and can be constant equal to `M` on a smaller open
neighbourhood. No limit of the original function at the exceptional set is required.

This permits boundary data with finitely many discontinuities to be used in estimates stated
for continuous boundary functions. Integral approximation by these majorants is developed in
`TauCeti.MeasureTheory.Integral.ContinuousMajorant`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976,
  Lemma 4.3.2 (majorization of logarithmic boundary data).
-/

public section

open Set

variable {α : Type*} [TopologicalSpace α] [NormalSpace α]
  {f : α → ℝ} {K U : Set α} {M : ℝ}

/-- A function continuous off a closed exceptional set and bounded above by `M` has a continuous
majorant bounded by `M`, equal to the function outside a prescribed open neighbourhood `U`,
and constant equal to `M` on a smaller open neighbourhood of the exceptional set. -/
theorem ContinuousOn.exists_continuous_majorant_eqOn_compl (hf : ContinuousOn f Kᶜ)
    (hK : IsClosed K) (hM : ∀ x, f x ≤ M) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (g : C(α, ℝ)) (V : Set α), IsOpen V ∧ K ⊆ V ∧ EqOn g (fun _ => M) V ∧
      EqOn g f Uᶜ ∧ ∀ x, f x ≤ g x ∧ g x ≤ M := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨χ, hχV, hχU, hχ⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hVU)
  let g : α → ℝ := fun x => M - χ x * (M - f x)
  have hgV : EqOn g (fun _ => M) V := by
    intro x hx
    simp [g, hχV (subset_closure hx)]
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ K
    · apply continuousAt_const.congr
      filter_upwards [hV.mem_nhds (hKV hx)] with y hy using (hgV hy).symm
    · exact continuousAt_const.sub <| χ.continuous.continuousAt.mul <|
        continuousAt_const.sub ((hf x hx).continuousAt (hK.isOpen_compl.mem_nhds hx))
  refine ⟨⟨g, hgc⟩, V, hV, hKV, hgV, ?_, ?_⟩
  · intro x hx
    simp [g, hχU hx]
  · intro x
    dsimp [g]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 (hχ x).2) (sub_nonneg.2 (hM x))]
    · exact sub_le_self _ (mul_nonneg (hχ x).1 (sub_nonneg.2 (hM x)))
