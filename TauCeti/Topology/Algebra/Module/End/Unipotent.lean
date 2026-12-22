/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Topology.Sets.OuterInnerLimit
public import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.End.Binomial
import TauCeti.Analysis.SpecialFunctions.Choose
import Mathlib.Order.Interval.Finset.Nat

/-!
# Recurrence of subspaces under a unipotent action

The powers of a unipotent map are polynomial in the iterate number.
At each degree remove the higher coefficients, which already lie in
all iterated subspaces. Divide by the leading binomial coefficient and
pass to the limit. This recovers each coefficient in the initial space.

## References

The application to stabilizers uses G. A. Margulis and G. M. Tomanov, *Invariant
measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), proof of Theorem 1, §10, pp. 386–387. The inner limit
formulation here isolates the recurrence argument for real linear maps.
-/

public section

open Set Filter
open scoped Topology

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]
  {D : Submodule ℝ E} {F : Module.End ℝ E}

private theorem coeff_mem_of_higher
    (h : TauCeti.innerLimit atTop (fun n : ℕ ↦ (D.map (F ^ n) : Set E)) ⊆ D)
    {x : E} (hx : x ∈ D) {d k : ℕ} (hd : (F - 1) ^ d = 0) (hk : k < d)
    (hh : ∀ j : ℕ, k < j → ∀ n : ℕ, ((F - 1) ^ j) x ∈ D.map (F ^ n)) :
    ((F - 1) ^ k) x ∈ D := by
  let v (j : ℕ) := ((F - 1) ^ j) x
  refine h (TauCeti.mem_innerLimit_of_tendsto ?_
    (TauCeti.tendsto_sum_choose_div_choose_smul v k))
  refine Eventually.of_forall fun n ↦ ?_
  have he : (F ^ n) x = ∑ j ∈ Finset.range d, (n.choose j : ℝ) • v j := by
    simpa only [v, Nat.cast_smul_eq_nsmul] using
      Module.End.pow_apply_eq_sum_choose_of_sub_one_pow_apply_eq_zero F x
        (d := d) (by rw [hd, LinearMap.zero_apply]) n
  have hm : (F ^ n) x ∈ D.map (F ^ n) := Submodule.mem_map_of_mem hx
  have ht : (∑ j ∈ Finset.range d \ Finset.range (k + 1), (n.choose j : ℝ) • v j) ∈
      D.map (F ^ n) := by
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hh j ?_ n)
    exact le_of_not_gt (fun hj' ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr hj'))
  rw [Finset.sum_sdiff_eq_sub (Finset.range_mono hk), ← he] at ht
  have hl := (D.map (F ^ n)).sub_mem hm ht
  rw [sub_sub_cancel] at hl
  have ha := (D.map (F ^ n)).smul_mem (n.choose k : ℝ)⁻¹ hl
  simpa only [SetLike.mem_coe, Finset.smul_sum, smul_smul, div_eq_inv_mul] using ha

/-- If a subspace contains the inner limit of its images under the powers of a
unipotent endomorphism, the endomorphism maps that subspace into itself. -/
theorem mapsTo_of_innerLimit_subset_of_isNilpotent_sub_one (F : Module.End ℝ E)
    (h : TauCeti.innerLimit atTop (fun n : ℕ ↦ (D.map (F ^ n) : Set E)) ⊆ D)
    (hu : IsNilpotent (F - 1)) : MapsTo F D D := by
  intro x hx
  obtain ⟨d, hd⟩ := hu
  -- Each coefficient lies in every image. Use the next coefficient to pass from n to n + 1.
  have he (j : ℕ) : ∀ n : ℕ, ((F - 1) ^ j) x ∈ D.map (F ^ n) := by
    induction j using Nat.strong_decreasing_induction with
    | base =>
      refine ⟨d, fun m hm n ↦ ?_⟩
      rw [pow_eq_zero_of_le hm.le hd, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | step j hh =>
      rcases lt_or_ge j d with hj | hj
      · intro n
        induction n with
        | zero =>
          rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
          exact coeff_mem_of_higher h hx hd hj hh
        | succ n ihn =>
          have hF : F (((F - 1) ^ j) x) ∈ D.map (F ^ (n + 1)) := by
            rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
            exact Submodule.mem_map_of_mem ihn
          have ht := hh (j + 1) (Nat.lt_succ_self j) (n + 1)
          rw [pow_succ' (F - 1) j, Module.End.mul_eq_comp, LinearMap.comp_apply,
            LinearMap.sub_apply, one_apply_eq_self] at ht
          simpa only [sub_sub_cancel] using (D.map (F ^ (n + 1))).sub_mem hF ht
      · intro n
        rw [pow_eq_zero_of_le hj hd, LinearMap.zero_apply]
        exact Submodule.zero_mem _
  have hm := he 1 0
  rw [pow_zero, pow_one, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
    Submodule.map_id] at hm
  simpa only [SetLike.mem_coe, sub_add_cancel] using D.add_mem hm hx

end LinearMap
