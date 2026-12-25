/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Open.Basic

/-!
# The coordinate Koszul complex off the zero set

On any open set disjoint from the simultaneous kernel, divide the tuple of
equations by its squared norm. Exterior multiplication by this tuple contracts
the whole complex via `koszulComplex.smulHomotopy`. No individual equation has to
be invertible throughout the set.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (L : ι → E →L[ℝ] ℝ) (U : TopologicalSpace.Opens E)
  (h : ∀ x : U, ∃ i, L i x ≠ 0)

local notation "B" => C^∞⟮𝓘(ℝ, E), U; ℝ⟯
local notation "q" => fun i ↦ restrictTo U (coordinate (L i))

private theorem norm_apply (x : U) :
    equationsOn L U q x = ∑ i, (L i x) ^ 2 := by
  rw [equationsOn_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [pow_two]

include h in
private theorem norm_pos (x : U) : 0 < equationsOn L U q x := by
  rw [norm_apply]
  obtain ⟨i, hi⟩ := h x
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private def scale : B :=
  let a := equationsOn L U q
  ⟨fun x ↦ (a x)⁻¹, a.contMDiff.inv₀ (fun x ↦ (norm_pos L U h x).ne')⟩

/-- Divide the equations by their sum of squares on the complement of the zero set. -/
def inverseVector : ι → B :=
  scale L U h • q

theorem equationsOn_inverseVector : equationsOn L U (inverseVector L U h) = 1 := by
  rw [inverseVector, map_smul, smul_eq_mul]
  ext x
  exact inv_mul_cancel₀ (norm_pos L U h x).ne'

/-- A global contraction off the zero set, including degree zero. -/
def offHomotopy : Homotopy (𝟙 (koszulComplex (equationsOn L U))) 0 := by
  simpa only [equationsOn_inverseVector, one_smul] using
    smulHomotopy (equationsOn L U) (inverseVector L U h)

include h in
/-- No splitting or finite-dimensionality of the ambient space is needed off the locus. -/
theorem exactAt_off (n : ℕ) : (koszulComplex (equationsOn L U)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, Limits.IsZero.iff_id_eq_zero]
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using
    (offHomotopy L U h).homologyMap_eq n

end TauCeti.koszulComplex.Smooth
