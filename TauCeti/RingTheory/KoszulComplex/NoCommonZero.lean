/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Contraction
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The Koszul complex of smooth functions with no common zero

For finitely many smooth real functions on a manifold with no common zero,
divide the tuple by its squared norm. Exterior multiplication by the result
contracts the whole Koszul complex. No individual function has to be invertible
throughout the manifold.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [Fintype ι]

local notation "A" => C^∞⟮I, M; ℝ⟯

variable (q : ι → C^∞⟮I, M; ℝ⟯) (h : ∀ x : M, ∃ i, q i x ≠ 0)

private theorem norm_apply (x : M) :
    Fintype.linearCombination A q q x = ∑ i, (q i x) ^ 2 := by
  rw [Fintype.linearCombination_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [pow_two, smul_eq_mul]

include h in
private theorem norm_pos (x : M) : 0 < Fintype.linearCombination A q q x := by
  rw [norm_apply]
  obtain ⟨i, hi⟩ := h x
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private def scale : A :=
  let a := Fintype.linearCombination A q q
  ⟨fun x ↦ (a x)⁻¹, a.contMDiff.inv₀ (fun x ↦ (norm_pos q h x).ne')⟩

/-- A smooth family with no common zero, divided by the sum of its squares. -/
def normalizedEquations : ι → A :=
  scale q h • q

@[simp] theorem normalizedEquations_apply (i : ι) (x : M) :
    normalizedEquations q h i x = (∑ j, (q j x) ^ 2)⁻¹ * q i x := by
  rw [normalizedEquations, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul,
    Pi.mul_apply, ← norm_apply q x]
  rfl

/-- The equations pair to one with their normalized family. -/
theorem linearCombination_normalizedEquations :
    Fintype.linearCombination A q (normalizedEquations q h) = 1 := by
  rw [normalizedEquations, map_smul, smul_eq_mul]
  ext x
  exact inv_mul_cancel₀ (norm_pos q h x).ne'

/-- A finite smooth family with no common zero contracts the entire complex. -/
def homotopyOfNoCommonZero :
    Homotopy (𝟙 (koszulComplex (Fintype.linearCombination A q))) 0 :=
  homotopyOfEqOne _ _ (linearCombination_normalizedEquations q h)

@[simp] theorem homotopyOfNoCommonZero_hom (n : ℕ) :
    (homotopyOfNoCommonZero q h).hom n (n + 1) =
      ModuleCat.ofHom (ExteriorAlgebra.wedgeLeft (normalizedEquations q h) n) :=
  homotopyOfEqOne_hom _ _ _ _

include h in
/-- The Koszul complex of a smooth real family without common zeros is exact in all degrees. -/
theorem exactAt_of_noCommonZero (n : ℕ) :
    (koszulComplex (Fintype.linearCombination A q)).ExactAt n :=
  exactAt_of_eq_one _ _ (linearCombination_normalizedEquations q h) n

end TauCeti.koszulComplex.Smooth
