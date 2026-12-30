/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Closed subspaces that contain finite-codimensional pieces of a dense subspace

Let `T : V → X` be a linear map with dense range and `R` a closed subspace of `X`. If the image
under `T` of the kernel of a linear map `m : V → E` to a finite-dimensional space lies in `R`, then
`R` has finite codimension in `X`, at most the dimension of `E`: finitely many linear conditions on
the dense subspace `T V` are finitely many conditions on `X`.

Indeed `V → X ⧸ R` factors through `V ⧸ ker m`, which embeds in `E`, so its range is a
finite-dimensional subspace of the Hausdorff space `X ⧸ R`. It is therefore closed, and it is dense,
so it is everything.

## Main results

* `Submodule.finiteDimensional_quotient_of_ker_le_comap`: the codimension of `R` is finite.
* `Submodule.finrank_quotient_le_of_ker_le_comap`: it is at most the dimension of `E`.
* `Submodule.finrank_quotient_eq_of_ker_eq_comap`: it is the dimension of `E` when `m` is surjective
  and its kernel is all of the preimage of `R`.
* `DenseRange.exists_apply_mem_and_apply_eq_zero`: conversely, a vector satisfying finitely many
  continuous linear conditions can be approximated by vectors `T v` satisfying them.
-/

public section

namespace Submodule

variable {𝕜 V X E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [AddCommGroup E] [Module 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : V →ₗ[𝕜] X} {R : Submodule 𝕜 X} {m : V →ₗ[𝕜] E}

/-- The map `V ⧸ ker m → X ⧸ R` induced by a linear map `T : V → X` with dense range is
surjective when `R` is closed and `m` has finite-dimensional target. -/
private theorem surjective_liftQ_mkQ_comp (hT : DenseRange T) (hR : IsClosed (R : Set X))
    (h : LinearMap.ker m ≤ R.comap T) :
    Function.Surjective ((LinearMap.ker m).liftQ (R.mkQ ∘ₗ T)
      (by rwa [LinearMap.ker_comp, ker_mkQ])) := by
  set g := (LinearMap.ker m).liftQ (R.mkQ ∘ₗ T) (by rwa [LinearMap.ker_comp, ker_mkQ]) with hg
  have : FiniteDimensional 𝕜 (V ⧸ LinearMap.ker m) := m.quotKerEquivRange.symm.finiteDimensional
  have hdense : DenseRange (R.mkQ ∘ₗ T) := by
    rw [LinearMap.coe_comp]
    exact R.mkQ_surjective.denseRange.comp hT R.continuous_mkQ
  rw [← Set.range_eq_univ, ← LinearMap.coe_range,
    ← (LinearMap.range g).isClosed_of_finiteDimensional.closure_eq, LinearMap.coe_range]
  refine (hdense.mono ?_).closure_eq
  rintro _ ⟨v, rfl⟩
  exact ⟨(LinearMap.ker m).mkQ v, by simp [hg]⟩

/-- **A closed subspace that contains a finite-codimensional piece of a dense subspace has finite
codimension.** If `T : V → X` has dense range, `R` is closed and `T v ∈ R` whenever `m v = 0`, for a
linear map `m` to a finite-dimensional space, then `X ⧸ R` is finite dimensional. -/
theorem finiteDimensional_quotient_of_ker_le_comap (hT : DenseRange T)
    (hR : IsClosed (R : Set X)) (h : LinearMap.ker m ≤ R.comap T) :
    FiniteDimensional 𝕜 (X ⧸ R) :=
  have : FiniteDimensional 𝕜 (V ⧸ LinearMap.ker m) := m.quotKerEquivRange.symm.finiteDimensional
  .of_surjective _ (surjective_liftQ_mkQ_comp hT hR h)

/-- If `T : V → X` has dense range, `R` is closed and `T v ∈ R` whenever `m v = 0`, for a linear map
`m : V → E` to a finite-dimensional space, then the codimension of `R` is at most the dimension of
`E`. -/
theorem finrank_quotient_le_of_ker_le_comap (hT : DenseRange T) (hR : IsClosed (R : Set X))
    (h : LinearMap.ker m ≤ R.comap T) :
    Module.finrank 𝕜 (X ⧸ R) ≤ Module.finrank 𝕜 E := by
  have : FiniteDimensional 𝕜 (V ⧸ LinearMap.ker m) := m.quotKerEquivRange.symm.finiteDimensional
  calc Module.finrank 𝕜 (X ⧸ R) ≤ Module.finrank 𝕜 (V ⧸ LinearMap.ker m) :=
        LinearMap.finrank_le_finrank_of_surjective (surjective_liftQ_mkQ_comp hT hR h)
    _ = Module.finrank 𝕜 (LinearMap.range m) := m.quotKerEquivRange.finrank_eq
    _ ≤ Module.finrank 𝕜 E := finrank_le _

/-- **The codimension of a closed subspace, read on a dense subspace.** If `T : V → X` has dense
range, `R` is closed and `m : V → E` is a surjective linear map to a finite-dimensional space with
`T v ∈ R` exactly when `m v = 0`, then the codimension of `R` is the dimension of `E`. -/
theorem finrank_quotient_eq_of_ker_eq_comap (hT : DenseRange T) (hR : IsClosed (R : Set X))
    (hm : Function.Surjective m) (h : LinearMap.ker m = R.comap T) :
    Module.finrank 𝕜 (X ⧸ R) = Module.finrank 𝕜 E := by
  refine (finrank_quotient_le_of_ker_le_comap hT hR h.le).antisymm ?_
  have := finiteDimensional_quotient_of_ker_le_comap hT hR h.le
  have hker : LinearMap.ker (R.mkQ ∘ₗ T) = LinearMap.ker m := by
    rw [LinearMap.ker_comp, ker_mkQ, h]
  rw [← (m.quotKerEquivOfSurjective hm).finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective
    (LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ (R.mkQ ∘ₗ T) hker.ge hker.le))

end Submodule

/-- **Approximation under finitely many linear conditions.** Let `T : V → X` be a linear map with
dense range and `f` a continuous linear map on `X` whose range is finite-dimensional. Then every
open set which contains a zero of `f` contains a zero of `f` of the form `T v`. -/
theorem DenseRange.exists_apply_mem_and_apply_eq_zero {𝕜 V X E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [T1Space E] {T : V →ₗ[𝕜] X} (hT : DenseRange T)
    (f : X →L[𝕜] E) [FiniteDimensional 𝕜 f.range] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (hfx : f x = 0) : ∃ v, T v ∈ U ∧ f (T v) = 0 := by
  have : FiniteDimensional 𝕜 (X ⧸ f.ker) := f.toLinearMap.quotKerEquivRange.symm.finiteDimensional
  have hx' : x ∈ closure ((f.ker ⊓ LinearMap.range T : Submodule 𝕜 X) : Set X) := by
    rw [Submodule.closure_inf_eq_of_dense f.isClosed_ker (by rw [LinearMap.coe_range]; exact hT)]
    exact hfx
  obtain ⟨_, hvU, hv, v, rfl⟩ := mem_closure_iff.1 hx' U hU hx
  exact ⟨v, hvU, hv⟩
