/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.LinearAlgebra.PolynomialFamily

/-!
# Polynomial families of operators on a subrepresentation

Let `σ` be a representation of a monoid `G` over an infinite field `K` and `γ : K → G` a family
along which the action is polynomial: `σ (γ c) = ∑ m < d, c ^ m • A m` for operators `A m` not
depending on `c`. Then the action along `γ` is again polynomial on every subrepresentation
(`Subrepresentation.exists_forall_toRepresentation_eq_sum_smul`). The main instance is a root
subgroup `γ c = xᵢⱼ(c)` of `GL_n`, acting on a subrepresentation of a tensor power.
-/

public section

namespace Subrepresentation

variable {K : Type*} [Field K] [Infinite K] {W : Type*} [AddCommGroup W] [Module K W]

/-- **A polynomial family of operators stays polynomial on a subrepresentation.** If the action
of `γ c` is a power sum `∑ m < d, c ^ m • A m` in the parameter `c`, then the action of `γ c` on a
subrepresentation `W'` is again a power sum `∑ m < d, c ^ m • A' m`, with operators `A' m` on
`W'` not depending on `c`. The main instance is a root subgroup `γ c = xᵢⱼ(c)` of `GL_n`. -/
theorem exists_forall_toRepresentation_eq_sum_smul {G : Type*} [Monoid G]
    {σ : Representation K G W} (W' : Subrepresentation σ) {γ : K → G} {d : ℕ}
    {A : ℕ → Module.End K W} (hA : ∀ c : K, σ (γ c) = ∑ m ∈ Finset.range d, c ^ m • A m) :
    ∃ A' : ℕ → Module.End K W'.toSubmodule, ∀ c : K,
      W'.toRepresentation (γ c) = ∑ m ∈ Finset.range d, c ^ m • A' m := by
  -- Each coefficient `A m` preserves `W'`, since the values at `d` distinct parameters lie in
  -- `W'`; the action on `W'` is the power sum of the restricted coefficients.
  have hmem {m : ℕ} (hm : m < d) {v : W} (hv : v ∈ W'.toSubmodule) :
      A m v ∈ W'.toSubmodule :=
    TauCeti.mem_of_forall_sum_range_pow_smul_mem W'.toSubmodule
      (x := fun a : Fin d ↦ Infinite.natEmbedding K a)
      ((Infinite.natEmbedding K).injective.comp Fin.val_injective) (u := fun m ↦ A m v)
      (fun a ↦ by
        simpa only [hA, LinearMap.sum_apply, LinearMap.smul_apply] using
          W'.apply_mem_toSubmodule (γ _) hv) hm
  refine ⟨fun m ↦ if hm : m < d then (A m).restrict fun _ hv ↦ hmem hm hv else 0,
    fun c ↦ LinearMap.ext fun v ↦ toRepresentation_apply_coe.mpr ?_⟩
  rw [hA c, LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp [Finset.mem_range.mp hm]

end Subrepresentation
