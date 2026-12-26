/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Joint continuity of families of linear maps in basis coordinates

Let `V` be a module with a finite basis `b` over a semiring `R` with a topology, `V` carrying no
topology, and let `L x : V →ₗ[R] F` be a family of linear maps into a topological module. If
`x ↦ L x (b i)` is continuous at `x₀` for each basis vector `b i`, then the value of `L x` at the
vector with coordinates `c` is jointly continuous in `x` and `c` at every point `(x₀, c)`, since it
is the finite sum `∑ i, c i • L x (b i)`.

For `V` with the module topology and a family continuous on the whole parameter space, joint
continuity on `X × V` is `IsModuleTopology.continuous_linearMap_apply_iff_of_projective`.

## Main results

* `Module.Basis.continuousAt_apply_equivFun_symm`: joint continuity at a point `(x₀, c)`, from
  continuity at `x₀` on the basis vectors.
-/

public section

namespace Module.Basis

variable {ι R V F X : Type*} [Finite ι] [Semiring R] [TopologicalSpace R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid F] [Module R F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul R F] [TopologicalSpace X] (b : Basis ι R V) {L : X → V →ₗ[R] F}

/-- In coordinates for a finite basis `b` of `V`, a family of linear maps `L x : V →ₗ[R] F` that is
continuous in `x` at `x₀` on each basis vector is jointly continuous at `(x₀, c)`, for all
coordinates `c`. -/
theorem continuousAt_apply_equivFun_symm {x₀ : X} (hL : ∀ i, ContinuousAt (fun x ↦ L x (b i)) x₀)
    (c : ι → R) :
    ContinuousAt (fun p : X × (ι → R) ↦ L p.1 (b.equivFun.symm p.2)) (x₀, c) := by
  have := Fintype.ofFinite ι
  simp_rw [b.equivFun_symm_apply, map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).continuousAt.smul
      ((hL i).comp_of_eq continuousAt_fst rfl)

end Module.Basis
