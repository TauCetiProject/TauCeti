/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.LinearAlgebra.End.DiagonalAction
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Algebra.DirectSum.Internal

/-!
# Continuity of diagonal scalar actions on internal direct sums

For an internal direct sum `hV : DirectSum.IsInternal V` of submodules `V : ι → Submodule R M`
and any semilinear map `φ : M →ₛₗ[σ] β` along a continuous ring hom `σ : R →+* R'` into a
topological module `β`, the evaluation map `t ↦ φ (hV.diagonalAlgHom t x)` is continuous on
`ι → R`, so sets cut out by closed conditions on such images are closed.

## Main results

* `DirectSum.IsInternal.continuous_map_diagonalAlgHom_apply`: continuity of
  `t ↦ φ (hV.diagonalAlgHom t x)`.
* `DirectSum.IsInternal.isClosed_setOf_forall_map_diagonalAlgHom_mem`: closedness of subsets cut
  out by closed target conditions.

## Provenance

Adapted from `isClosed_heckeAlgebra` in `src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace DirectSum.IsInternal

variable {R R' M β ι : Type*} [CommSemiring R] [Semiring R']
  [AddCommMonoid M] [Module R M] [AddCommMonoid β] [Module R' β]
  [TopologicalSpace R] [TopologicalSpace R'] [TopologicalSpace β]
  [ContinuousAdd β] [ContinuousSMul R' β] {V : ι → Submodule R M} [DecidableEq ι]

/-- For `x : M` and `φ : M →ₛₗ[σ] β` along a continuous `σ : R →+* R'`, the map
`t ↦ φ (hV.diagonalAlgHom t x)` is continuous on `ι → R`. -/
theorem continuous_map_diagonalAlgHom_apply (hV : DirectSum.IsInternal V)
    {σ : R →+* R'} (hσ : Continuous σ) (φ : M →ₛₗ[σ] β) (x : M) :
    Continuous fun t : ι → R ↦ φ (hV.diagonalAlgHom t x) := by
  induction x using hV.induction with
  | mem i y hy =>
    have hfun : (fun t : ι → R ↦ φ (hV.diagonalAlgHom t y)) = fun t ↦ σ (t i) • φ y :=
      funext fun t ↦ by rw [hV.diagonalAlgHom_apply_of_mem _ hy, map_smulₛₗ]
    rw [hfun]
    exact (hσ.comp (continuous_apply i)).smul continuous_const
  | zero => simpa using continuous_const
  | add _ _ hy hz => simp_rw [map_add]; exact hy.add hz

/-- For semilinear maps `φ a : M →ₛₗ[σ] β` along continuous `σ` and closed sets `C a ⊆ β`,
`{t | ∀ x ∈ S, ∀ a, φ a (hV.diagonalAlgHom t x) ∈ C a}` is closed in `ι → R`. -/
theorem isClosed_setOf_forall_map_diagonalAlgHom_mem (hV : DirectSum.IsInternal V)
    {σ : R →+* R'} (hσ : Continuous σ) {α : Type*} (φ : α → M →ₛₗ[σ] β)
    (C : α → Set β) (hC : ∀ a, IsClosed (C a)) (S : Set M) :
    IsClosed {t : ι → R | ∀ x ∈ S, ∀ a : α, φ a (hV.diagonalAlgHom t x) ∈ C a} := by
  have hset : {t : ι → R | ∀ x ∈ S, ∀ a : α, φ a (hV.diagonalAlgHom t x) ∈ C a} =
      ⋂ x ∈ S, ⋂ a : α, (fun t : ι → R ↦ φ a (hV.diagonalAlgHom t x)) ⁻¹' C a := by ext t; simp
  rw [hset]
  exact isClosed_biInter fun x _ ↦ isClosed_iInter fun a ↦
    (hC a).preimage (hV.continuous_map_diagonalAlgHom_apply hσ (φ a) x)

end DirectSum.IsInternal
