/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Orthogonal complements of subrepresentations

For a representation `ρ` of a group `G` on an `A`-module `V` and a `ρ`-invariant sesquilinear
pairing `B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W` (satisfying `B (ρ g u) (ρ g v) = B u v`), the left orthogonal
complement `{w : V | ∀ v ∈ M, B w v = 0}` of a subrepresentation `M : Subrepresentation ρ` is again
a subrepresentation of `ρ`, with underlying submodule `M.toSubmodule.orthogonalBilin B.flip`.

## Main definitions

* `Subrepresentation.leftOrthogonal`: the left orthogonal complement of a subrepresentation under a
  `ρ`-invariant sesquilinear pairing, as a subrepresentation of `ρ`.

## Main results

* `Subrepresentation.toSubmodule_leftOrthogonal`: the underlying submodule of
  `M.leftOrthogonal B hB` is `M.toSubmodule.orthogonalBilin B.flip`.
* `Subrepresentation.mem_leftOrthogonal`: `w ∈ M.leftOrthogonal B hB ↔ ∀ v ∈ M, B w v = 0`.
-/

public section

namespace Subrepresentation

variable {A G V W : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ₁ σ₂ : A →+* A}

/-- The left orthogonal complement `{w : V | ∀ v ∈ M, B w v = 0}` of a subrepresentation `M` with
respect to a `ρ`-invariant sesquilinear pairing `B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W`, as a
subrepresentation of `ρ`. -/
def leftOrthogonal (B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W) (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    (M : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := M.toSubmodule.orthogonalBilin B.flip
  apply_mem_toSubmodule g w hw := by
    rw [Submodule.mem_orthogonalBilin] at hw ⊢
    intro v hv
    rw [LinearMap.flip_apply, ← Representation.self_inv_apply ρ g v, hB g w (ρ g⁻¹ v)]
    exact hw _ (M.apply_mem_toSubmodule g⁻¹ hv)

/-- The underlying submodule of `M.leftOrthogonal B hB` is
`M.toSubmodule.orthogonalBilin B.flip`. -/
@[simp]
theorem toSubmodule_leftOrthogonal (B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W)
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v) (M : Subrepresentation ρ) :
    (M.leftOrthogonal B hB).toSubmodule = M.toSubmodule.orthogonalBilin B.flip :=
  (rfl)

/-- A vector lies in `M.leftOrthogonal B hB` if and only if it pairs to zero on the left with every
vector of `M`. -/
@[simp]
theorem mem_leftOrthogonal {B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W}
    {hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v} {M : Subrepresentation ρ} {w : V} :
    w ∈ M.leftOrthogonal B hB ↔ ∀ v ∈ M, B w v = 0 :=
  Submodule.mem_orthogonalBilin

end Subrepresentation
