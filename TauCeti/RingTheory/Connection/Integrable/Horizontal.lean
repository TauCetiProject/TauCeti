/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Connection.DeRham
public import TauCeti.RingTheory.Connection.Quotient

/-!
# Integrability along horizontal maps

Horizontal maps commute with curvature. Hence integrability, the vanishing of the curvature form,
passes from the source of a surjective horizontal map to its target, and from the target of a
horizontal map `f : M →ₗ[A] N` to its source if `M ⊗ ⋀Ω → N ⊗ ⋀Ω` is injective, for example if
`f` is injective and `⋀Ω` is flat. So quotients of an integrable connection are integrable, and so
are horizontal submodules when `⋀Ω` is flat.

For `TauCeti.ModuleConnection.IsFlat`, which only tests the curvature on pairs of derivations, the
statement on surjective maps is `TauCeti.ModuleConnection.IsHorizontal.isFlat_of_surjective`. It
does not imply the one here, because the two notions may differ if `Ω[A⁄R]` is not projective
(they are only known to agree when `Ω[A⁄R]` is projective, `isIntegrable_iff_isFlat`).

## Main results

* `TauCeti.ModuleConnection.IsHorizontal.isIntegrable_of_surjective`,
  `TauCeti.ModuleConnection.IsIntegrable.quotient`: targets of surjective horizontal maps.
* `TauCeti.ModuleConnection.IsHorizontal.isIntegrable_of_injective`: sources of injective ones, if
  `⋀Ω` is flat.
* `TauCeti.ModuleConnection.IsHorizontal.isIntegrable_congr`: invariance under isomorphisms.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970), §1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
  {hD : d.IsExtDeriv D} {c : ModuleConnection d M} {c' : ModuleConnection d N}

/-- The target of a surjective horizontal map from an integrable connection is integrable. -/
theorem IsHorizontal.isIntegrable_of_surjective {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f)
    (hs : Function.Surjective f) (hc : c.IsIntegrable hD) : c'.IsIntegrable hD := by
  rw [isIntegrable_iff] at hc ⊢
  intro n
  obtain ⟨m, rfl⟩ := hs n
  rw [← hf.rTensor_curvature, hc, map_zero]

/-- The source of a horizontal map `f` to an integrable connection is integrable if `f ⊗ ⋀Ω` is
injective, for example if `f` is the inclusion of a direct summand. -/
theorem IsHorizontal.isIntegrable_of_rTensor_injective {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f)
    (hi : Function.Injective (f.rTensor (ExteriorAlgebra A Ω))) (hc' : c'.IsIntegrable hD) :
    c.IsIntegrable hD := by
  rw [isIntegrable_iff] at hc' ⊢
  exact fun m ↦ hi (by rw [hf.rTensor_curvature, hc', map_zero])

/-- The source of an injective horizontal map to an integrable connection is integrable if the
exterior algebra of `Ω` is flat, for example if `Ω` is projective. -/
theorem IsHorizontal.isIntegrable_of_injective [Module.Flat A (ExteriorAlgebra A Ω)]
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hi : Function.Injective f)
    (hc' : c'.IsIntegrable hD) : c.IsIntegrable hD :=
  hf.isIntegrable_of_rTensor_injective (Module.Flat.rTensor_preserves_injective_linearMap f hi) hc'

/-- Integrability is invariant under horizontal isomorphisms. -/
theorem IsHorizontal.isIntegrable_congr {e : M ≃ₗ[A] N} (he : c.IsHorizontal c' e.toLinearMap) :
    c.IsIntegrable hD ↔ c'.IsIntegrable hD :=
  ⟨he.isIntegrable_of_surjective e.surjective, he.symm.isIntegrable_of_surjective e.symm.surjective⟩

/-- The quotient of an integrable connection by a horizontal submodule is integrable. -/
theorem IsIntegrable.quotient (hc : c.IsIntegrable hD) (P : Submodule A M)
    (hP : ∀ m ∈ P, P.mkQ.rTensor Ω (c m) = 0) : (c.quotient P hP).IsIntegrable hD :=
  (c.isHorizontal_mkQ P hP).isIntegrable_of_surjective P.mkQ_surjective hc

end TauCeti.ModuleConnection
