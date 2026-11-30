/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Faithful

/-!
# The faithfulness dictionary for Lie representations

For a representation `ρ : L →ₗ⁅R⁆ Module.End R M`,
`LieModule.isFaithful_compLieHom_moduleEnd_iff` and
`LieModule.isFaithful_compLieHom_moduleEnd_iff_ker_eq_bot` identify faithfulness with
injectivity and with triviality of `ρ.ker`, respectively.
`LieHom.mem_ker_iff_forall_apply_eq_zero` tests membership in `ρ.ker` pointwise.
-/

public section

namespace LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-- An element lies in the kernel of a Lie representation `ρ` if and only if its
endomorphism vanishes on every vector. -/
theorem mem_ker_iff_forall_apply_eq_zero (ρ : L →ₗ⁅R⁆ Module.End R M) (x : L) :
    x ∈ ρ.ker ↔ ∀ m : M, ρ x m = 0 := by
  rw [LieHom.mem_ker, LinearMap.ext_iff]
  simp only [LinearMap.zero_apply]

end LieHom
