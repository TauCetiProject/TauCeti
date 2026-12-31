/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.DeRham
public import TauCeti.RingTheory.Connection.Quotient
public import TauCeti.RingTheory.Connection.Submodule
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Integrability along horizontal maps

Horizontal maps commute with curvature. Hence integrability, the vanishing of the curvature form,
passes from the source of a surjective horizontal map to its target, and from the target of a
horizontal map `f : M →ₗ[A] N` to its source if `M ⊗ ⋀²Ω → N ⊗ ⋀²Ω` is injective, for example if
`f` is injective and `⋀²Ω` is flat. So quotients of an integrable connection are integrable, and so
are horizontal submodules when `⋀²Ω` is flat.

For `TauCeti.ModuleConnection.IsFlat`, which only tests the curvature on pairs of derivations, the
statement on surjective maps is `TauCeti.ModuleConnection.IsHorizontal.isFlat_of_surjective`. It
does not imply the one here, because the two notions may differ if `Ω[A⁄R]` is not projective
(they are only known to agree when `Ω[A⁄R]` is projective, `isIntegrable_iff_isFlat`).

## Main results

* `TauCeti.ModuleConnection.IsHorizontal.isIntegrable_of_surjective`,
  `TauCeti.ModuleConnection.IsIntegrable.quotient`: targets of surjective horizontal maps.
* `TauCeti.ModuleConnection.IsHorizontal.isIntegrable_of_injective`,
  `TauCeti.ModuleConnection.IsIntegrable.restrict_of_rTensor_injective`,
  `TauCeti.ModuleConnection.IsIntegrable.restrict`,
  `TauCeti.ModuleConnection.IsIntegrable.kerConnection_of_rTensor_injective`,
  `TauCeti.ModuleConnection.IsIntegrable.kerConnection`: sources of injective horizontal maps,
  horizontal submodules, and kernel connections.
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

/-- The source of a horizontal map to an integrable connection is integrable if tensoring the map
with the second exterior power of `Ω` is injective. -/
theorem IsHorizontal.isIntegrable_of_rTensor_injective {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f)
    (hi : Function.Injective (f.rTensor (⋀[A]^2 Ω))) (hc' : c'.IsIntegrable hD) :
    c.IsIntegrable hD := by
  rw [isIntegrable_iff] at hc' ⊢
  intro m
  obtain ⟨y, hy⟩ := c.curvature_mem_range_lTensor_exteriorPower hD m
  have hfzero : f.rTensor (ExteriorAlgebra A Ω) (((⋀[A]^2 Ω).subtype.lTensor M) y) = 0 := by
    rw [hy, hf.rTensor_curvature, hc']
  have hn : (ExteriorAlgebra.toExteriorPower A Ω 2).lTensor N ∘ₗ
      f.rTensor (ExteriorAlgebra A Ω) ∘ₗ ((⋀[A]^2 Ω).subtype.lTensor M) =
        f.rTensor (⋀[A]^2 Ω) := by
    rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
    have hp : ExteriorAlgebra.toExteriorPower A Ω 2 ∘ₗ (⋀[A]^2 Ω).subtype = LinearMap.id := by
      apply LinearMap.ext
      intro x
      simpa only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, Submodule.subtype_apply] using
        (ExteriorAlgebra.toExteriorPower_coe A Ω 2 x)
    simp [hp, LinearMap.rTensor_def]
  have hfy : f.rTensor (⋀[A]^2 Ω) y = 0 := by
    have hproj := congrArg ((ExteriorAlgebra.toExteriorPower A Ω 2).lTensor N) hfzero
    calc
      _ = ((ExteriorAlgebra.toExteriorPower A Ω 2).lTensor N ∘ₗ
          f.rTensor (ExteriorAlgebra A Ω) ∘ₗ ((⋀[A]^2 Ω).subtype.lTensor M)) y := by rw [hn]
      _ = 0 := by simpa only [LinearMap.comp_apply, map_zero] using hproj
  have hyzero : y = 0 := hi (by simpa only [map_zero] using hfy)
  rw [← hy, hyzero, map_zero]

/-- The source of an injective horizontal map to an integrable connection is integrable if the
second exterior power of `Ω` is flat. -/
theorem IsHorizontal.isIntegrable_of_injective [Module.Flat A (⋀[A]^2 Ω)]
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

/-- A horizontal submodule of an integrable connection is integrable when
`P ⊗ ⋀²Ω → M ⊗ ⋀²Ω` is injective. -/
theorem IsIntegrable.restrict_of_rTensor_injective (hc : c.IsIntegrable hD) (P : Submodule A M)
    (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω))
    (hPext : Function.Injective (P.subtype.rTensor (⋀[A]^2 Ω))) :
    (c.restrict P hP h).IsIntegrable hD :=
  (isHorizontal_subtype_restrict hP h).isIntegrable_of_rTensor_injective hPext hc

/-- A horizontal submodule of an integrable connection is integrable when `⋀²Ω` is flat. -/
theorem IsIntegrable.restrict [Module.Flat A (⋀[A]^2 Ω)] (hc : c.IsIntegrable hD)
    (P : Submodule A M) (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) :
    (c.restrict P hP h).IsIntegrable hD :=
  (isHorizontal_subtype_restrict hP h).isIntegrable_of_injective Subtype.val_injective hc

omit [Module R N] [IsScalarTower R A N] in
/-- The kernel connection of a horizontal map out of an integrable connection is integrable when
`(ker f) ⊗ ⋀²Ω → M ⊗ ⋀²Ω` is injective. -/
theorem IsIntegrable.kerConnection_of_rTensor_injective (hc : c.IsIntegrable hD) {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω))
    (hkext : Function.Injective ((LinearMap.ker f).subtype.rTensor (⋀[A]^2 Ω))) :
    (hf.kerConnection hr hk).IsIntegrable hD :=
  (hf.isHorizontal_subtype_kerConnection hr hk).isIntegrable_of_rTensor_injective hkext hc

omit [Module R N] [IsScalarTower R A N] in
/-- The kernel connection of a horizontal map out of an integrable connection is integrable when
`⋀²Ω` is flat. -/
theorem IsIntegrable.kerConnection [Module.Flat A (⋀[A]^2 Ω)] (hc : c.IsIntegrable hD)
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω)) :
    (hf.kerConnection hr hk).IsIntegrable hD :=
  (hf.isHorizontal_subtype_kerConnection hr hk).isIntegrable_of_injective Subtype.val_injective hc

end TauCeti.ModuleConnection
