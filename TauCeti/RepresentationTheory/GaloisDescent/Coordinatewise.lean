/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.LinearAlgebra.Pi.Descent
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Coordinatewise descent to a perfect subfield

For an algebraically closed extension `Ω` of a perfect field `K`, the elements fixed by
every automorphism over `K` are exactly the image of `K`
(`TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed`). Thus a linear map to `Ω`-valued
functions whose finite-dimensional image is stable under these coordinatewise automorphisms
has its source spanned by vectors with `K`-valued coordinates. A finite-dimensional source
has a basis of such vectors.

The generic coordinatewise descent argument is in `TauCeti.LinearAlgebra.Pi.Descent`.
With `Ω = ℂ`, this supplies the linear algebra step for descent of spaces of q-expansions.

## Main results

* `LinearMap.exists_basis_apply_mem_range_algebraMap`: a basis with `K`-valued coordinates.
* `LinearMap.span_setOf_apply_mem_range_algebraMap_eq_top`: vectors with `K`-valued
  coordinates span.
-/

public section

open Module

namespace LinearMap

variable {ι V : Type*}
variable {K Ω : Type*} [Field K] [PerfectField K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]

section Basis

variable [AddCommGroup V] [Module Ω V]

/-- **Descent to a subfield of an algebraically closed field.** Let `K` be a perfect field and
`Ω` an algebraically closed extension. Let `φ : V → (ι → Ω)` be a linear map from a
finite-dimensional `Ω`-vector space, with image stable under applying any automorphism of `Ω`
over `K` to every coordinate. Then `V` has a basis whose coordinates `φ (b k) i` all lie in `K`. -/
theorem exists_basis_apply_mem_range_algebraMap (φ : V →ₗ[Ω] ι → Ω)
    [FiniteDimensional Ω V]
    (hK : ∀ (τ : Ω ≃ₐ[K] Ω) (v : V), ∃ w, φ w = fun i ↦ τ (φ v i)) :
    ∃ b : Basis (Fin (finrank Ω V)) Ω V, ∀ k i, φ (b k) i ∈ Set.range (algebraMap K Ω) := by
  obtain ⟨b, hb⟩ := φ.exists_basis_forall_apply_eq (fun τ : Ω ≃ₐ[K] Ω ↦ τ)
    (fun τ ↦ τ.map_zero) (fun τ ↦ τ.map_one) hK
  exact ⟨b, fun k i ↦ (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr
    fun τ ↦ hb k τ i⟩

end Basis

variable [AddCommMonoid V] [Module Ω V]

/-- **Descent to a subfield, spanning form.** If the finite-dimensional image of a linear map
`φ` to functions over an algebraically closed extension `Ω` of a perfect field `K` is stable
under coordinatewise automorphisms over `K`, then vectors with `K`-valued coordinates span
the source over `Ω`. -/
theorem span_setOf_apply_mem_range_algebraMap_eq_top (φ : V →ₗ[Ω] ι → Ω)
    [FiniteDimensional Ω (range φ)]
    (hK : ∀ (τ : Ω ≃ₐ[K] Ω) (v : V), ∃ w, φ w = fun i ↦ τ (φ v i)) :
    Submodule.span Ω {v | ∀ i, φ v i ∈ Set.range (algebraMap K Ω)} = ⊤ :=
  eq_top_iff.mpr <| (φ.span_setOf_forall_apply_eq_eq_top (fun τ : Ω ≃ₐ[K] Ω ↦ τ)
    (fun τ ↦ τ.map_zero) (fun τ ↦ τ.map_one) hK).ge.trans <| Submodule.span_mono fun _ hv i ↦
      (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ hv τ i

end LinearMap
