/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import TauCeti.RingTheory.Connection.Basic
import TauCeti.RingTheory.LocalRing.Module

/-!
# Bases of horizontal sections

Over a local ring `A`, a finite flat module with a connection is spanned by its
horizontal sections if and only if it has a basis of horizontal sections. In such a basis the
connection differentiates coordinates, so a section is horizontal if and only if `d` kills its
coordinates. Together with Cartier descent, this describes the connections with vanishing
`p`-curvature over a local ring.

## Main results

* `TauCeti.ModuleConnection.apply_eq_sum_of_basis`: a connection in a basis of horizontal sections.
* `TauCeti.ModuleConnection.apply_eq_zero_iff_of_basis`: its horizontal sections.
* `TauCeti.ModuleConnection.span_eq_top_iff_exists_basis`: the criterion over a local ring.

The matrix criterion `TauCeti.ModuleConnection.isHorizontal_iff_of_bases`
tests a map in horizontal bases of arbitrary cardinality.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

section Basis

variable {R A Ω M ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid Ω]
  [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M] {d : Derivation R A Ω}
  (c : ModuleConnection d M) (b : Module.Basis ι A M) (hb : ∀ i, c (b i) = 0)

include hb

/-- In a basis of horizontal sections, a connection differentiates the coordinates. -/
theorem apply_eq_sum_of_basis (m : M) : c m = (b.repr m).sum fun i a ↦ b i ⊗ₜ[A] d a := by
  conv_lhs => rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [leibniz, hb, smul_zero, zero_add]

/-- If `b` is a basis of horizontal sections, a section is horizontal if and only if `d` kills its
coordinates in `b`. -/
theorem apply_eq_zero_iff_of_basis {m : M} : c m = 0 ↔ ∀ i, d (b.repr m i) = 0 := by
  classical
  have h (i : ι) : TensorProduct.equivFinsuppOfBasisLeft b (c m) i = d (b.repr m i) := by
    rw [c.apply_eq_sum_of_basis b hb, Finsupp.sum, map_sum, sum_apply]
    simp +contextual [Finsupp.single_apply]
  rw [← (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff, Finsupp.ext_iff]
  simp [h]

/-- In horizontal bases, a linear map is horizontal exactly when the derivation
annihilates every coefficient of its matrix. -/
theorem isHorizontal_iff_of_bases {N κ : Type*} [AddCommMonoid N] [Module A N]
    (c' : ModuleConnection d N) (b' : Module.Basis κ A N) (hb' : ∀ j, c' (b' j) = 0)
    (f : M →ₗ[A] N) :
    c.IsHorizontal c' f ↔ ∀ i j, d (b'.repr (f (b i)) j) = 0 := by
  simp_rw [← c'.apply_eq_zero_iff_of_basis b' hb']
  rw [isHorizontal_iff]
  refine ⟨fun h i ↦ by rw [h, hb, map_zero], fun h m ↦ ?_⟩
  rw [c.apply_eq_sum_of_basis b hb, Finsupp.sum, map_sum]
  conv_lhs => rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, leibniz, h, smul_zero, zero_add, LinearMap.rTensor_tmul]

end Basis

/-- Over a local ring, a finite flat module with a connection is spanned by its
horizontal sections if and only if it has a basis of horizontal sections. -/
theorem span_eq_top_iff_exists_basis {R A Ω M : Type*} [CommSemiring R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Flat A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) : Submodule.span A {m | c m = 0} = ⊤ ↔
      ∃ b : Module.Basis (Fin (Module.finrank A M)) A M, ∀ i, c (b i) = 0 := by
  refine ⟨IsLocalRing.exists_basis_forall_mem_of_span_eq_top, ?_⟩
  rintro ⟨b, hb⟩
  exact top_le_iff.mp (b.span_eq ▸ Submodule.span_mono (Set.range_subset_iff.mpr hb))

end TauCeti.ModuleConnection
