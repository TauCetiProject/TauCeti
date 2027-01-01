/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Colimit.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Flatness from flat submodules containing finite subsets

A module over a commutative semiring is flat as soon as each of its finite subsets lies in a flat
submodule. In particular a directed union of flat submodules is flat.

## Main results

* `Module.Flat.of_forall_finset_subset`: a module is flat when each of its finite subsets lies in
  a flat submodule.

## References

* The Stacks project, Tag 05UT (directed colimits of flat modules).
-/

public section

namespace Module.Flat

/-- A module over a commutative semiring is flat when each of its finite subsets lies in a flat
submodule. -/
theorem of_forall_finset_subset {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (h : ∀ s : Finset M, ∃ N : Submodule R M, Module.Flat R N ∧ (s : Set M) ⊆ N) :
    Module.Flat R M := by
  refine iff_lTensor_injectiveₛ.mpr fun Q _ _ N t t' htt' ↦ ?_
  obtain ⟨M', hM', ht⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {t, t'}
    (Set.toFinite _)
  obtain ⟨y, rfl⟩ := ht (Set.mem_insert _ _)
  obtain ⟨y', rfl⟩ := ht (Set.mem_insert_of_mem _ rfl)
  simp only [LinearMap.lTensor_rTensor_comm] at htt'
  -- The images in `M ⊗ Q` agree already in `M'' ⊗ Q` for a finitely generated submodule `M''`.
  obtain ⟨M'', hM'', hle, hyy'⟩ :=
    (Module.Finite.iff_fg.mp hM').exists_rTensor_fg_inclusion_eq htt'
  obtain ⟨s, rfl⟩ := hM''
  obtain ⟨P, hP, hsP⟩ := h s
  let φ := Submodule.inclusion (Submodule.span_le.mpr hsP) ∘ₗ Submodule.inclusion hle
  have hφ : P.subtype ∘ₗ φ = M'.subtype := LinearMap.ext fun _ ↦ rfl
  have hyP : φ.rTensor N y = φ.rTensor N y' :=
    lTensor_preserves_injective_linearMap (M := P) N.subtype N.subtype_injective <| by
      rw [LinearMap.lTensor_rTensor_comm, LinearMap.lTensor_rTensor_comm,
        LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, hyy']
  rw [← hφ, LinearMap.rTensor_comp_apply N P.subtype φ, LinearMap.rTensor_comp_apply N P.subtype φ,
    hyP]

end Module.Flat
