/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Flatness from flat submodules containing finite subsets

A module is flat as soon as each of its finite subsets lies in a flat submodule. In particular a
directed union of flat submodules is flat.

Over a commutative semiring we show this under the stronger assumption that each finitely generated
submodule lies in a flat retract of the module.

## Main results

* `Module.Flat.of_forall_finset_subset`: a module is flat when each of its finite subsets lies in
  a flat submodule.
* `Module.Flat.of_forall_fg_le_range`: a module over a commutative semiring is flat when each of its
  finitely generated submodules lies in a flat retract.

## References

* The Stacks project, Tag 058C (equational criterion for flatness).
-/

public section

universe u v

namespace Module.Flat

/-- A module is flat when each of its finite subsets lies in a flat submodule. -/
theorem of_forall_finset_subset {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h : ∀ s : Finset M, ∃ N : Submodule R M, Module.Flat R N ∧ (s : Set M) ⊆ N) :
    Module.Flat R M := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  obtain ⟨N, hN, hs⟩ := h (Finset.univ.image x)
  let x' (i : Fin l) : N := ⟨x i, hs (by simp)⟩
  have hx' : ∑ i, f i • x' i = 0 := Subtype.ext (by simpa [x'] using hfx)
  obtain ⟨k, a, y, h₁, h₂⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx'
  exact ⟨k, a, fun j ↦ y j, fun i ↦ by simpa [x'] using congrArg Subtype.val (h₁ i), h₂⟩

/-- A module over a commutative semiring is flat when each of its finitely generated submodules lies
in a flat retract `P`, embedded by `i` with retraction `r`. -/
theorem of_forall_fg_le_range {R : Type u} {M : Type v} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (h : ∀ N : Submodule R M, N.FG → ∃ (P : Type v) (_ : AddCommMonoid P)
      (_ : Module R P) (i : P →ₗ[R] M) (r : M →ₗ[R] P),
        Module.Flat R P ∧ Function.LeftInverse r i ∧ N ≤ LinearMap.range i) :
    Module.Flat R M := by
  refine iff_rTensor_injectiveₛ.mpr fun Q _ _ N t t' htt' ↦ ?_
  obtain ⟨M', hM', ht⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {t, t'}
    (Set.toFinite _)
  obtain ⟨P, _, _, i, r, _, hr, hi⟩ := h M' (Module.Finite.iff_fg.mp hM')
  have hr' : r ∘ₗ i = .id := LinearMap.ext hr
  -- Both elements lie in `N ⊗ P`, and `Q ⊗ P` is a retract of `Q ⊗ M`.
  have hP : LinearMap.range (M'.subtype.lTensor N) ≤ LinearMap.range (i.lTensor N) :=
    TensorProduct.range_map_mono le_rfl (M'.range_subtype.trans_le hi)
  obtain ⟨y, rfl⟩ := hP (ht (Set.mem_insert _ _))
  obtain ⟨y', rfl⟩ := hP (ht (Set.mem_insert_of_mem _ rfl))
  have hyy' := congrArg (r.lTensor Q) htt'
  simp only [← LinearMap.lTensor_rTensor_comm, ← LinearMap.lTensor_comp_apply, hr',
    LinearMap.lTensor_id_apply] at hyy'
  exact congrArg _ (iff_rTensor_injectiveₛ.mp inferInstance N hyy')

end Module.Flat
