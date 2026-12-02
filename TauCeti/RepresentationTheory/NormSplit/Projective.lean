/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.NormSplit.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit
import TauCeti.RepresentationTheory.Rep.Projective

/-!
# Higman's criterion for projectivity

Let `A` be a representation of a finite group `G` over a commutative ring `k`, and let `G` act on
`End_k(A)` by conjugation (`Representation.linHom A.ρ A.ρ`). **Higman's criterion** (at the trivial
subgroup) says that, when `A` is projective over `k`, `A` is a projective representation exactly
when the identity of `A` is a norm for this action: `id_A = ∑ g, A.ρ g ∘ α ∘ A.ρ g⁻¹` for some
`k`-linear `α`.

`TauCeti/RepresentationTheory/NormSplit/Basic.lean` proves that a norm identity gives
projectivity (`Rep.projective_of_id_mem_range_norm_linHom`). This file proves the converse, with
no hypothesis on `k`, from the identity of the projective `k[G]`-module `A.ρ.asModule` being a sum
of conjugates (`TauCeti.exists_sumOfConjugates_eq_id_of_moduleProjective`).

## Main results

* `Rep.id_mem_range_norm_linHom_of_projective`: the identity of a projective representation is a
  norm.
* `Rep.projective_iff_id_mem_range_norm_linHom`,
  `Rep.moduleProjective_iff_id_mem_range_norm_linHom`: Higman's criterion, for a representation
  projective over `k`, in `Rep k G` and as a `k[G]`-module.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Proposition 11.3.4, pp. 198–199
  (the case `H = 1`).
-/

public section

universe u v

namespace Rep

open CategoryTheory

section

variable {k : Type u} {G : Type v} [CommRing k] [Group G] [Fintype G]

/-- **The identity of a projective representation is a norm**: `id_A = ∑ g, A.ρ g ∘ α ∘ A.ρ g⁻¹`
for some `k`-linear `α`. -/
theorem id_mem_range_norm_linHom_of_projective (A : Rep.{max u v} k G) [Projective A] :
    LinearMap.id ∈ LinearMap.range (Representation.linHom A.ρ A.ρ).norm := by
  have := (projective_iff_moduleProjective A).1 ‹_›
  obtain ⟨φ, hφ⟩ :=
    TauCeti.exists_sumOfConjugates_eq_id_of_moduleProjective (k := k) (G := G) (V := A.ρ.asModule)
  refine ⟨A.ρ.asModuleEquiv.toLinearMap ∘ₗ φ ∘ₗ A.ρ.asModuleEquiv.symm.toLinearMap,
    LinearMap.ext fun x ↦ ?_⟩
  -- The norm is the sum of conjugates of `φ`, reindexed by `g ↦ g⁻¹`.
  conv_rhs => rw [LinearMap.id_apply, ← A.ρ.asModuleEquiv.apply_symm_apply x,
    ← LinearMap.id_apply (R := k) (A.ρ.asModuleEquiv.symm x), ← hφ,
    LinearMap.sumOfConjugates_apply, map_sum]
  rw [Representation.norm_linHom_apply]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp only [LinearMap.conjugate_apply, Representation.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_single_one, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Representation.asModuleEquiv_symm_map_rho, MonoidAlgebra.of_apply, Equiv.inv_apply, inv_inv]

end

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- **Higman's criterion.** A representation projective over `k` is projective exactly when its
identity is a norm for the conjugation action on its `k`-linear endomorphisms. -/
theorem projective_iff_id_mem_range_norm_linHom (A : Rep.{u} k G) [Module.Projective k A.V] :
    Projective A ↔ LinearMap.id ∈ LinearMap.range (Representation.linHom A.ρ A.ρ).norm :=
  ⟨fun _ ↦ id_mem_range_norm_linHom_of_projective A, projective_of_id_mem_range_norm_linHom A⟩

/-- **Higman's criterion** for `k[G]`-modules: a representation projective over `k` is a projective
`k[G]`-module exactly when its identity is a norm for the conjugation action on its `k`-linear
endomorphisms. -/
theorem moduleProjective_iff_id_mem_range_norm_linHom (A : Rep.{u} k G)
    [Module.Projective k A.V] :
    Module.Projective (MonoidAlgebra k G) A.ρ.asModule ↔
      LinearMap.id ∈ LinearMap.range (Representation.linHom A.ρ A.ρ).norm :=
  (projective_iff_moduleProjective A).symm.trans (projective_iff_id_mem_range_norm_linHom A)

end Rep
