/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible

/-!
# Density for irreducible representations of arbitrary dimension

Let `ρ` be an irreducible representation of a monoid `G` over a field `k` whose intertwining
endomorphisms are scalars, for instance an irreducible admissible representation, over an
algebraically closed field, of a topological group with a compact open subgroup. The
representation space `V` may be infinite-dimensional, and then `k[G]` need not map onto `End V`. By
the Jacobson density theorem it still maps onto a dense subring: every linear endomorphism of `V`
agrees with the action of an element of `k[G]` on any given finite set of vectors
(`Representation.IsIrreducible.exists_forall_mem_asAlgebraHom_apply_eq`). When `V` is
finite-dimensional, it follows that `k[G]` maps onto `End V`:
`Representation.asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective`.

The step before Jacobson density needs neither irreducibility nor a field: if the intertwining
endomorphisms are scalars, then every linear endomorphism of `V` is linear over `End_{k[G]}(V)`
(`Representation.exists_end_asModule_apply_eq`).
-/

public section

open scoped MonoidAlgebra

namespace Representation

/-- If the intertwining endomorphisms of `ρ` are scalars, then every linear endomorphism of the
space `V` of the representation is an endomorphism of `V` as a module over `End_{k[G]}(V)`. -/
theorem exists_end_asModule_apply_eq {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] {ρ : Representation k G V}
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) (f : V →ₗ[k] V) :
    ∃ F : Module.End (Module.End k[G] ρ.asModule) ρ.asModule,
      ∀ v, F (ρ.asModuleEquiv.symm v) = ρ.asModuleEquiv.symm (f v) := by
  have h : Function.Surjective (algebraMap k (Module.End k[G] ρ.asModule)) := by
    rw [← (IntertwiningMap.equivAlgEnd (ρ := ρ)).toAlgHom.comp_algebraMap, RingHom.coe_comp]
    exact (IntertwiningMap.equivAlgEnd (ρ := ρ)).surjective.comp hEnd
  exact ⟨(ρ.asModuleEquiv.symm.conj f).extendScalarsOfSurjective h, fun v ↦ by
    simp only [LinearMap.extendScalarsOfSurjective_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]⟩

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Density for an irreducible representation with scalar endomorphisms.** Every linear
endomorphism of the space of the representation, which may be infinite-dimensional, agrees on any
given finite set of vectors with an element of the monoid algebra. -/
theorem IsIrreducible.exists_forall_mem_asAlgebraHom_apply_eq (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) (f : V →ₗ[k] V)
    (s : Finset V) : ∃ a : k[G], ∀ v ∈ s, ρ.asAlgebraHom a v = f v := by
  classical
  have : ρ.IsIrreducible := hρ
  -- As the endomorphisms are scalars, `f` is linear over them.
  obtain ⟨F, hF⟩ := exists_end_asModule_apply_eq hEnd f
  obtain ⟨a, ha⟩ := jacobson_density F (s.image ρ.asModuleEquiv.symm)
  refine ⟨a, fun v hv ↦ ?_⟩
  have := congrArg ρ.asModuleEquiv ((hF v).symm.trans (ha _ (Finset.mem_image_of_mem _ hv)))
  simpa only [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] using this.symm

end Representation
