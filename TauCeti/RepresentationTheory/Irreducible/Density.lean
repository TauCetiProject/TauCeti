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
-/

public section

open scoped MonoidAlgebra

namespace Representation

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
  have h : Function.Surjective (algebraMap k (Module.End k[G] ρ.asModule)) := fun g ↦ by
    obtain ⟨c, hc⟩ := hEnd ((IntertwiningMap.equivAlgEnd (ρ := ρ)).symm g)
    exact ⟨c, by rw [← AlgEquiv.commutes (IntertwiningMap.equivAlgEnd (ρ := ρ)) c, hc,
      AlgEquiv.apply_symm_apply]⟩
  -- As the endomorphisms are scalars, `f` is linear over them.
  let T := (ρ.asModuleEquiv.symm.conj f).extendScalarsOfSurjective h
  obtain ⟨a, ha⟩ := jacobson_density T (s.image ρ.asModuleEquiv.symm)
  refine ⟨a, fun v hv ↦ ?_⟩
  have := congrArg ρ.asModuleEquiv (ha _ (Finset.mem_image_of_mem _ hv))
  simpa [T, LinearEquiv.conj_apply, asModuleEquiv_map_smul] using this.symm

end Representation
