/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Irreducible

/-!
# Operators that are scalar on invariant vectors

Purely algebraic statements about a representation `ρ` of `G`, possibly infinite-dimensional,
and its invariants under a subgroup `K` or, more generally, under a group `H` mapping to `G`.

* If a subgroup `Z` acts on the `K`-invariants by scalars, then so does the subgroup `K ⊔ Z`. The
  scalars can be chosen uniformly in a family of representations if those for `Z` are.
* Schur's lemma: if `ρ` is irreducible over an algebraically closed field and its invariants under
  `H` are nonzero and finite-dimensional, then its intertwining endomorphisms are scalars. Such an
  endomorphism is determined by its value at one nonzero invariant vector, which is again
  invariant, so the endomorphisms form a finite-dimensional algebra. Consequently every linear
  endomorphism of the invariants extends to an endomorphism of the whole space that commutes with
  the intertwining endomorphisms, as is needed to apply Jacobson density.

## Main results

* `Representation.exists_forall_apply_eq_smul_of_mem_sup`: scalar action of `K ⊔ Z` on the
  `K`-invariants.
* `IsIrreducible.algebraMap_intertwiningMap_bijective_of_finiteDimensional_invariants`, in the
  namespace `Representation`: Schur's lemma for irreducible representations with nonzero
  finite-dimensional invariants.
* `Representation.IsIrreducible.exists_end_asModule_apply_eq`: endomorphisms of the invariants
  extend to endomorphisms that commute with the intertwining endomorphisms.
-/

public section

namespace Representation

/-- If a subgroup `Z` acts on the `K`-invariants of all the `ρ i` by common scalars, then so does
`K ⊔ Z`. -/
theorem exists_forall_apply_eq_smul_of_mem_sup {k G ι : Type*} [CommRing k] [Group G]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {ρ : ∀ i, Representation k G (V i)} {K Z : Subgroup G}
    (hZ : ∀ z ∈ Z, ∃ a : k, ∀ i, ∀ v ∈ invariants ((ρ i).comp K.subtype), ρ i z v = a • v)
    {x : G} (hx : x ∈ K ⊔ Z) :
    ∃ a : k, ∀ i, ∀ v ∈ invariants ((ρ i).comp K.subtype), ρ i x v = a • v := by
  rw [sup_eq_iSup] at hx
  refine Subgroup.iSup_induction _ (C := fun x ↦ ∃ a : k, ∀ i,
    ∀ v ∈ invariants ((ρ i).comp K.subtype), ρ i x v = a • v) hx (fun b x hx ↦ ?_) ⟨1, by simp⟩ ?_
  · cases b with
    | true => exact ⟨1, fun i v hv ↦ by simpa using hv ⟨x, hx⟩⟩
    | false => exact hZ x hx
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b * a, fun i v hv ↦ by
      rw [map_mul, mul_apply_eq_comp, hb i v hv, map_smul, ha i v hv, smul_smul]⟩

/-- **Schur's lemma for irreducible representations with finite-dimensional invariants.** Over an
algebraically closed field, let `ρ` be an irreducible representation of a monoid `G` whose
invariants under the image of some homomorphism `φ : H →* G` from a group are nonzero and
finite-dimensional. Then every intertwining endomorphism of `ρ` is multiplication by a unique
scalar. The representation itself may be infinite-dimensional. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_finiteDimensional_invariants
    {k G H V : Type*} [Field k] [IsAlgClosed k] [Monoid G] [Group H] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} [ρ.IsIrreducible] (φ : H →* G) [Nontrivial (invariants (ρ.comp φ))]
    [FiniteDimensional k (invariants (ρ.comp φ))] :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : invariants (ρ.comp φ))
  -- An endomorphism is determined by its value at `v`, which is again invariant.
  let ev : IntertwiningMap ρ ρ →ₗ[k] invariants (ρ.comp φ) :=
    ((IntertwiningMap.toLinearMapl ρ ρ).flip (v : V)).codRestrict _
      fun f ↦ by simpa using ((f.res φ).invariantsMap v).property
  have : FiniteDimensional k (IntertwiningMap ρ ρ) := by
    refine .of_injective ev fun f f' h ↦ IntertwiningMap.toLinearMap_injective _ _ ?_
    refine LinearMap.ext_on_range
      (IsIrreducible.span_range_apply_eq_top (ρ := ρ) (Subtype.coe_ne_coe.2 hv)) fun g ↦ ?_
    have hv' : f v = f' v := congrArg Subtype.val h
    simp [f.isIntertwining, f'.isIntertwining, hv']
  exact algebraMap_intertwiningMap_bijective_of_finiteDimensional_intertwiningMap

open scoped MonoidAlgebra in
/-- Over an algebraically closed field, let `ρ` be an irreducible representation of `G` on `V` with
finite-dimensional invariants `V^H` under a group `H` mapping to `G`. Then every linear endomorphism
of `V^H` extends to an endomorphism of `V` that commutes with `End_{k[G]}(V)`. -/
theorem IsIrreducible.exists_end_asModule_apply_eq {k G H V : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] [Group H] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    [ρ.IsIrreducible] (φ : H →* G) [FiniteDimensional k (invariants (ρ.comp φ))]
    (f : Module.End k (invariants (ρ.comp φ))) :
    ∃ F : Module.End (Module.End k[G] ρ.asModule) ρ.asModule,
      ∀ v : invariants (ρ.comp φ), F (ρ.asModuleEquiv.symm v) = ρ.asModuleEquiv.symm (f v) := by
  rcases subsingleton_or_nontrivial (invariants (ρ.comp φ)) with _ | _
  · exact ⟨0, fun v ↦ by rw [Subsingleton.elim v 0, map_zero, ZeroMemClass.coe_zero, map_zero,
      map_zero]⟩
  -- By Schur's lemma, `End_{k[G]}(V)` consists of scalars.
  have hS : Function.Surjective (algebraMap k (Module.End k[G] ρ.asModule)) := by
    rw [← (IntertwiningMap.equivAlgEnd (ρ := ρ)).toAlgHom.comp_algebraMap, RingHom.coe_comp]
    exact (IntertwiningMap.equivAlgEnd (ρ := ρ)).surjective.comp
      (algebraMap_intertwiningMap_bijective_of_finiteDimensional_invariants φ).surjective
  obtain ⟨F, hF⟩ := (Submodule.subtype _ ∘ₗ f).exists_extend
  refine ⟨(ρ.asModuleEquiv.symm.conj F).extendScalarsOfSurjective hS, fun v ↦ ?_⟩
  rw [LinearMap.extendScalarsOfSurjective_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  exact congrArg ρ.asModuleEquiv.symm (LinearMap.congr_fun hF v)

end Representation
