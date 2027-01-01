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
import TauCeti.RepresentationTheory.Isotypic

/-!
# Operators that are scalar on invariant vectors

Purely algebraic statements about a representation `ρ` of `G`, possibly infinite-dimensional,
and its invariants under a subgroup `K` or, more generally, under a group `H` mapping to `G`.

* If a subgroup `Z` acts on the `K`-invariants by scalars, then so does the subgroup `K ⊔ Z`. The
  scalars can be chosen uniformly in a family of representations if those for `Z` are.
* If `ρ` is irreducible and has nonzero invariants under `H`, then an intertwining map from `ρ` to
  `σ` is determined by its value at one nonzero invariant vector, which is again invariant. So these
  maps form a finite-dimensional space if the invariants of `σ` under `H` are finite-dimensional.
* Schur's lemma: if `ρ` is irreducible over an algebraically closed field and its invariants under
  `H` are nonzero and finite-dimensional, then its intertwining endomorphisms are scalars.

## Main results

* `Representation.exists_forall_apply_eq_smul_of_mem_sup`: scalar action of `K ⊔ Z` on the
  `K`-invariants.
* `Representation.IsIrreducible.finiteDimensional_intertwiningMap_of_finiteDimensional_invariants`:
  finite-dimensional `Hom_G(ρ, σ)` for irreducible `ρ` with nonzero invariants and `σ` with
  finite-dimensional invariants.
* `IsIrreducible.algebraMap_intertwiningMap_bijective_of_finiteDimensional_invariants`, in the
  namespace `Representation`: Schur's lemma for irreducible representations with nonzero
  finite-dimensional invariants.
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

/-- Let `ρ` be an irreducible representation of a monoid `G` with a nonzero invariant vector under
the image of some homomorphism `φ : H →* G` from a group. If the invariants of a representation `σ`
under the image of `φ` are finite-dimensional, then so is the space of intertwining maps from `ρ`
to `σ`. -/
theorem IsIrreducible.finiteDimensional_intertwiningMap_of_finiteDimensional_invariants
    {k G H V W : Type*} [Field k] [Monoid G] [Group H] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    [ρ.IsIrreducible] (φ : H →* G) [Nontrivial (invariants (ρ.comp φ))]
    [FiniteDimensional k (invariants (σ.comp φ))] :
    FiniteDimensional k (IntertwiningMap ρ σ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : invariants (ρ.comp φ))
  -- An intertwining map is determined by its value at `v`, which is again invariant.
  let ev : IntertwiningMap ρ σ →ₗ[k] invariants (σ.comp φ) :=
    ((IntertwiningMap.toLinearMapl ρ σ).flip (v : V)).codRestrict _
      fun f ↦ by simpa using ((f.res φ).invariantsMap v).property
  exact .of_injective ev fun f f' h ↦ evalIntertwiningMap_injective (Subtype.coe_ne_coe.2 hv) <|
    Subtype.ext (by simpa [ev] using congrArg Subtype.val h)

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
  have := IsIrreducible.finiteDimensional_intertwiningMap_of_finiteDimensional_invariants
    (ρ := ρ) (σ := ρ) φ
  exact algebraMap_intertwiningMap_bijective_of_finiteDimensional_intertwiningMap

end Representation
