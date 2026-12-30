/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining.Center
public import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity

/-!
# A representation over the centre of its endomorphism algebra

The equivariant endomorphisms `End_G(ρ)` of a representation `ρ` of a monoid `G` on `V` act on `V`
by evaluation (`Representation.IntertwiningMap.applyModule`). Their centre `Z` is a commutative
algebra, and each `ρ g` is `Z`-linear, so `ρ` is also a representation over `Z`,
`Representation.overEndCenter ρ`, with the same operators.

When `ρ` is irreducible over a field `k`, `End_G(ρ)` is a division ring by Schur's lemma, and its
centre `Z` is a field (`Representation.IsIrreducible.isField_center_intertwiningMap`). If moreover
`End_G(ρ)` is commutative, so that `Z = End_G(ρ)` is a field extension `k'` of `k`, then the
equivariant `k'`-linear endomorphisms of `ρ` are exactly the scalars of `k'`
(`Representation.algebraMap_intertwiningMap_overEndCenter_bijective`), and `ρ` is absolutely
irreducible as a representation over `k'`: its base change to every field extension of `k'` is
irreducible (`Representation.IsIrreducible.isIrreducible_baseChange_overEndCenter`). The space `V`
may be infinite-dimensional, so absolute irreducibility is stated through base change rather than
through `Representation.IsAbsolutelyIrreducible`, which presupposes finite dimension.

This is how an irreducible admissible smooth representation `π` of a `p`-adic group over a finite
field `k` is studied over the finite field `k' = End_G(π)`, in the Galois descent of irreducible
admissible mod `p` representations.

## Main definitions

* `Representation.IntertwiningMap.applyModule`: `V` is a module over `End_G(ρ)`.
* `Representation.overEndCenter ρ`: `ρ` as a representation over the centre of `End_G(ρ)`.

## Main results

* `Representation.algebraMap_intertwiningMap_overEndCenter_bijective`: if `End_G(ρ)` is
  commutative, the endomorphisms of `ρ` over its centre are the scalars.
* `Representation.IsIrreducible.isField_center_intertwiningMap`: the centre of the endomorphism
  algebra of an irreducible representation is a field.
* `Representation.IsIrreducible.overEndCenter`: an irreducible representation is irreducible over
  the centre of its endomorphism algebra.
* `Representation.IsIrreducible.isIrreducible_baseChange_overEndCenter`: an irreducible
  representation with commutative endomorphism algebra `k'` is absolutely irreducible over `k'`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7 and its proof, p. 12.
-/

public section

open scoped MonoidAlgebra

namespace Representation

namespace IntertwiningMap

variable {A G V : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  (ρ : Representation A G V)

/-- The equivariant endomorphisms of a representation act on its space by evaluation. -/
instance applyModule : Module (IntertwiningMap ρ ρ) V where
  smul f v := f v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero f := map_zero f
  smul_add f := map_add f
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

@[simp]
theorem smul_def (f : IntertwiningMap ρ ρ) (v : V) : f • v = f v :=
  rfl

/-- Scalars act on `V` through their image in `End_G(ρ)`. This is what makes a submodule over a
subalgebra of `End_G(ρ)`, such as its centre, a submodule over `A`. -/
instance : IsScalarTower A (IntertwiningMap ρ ρ) V :=
  ⟨fun _ _ _ ↦ rfl⟩

end IntertwiningMap

variable {A G V : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  (ρ : Representation A G V)

/-- A representation `ρ` as a representation over the centre `Z` of its equivariant endomorphism
algebra, which acts on `V` by evaluation: each `ρ g` commutes with `Z`, so it is `Z`-linear. -/
def overEndCenter : Representation (Subalgebra.center A (IntertwiningMap ρ ρ)) G V where
  toFun g :=
    { toFun := ρ g
      map_add' := map_add (ρ g)
      map_smul' c v := (IntertwiningMap.isIntertwining _ _ (c : IntertwiningMap ρ ρ) g v).symm }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem overEndCenter_apply (g : G) (v : V) : ρ.overEndCenter g v = ρ g v :=
  (rfl)

/-- Restricting the scalars of `ρ.overEndCenter` back to `A` recovers `ρ`. -/
@[simp]
theorem restrictScalars_overEndCenter : ρ.overEndCenter.restrictScalars A = ρ := by
  ext; simp

/-- **The endomorphisms of a representation over the centre of its endomorphism algebra.** If the
equivariant endomorphisms of `ρ` commute with each other, then the equivariant endomorphisms of
`ρ` that are linear over their centre `Z` are exactly the scalars of `Z`. -/
theorem algebraMap_intertwiningMap_overEndCenter_bijective
    (h : ∀ f g : IntertwiningMap ρ ρ, Commute f g) :
    Function.Bijective
      (algebraMap (Subalgebra.center A (IntertwiningMap ρ ρ))
        (IntertwiningMap ρ.overEndCenter ρ.overEndCenter)) := by
  refine ⟨fun c d hcd ↦ Subtype.ext (DFunLike.ext _ _ fun v ↦ ?_), fun F ↦ ?_⟩
  · simpa [Subalgebra.smul_def] using DFunLike.congr_fun hcd v
  -- An endomorphism over the centre is in particular an `A`-linear endomorphism, hence central.
  let f : IntertwiningMap ρ ρ :=
    { toFun := F
      map_add' := map_add F
      map_smul' a v := by
        simpa [Subalgebra.smul_def, IntertwiningMap.algebraMap_apply] using
          map_smul F (algebraMap A (Subalgebra.center A (IntertwiningMap ρ ρ)) a) v
      isIntertwining' g := LinearMap.ext fun v ↦ IntertwiningMap.isIntertwining _ _ F g v }
  refine ⟨⟨f, Subalgebra.mem_center_iff.2 fun g ↦ (h g f).eq⟩, DFunLike.ext _ _ fun v ↦ ?_⟩
  simp [Subalgebra.smul_def, f]

/-- If a representation has exactly two subrepresentations, then so has the same representation over
the centre of its endomorphism algebra, since a subrepresentation over the centre is in particular
one over `A`. Over a field, this is `Representation.IsIrreducible.overEndCenter`. -/
instance [IsSimpleOrder (Subrepresentation ρ)] :
    IsSimpleOrder (Subrepresentation ρ.overEndCenter) := by
  have : Nontrivial V := by
    by_contra! h
    exact bot_ne_top (α := Subrepresentation ρ)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  refine ⟨fun U ↦ ?_⟩
  let U' : Subrepresentation ρ :=
    ⟨U.toSubmodule.restrictScalars A, fun g _ hv ↦ U.apply_mem_toSubmodule g hv⟩
  refine (eq_bot_or_eq_top U').imp (fun hU ↦ ?_) fun hU ↦ ?_ <;>
    exact Subrepresentation.toSubmodule_injective (Submodule.restrictScalars_injective A _ _
      (by simpa [U'] using congrArg Subrepresentation.toSubmodule hU))

section Field

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Schur's lemma for the centre.** The centre of the algebra of equivariant endomorphisms of an
irreducible representation is a field. -/
theorem IsIrreducible.isField_center_intertwiningMap (hρ : ρ.IsIrreducible) :
    IsField (Subalgebra.center k (IntertwiningMap ρ ρ)) := by
  have : IsSimpleModule k[G] ρ.asModule := (irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  exact MulEquiv.isField (Field.toIsField (Subring.center (Module.End k[G] ρ.asModule)))
    (Subalgebra.centerCongr (IntertwiningMap.equivAlgEnd ρ)).toMulEquiv

/-- **Irreducibility over the centre of the endomorphism algebra.** An irreducible representation is
irreducible as a representation over the centre of its endomorphism algebra, which is a field by
`Representation.IsIrreducible.isField_center_intertwiningMap`. -/
theorem IsIrreducible.overEndCenter (hρ : ρ.IsIrreducible) :
    letI := hρ.isField_center_intertwiningMap.toField
    ρ.overEndCenter.IsIrreducible :=
  inferInstance

/-- **Absolute irreducibility over the endomorphism field.** Let `ρ` be an irreducible
representation over a field `k` whose equivariant endomorphisms commute with each other, so that
they form a field `k'`, equal to their centre. Then `ρ`, viewed as a representation over `k'`, is
absolutely irreducible: for every field extension `L` of `k'`, the base change `L ⊗[k'] ρ` is
irreducible. -/
theorem IsIrreducible.isIrreducible_baseChange_overEndCenter (hρ : ρ.IsIrreducible)
    (h : ∀ f g : IntertwiningMap ρ ρ, Commute f g) {L : Type*} [Field L]
    [Algebra (Subalgebra.center k (IntertwiningMap ρ ρ)) L] :
    (baseChange L ρ.overEndCenter).IsIrreducible := by
  let := hρ.isField_center_intertwiningMap.toField
  exact hρ.overEndCenter.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    (algebraMap_intertwiningMap_overEndCenter_bijective ρ h).2

end Field

end Representation
