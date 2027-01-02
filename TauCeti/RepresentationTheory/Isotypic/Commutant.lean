/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.AsGroupHom
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RingTheory.Semisimple.IsotypicTensor

/-!
# The commutant of a semisimple representation

Let `ρ` be a semisimple representation on `V`, and let `σ i` be pairwise inequivalent irreducible
representations such that every irreducible subrepresentation of `ρ` is equivalent to some `σ i`.
Assume that the endomorphisms of each `σ i` are scalars, as is the case if `σ i` is absolutely
irreducible (`Representation.IsAbsolutelyIrreducible.algebraMap_intertwiningMap_surjective`); the
`σ i` may be infinite-dimensional. An endomorphism of `ρ` acts on each multiplicity space
`Hom_G(σ i, ρ)` by composition. By the isotypic decomposition `V ≅ ⨁ i, Hom_G(σ i, ρ) ⊗ W i`, these
actions are arbitrary and determine the endomorphism, so the commutant of `ρ` is the product of the
endomorphism algebras of the multiplicity spaces (`Representation.commutantEquiv`). This is the
theorem `TauCeti.endAlgEquivPiEnd` on semisimple modules, for the `k[G]`-module of `ρ`. On
invertible elements, the centralizer of the image of `ρ` in `GL(V)` is the product of the general
linear groups `GL(Hom_G(σ i, ρ))` (`Representation.centralizerEquiv`). Neither the family `σ` nor
`V` is required to be finite.

## Main definitions

* `Representation.commutantEquiv`: the commutant is the product of the endomorphism algebras of
  the multiplicity spaces.
* `Representation.centralizerEquiv`: the centralizer of the image is the product of the general
  linear groups of the multiplicity spaces.

## References

* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Interscience (1962), §§26 and 27.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section Monoid

variable {k G V ι : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : Representation k G V} {σ : ∀ i, Representation k G (W i)} [ρ.IsSemisimpleRepresentation]

omit [ρ.IsSemisimpleRepresentation] in
/-- A family containing every irreducible subrepresentation of `ρ` up to equivalence contains every
simple `k[G]`-submodule of `ρ.asModule` up to isomorphism. -/
private theorem exists_nonempty_linearEquiv_of_isSimpleModule
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {m : Submodule k[G] ρ.asModule} [hm : IsSimpleModule k[G] m] :
    ∃ i, Nonempty ((σ i).asModule ≃ₗ[k[G]] m) := by
  obtain ⟨U, rfl⟩ := Subrepresentation.subrepresentationSubmoduleOrderIso.surjective m
  obtain ⟨i, ⟨e⟩⟩ := hρ U (isIrreducible_toRepresentation_of_isAtom
    (Subrepresentation.isSimpleModule_asSubmodule_iff.1 hm))
  exact ⟨i, ⟨(TauCeti.Representation.asModuleLinearEquivOfEquiv e).symm.trans
    U.asModuleEquivAsSubmodule⟩⟩

omit [ρ.IsSemisimpleRepresentation] in
/-- On elements, the algebra equivalence `IntertwiningMap.equivAlgEnd` is the linear equivalence
`IntertwiningMap.equivLinearMapAsModule`. This unfolds the definition of the former. -/
private theorem equivAlgEnd_apply (T : IntertwiningMap ρ ρ) :
    IntertwiningMap.equivAlgEnd ρ T = IntertwiningMap.equivLinearMapAsModule ρ ρ T :=
  rfl

variable (ρ) in
/-- **The commutant of a semisimple representation.** Let `σ i` be pairwise inequivalent
irreducible representations whose endomorphisms are scalars, for instance absolutely irreducible
ones, such that every irreducible subrepresentation of the semisimple representation `ρ` is
equivalent to some `σ i`. Then the algebra of endomorphisms of `ρ` is the product of the
endomorphism algebras of the multiplicity spaces `Hom_G(σ i, ρ)`, on which it acts by
composition. -/
noncomputable def commutantEquiv (hσ : ∀ i, (σ i).IsIrreducible)
    (hEnd : ∀ i, Function.Surjective (algebraMap k (IntertwiningMap (σ i) (σ i))))
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    IntertwiningMap ρ ρ ≃ₐ[k] ∀ i, Module.End k (IntertwiningMap (σ i) ρ) :=
  (IntertwiningMap.equivAlgEnd ρ).trans <|
    (TauCeti.endAlgEquivPiEnd k (fun i ↦ (σ i).asModule)
      (fun i ↦ by
        simpa only [Function.comp_def, AlgEquiv.commutes] using
          (IntertwiningMap.equivAlgEnd (σ i)).surjective.comp (hEnd i))
      (fun i j h ↦ hσσ i j (TauCeti.Representation.nonempty_equiv_iff.2 h))
      (fun _ _ ↦ exists_nonempty_linearEquiv_of_isSimpleModule hρ)).trans <|
    .piCongrRight fun i ↦ (IntertwiningMap.equivLinearMapAsModule (σ i) ρ).symm.conjAlgEquiv k

@[simp]
theorem commutantEquiv_apply_apply (hσ : ∀ i, (σ i).IsIrreducible)
    (hEnd : ∀ i, Function.Surjective (algebraMap k (IntertwiningMap (σ i) (σ i))))
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (T : IntertwiningMap ρ ρ) (i : ι) (f : IntertwiningMap (σ i) ρ) :
    ρ.commutantEquiv hσ hEnd hσσ hρ T i f = T.comp f := by
  simp only [commutantEquiv, AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply,
    LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.symm_symm]
  rw [LinearEquiv.symm_apply_eq, IntertwiningMap.equivLinearMapAsModule_comp, equivAlgEnd_apply,
    TauCeti.endAlgEquivPiEnd_apply]

/-- The endomorphism of `ρ` with given actions `a i` on the multiplicity spaces sends `f w`, for an
equivariant map `f : σ i → ρ`, to `a i f w`. This determines it, by
`Representation.linearMap_ext_of_forall_apply`. -/
@[simp]
theorem commutantEquiv_symm_apply_apply (hσ : ∀ i, (σ i).IsIrreducible)
    (hEnd : ∀ i, Function.Surjective (algebraMap k (IntertwiningMap (σ i) (σ i))))
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (a : ∀ i, Module.End k (IntertwiningMap (σ i) ρ)) (i : ι) (f : IntertwiningMap (σ i) ρ)
    (w : W i) : (ρ.commutantEquiv hσ hEnd hσσ hρ).symm a (f w) = a i f w := by
  rw [← IntertwiningMap.comp_apply, ← commutantEquiv_apply_apply hσ hEnd hσσ hρ,
    AlgEquiv.apply_symm_apply]

end Monoid

section Group

variable {k G V ι : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  (ρ : Representation k G V) {σ : ∀ i, Representation k G (W i)} [ρ.IsSemisimpleRepresentation]

/-- **The centralizer of a semisimple representation is a product of general linear groups.** Let
`σ i` be pairwise inequivalent irreducible representations whose endomorphisms are scalars, for
instance absolutely irreducible ones, such that every irreducible subrepresentation of the
semisimple representation `ρ` is equivalent to some `σ i`. Then the centralizer of the image of `ρ`
in `GL(V)` is the product of the general linear groups of the multiplicity spaces `Hom_G(σ i, ρ)`,
on which it acts by composition. -/
noncomputable def centralizerEquiv (hσ : ∀ i, (σ i).IsIrreducible)
    (hEnd : ∀ i, Function.Surjective (algebraMap k (IntertwiningMap (σ i) (σ i))))
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    Subgroup.centralizer (Set.range ρ.asGroupHom) ≃*
      ∀ i, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ i) ρ) :=
  (ρ.centralizerEquivUnits.trans
    (Units.mapEquiv (ρ.commutantEquiv hσ hEnd hσσ hρ :
      _ ≃* ∀ i, Module.End k (IntertwiningMap (σ i) ρ)))).trans MulEquiv.piUnits

@[simp]
theorem centralizerEquiv_apply_apply (hσ : ∀ i, (σ i).IsIrreducible)
    (hEnd : ∀ i, Function.Surjective (algebraMap k (IntertwiningMap (σ i) (σ i))))
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (u : Subgroup.centralizer (Set.range ρ.asGroupHom)) (i : ι) (f : IntertwiningMap (σ i) ρ) :
    (ρ.centralizerEquiv hσ hEnd hσσ hρ u i).val f = (ρ.centralizerEquivUnits u).val.comp f := by
  rw [centralizerEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.val_piUnits_apply,
    Units.coe_mapEquiv, MulEquiv.coe_toMulEquiv, commutantEquiv_apply_apply]

/-- The invertible operator commuting with `ρ` with given actions `a i` on the multiplicity spaces
sends `f w`, for an equivariant map `f : σ i → ρ`, to `a i f w`. -/
@[simp]
theorem centralizerEquiv_symm_apply_apply (hσ : ∀ i, (σ i).IsIrreducible)
    (hEnd : ∀ i, Function.Surjective (algebraMap k (IntertwiningMap (σ i) (σ i))))
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (a : ∀ i, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ i) ρ)) (i : ι)
    (f : IntertwiningMap (σ i) ρ) (w : W i) :
    ((ρ.centralizerEquiv hσ hEnd hσσ hρ).symm a : (V →ₗ[k] V)ˣ).val (f w) = (a i).val f w := by
  rw [← centralizerEquivUnits_apply_apply, ← IntertwiningMap.comp_apply,
    ← centralizerEquiv_apply_apply ρ hσ hEnd hσσ hρ, MulEquiv.apply_symm_apply]

end Group

end Representation
