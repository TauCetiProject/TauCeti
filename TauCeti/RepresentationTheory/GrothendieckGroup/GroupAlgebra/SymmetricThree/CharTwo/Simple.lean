/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
public import TauCeti.RepresentationTheory.Symmetric.Modular.Three.CharTwo

/-!
# The simple-class basis for S₃ in characteristic two

The exact Grothendieck group of the group algebra of S₃ over any field of characteristic two
has the trivial and standard classes as an integral basis, indexed by `false` and `true`.
These independent coordinates are the composition multiplicities used to compute images of
induction. The basis specializes `TauCeti.simpleClassBasis` to the exhaustive classification
of irreducible S₃ representations, in the form of the family
`TauCeti.symmetricThreeCharTwoSimpleModule` of the two simple modules.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §14.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u

private theorem trivial_standard_not_equiv (k : Type u) [CommSemiring k] [Nontrivial k] :
    IsEmpty ((Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule
      ≃ₗ[k[Equiv.Perm (Fin 3)]] (standardRepresentation k (Fin 3)).asModule) := by
  rw [← Representation.isEmpty_equiv_iff, ← not_nonempty_iff]
  simp [nonempty_equiv_trivial_standardRepresentation_iff]

variable (k : Type u) [Field k]

local instance : Module.Finite k[Equiv.Perm (Fin 3)]
    (standardRepresentation k (Fin 3)).asModule :=
  Module.Finite.of_restrictScalars_finite k k[Equiv.Perm (Fin 3)] _

/-- The simple modules of S₃ in characteristic two: the trivial module at `false` and the standard
module at `true`. -/
noncomputable def symmetricThreeCharTwoSimpleModule (b : Bool) :
    FGModuleCat k[Equiv.Perm (Fin 3)] :=
  match b with
  | false => FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule
  | true => FGModuleCat.of k[Equiv.Perm (Fin 3)] (standardRepresentation k (Fin 3)).asModule

/-- The module at `false` is the trivial one. -/
@[simp]
theorem symmetricThreeCharTwoSimpleModule_false :
    symmetricThreeCharTwoSimpleModule k false = FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule :=
  (rfl)

/-- The module at `true` is the standard one. -/
@[simp]
theorem symmetricThreeCharTwoSimpleModule_true :
    symmetricThreeCharTwoSimpleModule k true =
      FGModuleCat.of k[Equiv.Perm (Fin 3)] (standardRepresentation k (Fin 3)).asModule :=
  (rfl)

/-- The trivial and the standard module of S₃ are not isomorphic, over any field. -/
theorem pairwise_isEmpty_symmetricThreeCharTwoSimpleModule :
    Pairwise fun b c ↦ IsEmpty ((symmetricThreeCharTwoSimpleModule k b : Type u)
      ≃ₗ[k[Equiv.Perm (Fin 3)]] symmetricThreeCharTwoSimpleModule k c) := by
  intro b c hbc
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact trivial_standard_not_equiv k
  · exact ⟨fun e ↦ (trivial_standard_not_equiv k).false e.symm⟩
  · exact (hbc rfl).elim

variable [CharP k 2]

local instance instIsArtinianRingSymmetricThreeCharTwo : IsArtinianRing k[Equiv.Perm (Fin 3)] :=
  IsArtinianRing.of_finite k k[Equiv.Perm (Fin 3)]

/-- The trivial and the standard module of S₃ are simple in characteristic two. -/
instance isSimpleModule_symmetricThreeCharTwoSimpleModule (b : Bool) :
    IsSimpleModule k[Equiv.Perm (Fin 3)] (symmetricThreeCharTwoSimpleModule k b) := by
  cases b
  · exact (_root_.Representation.irreducible_iff_isSimpleModule_asModule
      (Representation.trivial k (Equiv.Perm (Fin 3)) k)).mp inferInstance
  · exact (_root_.Representation.irreducible_iff_isSimpleModule_asModule
      (standardRepresentation k (Fin 3))).mp
        (isIrreducible_standardRepresentation_fin_three
          (CharP.cast_ne_zero_of_ne_of_prime k
            (by decide : Nat.Prime 3) (by decide : 2 ≠ 3)))

/-- Every simple module of S₃ in characteristic two is the trivial or the standard one. -/
theorem isExhaustiveSimpleFamily_symmetricThreeCharTwoSimpleModule :
    IsExhaustiveSimpleFamily (symmetricThreeCharTwoSimpleModule k) := by
  apply isExhaustiveSimpleFamily_of_forall_isIrreducible
  intro V _ _ ρ hρ
  rcases hρ.nonempty_equiv_trivial_or_standard_perm_fin_three with h | h
  · obtain ⟨e⟩ := h
    have he := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨false, ⟨he⟩⟩
  · obtain ⟨e⟩ := h
    have he := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨true, ⟨he⟩⟩

/-- The trivial and standard classes form an integral basis of the exact Grothendieck group
of S₃ in characteristic two. The index `false` denotes the trivial class and `true` the
standard class; the coordinates are their Jordan–Hölder multiplicities. -/
noncomputable def symmetricThreeCharTwoSimpleClassBasis :
    Module.Basis Bool ℤ (ExactK0 (finiteModulesExactStructure k[Equiv.Perm (Fin 3)])) :=
  simpleClassBasis (symmetricThreeCharTwoSimpleModule k)
    (pairwise_isEmpty_symmetricThreeCharTwoSimpleModule k)
    (isExhaustiveSimpleFamily_symmetricThreeCharTwoSimpleModule k)

/-- Each basis vector is the class of the corresponding simple representation. -/
@[simp]
theorem symmetricThreeCharTwoSimpleClassBasis_apply (b : Bool) :
    symmetricThreeCharTwoSimpleClassBasis k b = if b then
      ExactK0.of (FGModuleCat.of k[Equiv.Perm (Fin 3)]
        (standardRepresentation k (Fin 3)).asModule)
    else ExactK0.of (FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule) := by
  unfold symmetricThreeCharTwoSimpleClassBasis
  -- Splitting the Boolean index reduces both the match in
  -- `symmetricThreeCharTwoSimpleModule` and the `if`
  -- in the stated formula, so each branch is exactly `simpleClassBasis_apply`.
  cases b <;> exact simpleClassBasis_apply ..

/-- The two coordinates are the trivial and standard composition multiplicities,
extended additively to virtual classes. -/
@[simp]
theorem symmetricThreeCharTwoSimpleClassBasis_repr_apply
    (x : ExactK0 (finiteModulesExactStructure k[Equiv.Perm (Fin 3)])) (b : Bool) :
    (symmetricThreeCharTwoSimpleClassBasis k).repr x b = if b then
      jordanHolderCoordinate k[Equiv.Perm (Fin 3)] (standardRepresentation k (Fin 3)).asModule x
    else jordanHolderCoordinate k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule x := by
  unfold symmetricThreeCharTwoSimpleClassBasis
  -- Splitting the Boolean index reduces the match in
  -- `symmetricThreeCharTwoSimpleModule` and the displayed `if`.
  cases b <;> exact simpleClassBasis_repr_apply ..

end TauCeti
