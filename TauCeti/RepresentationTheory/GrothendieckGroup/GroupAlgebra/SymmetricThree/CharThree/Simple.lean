/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.RepresentationTheory.Symmetric.Modular.Three.Irreducible

/-!
# The simple-class basis for S₃ in characteristic three

The exact Grothendieck group of the group algebra of S₃ over a field of characteristic three
has a basis consisting of the trivial and sign classes, indexed by `false` and `true`.
Thus these classes are independent over ℤ, and every finite-dimensional representation is
determined in the Grothendieck group by its two composition multiplicities. The basis is the
specialization of `TauCeti.simpleClassBasis` to the classification of simple S₃ modules, in the form
of the family `TauCeti.symmetricThreeCharThreeSimpleModule` of the two simple modules.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §14.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u

variable (k : Type u) [Field k]

/-- The simple modules of S₃ in characteristic three: the trivial module at `false` and the sign
module at `true`. -/
noncomputable def symmetricThreeCharThreeSimpleModule (b : Bool) :
    FGModuleCat k[Equiv.Perm (Fin 3)] :=
  FGModuleCat.of k[Equiv.Perm (Fin 3)]
    (Representation.ofLinearCharacter (if b then signLinearCharacter k (Fin 3) else 1)).asModule

/-- The module at `false` is the trivial one. -/
@[simp]
theorem symmetricThreeCharThreeSimpleModule_false :
    symmetricThreeCharThreeSimpleModule k false = FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.trivial k (Equiv.Perm (Fin 3)) k).asModule := by
  have h {ρ σ : _root_.Representation k (Equiv.Perm (Fin 3)) k} (hρσ : ρ = σ)
      [Module.Finite k[Equiv.Perm (Fin 3)] ρ.asModule]
      [Module.Finite k[Equiv.Perm (Fin 3)] σ.asModule] :
      FGModuleCat.of k[Equiv.Perm (Fin 3)] ρ.asModule = FGModuleCat.of _ σ.asModule := by
    subst hρσ
    rfl
  exact h Representation.ofLinearCharacter_one

/-- The module at `true` is the sign module. -/
@[simp]
theorem symmetricThreeCharThreeSimpleModule_true :
    symmetricThreeCharThreeSimpleModule k true = FGModuleCat.of k[Equiv.Perm (Fin 3)]
      (Representation.ofLinearCharacter (signLinearCharacter k (Fin 3))).asModule :=
  (rfl)

/-- The trivial and the sign module of S₃ are simple, over any field. -/
instance isSimpleModule_symmetricThreeCharThreeSimpleModule (b : Bool) :
    IsSimpleModule k[Equiv.Perm (Fin 3)] (symmetricThreeCharThreeSimpleModule k b) :=
  inferInstanceAs (IsSimpleModule k[Equiv.Perm (Fin 3)] (Representation.ofLinearCharacter
    (if b then signLinearCharacter k (Fin 3) else 1)).asModule)

variable [CharP k 3]

local instance : IsArtinianRing k[Equiv.Perm (Fin 3)] :=
  IsArtinianRing.of_finite k k[Equiv.Perm (Fin 3)]

private theorem trivial_sign_not_equiv :
    IsEmpty ((Representation.ofLinearCharacter (1 : Equiv.Perm (Fin 3) →* kˣ)).asModule
      ≃ₗ[k[Equiv.Perm (Fin 3)]]
        (Representation.ofLinearCharacter (signLinearCharacter k (Fin 3))).asModule) := by
  have : NeZero (2 : k) :=
    ⟨CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two (by decide : 3 ≠ 2)⟩
  refine ⟨fun e ↦ not_nonempty_equiv_trivial_sign k (Fin 3) ?_⟩
  rw [← Representation.ofLinearCharacter_one]
  exact ⟨Representation.equivOfAsModuleLinearEquiv e⟩

/-- The trivial and the sign module of S₃ are not isomorphic in characteristic three. -/
theorem pairwise_isEmpty_symmetricThreeCharThreeSimpleModule :
    Pairwise fun b c ↦ IsEmpty ((symmetricThreeCharThreeSimpleModule k b : Type u)
      ≃ₗ[k[Equiv.Perm (Fin 3)]] symmetricThreeCharThreeSimpleModule k c) := by
  intro b c hbc
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact trivial_sign_not_equiv k
  · exact ⟨fun e ↦ (trivial_sign_not_equiv k).false e.symm⟩
  · exact (hbc rfl).elim

/-- Every simple module of S₃ in characteristic three is the trivial or the sign module. -/
theorem isExhaustiveSimpleFamily_symmetricThreeCharThreeSimpleModule :
    IsExhaustiveSimpleFamily (symmetricThreeCharThreeSimpleModule k) := by
  apply isExhaustiveSimpleFamily_of_forall_isIrreducible
  intro V _ _ ρ hρ
  rcases hρ.nonempty_equiv_trivial_or_sign_perm_fin_three with h | h
  · obtain ⟨e⟩ := h
    rw [← Representation.ofLinearCharacter_one] at e
    have he := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨false, ⟨he⟩⟩
  · obtain ⟨e⟩ := h
    have he := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨true, ⟨he⟩⟩

/-- The trivial and sign classes form a basis of the exact Grothendieck group of S₃ over
any field of characteristic three. The index `false` denotes the trivial class and `true`
the sign class. Coordinates are the corresponding Jordan–Hölder multiplicities. -/
noncomputable def symmetricThreeCharThreeSimpleClassBasis :
    Module.Basis Bool ℤ (ExactK0 (finiteModulesExactStructure k[Equiv.Perm (Fin 3)])) :=
  simpleClassBasis (symmetricThreeCharThreeSimpleModule k)
    (pairwise_isEmpty_symmetricThreeCharThreeSimpleModule k)
    (isExhaustiveSimpleFamily_symmetricThreeCharThreeSimpleModule k)

/-- Each basis vector is the class of its one-dimensional representation. -/
@[simp]
theorem symmetricThreeCharThreeSimpleClassBasis_apply (b : Bool) :
    symmetricThreeCharThreeSimpleClassBasis k b =
      ExactK0.of (FGModuleCat.of k[Equiv.Perm (Fin 3)]
        (Representation.ofLinearCharacter
          (if b then signLinearCharacter k (Fin 3) else 1)).asModule) := by
  apply simpleClassBasis_apply

/-- The coordinates in the trivial–sign basis are the corresponding composition
multiplicities, extended additively to virtual classes. -/
@[simp]
theorem symmetricThreeCharThreeSimpleClassBasis_repr_apply
    (x : ExactK0 (finiteModulesExactStructure k[Equiv.Perm (Fin 3)])) (b : Bool) :
    (symmetricThreeCharThreeSimpleClassBasis k).repr x b =
      jordanHolderCoordinate k[Equiv.Perm (Fin 3)]
        (Representation.ofLinearCharacter
          (if b then signLinearCharacter k (Fin 3) else 1)).asModule x := by
  apply simpleClassBasis_repr_apply

section Ring

variable (k : Type) [Field k] [CharP k 3]

/-- The basis vector indexed by `false` is the trivial class. -/
-- Simplify before the general basis-vector class formula expands the expression.
@[simp↓]
theorem symmetricThreeCharThreeSimpleClassBasis_false :
    symmetricThreeCharThreeSimpleClassBasis k false = 1 := by
  have hb : symmetricThreeCharThreeSimpleClassBasis k false =
      fdRepK0RingEquiv k (Equiv.Perm (Fin 3))
        (ExactK0.of (FDRep.ofLinearCharacter (1 : Equiv.Perm (Fin 3) →* kˣ))) := by
    rw [FDRep.ofLinearCharacter_def, fdRepK0RingEquiv_of, FDRep.of_ρ']
    simp [symmetricThreeCharThreeSimpleClassBasis_apply]
  rw [hb, FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one,
    fdRepK0RingEquiv_of, FDRep.of_ρ', ← exactK0_one_eq_of_trivial]

/-- The basis vector indexed by `true` is the sign class. -/
theorem symmetricThreeCharThreeSimpleClassBasis_true :
    symmetricThreeCharThreeSimpleClassBasis k true =
      fdRepK0RingEquiv k (Equiv.Perm (Fin 3))
        (ExactK0.of (FDRep.ofLinearCharacter (signLinearCharacter k (Fin 3)))) := by
  rw [FDRep.ofLinearCharacter_def, fdRepK0RingEquiv_of, FDRep.of_ρ']
  simp [symmetricThreeCharThreeSimpleClassBasis_apply]

end Ring

end TauCeti
