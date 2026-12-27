/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisModule.Basic

/-!
# Integral Galois lattices

An integral Galois lattice over a field is a finite free `ℤ`-module equipped with an action of
the absolute Galois group for which every vector has an open stabilizer. This is the continuity
criterion when the module carries the discrete topology.
These lattices encode the character and cocharacter groups of tori over arbitrary fields.

## Main declarations

* `TauCeti.galoisLatticeProperty`: integral representations that are finite free and have open
  stabilizers.
* `TauCeti.GaloisLatticeCat`: the corresponding full subcategory of integral representations.
* `TauCeti.galoisLatticeProperty_iff_free_and_fgGaloisModuleProperty`: the Galois lattices are the
  finitely generated Galois modules whose underlying group is free.

## References

See J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- The property of an integral representation of the absolute Galois group being a Galois
lattice: its module is finite free and every vector has an open stabilizer. -/
def galoisLatticeProperty (k : Type u) [Field k] :
    ObjectProperty (Rep.{u} ℤ (Field.absoluteGaloisGroup k)) :=
  fun M ↦ (@Module.Free ℤ M _ _ M.hV2 ∧ @Module.Finite ℤ M _ _ M.hV2) ∧
    ∀ x : M, IsOpen {sigma | M.ρ sigma x = x}

/-- Membership in the Galois-lattice property. -/
@[simp]
theorem galoisLatticeProperty_iff (k : Type u) [Field k]
    (M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)) :
    galoisLatticeProperty k M ↔
      (@Module.Free ℤ M _ _ M.hV2 ∧ @Module.Finite ℤ M _ _ M.hV2) ∧
        ∀ x : M, IsOpen {sigma | M.ρ sigma x = x} :=
  Iff.rfl

/-- An integral representation of the absolute Galois group is a Galois lattice exactly when it is
a finitely generated Galois module whose underlying group is free. -/
theorem galoisLatticeProperty_iff_free_and_fgGaloisModuleProperty (k : Type u) [Field k]
    (M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)) :
    galoisLatticeProperty k M ↔
      @Module.Free ℤ M _ _ M.hV2 ∧ fgGaloisModuleProperty k M := by
  rw [galoisLatticeProperty_iff, fgGaloisModuleProperty_iff, Representation.isSmooth_iff,
    and_assoc]
  simp only [Representation.coe_stabilizer]

/-- Every Galois lattice is a finitely generated Galois module. -/
theorem galoisLatticeProperty_le_fgGaloisModuleProperty (k : Type u) [Field k] :
    galoisLatticeProperty k ≤ fgGaloisModuleProperty k :=
  fun M hM ↦ ((galoisLatticeProperty_iff_free_and_fgGaloisModuleProperty k M).mp hM).2

/-- The representation of the absolute Galois group induced on the additive carrier of a
commutative group is an integral Galois lattice exactly when the group is finitely generated free
abelian and each of its elements has an open stabilizer. -/
theorem galoisLatticeProperty_ofMulDistribMulAction_iff (k : Type u) [Field k]
    (G : Type u) [CommGroup G] [MulDistribMulAction (Field.absoluteGaloisGroup k) G] :
    galoisLatticeProperty k (Rep.ofMulDistribMulAction (Field.absoluteGaloisGroup k) G) ↔
      (Module.Free ℤ (Additive G) ∧ Module.Finite ℤ (Additive G)) ∧
        ∀ x : G, IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
          Set (Field.absoluteGaloisGroup k)) := by
  rw [galoisLatticeProperty_iff_free_and_fgGaloisModuleProperty,
    fgGaloisModuleProperty_ofMulDistribMulAction_iff,
    Module.Free.iff_of_equiv Rep.toAdditive.toIntLinearEquiv, and_assoc]

/-- Being a Galois lattice is invariant under equivariant integral-linear isomorphisms. -/
instance (k : Type u) [Field k] :
    (galoisLatticeProperty k).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [galoisLatticeProperty_iff_free_and_fgGaloisModuleProperty] at hX ⊢
    let _ : Module.Free ℤ X := hX.1
    exact ⟨Module.Free.of_equiv (Representation.equivOfIso e).toLinearEquiv,
      (fgGaloisModuleProperty k).prop_of_iso e hX.2⟩

/-- The category of finite free integral representations of the absolute Galois group whose
vectors have open stabilizers. -/
abbrev GaloisLatticeCat (k : Type u) [Field k] : Type _ :=
  (galoisLatticeProperty k).FullSubcategory

namespace GaloisLatticeCat

/-- The integral module of a Galois lattice is free. -/
instance instModuleFree (k : Type u) [Field k] (M : GaloisLatticeCat k) :
    Module.Free ℤ M.obj :=
  M.property.1.1

/-- The integral module of a Galois lattice is finite. -/
instance instModuleFinite (k : Type u) [Field k] (M : GaloisLatticeCat k) :
    Module.Finite ℤ M.obj :=
  M.property.1.2

/-- Every vector of a Galois lattice has an open stabilizer. -/
theorem isOpen_setOf_ρ_eq (k : Type u) [Field k] (M : GaloisLatticeCat k) (x : M.obj) :
    IsOpen {sigma | M.obj.ρ sigma x = x} :=
  M.property.2 x

end GaloisLatticeCat

end TauCeti
