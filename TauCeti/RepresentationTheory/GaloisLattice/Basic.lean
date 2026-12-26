/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.RepresentationTheory.GaloisModule.Basic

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

/-- The representation of the absolute Galois group induced on the additive carrier of a
commutative group is an integral Galois lattice exactly when the group is finitely generated free
abelian and each of its elements has an open stabilizer. -/
theorem galoisLatticeProperty_ofMulDistribMulAction_iff (k : Type u) [Field k]
    (G : Type u) [CommGroup G] [MulDistribMulAction (Field.absoluteGaloisGroup k) G] :
    galoisLatticeProperty k (Rep.ofMulDistribMulAction (Field.absoluteGaloisGroup k) G) ↔
      (Module.Free ℤ (Additive G) ∧ Module.Finite ℤ (Additive G)) ∧
        ∀ x : G, IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
          Set (Field.absoluteGaloisGroup k)) := by
  rw [galoisLatticeProperty_iff, Module.Free.iff_of_equiv Rep.toAdditive.toIntLinearEquiv,
    and_assoc, and_assoc]
  refine and_congr_right fun _ ↦
    Iff.trans ?_ (fgGaloisModuleProperty_ofMulDistribMulAction_iff k G)
  rw [fgGaloisModuleProperty_iff, Representation.isSmooth_iff]
  simp only [Representation.coe_stabilizer]

/-- Being a Galois lattice is invariant under equivariant integral-linear isomorphisms. -/
instance (k : Type u) [Field k] :
    (galoisLatticeProperty k).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [galoisLatticeProperty_iff] at hX ⊢
    let _ : Module.Free ℤ X := hX.1.1
    let _ : Module.Finite ℤ X := hX.1.2
    let f := Representation.equivOfIso e
    have hsmooth : X.ρ.IsSmooth := (Representation.isSmooth_iff _).mpr fun x ↦ by
      simpa only [Representation.coe_stabilizer] using hX.2 x
    have hY := (fgGaloisModuleProperty k).prop_of_iso e
      ((fgGaloisModuleProperty_iff k X).mpr ⟨hX.1.2, hsmooth⟩)
    rw [fgGaloisModuleProperty_iff, Representation.isSmooth_iff] at hY
    simp only [Representation.coe_stabilizer] at hY
    exact ⟨⟨Module.Free.of_equiv f.toLinearEquiv, hY.1⟩, hY.2⟩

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
