/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Finitely generated Galois modules

A finitely generated Galois module over a field `k` is a finitely generated abelian group with an
action of the absolute Galois group of `k` for which every element has an open stabilizer, that
is, a smooth representation (`Representation.IsSmooth`). This is continuity of the action for the
discrete topology on the group. Torsion is allowed. The Galois lattices of
`TauCeti.RepresentationTheory.GaloisLattice.Basic` are the objects whose underlying group is
free.

## Main declarations

* `TauCeti.fgGaloisModuleProperty`: the integral representations of the absolute Galois group that
  are finitely generated and smooth.
* `TauCeti.FGGaloisModuleCat`: the corresponding full subcategory.

## References

See J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- The property of an integral representation of the absolute Galois group being a finitely
generated Galois module: its module is finitely generated and the representation is smooth,
that is, every vector has an open stabilizer. -/
def fgGaloisModuleProperty (k : Type u) [Field k] :
    ObjectProperty (Rep.{u} ℤ (Field.absoluteGaloisGroup k)) :=
  fun M ↦ @Module.Finite ℤ M _ _ M.hV2 ∧ M.ρ.IsSmooth

/-- Membership in the property of finitely generated Galois modules. -/
@[simp]
theorem fgGaloisModuleProperty_iff (k : Type u) [Field k]
    (M : Rep.{u} ℤ (Field.absoluteGaloisGroup k)) :
    fgGaloisModuleProperty k M ↔
      @Module.Finite ℤ M _ _ M.hV2 ∧ M.ρ.IsSmooth :=
  Iff.rfl

/-- The representation of the absolute Galois group induced on the additive carrier of a
commutative group is a finitely generated Galois module exactly when the group is finitely
generated and each of its elements has an open stabilizer. -/
theorem fgGaloisModuleProperty_ofMulDistribMulAction_iff (k : Type u) [Field k]
    (G : Type u) [CommGroup G] [MulDistribMulAction (Field.absoluteGaloisGroup k) G] :
    fgGaloisModuleProperty k (Rep.ofMulDistribMulAction (Field.absoluteGaloisGroup k) G) ↔
      Module.Finite ℤ (Additive G) ∧
        ∀ x : G, IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
          Set (Field.absoluteGaloisGroup k)) := by
  rw [fgGaloisModuleProperty_iff, Module.Finite.equiv_iff Rep.toAdditive.toIntLinearEquiv]
  refine and_congr_right fun _ ↦ ?_
  rw [Representation.isSmooth_iff]
  simp only [Representation.coe_stabilizer]
  refine
    (Rep.toAdditive.toEquiv.trans Additive.toMul).forall_congr fun x ↦ ?_
  refine Iff.of_eq (congrArg IsOpen (Set.ext fun sigma ↦ ?_))
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
    Rep.ofMulDistribMulAction_ρ_apply_apply (G := G) sigma x]
  simp only [AddEquiv.toEquiv_eq_coe, Equiv.trans_apply, EquivLike.coe_coe, Rep.toAdditive_apply]
  exact Additive.ofMul.eq_symm_apply.symm

/-- Being a finitely generated Galois module is invariant under equivariant integral-linear
isomorphisms. -/
instance (k : Type u) [Field k] :
    (fgGaloisModuleProperty k).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [fgGaloisModuleProperty_iff] at hX ⊢
    let _ : Module.Finite ℤ X := hX.1
    exact ⟨Module.Finite.equiv (Representation.equivOfIso e).toLinearEquiv,
      (Representation.equivOfIso e).isSmooth_iff.mp hX.2⟩

/-- The category of finitely generated integral representations of the absolute Galois group whose
representation is smooth. -/
-- An `abbrev`, so that the instances and lemmas for full subcategories apply to it.
abbrev FGGaloisModuleCat (k : Type u) [Field k] : Type _ :=
  (fgGaloisModuleProperty k).FullSubcategory

namespace FGGaloisModuleCat

/-- The integral module of a finitely generated Galois module is finite. -/
instance instModuleFinite (k : Type u) [Field k] (M : FGGaloisModuleCat k) :
    Module.Finite ℤ M.obj :=
  M.property.1

/-- The representation of a finitely generated Galois module is smooth: every vector has an open
stabilizer. -/
instance instIsSmooth (k : Type u) [Field k] (M : FGGaloisModuleCat k) :
    M.obj.ρ.IsSmooth :=
  M.property.2

end FGGaloisModuleCat

end TauCeti
