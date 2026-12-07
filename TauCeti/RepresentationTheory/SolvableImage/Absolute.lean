/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.GroupTheory.Solvable
import TauCeti.RepresentationTheory.Irreducible.Absolute.Rigidity
import TauCeti.RepresentationTheory.SolvableImage

/-!
# Rank-two representations with nonsolvable image are absolutely irreducible

A two-dimensional representation `ρ` over a field `k` whose image `ρ.asGroupHom.range` is not
solvable is irreducible (`Representation.isIrreducible_of_not_isSolvable_range_asGroupHom`). This
file shows that it is even absolutely irreducible, in the span formulation
`Representation.IsAbsolutelyIrreducible`, over every field `k` and not only over algebraically
closed ones.

Extending scalars to a faithful algebra does not change the image of a representation on a flat
module up to isomorphism, because it does not change the kernel. So the base change of `ρ` to an
algebraic closure of `k` still has nonsolvable image, hence is irreducible, hence absolutely
irreducible by Burnside's theorem; and absolute irreducibility descends to `k`
(`Representation.isAbsolutelyIrreducible_of_baseChange`).

Together with the passage of nonsolvability to normal subgroups with solvable quotient
(`Representation.not_isSolvable_range_asGroupHom_comp_subtype`), this shows that the
restriction of such a representation to every such subgroup is absolutely irreducible. For a
two-dimensional residual representation of an absolute Galois group over a finite field `𝔽`,
this is the absolute irreducibility of the representation and of its restrictions to the absolute
Galois groups of solvable extensions that modularity lifting theorems with a nonsolvable-image
hypothesis use.

## Main results

* `Representation.isSolvable_range_asGroupHom_baseChange_iff`: extending scalars to a faithful
  algebra does not change whether the image of a representation on a flat module is solvable.
* `Representation.isAbsolutelyIrreducible_of_not_isSolvable_range_asGroupHom`: a
  two-dimensional representation over a field with nonsolvable image is absolutely irreducible.
* `Representation.isAbsolutelyIrreducible_comp_subtype_of_not_isSolvable_range_asGroupHom`: such
  a representation stays absolutely irreducible on every normal subgroup with solvable quotient.

## References

* L. V. Dieulefait, A. M. Pacetti, *A simplified proof of Serre's conjecture*,
  arXiv:2108.07577v2, Theorem 1.5 and its proof, p. 4.
-/

public section

open Module TensorProduct

namespace Representation

variable {k G V : Type*} [Group G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Extending the scalars of a representation on a flat module to a faithful algebra does not
change whether its image is solvable: both images are isomorphic to the quotient of `G` by the
common kernel. -/
theorem isSolvable_range_asGroupHom_baseChange_iff (A : Type*) [CommSemiring A] [Algebra k A]
    [FaithfulSMul k A] [Module.Flat k V] (ρ : Representation k G V) :
    Group.IsSolvable (baseChange A ρ).asGroupHom.range ↔ Group.IsSolvable ρ.asGroupHom.range := by
  have hker : (baseChange A ρ).asGroupHom.ker = ρ.asGroupHom.ker := by
    simp only [asGroupHom, MonoidHom.ker_toHomUnits, ker_baseChange]
  exact ((QuotientGroup.quotientKerEquivRange _).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivRange _))).isSolvable_congr

end CommSemiring

variable [Field k] [AddCommGroup V] [Module k V]

/-- **A two-dimensional representation with nonsolvable image is absolutely irreducible.** Its
base change to an algebraic closure of `k` has isomorphic, hence nonsolvable, image, so it is
irreducible there, hence absolutely irreducible, and absolute irreducibility descends to `k`. -/
theorem isAbsolutelyIrreducible_of_not_isSolvable_range_asGroupHom {ρ : Representation k G V}
    (hV : finrank k V = 2) (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    ρ.IsAbsolutelyIrreducible := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  let K := AlgebraicClosure k
  have hK : finrank K (K ⊗[k] V) = 2 := by rw [Module.finrank_baseChange, hV]
  have hirr := isIrreducible_of_not_isSolvable_range_asGroupHom hK
    ((isSolvable_range_asGroupHom_baseChange_iff K ρ).not.mpr h)
  exact isAbsolutelyIrreducible_of_baseChange hirr.isAbsolutelyIrreducible

/-- A two-dimensional representation with nonsolvable image stays absolutely irreducible on every
normal subgroup with solvable quotient. -/
theorem isAbsolutelyIrreducible_comp_subtype_of_not_isSolvable_range_asGroupHom
    {ρ : Representation k G V} (hV : finrank k V = 2) (N : Subgroup G) [N.Normal]
    [Group.IsSolvable (G ⧸ N)] (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    IsAbsolutelyIrreducible (ρ.comp N.subtype) :=
  isAbsolutelyIrreducible_of_not_isSolvable_range_asGroupHom hV
    (not_isSolvable_range_asGroupHom_comp_subtype N h)

end Representation
