/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.SolvableImage
import TauCeti.RepresentationTheory.SolvableImage.BaseChange

/-!
# Rank-two representations with nonsolvable image are absolutely irreducible

A two-dimensional representation `ρ` over a field `k` whose image `ρ.asGroupHom.range` is not
solvable is irreducible (`Representation.isIrreducible_of_not_isSolvable_range_asGroupHom`). This
file shows that it is even absolutely irreducible, in the span formulation
`Representation.IsAbsolutelyIrreducible`, over every field `k` and not only over algebraically
closed ones.

Extending scalars to a faithful algebra does not change whether the image of a representation on a
flat module is solvable (`Representation.isSolvable_range_asGroupHom_baseChange_iff`). So the base
change of `ρ` to an algebraic closure of `k` still has nonsolvable image, hence is irreducible,
hence absolutely irreducible by Burnside's theorem; and absolute irreducibility is unchanged by
extension of scalars (`Representation.isAbsolutelyIrreducible_baseChange_iff`).

Together with the passage of nonsolvability to normal subgroups with solvable quotient
(`Representation.not_isSolvable_range_asGroupHom_comp_subtype`), this shows that the
restriction of such a representation to every such subgroup is absolutely irreducible. For a
two-dimensional residual representation of an absolute Galois group over a finite field `𝔽`,
this gives the absolute irreducibility of the representation and of its restrictions to the
absolute Galois groups of solvable extensions, in the form used by modularity lifting theorems
with a nonsolvable-image hypothesis.

## Main results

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

variable {k G V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]

/-- **A two-dimensional representation with nonsolvable image is absolutely irreducible**, over
any field. -/
theorem isAbsolutelyIrreducible_of_not_isSolvable_range_asGroupHom {ρ : Representation k G V}
    (hV : finrank k V = 2) (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    ρ.IsAbsolutelyIrreducible := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  let K := AlgebraicClosure k
  have hK : finrank K (K ⊗[k] V) = 2 := by rw [Module.finrank_baseChange, hV]
  have hirr := isIrreducible_of_not_isSolvable_range_asGroupHom hK
    ((isSolvable_range_asGroupHom_baseChange_iff K ρ).not.mpr h)
  exact isAbsolutelyIrreducible_baseChange_iff.mp hirr.isAbsolutelyIrreducible

/-- A two-dimensional representation with nonsolvable image stays absolutely irreducible on every
normal subgroup with solvable quotient. -/
theorem isAbsolutelyIrreducible_comp_subtype_of_not_isSolvable_range_asGroupHom
    {ρ : Representation k G V} (hV : finrank k V = 2) (N : Subgroup G) [N.Normal]
    [Group.IsSolvable (G ⧸ N)] (h : ¬ Group.IsSolvable ρ.asGroupHom.range) :
    IsAbsolutelyIrreducible (ρ.comp N.subtype) :=
  isAbsolutelyIrreducible_of_not_isSolvable_range_asGroupHom hV
    (not_isSolvable_range_asGroupHom_comp_subtype N h)

end Representation
