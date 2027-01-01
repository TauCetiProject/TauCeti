/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.StandardResolution
import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Hereditary

/-!
# Path algebras of finite acyclic quivers are quasihereditary

The path algebra of a finite acyclic quiver over a field is hereditary and finite-dimensional.
Hence it is quasihereditary for every adapted partial order on the labels of its simple modules,
and in particular for every linear order, whatever the orientation of the arrows.

## References

* V. Dlab and C. M. Ringel, *Quasi-hereditary algebras*, Illinois J. Math. 33 (1989), 280–291,
  Theorem 1.
* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726v3),
  Proposition 2.14.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w t s

/-- The path algebra of a finite acyclic quiver over a field is quasihereditary for every adapted
partial order on the labels of its simple modules. Every linear order is adapted by
`isAdapted_of_total`. -/
theorem isQuasihereditary_pathAlgebra_of_isAcyclic {k : Type w} [Field k] {Q : Type u}
    [Quiver.{v} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] (hQ : Quiver.IsAcyclic Q)
    [Small.{t} (pathAlgebra k Q)] {I : Type s} [PartialOrder I]
    {D : LabelledCovers.{max u v w, t} (pathAlgebra k Q) I} (h : IsAdapted D) :
    IsQuasihereditary D := by
  have := finiteDimensional_pathAlgebra_of_isAcyclic k Q hQ
  refine (globalDimension_le_one_iff_forall_isAdapted_imp_isQuasihereditary D).mp ?_ _ h
  exact_mod_cast (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE
    (ModuleCat.{t} (pathAlgebra k Q)) 1).mpr fun M ↦ hasProjectiveDimensionLT_two_pathAlgebra M

end TauCeti.StratifiedAlgebras
