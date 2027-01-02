/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Hereditary
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.StandardResolution
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted

/-!
# Quasihereditary orders on path algebras

For the path algebra of a finite acyclic quiver over a field, the adapted
orders on its simple modules are exactly the quasihereditary orders. In
particular every linear order works. We use finite-dimensionality of the
path algebra, supplied by `finiteDimensional_pathAlgebra_of_isAcyclic`, and
heredity from the standard resolution `hasProjectiveDimensionLT_two_pathAlgebra`.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe t u v w w'

/-- A partial order on the simple labels of a finite-dimensional path algebra
over any field makes it quasihereditary if and only if it is adapted. -/
theorem isQuasihereditary_pathAlgebra_iff_isAdapted
    {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
    [FiniteDimensional k (pathAlgebra k Q)] {I : Type w'} [PartialOrder I]
    (D : LabelledCovers.{_, t} (pathAlgebra k Q) I) :
    IsQuasihereditary D ↔ IsAdapted D := by
  refine ⟨IsQuasihereditary.isAdapted, fun ha ↦ ?_⟩
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [isQuasihereditary_def, IsStandardlyStratified, isPrestandardlyStratified_def,
      hasDivisionStandardEnds_def]
  -- A nonzero vector in one simple embeds the field into the module universe.
  have : Small.{t} k := by
    obtain ⟨i⟩ := hI
    let : Module k (D.L i) := Module.compHom (D.L i) (algebraMap k (pathAlgebra k Q))
    have := IsSimpleModule.nontrivial (pathAlgebra k Q) (D.L i)
    obtain ⟨x, hx⟩ := exists_ne (0 : D.L i)
    exact small_of_injective (smul_left_injective k hx)
  have := Module.Finite.small.{t} k (pathAlgebra k Q)
  refine (globalDimension_le_one_iff_forall_isAdapted_imp_isQuasihereditary D).mp ?_ _ ha
  exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE
    (ModuleCat (pathAlgebra k Q)) 1).mpr hasProjectiveDimensionLT_two_pathAlgebra

end TauCeti.StratifiedAlgebras
