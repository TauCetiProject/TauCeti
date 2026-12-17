/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic
public import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometric reducedness of regular maps

A regular map has geometrically reduced fibres. This allows one to use descent results
requiring reducedness after scalar extension, in particular for the formal fibres of
a G-ring. Over a field we pass from finite extensions to the algebraic closure by
the finitely generated subalgebra argument of `TauCeti.isReduced_tensorProduct_of_isSeparable`.
-/

public section

open TensorProduct

namespace TauCeti.Excellence

/-- A geometrically regular algebra over a field is geometrically reduced. -/
theorem GeometricallyRegular.isGeometricallyReduced {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] [GeometricallyRegular k B] : Algebra.IsGeometricallyReduced k B := by
  have : IsReduced (B ⊗[k] AlgebraicClosure k) := by
    apply IsReduced.tensorProduct_of_flat_of_forall_fg
    intro L hL
    let : Field L := (Subalgebra.isField_of_algebraic L).toField
    have : Algebra.FiniteType k L := ⟨L.fg_top.mpr hL⟩
    have : Module.Finite k L := Algebra.IsIntegral.finite
    have := GeometricallyRegular.isRegularRing_tensorProduct_of_finite (k := k) (B := B) L
    have : IsReduced (L ⊗[k] B) := TauCeti.IsRegularRing.isReduced
    exact isReduced_of_injective _ (Algebra.TensorProduct.comm k B L).injective
  exact Algebra.IsGeometricallyReduced.of_isReduced_tensorProduct' (AlgebraicClosure k)

/-- Every regular ring map has geometrically reduced fibres. -/
instance (priority := 100) RegularAlgebraMap.isGeometricallyReduced {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [RegularAlgebraMap R S] :
    Algebra.IsGeometricallyReduced R S where
  isReduced_algebraicClosure_tensorProduct p _ := by
    have : Algebra.IsGeometricallyReduced p.ResidueField (p.Fiber S) :=
      GeometricallyRegular.isGeometricallyReduced
    let L := AlgebraicClosure p.ResidueField
    exact isReduced_of_injective _
      (Algebra.TensorProduct.cancelBaseChange R p.ResidueField L L S).symm.injective

end TauCeti.Excellence
