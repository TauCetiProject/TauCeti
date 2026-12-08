/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Numerical
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.ExtEuler
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.Multiplicity

/-!
# The numerical Grothendieck groups of a finite acyclic quiver

Let `Q` be a finite quiver whose path algebra `kQ` is finite-dimensional. On the Grothendieck group
`G₀(mod kQ)` of finitely generated modules, the Ext-Euler pairing is the Ringel form of the
dimension vectors (`TauCeti.extEulerPairing_eq_pathAlgebraEulerPairingK0`), and the dimension
vector identifies `G₀(mod kQ)` with `Q → ℤ` (`TauCeti.pathAlgebraDimensionVectorK0Equiv`). The
Ringel form of a quiver with finitely many paths is a perfect pairing over `ℤ`
(`TauCeti.isPerfPair_eulerForm`): its Gram matrix `δᵢⱼ - #(i ⟶ j)` is unimodular. Hence the
Ext-Euler pairing on `G₀(mod kQ)` is perfect, both of its radicals vanish, and both numerical
Grothendieck groups are `G₀(mod kQ)` itself. For the quiver `1 ⟶ 2`, whose Euler matrix is
`[1, -1; 0, 1]`, this is the expected outcome of the left and right numerical constructions on a
unimodular form.

A perfect pairing over `ℤ` is more than a pairing with zero radicals: `(x, y) ↦ 2xy` on `ℤ` has
zero radicals and is not perfect. The quiver statement is the perfect one.

## Main results

* `TauCeti.isPerfPair_extEulerBilinear_pathAlgebra`: the Ext-Euler pairing on `G₀(mod kQ)` is a
  perfect pairing.
* `TauCeti.leftRadical_extEulerBilinear_pathAlgebra` and
  `TauCeti.rightRadical_extEulerBilinear_pathAlgebra`: both of its radicals vanish.
* `TauCeti.extEulerLeftNumericalQuotientMk_bijective_pathAlgebra` and
  `TauCeti.extEulerRightNumericalQuotientMk_bijective_pathAlgebra`: both numerical quotient maps
  are bijective.

## References

* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory
  of Associative Algebras I*, Chapter III, Section 3.
* Zsuzsanna Dancso and Anthony Licata, *Koszul algebras and flow lattices*, Section 3.1, for the
  left and right numerical quotients.
-/

public section

namespace TauCeti

open CategoryTheory

universe v w

variable (k : Type (max v w)) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite Q]
  [FiniteDimensional k (pathAlgebra k Q)]

/-- **The Ext-Euler pairing of a finite acyclic quiver is perfect.** On the Grothendieck group of
finitely generated modules over a finite-dimensional path algebra, the Ext-Euler pairing is a
perfect pairing over `ℤ`: it is the Ringel form of the dimension vectors, whose Gram matrix is
unimodular. -/
instance isPerfPair_extEulerBilinear_pathAlgebra :
    (extEulerBilinear.{max v w} (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isEulerAdmissibleOn_isFG_pathAlgebra k Q)).IsPerfPair := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (a b : Q) : Fintype (a ⟶ b) :=
    have := finite_hom_of_module_finite_pathAlgebra k Q inferInstance a b
    Fintype.ofFinite _
  have := finite_path_of_module_finite_pathAlgebra k Q inferInstance
  let F := finiteModulesExactK0Equiv (pathAlgebra k Q)
  let D := pathAlgebraDimensionVectorK0Equiv k Q
  let e : ExactK0 ((ExactStructure.abelian (ModuleCat (pathAlgebra k Q))).fullSubcategory _
      (isExtensionClosed_finiteModules (pathAlgebra k Q))) ≃ₗ[ℤ] (Q → ℤ) :=
    (F.symm.trans D).toIntLinearEquiv
  refine LinearMap.IsPerfPair.congr (eulerForm Q) e e _ (LinearMap.ext₂ fun d d' ↦ ?_)
  obtain ⟨x, rfl⟩ := D.surjective d
  obtain ⟨y, rfl⟩ := D.surjective d'
  have he (z) : e.symm (D z) = F z := by simp [e]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap]
  rw [he, he, extEulerBilinear_apply, extEulerPairing_eq_pathAlgebraEulerPairingK0,
    pathAlgebraEulerPairingK0_apply]
  simp only [D, pathAlgebraDimensionVectorK0Equiv_apply]

/-- The left radical of the Ext-Euler pairing on `G₀(mod kQ)` of a finite acyclic quiver is
trivial, as for every perfect pairing (`TauCeti.leftRadical_eq_bot_of_isPerfPair`). -/
theorem leftRadical_extEulerBilinear_pathAlgebra :
    leftRadical (extEulerBilinear.{max v w} (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isEulerAdmissibleOn_isFG_pathAlgebra k Q)) = ⊥ :=
  leftRadical_eq_bot_of_isPerfPair _

/-- The right radical of the Ext-Euler pairing on `G₀(mod kQ)` of a finite acyclic quiver is
trivial, as for every perfect pairing (`TauCeti.rightRadical_eq_bot_of_isPerfPair`). -/
theorem rightRadical_extEulerBilinear_pathAlgebra :
    rightRadical (extEulerBilinear.{max v w} (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isEulerAdmissibleOn_isFG_pathAlgebra k Q)) = ⊥ :=
  rightRadical_eq_bot_of_isPerfPair _

/-- **The left numerical Grothendieck group of a finite acyclic quiver is `G₀(mod kQ)`**: the
quotient map by the left radical of the Ext-Euler pairing is bijective, as for every perfect
pairing (`TauCeti.extEulerLeftNumericalQuotientMk_bijective_of_isPerfPair`). -/
theorem extEulerLeftNumericalQuotientMk_bijective_pathAlgebra :
    Function.Bijective (extEulerLeftNumericalQuotientMk.{max v w}
      (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isEulerAdmissibleOn_isFG_pathAlgebra k Q)) :=
  extEulerLeftNumericalQuotientMk_bijective_of_isPerfPair _ _ _

/-- **The right numerical Grothendieck group of a finite acyclic quiver is `G₀(mod kQ)`**: the
quotient map by the right radical of the Ext-Euler pairing is bijective, as for every perfect
pairing (`TauCeti.extEulerRightNumericalQuotientMk_bijective_of_isPerfPair`). -/
theorem extEulerRightNumericalQuotientMk_bijective_pathAlgebra :
    Function.Bijective (extEulerRightNumericalQuotientMk.{max v w}
      (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isExtensionClosed_finiteModules (pathAlgebra k Q))
      (isEulerAdmissibleOn_isFG_pathAlgebra k Q)) :=
  extEulerRightNumericalQuotientMk_bijective_of_isPerfPair _ _ _

end TauCeti
