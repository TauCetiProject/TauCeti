/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Set.PowersetCard
public import TauCeti.RingTheory.DeRham.Pullback
public import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-!
# Coordinates of differential forms along a formally étale extension

The basis of Kähler differentials induced along a formally étale extension gives bases of all
exterior powers. This file computes pullback and left wedging with a basis vector in those bases.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

variable {A R T ι : Type*} [CommRing A] [CommRing R] [CommRing T] [Algebra A R]
  [Algebra A T] [Algebra R T] [IsScalarTower A R T] [Algebra.FormallyEtale R T]
  [LinearOrder ι] (b : Module.Basis ι R Ω[R⁄A])

/-- Pullback along a formally étale extension sends each exterior basis vector to the
corresponding exterior basis vector of the induced Kähler basis. -/
theorem pullback_exteriorPower_basis {n : ℕ} (I : Set.powersetCard ι n) :
    pullback (IsScalarTower.toAlgHom A R T) n (b.exteriorPower n I) =
      (kaehlerBasisOfFormallyEtale A R T b).exteriorPower n I := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, pullback_ιMulti]
  congr 1
  ext k
  simp only [Function.comp_apply, kaehlerBasisOfFormallyEtale_apply]
  exact KaehlerDifferential.mapSemilinear_toAlgHom_apply (b _)

/-- Taking exterior-power coordinates after formally étale pullback applies the algebra map to
each original coordinate. -/
theorem repr_pullback_exteriorPower {n : ℕ} (ω : Forms A R n)
    (I : Set.powersetCard ι n) :
    ((kaehlerBasisOfFormallyEtale A R T b).exteriorPower n).repr
        (pullback (IsScalarTower.toAlgHom A R T) n ω) I =
      algebraMap R T ((b.exteriorPower n).repr ω I) := by
  have h : pullback (IsScalarTower.toAlgHom A R T) n =
      (b.exteriorPower n).semilinearMap (IsScalarTower.toAlgHom A R T : R →+* T)
        ((kaehlerBasisOfFormallyEtale A R T b).exteriorPower n) :=
    (b.exteriorPower n).ext fun J ↦ by
      simp only [pullback_exteriorPower_basis b, Module.Basis.semilinearMap_apply_self]
  rw [h, Module.Basis.repr_semilinearMap_apply, RingHom.coe_coe, IsScalarTower.coe_toAlgHom']

/-- In the induced basis along a formally étale extension, the coordinate of the pullback of a
form wedged on the left by a basis vector is its erased coordinate times the shuffle sign.
It vanishes when the chosen basis index is absent. -/
theorem repr_wedgeLeft_pullback {n : ℕ} (ω : Forms A R n) (k : ι)
    (J : Set.powersetCard ι (n + 1)) :
    ((kaehlerBasisOfFormallyEtale A R T b).exteriorPower (n + 1)).repr
        (TauCeti.ExteriorAlgebra.wedgeLeft (kaehlerBasisOfFormallyEtale A R T b k) n
          (pullback (IsScalarTower.toAlgHom A R T) n ω)) J =
      if hk : k ∈ J.val then
        ((TauCeti.ExteriorAlgebra.basisEraseSign k J.val : ℤ) : T) *
          algebraMap R T ((b.exteriorPower n).repr ω (Set.powersetCard.eraseOfMem J hk))
      else 0 := by
  rw [← Module.Basis.exteriorAlgebra_repr_coe (kaehlerBasisOfFormallyEtale A R T b) _ J,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
    (kaehlerBasisOfFormallyEtale A R T b).exteriorAlgebra_repr_ι_mul]
  split_ifs with hk
  · conv_lhs =>
      rw [← Set.powersetCard.val_eraseOfMem J hk, Module.Basis.exteriorAlgebra_repr_coe,
        repr_pullback_exteriorPower b, Units.smul_def, zsmul_eq_mul]
  · rfl

/-- When `Ω[R⁄A]` is free and `R → T` is formally étale and injective, regular forms embed
injectively into `Forms A T n`. -/
theorem pullbackTowerLinear_injective [Module.Free R Ω[R⁄A]]
    (hinj : Function.Injective (algebraMap R T)) (n : ℕ) :
    Function.Injective (pullbackTowerLinear A R T n) := by
  let b := Module.Free.chooseBasis R Ω[R⁄A]
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R Ω[R⁄A]) :=
    IsWellOrder.linearOrder WellOrderingRel
  intro ω₁ ω₂ h
  apply (b.exteriorPower n).repr.injective
  ext I
  apply hinj
  rw [← repr_pullback_exteriorPower b ω₁ I, ← repr_pullback_exteriorPower b ω₂ I,
    ← pullbackTowerLinear_apply ω₁, ← pullbackTowerLinear_apply ω₂, h]

/-- In the induced basis along a formally étale extension, the coordinates of the exterior
derivative of a pulled-back form are the images of the coordinates of its original exterior
derivative. -/
theorem repr_d_pullback {n : ℕ} (ω : Forms A R n) (I : Set.powersetCard ι (n + 1)) :
    ((kaehlerBasisOfFormallyEtale A R T b).exteriorPower (n + 1)).repr
        (d A T n (pullback (IsScalarTower.toAlgHom A R T) n ω)) I =
      algebraMap R T ((b.exteriorPower (n + 1)).repr (d A R n ω) I) := by
  rw [← pullback_d, repr_pullback_exteriorPower]

/-- In the induced basis along a formally étale extension, the coordinates of the logarithmic
differential `dlog (f u)` of a unit `u : Rˣ` are the images of the coordinates of `dlog u`. -/
theorem repr_dlogForm_map_units (u : Rˣ) (I : Set.powersetCard ι 1) :
    ((kaehlerBasisOfFormallyEtale A R T b).exteriorPower 1).repr
        (dlogForm A T (Units.map (IsScalarTower.toAlgHom A R T).toMonoidHom u)) I =
      algebraMap R T ((b.exteriorPower 1).repr (dlogForm A R u) I) := by
  rw [← pullback_dlogForm, repr_pullback_exteriorPower]

end TauCeti.DeRham
