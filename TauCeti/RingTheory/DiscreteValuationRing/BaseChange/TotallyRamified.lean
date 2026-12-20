/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Flat
public import TauCeti.RingTheory.IsGaloisGroup.BaseChange
public import TauCeti.RingTheory.LocalRing.RamificationGroup.BaseChange
public import TauCeti.RingTheory.TensorProduct.LocalRing
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.IsTensorProduct
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# Extending the base of a totally ramified extension

Let `B/R` be a finite extension of discrete valuation rings with trivial residue extension.
Let `A/R` be an extension of discrete valuation rings preserving a uniformizer, possibly
with an infinite or inseparable residue extension. Then `A ⊗[R] B` is again a discrete
valuation ring. The ramification index over `A` is the original one over `R`, and the map
from `B` preserves normalized valuations. No completeness is needed.

This is the residue enlargement step in the study of ramification groups (J.-P. Serre,
*Local Fields*, I §6 and IV §1). Instead of choosing an Eisenstein presentation, we use
`Algebra.TensorProduct.map_maximalIdeal_eq_of_isLocalRing` and ascent of regularity along
the flat local map from `B`. For a group acting on `B`, use
`Algebra.TensorProduct.rightMulSemiringAction` on the tensor product. The same maximal
ideal equality gives `TauCeti.IsLocalRing.ramificationGroup_tensorProduct` and its
Herbrand and upper numbering counterparts.

The result for use in Hasse–Arf is
`TauCeti.IsDiscreteValuationRing.exists_isGaloisGroup_ramificationGroup_eq`. It realizes the
same filtration of the same finite group over the new base. Thus a divisibility statement
about orders of lower groups at jumps can be checked after enlarging the residue field.
-/

public section

open TensorProduct IsLocalRing
open Algebra.TensorProduct

attribute [local instance] rightAlgebra rightMulSemiringAction

namespace TauCeti.IsDiscreteValuationRing

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

section Flat

variable [IsLocalRing R] [IsLocalRing A] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra R A] [Algebra R B] [IsLocalHom (algebraMap R B)]
  (hres : Function.Surjective (algebraMap (ResidueField R) (ResidueField B)))
  (hm : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A)
include hres hm

/-- **Total ramification survives flat base change preserving the maximal ideal.**
For a finite local algebra `B/R` with `B` a DVR and residue field unchanged, the base change
to a flat Noetherian local algebra `A` with `𝔪_R A = 𝔪_A` is a DVR. -/
theorem exists_isDiscreteValuationRing_tensorProduct [Module.Finite R B]
    [IsNoetherianRing A] [Module.Flat R A] :
    ∃ _ : IsDomain (A ⊗[R] B), IsDiscreteValuationRing (A ⊗[R] B) := by
  have : IsLocalHom (algebraMap R A) := ((local_hom_tfae _).out 1 3).mpr hm.le
  have := isLocalRing_of_algebraMap_residueField_surjective (A := A) hres
  have := IsNoetherianRing.of_finite A (A ⊗[R] B)
  have : Module.Flat B (A ⊗[R] B) :=
    Module.Flat.isBaseChange R B A _ (Algebra.IsPushout.out (R := R) (S := B) (R' := A))
  have he := map_maximalIdeal_eq_of_isLocalRing hres hm
  have := TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq he
  exact ⟨inferInstance, of_flat_of_map_maximalIdeal_eq he⟩

variable [IsDomain (A ⊗[R] B)] [IsDiscreteValuationRing (A ⊗[R] B)]

/-- The embedding `b ↦ 1 ⊗ b` preserves normalized valuations. In particular this applies
to every displacement `σ • π - π` of a uniformizer. -/
theorem addVal_one_tmul (b : B) :
    _root_.IsDiscreteValuationRing.addVal (A ⊗[R] B) (1 ⊗ₜ[R] b) =
      _root_.IsDiscreteValuationRing.addVal B b := by
  rw [← right_algebraMap_apply]
  exact addVal_algebraMap_of_map_maximalIdeal_eq
    (map_maximalIdeal_eq_of_isLocalRing hres hm) b

/-- The ramification index of a totally ramified extension is unchanged by base change
preserving the maximal ideal of the base. -/
theorem ramificationIdx_tensorProduct :
    (maximalIdeal (A ⊗[R] B)).ramificationIdx A = (maximalIdeal B).ramificationIdx R := by
  have he := map_maximalIdeal_eq_of_isLocalRing hres hm
  have := faithfullyFlat_of_map_maximalIdeal_eq he
  have : IsLocalHom (algebraMap R A) := ((local_hom_tfae _).out 1 3).mpr hm.le
  have : IsLocalHom (algebraMap A (A ⊗[R] B)) := by
    apply ((local_hom_tfae _).out 1 3).mpr
    exact le_sup_left.trans (le_maximalIdeal
      (map_maximalIdeal_sup_map_maximalIdeal_ne_top (R := R) (A := A) (B := B)))
  have := Ideal.LiesOver.trans (maximalIdeal (A ⊗[R] B)) (maximalIdeal B) (maximalIdeal R)
  have hidx : (maximalIdeal (A ⊗[R] B)).ramificationIdx B = 1 :=
    ramificationIdx_eq_of_map_maximalIdeal_eq_pow (by rw [pow_one, he])
  calc
    _ = (maximalIdeal (A ⊗[R] B)).ramificationIdx R := by
      rw [Ideal.ramificationIdx_eq (maximalIdeal A), Ideal.ramificationIdx_eq (maximalIdeal R),
        ← hm, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    _ = _ := by rw [Ideal.ramificationIdx_tower (q := maximalIdeal B), hidx, mul_one]

end Flat

universe u v

/-- **Realization of the same ramification filtration over a larger base.** Let a finite
group `G` act faithfully on a DVR `B` with invariant DVR `R` and trivial residue extension.
For every extension of DVRs `A/R` of ramification index one, there is a totally ramified
extension of `A` with Galois group `G` and exactly the original lower groups. In particular
`A` may have algebraically closed residue field even when `R` does not. -/
theorem exists_isGaloisGroup_ramificationGroup_eq {R : Type*} {A : Type u} {B : Type v}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra R A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra R B]
    [IsLocalHom (algebraMap R B)] (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G R B]
    (hres : Function.Surjective (algebraMap (ResidueField R) (ResidueField B)))
    (hm : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A) :
    ∃ (C : Type (max u v)) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C)
      (_ : Algebra A C) (_ : IsLocalHom (algebraMap A C)) (_ : MulSemiringAction G C),
      IsGaloisGroup G A C ∧ Function.Surjective (algebraMap (ResidueField A) (ResidueField C)) ∧
        ∀ i : ℤ, IsLocalRing.ramificationGroup G C i = IsLocalRing.ramificationGroup G B i := by
  have := Algebra.IsInvariant.isIntegral R B G
  have := faithfulSMul_of_isIntegral (R := R) (S := B)
  have := IsGaloisGroup.moduleFinite_of_isIntegrallyClosed G R B
  have := faithfullyFlat_of_map_maximalIdeal_eq hm
  obtain ⟨hdom, hdvr⟩ := exists_isDiscreteValuationRing_tensorProduct hres hm
  have he := map_maximalIdeal_eq_of_isLocalRing hres hm
  have := faithfullyFlat_of_map_maximalIdeal_eq he
  have : IsLocalHom (algebraMap A (A ⊗[R] B)) :=
    ((local_hom_tfae _).out 1 5).mpr (Ideal.comap_eq_maximalIdeal_of_isIntegral _)
  exact ⟨A ⊗[R] B, inferInstance, hdom, hdvr, inferInstance, inferInstance,
    rightMulSemiringAction (K := R) A B G, IsGaloisGroup.baseChange G R B A,
    algebraMap_residueField_surjective hres, IsLocalRing.ramificationGroup_tensorProduct G he⟩

end TauCeti.IsDiscreteValuationRing
