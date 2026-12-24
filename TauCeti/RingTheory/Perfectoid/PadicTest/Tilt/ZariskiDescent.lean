/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Support
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.PartitionDescent
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Zariski descent and local support for tilted coefficients

Tilted tensor coefficients `S ↦ S♭ ⊗ M` carry partitions of a test to products, which gives Zariski
descent along the generic-fibre functor `S ↦ S[1/p]`. A section killed by the quotient map of the
tilt along an ideal `I` of the generic ring vanishes near each maximal ideal containing `I`. The
prime `p` kills these coefficients. Over a valuation ring separated for a choice of `p♭`, tilts of
tests are flat over the base tilt. These are the remaining clauses of the tilted theory.

* `TauCeti.PadicTest.hasZariskiDescent_tiltTensorCoeff`: Zariski descent.
* `TauCeti.PadicTest.exists_notMem_of_tiltQuotientMap_eq_zero`: local vanishing.
* `TauCeti.PadicTest.flat_tiltRing_of_isHausdorff`: flatness of tilts of tests.
* `TauCeti.PadicTest.nsmul_tiltTensorCoeff_eq_zero`: `p` kills the coefficients.

## Provenance

Adapted from `New.Variety.tiltTheory` in `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean`
of `leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian
open IsLocalRing
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

/-- The localization maps into the generic fibres of tests. -/
private noncomputable abbrev ringToGeneric :
    ringFunctor (p := p) (R := R) ⟶ genericRingFunctor :=
  Functor.whiskerRight algToGeneric (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})

omit [Fact ¬IsUnit (p : R)] in
private theorem ringToGeneric_app_apply (c : PadicTest p R) (x : c.ProdRing) :
    (ringToGeneric.app c) x = algebraMap c.ProdRing c.GenericRing x := by
  rw [ringToGeneric, Functor.whiskerRight_app, algToGeneric_app]
  rfl

/-- Tilted tensor coefficients have Zariski descent along the generic-fibre functor. -/
theorem hasZariskiDescent_tiltTensorCoeff
    [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]
    [∀ X : PadicTest p R ⥤ Type (u + 1), HasExt.{t} (X.Elements ⥤ AddCommGrpCat.{u + 1})]
    (M : ModuleCat.{u} (PreTilt R p)) :
    HasZariskiDescent.{t} (genericRingFunctor (p := p) (R := R))
      ((tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  refine HasPartitions.hasZariskiDescent.{t, t, u, u, u, u + 1}
    (hasPartitions_tiltTensorCoeff M).ulift ringToGeneric
    (fun c x y h ↦ c.algebraMap_genericRing_injective
      ((ringToGeneric_app_apply c x).symm.trans (h.trans (ringToGeneric_app_apply c y)))) ?_
  intro c a b
  let f := algebraMap c.ProdRing c.GenericRing
  have associated_to_algebraMap (x : c.GenericRing) : ∃ y, Associated x (f y) := by
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (p : c.ProdRing)) x
    obtain ⟨u, hu⟩ := IsLocalization.map_units (M := Submonoid.powers (p : c.ProdRing))
      (S := c.GenericRing) s
    exact ⟨r, u, by simpa only [hu] using hs⟩
  obtain ⟨a₀, ha⟩ := associated_to_algebraMap a
  obtain ⟨b₀, hb⟩ := associated_to_algebraMap b
  obtain ⟨e, he, hab, hba⟩ := IsTestRing.exists_isIdempotentElem_dvd_mul a₀ b₀
  refine ⟨e, he, ?_, ?_⟩
  · rw [ringToGeneric_app_apply]
    have hd : f a₀ ∣ f e * f b₀ := by simpa only [map_mul] using map_dvd f hab
    exact ha.dvd.trans (hd.trans (hb.mul_left (f e)).symm.dvd)
  · rw [ringToGeneric_app_apply]
    have hd : f b₀ ∣ (1 - f e) * f a₀ := by
      simpa only [map_mul, _root_.map_sub, map_one] using map_dvd f hba
    exact hb.dvd.trans (hd.trans (ha.mul_left (1 - f e)).symm.dvd)

/-- A tensor coefficient section killed by the quotient of the tilt vanishes on a neighborhood
of each maximal ideal containing the specified ideal of the generic fibre. -/
theorem exists_notMem_of_tiltQuotientMap_eq_zero (c : PadicTest p R)
    (M : ModuleCat.{u} (PreTilt R p)) (I m : Ideal c.GenericRing) (hm : m.IsMaximal) (hIm : I ≤ m)
    (x : c.TiltRing ⊗[PreTilt R p] M)
    (hx : ((Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)).toLinearMap.rTensor M) x = 0) :
    ∃ r : c.GenericRing, r ∉ m ∧ ∀ (d : PadicTest p R) (f : c ⟶ d),
      IsUnit (c.genericRingMap f r) →
        (tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat).map f x = 0 := by
  obtain ⟨a, ha, h⟩ := Ideal.mem_nearZeros.1 (c.ker_rTensor_mkₐ_tiltNearZeros_le I M hx)
  refine ⟨1 - a, fun h₁ ↦ hm.ne_top ?_, fun d f hf ↦ ?_⟩
  · apply Ideal.eq_top_of_isUnit_mem m _ isUnit_one
    simpa using m.add_mem h₁ (hIm ha)
  · exact h ⟨d, f⟩ hf


local notation "B" => PreTilt R p

/-- Over a valuation domain separated for a choice of `p♭`, tilts of tests are flat
over the base tilt. -/
theorem flat_tiltRing_of_isHausdorff [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsDomain B] [ValuationRing B] {t : B}
    [IsHausdorff (Ideal.span {t}) B] (ht : Associated t.untilt (p : R)) (c : PadicTest p R) :
    Module.Flat B c.TiltRing := by
  have ha : Associated (algebraMap B c.TiltRing t).untilt (p : c.ProdRing) := by
    rw [c.algebraMap_tiltRing, PreTilt.untilt_natural]
    simpa only [map_natCast] using ht.map c.structureMap
  have hreg : IsSMulRegular c.TiltRing t := by
    rw [← isSMulRegular_algebraMap_iff c.TiltRing]
    have h := isRegular_iff_mem_nonZeroDivisors.mpr (c.mem_nonZeroDivisors_of_associated_untilt ha)
    exact h.left.isSMulRegular
  have : Module.IsTorsionFree B c.TiltRing := ⟨fun a ha ↦ hreg.of_isHausdorff ha.ne_zero⟩
  exact Module.Flat.of_isBezout

/-- The prime kills tilted tensor coefficients. -/
theorem nsmul_tiltTensorCoeff_eq_zero (M : ModuleCat.{u} B) (c : PadicTest p R)
    (x : (tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat).obj c) : p • x = 0 := by
  let y : c.TiltRing ⊗[B] M := x
  change p • y = 0
  exact Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero B p) y

end TauCeti.PadicTest
