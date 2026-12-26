/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Coefficients
public import TauCeti.RingTheory.Perfectoid.PadicTest.NearZeros
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.PartitionDescent

/-!
# Zariski descent and local support for tilted coefficients

Tilted tensor coefficients `S ↦ S♭ ⊗ M` carry partitions of a test to products, which gives Zariski
descent along the generic-fibre functor `S ↦ S[1/p]`. A section killed by the quotient map of the
tilt along an ideal `I` of the generic ring vanishes near each maximal ideal containing `I`.
Together with the vanishing of `p` on these coefficients
(`TauCeti.PadicTest.nsmul_tiltTensorCoeff_eq_zero`), these are the remaining clauses of the tilted
theory.

* `TauCeti.PadicTest.hasZariskiDescent_tiltTensorCoeff`: Zariski descent.
* `TauCeti.PadicTest.exists_notMem_forall_map_eq_zero_of_tiltQuotientMap_eq_zero`: local vanishing.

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
  rw [ringToGeneric, Functor.whiskerRight_app]
  exact algToGeneric_app_apply c x

/-- Tilted tensor coefficients have Zariski descent along the generic-fibre functor. -/
theorem hasZariskiDescent_tiltTensorCoeff
    [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]
    (M : ModuleCat.{u} (PreTilt R p)) :
    HasZariskiDescent.{t} (genericRingFunctor (p := p) (R := R))
      ((tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  -- the `Ext` groups over categories of elements only enter the proof
  have (X : PadicTest p R ⥤ Type (u + 1)) : HasExt (X.Elements ⥤ AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  refine HasPartitions.hasZariskiDescent.{t, _, u, u, u, u + 1}
    (hasPartitions_tiltTensorCoeff M).ulift ringToGeneric
    (fun c x y h ↦ c.algebraMap_genericRing_injective
      ((ringToGeneric_app_apply c x).symm.trans (h.trans (ringToGeneric_app_apply c y)))) ?_
  intro c a b
  let f := algebraMap c.ProdRing c.GenericRing
  let a₀ := (IsLocalization.Away.sec (S := c.GenericRing) (p : c.ProdRing) a).1
  let b₀ := (IsLocalization.Away.sec (S := c.GenericRing) (p : c.ProdRing) b).1
  have ha : Associated a (f a₀) :=
    (IsLocalization.Away.associated_sec_fst (S := c.GenericRing) (p : c.ProdRing) a).symm
  have hb : Associated b (f b₀) :=
    (IsLocalization.Away.associated_sec_fst (S := c.GenericRing) (p : c.ProdRing) b).symm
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
theorem exists_notMem_forall_map_eq_zero_of_tiltQuotientMap_eq_zero (c : PadicTest p R)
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
  · -- the map of `tiltTensorCoeff M` along `f` is `(c.tiltAlgHom f).toLinearMap.rTensor M` by
    -- definition, which is the map in `h`
    exact h ⟨d, f⟩ hf

end TauCeti.PadicTest
