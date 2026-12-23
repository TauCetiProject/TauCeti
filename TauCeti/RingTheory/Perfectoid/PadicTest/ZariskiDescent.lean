/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.PartitionDescent
public import TauCeti.RingTheory.Perfectoid.PadicTest.Partitions

/-!
# Zariski descent for the generic rings of `p`-adic tests

The coefficients `S ↦ T = S[1/p]` on `p`-adic tests have partitions along the rings `S` of the
tests (`TauCeti.PadicTest.hasPartitions_genericAddCommGrp`): a test is cut along an idempotent
of `S`, and `S[1/p]` of a product is the product of the `S_i[1/p]`. An element of `T` is a unit
multiple of an element of `S`, and `S` is a test ring, so any two elements of `T` become comparable
for divisibility after splitting along an idempotent of `S`
(`TauCeti.PadicTest.exists_isIdempotentElem_dvd_mul_genericRing`). Hence, for any functor `Θ` to
`p`-adic tests, coefficients with partitions along the rings of the tests `Θ c` have Zariski
descent for their rings `T`, with any `k`-algebra structure
(`TauCeti.PadicTest.hasZariskiDescent_genericAlgFunctor`); in particular `S ↦ S[1/p]` does
(`TauCeti.PadicTest.hasZariskiDescent_genericAddCommGrp`).

## Main results

* `TauCeti.PadicTest.hasPartitions_genericAddCommGrp`: `S ↦ S[1/p]` has partitions along
  `PadicTest.ringFunctor`.
* `TauCeti.PadicTest.hasZariskiDescent_genericAlgFunctor`: Zariski descent for the rings `T` from
  partitions along the rings `S`, for any functor to `p`-adic tests.
* `TauCeti.PadicTest.hasZariskiDescent_genericAddCommGrp`: `S ↦ S[1/p]`, raised to the universe
  of the category of tests, has Zariski descent for the rings `S[1/p]` of
  `PadicTest.genericAlgFunctor ψ`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`: declaration
  `New.Variety.hasZariskiDescent_genericOver`; and file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: declaration
  `New.Variety.hasPartitions_genericCoeff`. There the partitions come from the period rings; here
  they come from `TauCeti.PadicTest.bijective_prod_genericRing`.
-/

public section

noncomputable section

universe t t' w u u' v'

open CategoryTheory Abelian

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

variable (p R) in
/-- The generic rings `S ↦ S[1/p]` of `p`-adic tests have partitions along the rings `S`. -/
theorem hasPartitions_genericAddCommGrp :
    HasPartitions (ringFunctor (p := p) (R := R)) (genericAddCommGrp p R) where
  exists_quotient {c e} he h1 := c.exists_quotient e he h1
  bijective_prod _ _ hπ := bijective_prod_genericRing _ _ hπ

/-- Any two elements of the generic ring `S[1/p]` of a `p`-adic test become comparable for
divisibility after splitting along an idempotent `e` of `S`: they are unit multiples of elements of
`S`, which is a test ring. -/
theorem exists_isIdempotentElem_dvd_mul_genericRing (c : PadicTest p R) (x y : c.GenericRing) :
    ∃ e : c.ProdRing, IsIdempotentElem e ∧
      x ∣ algebraMap c.ProdRing c.GenericRing e * y ∧
      y ∣ (1 - algebraMap c.ProdRing c.GenericRing e) * x := by
  let M := Submonoid.powers (p : c.ProdRing)
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, t⟩, hy⟩ := IsLocalization.surj M y
  have hx : Associated x (algebraMap _ c.GenericRing a) :=
    ⟨(IsLocalization.map_units c.GenericRing s).unit, hx⟩
  have hy : Associated y (algebraMap _ c.GenericRing b) :=
    ⟨(IsLocalization.map_units c.GenericRing t).unit, hy⟩
  obtain ⟨e, he, hab, hba⟩ := IsTestRing.exists_isIdempotentElem_dvd_mul a b
  refine ⟨e, he, ?_, ?_⟩
  · rw [hx.dvd_iff_dvd_left, (hy.mul_left _).dvd_iff_dvd_right, ← map_mul]
    exact map_dvd _ hab
  · rw [hy.dvd_iff_dvd_left, (hx.mul_left _).dvd_iff_dvd_right,
      ← map_one (algebraMap c.ProdRing c.GenericRing), ← map_sub, ← map_mul]
    exact map_dvd _ hba

variable {k : Type u} [CommRing k]

/-- The localization maps `S → S[1/p]`, as a map from `PadicTest.ringFunctor` to the rings of
`genericAlgFunctor ψ`. -/
-- Exposed so that its components are, by definition, the localization maps `S → S[1/p]`: this is
-- what `HasPartitions.hasZariskiDescent` asks about on pairs as well as on tests.
@[expose]
def ringToGenericAlg (ψ : k →+* Localization.Away (p : R)) :
    ringFunctor (p := p) (R := R) ⟶
      genericAlgFunctor ψ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} where
  app c := CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)
  naturality c d f := by
    ext x
    exact (genericRingMap_algebraMap (c := c) f x).symm

/-- On elements, `ringToGenericAlg ψ` is the localization map `S → S[1/p]`. -/
theorem ringToGenericAlg_app_apply (ψ : k →+* Localization.Away (p : R)) (c : PadicTest p R)
    (x : c.ProdRing) :
    ((ringToGenericAlg ψ).app c).hom x = algebraMap c.ProdRing c.GenericRing x :=
  (rfl)

/-- **Zariski descent for the generic rings of `p`-adic tests** (PadicComparison 6.1 (a)). For a
functor `Θ` from `C` to `p`-adic tests, a coefficient functor on `C` with partitions along the
rings `S` of the tests `Θ c` has Zariski descent for their generic rings `T = S[1/p]`: `S → T` is
injective, and two elements of `T` are comparable after splitting along an idempotent of `S`. -/
theorem hasZariskiDescent_genericAlgFunctor {C : Type u'} [Category.{v'} C]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u' v' w})]
    [∀ X : C ⥤ Type (max u' v' w), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{max u' v' w})]
    (Θ : C ⥤ PadicTest p R) (ψ : k →+* Localization.Away (p : R))
    {F : C ⥤ AddCommGrpCat.{max u' v' w}} (hF : HasPartitions (Θ ⋙ ringFunctor) F) :
    HasZariskiDescent.{t} (Θ ⋙ genericAlgFunctor ψ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
      F :=
  hF.hasZariskiDescent (Θ.whiskerLeft (ringToGenericAlg ψ))
    (fun c ↦ (Θ.obj c).algebraMap_genericRing_injective)
    fun c x y ↦ exists_isIdempotentElem_dvd_mul_genericRing (Θ.obj c) x y

/-- **Zariski descent for the generic rings of `p`-adic tests.** The coefficients `S ↦ S[1/p]`,
raised to the universe of the category of tests, have Zariski descent for the rings `S[1/p]`. -/
theorem hasZariskiDescent_genericAddCommGrp (ψ : k →+* Localization.Away (p : R))
    [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]
    [∀ X : PadicTest p R ⥤ Type (u + 1), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{u + 1})] :
    HasZariskiDescent.{t} (genericAlgFunctor ψ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
      (genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  hasZariskiDescent_genericAlgFunctor.{t, t', u, u, u + 1, u} (𝟭 _) ψ
    (hasPartitions_genericAddCommGrp p R).ulift

end TauCeti.PadicTest
