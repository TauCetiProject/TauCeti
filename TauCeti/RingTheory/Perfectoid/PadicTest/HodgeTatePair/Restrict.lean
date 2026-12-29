/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.PairAlg

/-!
# Restriction of cohomology from `p`-adic tests to Hodge–Tate pairs

Let `ρ : k →+* B_R` and `ψ = θ ∘ ρ : k →+* R[1/p]`. For a functor `N` from `k`-algebras to
abelian groups, *restriction to pairs* (`TauCeti.PadicTest.HodgeTatePair.restrictToPairs`) pulls a
class of `Hⁿ(S ↦ N(T), T)` on `p`-adic tests back along the natural projection `B_{S,M} → T`
(`TauCeti.PadicTest.HodgeTatePair.pairAlgToGeneric`) to the total cohomology of
`(S, M) ↦ N(B_{S,M})` on Hodge–Tate pairs, the target of the Hodge–Tate map
`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap` for `B = pairAlg`.

When restriction is bijective in every degree
(`TauCeti.PadicTest.HodgeTatePair.PairRestrictBijective`), it is injective
(`TauCeti.PadicTest.HodgeTatePair.PairRestrictBijective.restrictToPairs_injective`) and every
value of the Hodge–Tate map on a class of degree `q` is the restriction of a class of degree
`q + h` on tests
(`TauCeti.PadicTest.HodgeTatePair.PairRestrictBijective.exists_hodgeTateMap_eq`).

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.pairAlgToGeneric`: the natural projection `B_{S,M} → T`, onto
  (`pairAlgToGeneric_app_surjective`) with nilpotent kernel
  (`isNilpotent_ker_pairAlgToGeneric_app`).
* `TauCeti.PadicTest.HodgeTatePair.restrictComparison`,
  `TauCeti.PadicTest.HodgeTatePair.restrictToPairs`: restriction to pairs, in one degree and into
  total cohomology.
* `TauCeti.PadicTest.HodgeTatePair.PairRestrictBijective`: restriction is bijective in every degree.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.restrictToPairs_eq_totalExtComparison`: restriction to pairs is
  the comparison map of total cohomology along the forgetful functor from pairs to tests.
* `TauCeti.PadicTest.HodgeTatePair.PairRestrictBijective.restrictToPairs_injective`,
  `TauCeti.PadicTest.HodgeTatePair.PairRestrictBijective.exists_hodgeTateMap_eq`: injectivity of
  restriction, and the Hodge–Tate map factors through it.

## References

* B. Bhatt, *The Hodge–Tate decomposition via perfectoid spaces*, Arizona Winter School notes
  (2017), §3.4.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/Map.lean`
(`New.Variety.HodgeTatePair.toGeneric`, `New.Variety.restrictToPairs`,
`New.Variety.PairRestrictBijective`, `New.Variety.PairRestrictBijective.restrictToPairs_injective`,
`New.Variety.PairRestrictBijective.exists_hodgeTateMap_eq`). There the base is `O_C` and `k` lies
in an algebraic closure of `ℚ_p`.
-/

public section

noncomputable section

universe t t' w u

open CategoryTheory Abelian Ideal WittVector

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]

namespace HodgeTatePair

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
  (ρ : k →+* fontaineThickening R p 2)

/-- The natural projection `B_{S,M} → T` of `k`-algebras. -/
def pairAlgToGeneric :
    pairAlg hker hτ ρ ⟶
      forgetTest p R ⋙ genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) where
  app P :=
    let : Algebra k P.pairRing := (pairRingAlgebraMap ρ P).toAlgebra
    letI : Algebra k ((forgetTest p R).obj P).GenericRing :=
      (P.test.genericStructureMap.comp
        ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).toAlgebra
    CommAlgCat.ofHom
      { P.pairRingToGeneric with commutes' := fun t ↦ pairRingToGeneric_pairRingAlgebraMap ρ P t }
  naturality {P Q} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact pairRingToGeneric_pairRingMap hker hτ f x

/-- On elements, `pairAlgToGeneric` is `pairRingToGeneric`. -/
@[simp]
theorem pairAlgToGeneric_app_apply (P : HodgeTatePair p R) (x : P.pairRing) :
    CommAlgCat.Hom.hom (B := (genericAlgFunctor
        ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj ((forgetTest p R).obj P))
      ((pairAlgToGeneric hker hτ ρ).app P) x = P.pairRingToGeneric x :=
  (rfl)

/-- The projection `B_{S,M} → T` is onto. -/
theorem pairAlgToGeneric_app_surjective (P : HodgeTatePair p R) :
    Function.Surjective ((pairAlgToGeneric hker hτ ρ).app P).hom := fun y ↦ by
  obtain ⟨x, hx⟩ := P.pairRingToGeneric_surjective y
  exact ⟨x, (pairAlgToGeneric_app_apply hker hτ ρ P x).trans hx⟩

/-- The kernel of the projection `B_{S,M} → T` is a nilpotent ideal: its square is zero. -/
theorem isNilpotent_ker_pairAlgToGeneric_app (P : HodgeTatePair p R) :
    IsNilpotent (RingHom.ker ((pairAlgToGeneric hker hτ ρ).app P).hom.toRingHom) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hx' : P.pairRingToGeneric x = 0 :=
    (pairAlgToGeneric_app_apply hker hτ ρ P x).symm.trans hx
  have hy' : P.pairRingToGeneric y = 0 :=
    (pairAlgToGeneric_app_apply hker hτ ρ P y).symm.trans hy
  have h := Ideal.mul_mem_mul (RingHom.mem_ker.2 hx') (RingHom.mem_ker.2 hy')
  rw [← pow_two, P.ker_pairRingToGeneric_sq_eq_bot] at h
  exact h

variable [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- The comparison map `Hⁿ(S ↦ N(T), T) → Hⁿ((S, M) ↦ N(B_{S,M}), T)` from `p`-adic tests to
Hodge–Tate pairs, pulling back along `B_{S,M} → T`. -/
def restrictComparison (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    Ext.{t} (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙ N)
        (PadicTest.genericAddCommGrp p R) n →+
      Ext.{w} (pairAlg hker hτ ρ ⋙ N) (genericAddCommGrp p R) n :=
  Functor.extComparison (F := PadicTest.genericAddCommGrp p R) (F' := genericAddCommGrp p R)
    (N := genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙ N)
    (forgetTest p R) (𝟙 _) (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) N) n

/-- `restrictComparison` is `Functor.extComparison` along `forgetTest`, for the map of
coefficients induced by `pairAlgToGeneric`. -/
theorem restrictComparison_def (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    restrictComparison.{t, w} hker hτ ρ N n =
      Functor.extComparison (F := PadicTest.genericAddCommGrp p R) (F' := genericAddCommGrp p R)
        (N := genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙ N)
        (forgetTest p R) (𝟙 _) (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) N) n :=
  (rfl)

/-- *Restriction to pairs* in degree `n`: `restrictComparison`, followed by the inclusion of
degree `n` into the total cohomology of `(S, M) ↦ N(B_{S,M})` on Hodge–Tate pairs. -/
def restrictToPairs (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    Ext.{t} (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙ N)
        (PadicTest.genericAddCommGrp p R) n →+
      TotalExt.{w} (pairAlg hker hτ ρ ⋙ N) (genericAddCommGrp p R) :=
  (DirectSum.of _ n).comp (restrictComparison hker hτ ρ N n)

/-- `restrictToPairs` is `restrictComparison` in degree `n`. -/
theorem restrictToPairs_apply (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (x : Ext.{t} (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙ N)
      (PadicTest.genericAddCommGrp p R) n) :
    restrictToPairs.{t, w} hker hτ ρ N n x =
      DirectSum.of _ n (restrictComparison hker hτ ρ N n x) :=
  (rfl)

/-- `restrictToPairs` is the comparison map of total cohomology along the forgetful functor
`(S, M) ↦ S` and the projections `B_{S,M} → T`. -/
theorem restrictToPairs_eq_totalExtComparison (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (x : Ext.{t} (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙ N)
      (PadicTest.genericAddCommGrp p R) n) :
    restrictToPairs.{t, w} hker hτ ρ N n x =
      Functor.totalExtComparison (F := PadicTest.genericAddCommGrp p R)
        (F' := genericAddCommGrp p R)
        (N := genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙ N)
        (forgetTest p R) (𝟙 _) (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) N)
        (DirectSum.of _ n x) := by
  rw [restrictToPairs_apply, restrictComparison_def]
  exact (Functor.totalExtComparison_of _ _ _ x).symm

/-- Restriction to pairs is bijective on the cohomology of `N` in every degree. -/
def PairRestrictBijective (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) : Prop :=
  ∀ n, Function.Bijective (restrictComparison.{t, w} hker hτ ρ N n)

/-- `PairRestrictBijective` unfolded: restriction is bijective in every degree. -/
theorem pairRestrictBijective_iff (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) :
    PairRestrictBijective.{t, w} hker hτ ρ N ↔
      ∀ n, Function.Bijective (restrictComparison.{t, w} hker hτ ρ N n) :=
  Iff.rfl

variable {hker hτ ρ}

/-- If restriction to pairs is bijective in every degree, the map to total cohomology on pairs is
injective in every degree. -/
theorem PairRestrictBijective.restrictToPairs_injective
    {N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (hN : PairRestrictBijective hker hτ ρ N) (n : ℕ) :
    Function.Injective (restrictToPairs.{t, w} hker hτ ρ N n) :=
  (DirectSum.of_injective n).comp (hN n).injective

/-- If restriction to pairs is bijective in every degree, the Hodge–Tate map sends a Hodge class
of degree `q` to the restriction of a class of degree `q + h` on `p`-adic tests. -/
theorem PairRestrictBijective.exists_hodgeTateMap_eq
    [HasExt.{t'} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
    {N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (hN : PairRestrictBijective hker hτ ρ N)
    (h q : ℕ)
    (x : Ext.{t'} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    ∃ y, hodgeTateMap.{t', w} ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)
      (pairAlgToSqZero hker hτ ρ) N h q x = restrictToPairs.{t, w} hker hτ ρ N (q + h) y := by
  obtain ⟨e, he⟩ := exists_hodgeTateMap_eq_directSumOf.{t', w}
    ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) (pairAlgToSqZero hker hτ ρ) N h q x
  obtain ⟨y, hy⟩ := (hN (q + h)).surjective e
  exact ⟨y, by rw [he, restrictToPairs_apply, hy]⟩

end HodgeTatePair

end TauCeti.PadicTest
