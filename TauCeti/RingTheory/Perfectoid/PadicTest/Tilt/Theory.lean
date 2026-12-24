/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.AlmostDescent.Acyclic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.ZariskiDescent

/-!
# The tilted coefficient theory

Let `M` be a module over `O♭ = PreTilt R p`. `TauCeti.PadicTest.IsTiltTheory M` collects the
properties of the tilted coefficients `S ↦ S♭ ⊗ M` along the generic-fibre functor that the
primitive comparison uses: prime torsion, Zariski descent, and, for an ideal of the generic ring,
surjectivity of restriction to the sieve of maps killing it together with local support of
sections vanishing on the sieve. Acyclicity on perfect algebras gives the last two properties, so
almost descent makes `N ⊗ 𝔪` a tilted theory for every module `N` killed by a choice of `p♭`.

* `TauCeti.PadicTest.IsTiltTheory`: the tilted theory.
* `TauCeti.PadicTest.isTiltTheory_of_isTiltAcyclic`: a theory from acyclicity on perfect algebras.
* `TauCeti.PadicTest.isTiltTheory_almostCoeff`: almost coefficients form a tilted theory.
* `TauCeti.PadicTest.tiltAlmostCoeff_surjective_restriction_and_local_support`: the support
  statement for almost coefficients.

## Provenance

Adapted from `New.Variety.tiltTheory_supp` and `New.Variety.tiltTheory` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t t' s

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian
open IsLocalRing
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Perfectoid.IsIntegralPerfectoid p R]

local notation "B" => PreTilt R p

variable [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
  [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]
  [HasExt.{s} (PerfectAlgCat p (PreTilt R p) ⥤ AddCommGrpCat.{u})]

section Theory

variable [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]

local notation "F[" M "]" => tilt (p := p) (R := R) ⋙ tensorCoeffOnTilt M

/-- The tilted coefficient theory along the generic fibre. The Zariski descent clause
uses lifted coefficient groups so that it applies to set-valued functors in the universe of
the category of tests. -/
structure IsTiltTheory (M : ModuleCat.{u} B) : Prop where
  /-- The prime annihilates every tilted coefficient group. -/
  prime_smul_eq_zero (c : PadicTest p R) (x : (F[M]).obj c) : p • x = 0
  /-- The coefficient functor has Zariski descent along the generic fibre. -/
  zariskiDescent : HasZariskiDescent.{t'} (genericRingFunctor (p := p) (R := R))
    (F[M] ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
  /-- Restriction to the maps of tests killing a generic-fibre ideal is surjective. -/
  restrict_surjective (c : PadicTest p R) (I : Ideal c.GenericRing) (n : ℕ) :
    let S := killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I
    Function.Surjective ((Ext.mk₀ (Functor.whiskerRight S.ι AddCommGrpCat.free)).precomp
      F[M] (zero_add n))
  /-- A section killed on a closed locus vanishes locally at each point of that locus. -/
  dies_near (c : PadicTest p R) (I : Ideal c.GenericRing) (x : (F[M]).obj c)
    (hx : ∀ (d : PadicTest p R) (f : c ⟶ d),
      f ∈ (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d →
        (F[M]).map f x = 0)
    (m : Ideal c.GenericRing) (hm : m.IsMaximal) (hIm : I ≤ m) :
    ∃ r : c.GenericRing, r ∉ m ∧ ∀ (d : PadicTest p R) (f : c ⟶ d),
      IsUnit (c.genericRingMap f r) → (F[M]).map f x = 0

omit [IsDomain B] [ValuationRing B] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [HasExt.{s} (PerfectAlgCat p (PreTilt R p) ⥤ AddCommGrpCat.{u})] in
/-- Acyclicity on perfect algebras supplies the closed-locus properties of tilted coefficients.
Together with Zariski descent and prime torsion these form the tilted theory. -/
theorem isTiltTheory_of_isTiltAcyclic
    [∀ X : PadicTest p R ⥤ Type (u + 1), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{u + 1})]
    (M : ModuleCat.{u} B)
    (hacyclic : ∀ (A : CommAlgCat.{u} B), PerfectRing A p →
      IsTiltAcyclic.{u, t, t'} (tensorCoeffOnTilt M) A) : IsTiltTheory.{u, t'} M where
  prime_smul_eq_zero := nsmul_tiltTensorCoeff_eq_zero M
  zariskiDescent := hasZariskiDescent_tiltTensorCoeff M
  restrict_surjective c I :=
    (c.tiltTensorCoeff_support I M
      (hacyclic _ (c.perfectRing_quotient_tiltNearZeros I))).1
  dies_near c I x hx m hm hIm :=
    c.exists_notMem_of_tiltNearZerosQuotientMap_eq_zero M I m hm hIm x
      ((c.tiltTensorCoeff_support I M
        (hacyclic _ (c.perfectRing_quotient_tiltNearZeros I))).2 x hx)

/-- Tensoring a module killed by a choice of p♭ with the maximal ideal gives a tilted
coefficient theory. -/
theorem isTiltTheory_almostCoeff
    [∀ X : PadicTest p R ⥤ Type (u + 1), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{u + 1})]
    (N : ModuleCat.{u} B) {t₀ : B} (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0) (hfg : ¬ (maximalIdeal B).FG)
    (hrad : ∀ t : B, t ≠ 0 → maximalIdeal B ≤ (Ideal.span {t}).radical) :
    IsTiltTheory.{u, t'} (ModuleCat.of B (N ⊗[B] maximalIdeal B)) :=
  isTiltTheory_of_isTiltAcyclic _ fun A hA ↦ by
    let _ : PerfectRing A p := hA
    exact isTiltAcyclic_almostCoeff N ht₀ hnt hN hfg hrad A

end Theory

/-- Restriction to a quotient sieve in the generic fibre is surjective on almost cohomology
in every degree. A section that vanishes on the sieve vanishes on a neighborhood of each
maximal ideal containing the defining ideal. -/
theorem tiltAlmostCoeff_surjective_restriction_and_local_support
    (N : ModuleCat.{u} B)
    {t₀ : B} (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0) (hfg : ¬ (maximalIdeal B).FG)
    (hrad : ∀ t : B, t ≠ 0 → maximalIdeal B ≤ (Ideal.span {t}).radical)
    (c : PadicTest p R) (I : Ideal c.GenericRing) :
    let M := ModuleCat.of B (N ⊗[B] maximalIdeal B)
    let S := killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I
    (∀ n : ℕ, Function.Surjective ((Ext.mk₀ (Functor.whiskerRight S.ι AddCommGrpCat.free)).precomp
        (tilt ⋙ tensorCoeffOnTilt M) (zero_add n))) ∧
      ∀ x : (tilt ⋙ tensorCoeffOnTilt M).obj c,
        (∀ (d : PadicTest p R) (f : c ⟶ d), f ∈ S.obj d →
          (tilt ⋙ tensorCoeffOnTilt M).map f x = 0) →
        ∀ m : Ideal c.GenericRing, m.IsMaximal → I ≤ m →
          ∃ r : c.GenericRing, r ∉ m ∧ ∀ (d : PadicTest p R) (f : c ⟶ d),
            IsUnit (c.genericRingMap f r) → (tilt ⋙ tensorCoeffOnTilt M).map f x = 0 := by
  let M := ModuleCat.of B (N ⊗[B] maximalIdeal B)
  let A := CommAlgCat.of B (c.TiltRing ⧸ c.tiltNearZeros I)
  have : PerfectRing A p := c.perfectRing_quotient_tiltNearZeros I
  have hA : IsTiltAcyclic.{u, t, t'} (tensorCoeffOnTilt M) A :=
    isTiltAcyclic_almostCoeff N ht₀ hnt hN hfg hrad A
  obtain ⟨hsurj, hzero⟩ := c.tiltTensorCoeff_support I M hA
  exact ⟨hsurj, fun x hx m hm hIm ↦
    c.exists_notMem_of_tiltNearZerosQuotientMap_eq_zero M I m hm hIm x (hzero x hx)⟩

end TauCeti.PadicTest
