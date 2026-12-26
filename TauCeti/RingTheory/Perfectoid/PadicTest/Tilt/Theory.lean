/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.AlmostDescent.Acyclic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.ZariskiDescent
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Support

/-!
# The tilted coefficient theory

Let `M` be a module over `O♭ = PreTilt R p`. `TauCeti.PadicTest.IsTiltTheory M` collects the
properties of the tilted coefficients `S ↦ S♭ ⊗ M` along the generic-fibre functor that the
primitive comparison uses: prime torsion, Zariski descent, and, for an ideal of the generic ring,
surjectivity of restriction to the sieve of maps killing it together with local support of
sections vanishing on the sieve. Acyclicity on perfect algebras gives the last two properties, so
almost descent makes `N ⊗ 𝔪` a tilted theory for every module `N` killed by a choice of `p♭`.
For this, `O♭` is a valuation domain whose maximal ideal `𝔪` lies in the radical of `(p♭)`, and
the chosen `p♭` is nonzero.

* `TauCeti.PadicTest.IsTiltTheory`: the tilted theory.
* `TauCeti.PadicTest.isTiltTheory_of_isTiltAcyclic`: a theory from acyclicity on perfect algebras.
* `TauCeti.PadicTest.isTiltTheory_almostCoeff`: almost coefficients form a tilted theory.

## Provenance

Adapted from `New.Variety.tiltTheory_supp` and `New.Variety.tiltTheory` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t t'

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian
open IsLocalRing
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Perfectoid.IsIntegralPerfectoid p R]

local notation "B" => PreTilt R p

variable [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
  [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]

section Theory

variable [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]

local notation "F[" M "]" => tiltTensorCoeff (p := p) (R := R) M ⋙ forget₂ _ AddCommGrpCat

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
  exists_notMem_forall_map_eq_zero (c : PadicTest p R) (I : Ideal c.GenericRing) (x : (F[M]).obj c)
    (hx : ∀ (d : PadicTest p R) (f : c ⟶ d),
      f ∈ (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d →
        (F[M]).map f x = 0)
    (m : Ideal c.GenericRing) (hm : m.IsMaximal) (hIm : I ≤ m) :
    ∃ r : c.GenericRing, r ∉ m ∧ ∀ (d : PadicTest p R) (f : c ⟶ d),
      IsUnit (c.genericRingMap f r) → (F[M]).map f x = 0

omit [IsDomain B] [ValuationRing B] in
/-- Acyclicity on perfect algebras supplies the closed-locus properties of tilted coefficients.
Together with Zariski descent and prime torsion these form the tilted theory. -/
theorem isTiltTheory_of_isTiltAcyclic
    [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})] (M : ModuleCat.{u} B)
    (hacyclic : ∀ (A : CommAlgCat.{u} B), PerfectRing A p →
      IsTiltAcyclic.{u, t, t'} (CommAlgCat.tensorModule B M ⋙ forget₂ _ AddCommGrpCat) A) :
    IsTiltTheory.{u, t'} M where
  prime_smul_eq_zero := nsmul_tiltTensorCoeff_eq_zero M
  zariskiDescent := hasZariskiDescent_tiltTensorCoeff M
  restrict_surjective c I :=
    c.precomp_whiskerRight_ι_surjective_tiltTensorCoeff I M
      (hacyclic _ (c.perfectRing_quotient_tiltNearZeros I))
  exists_notMem_forall_map_eq_zero c I x hx m hm hIm :=
    -- the map of `tiltTensorCoeff M` along `c.tiltQuotientMap I` is `rTensor M` of the quotient
    -- map by definition, unfolding `tensorModule`, `forget₂` and `AlgebraTensorModule.rTensor`
    c.exists_notMem_forall_map_eq_zero_of_tiltQuotientMap_eq_zero M I m hm hIm x
      (c.map_tiltQuotientMap_eq_zero_of_forall_mem_killingMaps I M
        (hacyclic _ (c.perfectRing_quotient_tiltNearZeros I)) x hx)

/-- Tensoring a module killed by a nonzero choice `t₀` of `p♭` with the maximal ideal `𝔪` gives a
tilted coefficient theory, when `𝔪` lies in the radical of `(t₀)` in the valuation domain
`O♭`. -/
theorem isTiltTheory_almostCoeff (N : ModuleCat.{u} B) {t₀ : B}
    (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0)
    (hrad : maximalIdeal B ≤ (Ideal.span {t₀}).radical) :
    IsTiltTheory.{u, t'} (ModuleCat.of B (N ⊗[B] maximalIdeal B)) :=
  let _ := HasExt.standard (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})
  isTiltTheory_of_isTiltAcyclic _ fun A hA ↦ by
    let _ : PerfectRing A p := hA
    exact isTiltAcyclic_almostCoeff N ht₀ hnt hN hrad A

end Theory

end TauCeti.PadicTest
