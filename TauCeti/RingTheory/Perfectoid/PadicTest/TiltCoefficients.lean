/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TestRing
public import TauCeti.RingTheory.Perfectoid.PadicTest.Partitions
public import TauCeti.RingTheory.Perfectoid.PadicTest.NearZeros
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
import TauCeti.CategoryTheory.Subfunctor.Representable
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tensor coefficients and the perfect quotient of a tilted test

Adapted from `New.Variety.almostCoeff` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` and
`New.Variety.genericTestOver`, `New.Variety.tiltTheory_supp`, and `New.Variety.tiltTheory` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The generic fibre `S[1/p]` of a `p`-adic test is a test algebra over a ring mapping to
`R[1/p]`. -/
noncomputable def genericTestOver {k : Type u} [CommRing k]
    (ψ : k →+* Localization.Away (p : R)) : PadicTest p R ⥤ TestRingOver.{u} k :=
  ObjectProperty.lift _ (genericAlgFunctor ψ) fun c ↦
    (CommAlgCat.isTestRing_iff _ _).2 (inferInstanceAs (IsTestRing c.GenericRing))

/-- The generic-fibre ring functor on `p`-adic tests. -/
noncomputable abbrev genericRingFunctor : PadicTest p R ⥤ CommRingCat.{u} where
  obj c := CommRingCat.of c.GenericRing
  map {c _d} f := CommRingCat.ofHom (c.genericRingMap f).toRingHom
  map_id c := CommRingCat.hom_ext (congrArg AlgHom.toRingHom (genericRingMap_id (c := c)))
  map_comp f g := CommRingCat.hom_ext (congrArg AlgHom.toRingHom (genericRingMap_comp (c := _) f g))

/-- The generic fibre `S[1/p]` of a `p`-adic test as an object of the category of test rings. -/
@[expose]
noncomputable def genericTest : PadicTest p R ⥤ TestRingCat.{u} :=
  ObjectProperty.lift _ genericRingFunctor fun c ↦
    (CommRingCat.isTestRing_iff _).2 (inferInstanceAs (IsTestRing c.GenericRing))

/-- The underlying module of the tilt of a test. -/
noncomputable abbrev tiltModule [Fact ¬IsUnit (p : R)] :
    PadicTest p R ⥤ ModuleCat.{u} (PreTilt R p) :=
  tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) (AlgCat.{u} (PreTilt R p)) ⋙
    forget₂ (AlgCat.{u} (PreTilt R p)) (ModuleCat.{u} (PreTilt R p))

/-- Tensoring the tilt of a test with a fixed module gives a module-valued coefficient functor. -/
noncomputable abbrev tiltTensorCoeff [Fact ¬IsUnit (p : R)]
    (M : ModuleCat.{u} (PreTilt R p)) : PadicTest p R ⥤ ModuleCat.{u} (PreTilt R p) :=
  tiltModule ⋙ MonoidalCategory.tensorRight M

/-- Almost coefficients on the tilts of tests are obtained by tensoring with `N ⊗ 𝔪`, where
`𝔪` is the maximal ideal of the base tilt. -/
noncomputable abbrev tiltAlmostCoeff [Fact ¬IsUnit (p : R)] [IsLocalRing (PreTilt R p)]
    (N : ModuleCat.{u} (PreTilt R p)) : PadicTest p R ⥤ ModuleCat.{u} (PreTilt R p) :=
  tiltTensorCoeff (ModuleCat.of (PreTilt R p)
    (N ⊗[PreTilt R p] IsLocalRing.maximalIdeal (PreTilt R p)))

/-- Tensor coefficients on tilted tests carry partitions to binary products. -/
theorem hasPartitions_tiltTensorCoeff [Fact ¬IsUnit (p : R)]
    (M : ModuleCat.{u} (PreTilt R p)) :
    HasPartitions (ringFunctor (p := p) (R := R))
      (tiltTensorCoeff M ⋙ forget₂ (ModuleCat.{u} (PreTilt R p)) AddCommGrpCat.{u}) := by
  have h : HasPartitions (ringFunctor (p := p) (R := R))
      (tiltModule ⋙ forget₂ (ModuleCat.{u} (PreTilt R p)) AddCommGrpCat.{u}) :=
    hasPartitions_tilt p R
  exact h.of_moduleCat_comp (MonoidalCategory.tensorRight M)

variable (c : PadicTest p R) [Fact ¬IsUnit (p : R)]

/-- The maps from a test whose generic-fibre maps kill an ideal form the functor of points of
the quotient of its tilt by the corresponding near-zero ideal. -/
noncomputable def killingMapsIsoTiltQuotient [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) :
    (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).toFunctor ≅
      tilt ⋙ coyoneda.obj (Opposite.op
        (CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I))) := by
  let B := PreTilt R p
  let q : (tilt (p := p) (R := R)).obj c ⟶ CommAlgCat.of B (c.TiltRing ⧸ c.tiltNearZeros I) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ B (c.tiltNearZeros I))
  let S := killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I
  have hkill_iff {d : PadicTest p R} (f : c ⟶ d) :
      f ∈ S.obj d ↔ I ≤ RingHom.ker (c.genericRingMap f).toRingHom :=
    (mem_killingMaps_iff (ι := genericRingFunctor (p := p) (R := R)) I f).trans
      (Ideal.map_eq_bot_iff_le_ker (c.genericRingMap f).toRingHom)
  have h_mem {d : PadicTest p R} (f : c ⟶ d)
      (g : CommAlgCat.of B (c.TiltRing ⧸ c.tiltNearZeros I) ⟶ tilt.obj d)
      (h : q ≫ g = tilt.map f) : f ∈ S.obj d := by
    apply (hkill_iff f).2
    apply (c.tiltNearZeros_le_ker_iff I f).mp
    intro x hx
    have h_apply : g.hom (Ideal.Quotient.mk (c.tiltNearZeros I) x) = c.tiltAlgHom f x :=
      ConcreteCategory.congr_hom h x
    exact (c.tiltAlgHom_apply f x).symm.trans (h_apply.symm.trans
      ((congrArg g.hom (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero g.hom)))
  have h_factor {d : PadicTest p R} (f : c ⟶ d) (hf : f ∈ S.obj d) :
      ∃! g : CommAlgCat.of B (c.TiltRing ⧸ c.tiltNearZeros I) ⟶ tilt.obj d, q ≫ g = tilt.map f := by
    have hkill : I ≤ RingHom.ker (c.genericRingMap f).toRingHom :=
      (hkill_iff f).1 hf
    let g := (c.homTiltQuotientTiltNearZerosEquiv I d).symm ⟨f, hkill⟩
    refine ⟨CommAlgCat.ofHom g, ?_, ?_⟩
    · ext x
      exact c.homTiltQuotientTiltNearZerosEquiv_symm_apply_mk I ⟨f, hkill⟩ x
    · intro g' hg'
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (ConcreteCategory.congr_hom hg' y).trans
        (c.homTiltQuotientTiltNearZerosEquiv_symm_apply_mk I ⟨f, hkill⟩ y).symm
  exact (S.quotientSieveIso tilt (Functor.CorepresentableBy.coyoneda (Opposite.op c))
    (Functor.CorepresentableBy.coyoneda (Opposite.op _)) q h_factor h_mem).symm

end TauCeti.PadicTest
