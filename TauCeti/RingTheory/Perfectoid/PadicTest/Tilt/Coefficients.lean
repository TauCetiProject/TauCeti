/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Partitions
public import TauCeti.RingTheory.Perfectoid.PadicTest.NearZeros
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
import TauCeti.CategoryTheory.Subfunctor.Representable
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tensor coefficients and the perfect quotient of a tilted test

Let `S` be the ring of a `p`-adic test over `R`, with tilt `S♭`, an algebra over `PreTilt R p`. This
file provides the coefficients on tests used in almost descent and in the primitive period
comparison, and describes the tests on which an ideal of the generic ring `S[1/p]` vanishes.

* `TauCeti.PadicTest.tiltTensorCoeff M` is the coefficient functor `S ↦ S♭ ⊗ M`, and
  `TauCeti.PadicTest.tiltAlmostCoeff N` is `S ↦ S♭ ⊗ (N ⊗ 𝔪)`, for `𝔪` the maximal ideal of
  `PreTilt R p`. Both carry partitions of a test to products
  (`TauCeti.PadicTest.hasPartitions_tiltTensorCoeff`).
* `TauCeti.PadicTest.killingMapsIsoTiltQuotient`: for an ideal `I` of the generic ring of a test
  `c`, the maps of tests `c ⟶ d` whose generic-fibre map kills `I` are the points in `d♭` of the
  perfect quotient `c♭ ⧸ c.tiltNearZeros I`. Under this identification a map `f` corresponds to the
  factorization of its tilt through the quotient
  (`TauCeti.PadicTest.killingMapsIsoTiltQuotient_hom_app_mk`,
  `TauCeti.PadicTest.tiltAlgHom_killingMapsIsoTiltQuotient_inv_app`).

## Provenance

Adapted from `New.Variety.almostCoeff` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` and `New.Variety.tiltTheory_supp` and
`New.Variety.tiltTheory` in `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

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

/-- The quotient map `c.TiltRing → c.TiltRing ⧸ c.tiltNearZeros I`, as a map of algebras over the
tilt of the base. -/
private noncomputable abbrev tiltQuotientMap (I : Ideal c.GenericRing) :
    CommAlgCat.of (PreTilt R p) c.TiltRing ⟶
      CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I))

/-- Factoring `tilt.map f` through the quotient map in `CommAlgCat` is factoring `c.tiltAlgHom f`
through it as a map of algebras. -/
private theorem tiltQuotientMap_comp_eq_iff (I : Ideal c.GenericRing) {d : PadicTest p R}
    (f : c ⟶ d)
    (g : CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I) ⟶
      CommAlgCat.of (PreTilt R p) d.TiltRing) :
    c.tiltQuotientMap I ≫ g = tilt.map f ↔
      g.hom.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)) = c.tiltAlgHom f := by
  rw [tilt_map, CommAlgCat.hom_ext_iff, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom,
    CommAlgCat.hom_ofHom]

omit [Fact ¬IsUnit (p : R)] in
/-- A map of tests kills `I` on generic rings exactly when it lies in `killingMaps`. -/
private theorem mem_killingMaps_genericRingFunctor_iff (I : Ideal c.GenericRing)
    {d : PadicTest p R} (f : c ⟶ d) :
    f ∈ (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d ↔
      I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) :=
  (mem_killingMaps_iff (ι := genericRingFunctor (p := p) (R := R)) I f).trans
    (Ideal.map_eq_bot_iff_le_ker _)

private theorem mem_killingMaps_of_tiltQuotientMap_comp_eq (I : Ideal c.GenericRing)
    {d : PadicTest p R} (f : c ⟶ d)
    (g : CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I) ⟶
      CommAlgCat.of (PreTilt R p) d.TiltRing)
    (h : c.tiltQuotientMap I ≫ g = tilt.map f) :
    f ∈ (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d := by
  rw [mem_killingMaps_genericRingFunctor_iff, ← tiltNearZeros_le_ker_iff, ← coe_tiltAlgHom,
    ← (c.tiltQuotientMap_comp_eq_iff I f g).1 h]
  intro x hx
  rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

private theorem existsUnique_tiltQuotientMap_comp_eq [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) {d : PadicTest p R} (f : c ⟶ d)
    (hf : f ∈ (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d) :
    ∃! g : CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I) ⟶
        CommAlgCat.of (PreTilt R p) d.TiltRing,
      c.tiltQuotientMap I ≫ g = tilt.map f := by
  let g := (c.homTiltQuotientTiltNearZerosEquiv I d).symm
    ⟨f, (c.mem_killingMaps_genericRingFunctor_iff I f).1 hf⟩
  have hg : g.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)) = c.tiltAlgHom f :=
    AlgHom.ext fun x ↦ c.homTiltQuotientTiltNearZerosEquiv_symm_apply_mk I _ x
  refine ⟨CommAlgCat.ofHom g, (c.tiltQuotientMap_comp_eq_iff I f _).2 hg, fun g' hg' ↦ ?_⟩
  exact CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _
    (((c.tiltQuotientMap_comp_eq_iff I f g').1 hg').trans hg.symm))

/-- The maps from a test whose generic-fibre maps kill an ideal form the functor of points of
the quotient of its tilt by the corresponding near-zero ideal. -/
noncomputable def killingMapsIsoTiltQuotient [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) :
    (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).toFunctor ≅
      tilt ⋙ coyoneda.obj (Opposite.op
        (CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I))) :=
  (Subfunctor.quotientSieveIso tilt (Functor.CorepresentableBy.coyoneda (Opposite.op c))
    (Functor.CorepresentableBy.coyoneda (Opposite.op _)) (c.tiltQuotientMap I) _
    (c.existsUnique_tiltQuotientMap_comp_eq I)
    (c.mem_killingMaps_of_tiltQuotientMap_comp_eq I)).symm

private theorem tiltQuotientMap_comp_killingMapsIsoTiltQuotient_hom_app
    [Perfectoid.IsIntegralPerfectoid p R] (I : Ideal c.GenericRing) {d : PadicTest p R}
    (f : (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d) :
    c.tiltQuotientMap I ≫ (c.killingMapsIsoTiltQuotient I).hom.app d f = tilt.map f.val :=
  Subfunctor.quotientSieveIso_inv_app_spec tilt
    (Functor.CorepresentableBy.coyoneda (Opposite.op c))
    (Functor.CorepresentableBy.coyoneda (Opposite.op _)) (c.tiltQuotientMap I) _
    (c.existsUnique_tiltQuotientMap_comp_eq I)
    (c.mem_killingMaps_of_tiltQuotientMap_comp_eq I) d f

/-- The point of the quotient of the tilt corresponding to a map of tests `f` that kills `I` sends
the class of `x` to the image of `x` under the tilt of `f`. -/
@[simp]
theorem killingMapsIsoTiltQuotient_hom_app_mk [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) {d : PadicTest p R}
    (f : (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d) (x : c.TiltRing) :
    CommAlgCat.Hom.hom (A := CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I))
        (B := CommAlgCat.of (PreTilt R p) d.TiltRing)
        (ConcreteCategory.hom
          (X := ↥((killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d))
          (Y := CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I) ⟶
            CommAlgCat.of (PreTilt R p) d.TiltRing)
          ((c.killingMapsIsoTiltQuotient I).hom.app d) f)
        (Ideal.Quotient.mk (c.tiltNearZeros I) x) =
      c.tiltAlgHom f.val x :=
  AlgHom.congr_fun ((c.tiltQuotientMap_comp_eq_iff I f.val _).1
    (c.tiltQuotientMap_comp_killingMapsIsoTiltQuotient_hom_app I f)) x

/-- The map of tests corresponding to a point `g` of the quotient of the tilt has as its tilt the
composite of `g` with the quotient map. -/
@[simp]
theorem tiltAlgHom_killingMapsIsoTiltQuotient_inv_app [Perfectoid.IsIntegralPerfectoid p R]
    (I : Ideal c.GenericRing) {d : PadicTest p R}
    (g : CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I) ⟶
      CommAlgCat.of (PreTilt R p) d.TiltRing) :
    c.tiltAlgHom (ConcreteCategory.hom
        (X := CommAlgCat.of (PreTilt R p) (c.TiltRing ⧸ c.tiltNearZeros I) ⟶
          CommAlgCat.of (PreTilt R p) d.TiltRing)
        (Y := ↥((killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d))
        ((c.killingMapsIsoTiltQuotient I).inv.app d) g).val =
      g.hom.comp (Ideal.Quotient.mkₐ (PreTilt R p) (c.tiltNearZeros I)) := by
  refine ((c.tiltQuotientMap_comp_eq_iff I _ g).1 ?_).symm
  have h : (c.killingMapsIsoTiltQuotient I).hom.app d
      ((c.killingMapsIsoTiltQuotient I).inv.app d g) = g :=
    ConcreteCategory.congr_hom ((c.killingMapsIsoTiltQuotient I).inv_hom_id_app d) g
  rw [← tiltQuotientMap_comp_killingMapsIsoTiltQuotient_hom_app]
  exact congrArg (c.tiltQuotientMap I ≫ ·) h.symm

end TauCeti.PadicTest
