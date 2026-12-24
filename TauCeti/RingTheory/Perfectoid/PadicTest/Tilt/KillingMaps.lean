/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.NearZeros
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Maps of tests killing an ideal of the generic ring

Let `c` be a `p`-adic test over an integral perfectoid ring `R`, with tilt `c♭`, and let `I` be an
ideal of its generic ring. The maps of tests `c ⟶ d` whose generic-fibre map kills `I` are the
points in `d♭` of the perfect quotient `c♭ ⧸ c.tiltNearZeros I`, naturally in `d`. This is the
natural form of `TauCeti.PadicTest.homTiltQuotientTiltNearZerosEquiv`.

* `TauCeti.PadicTest.tiltQuotientMap`: the quotient map `c♭ → c♭ ⧸ c.tiltNearZeros I`.
* `TauCeti.PadicTest.mem_killingMaps_genericRingFunctor_iff`,
  `TauCeti.PadicTest.mem_killingMaps_of_tiltQuotientMap_comp_eq`,
  `TauCeti.PadicTest.existsUnique_tiltQuotientMap_comp_eq`: a map of tests kills `I` exactly when
  its tilt factors through the quotient map, and then it factors uniquely.
* `TauCeti.PadicTest.killingMapsIsoTiltQuotient` is the natural isomorphism.
* `TauCeti.PadicTest.killingMapsIsoTiltQuotient_hom_app_mk` and
  `TauCeti.PadicTest.tiltAlgHom_killingMapsIsoTiltQuotient_inv_app`: under it, a map `f`
  corresponds to the factorization of its tilt through the quotient.

## Provenance

Adapted from `New.Variety.tiltTheory_supp` and `New.Variety.tiltTheory` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  (c : PadicTest p R) [Fact ¬IsUnit (p : R)]

/-- The quotient map `c.TiltRing → c.TiltRing ⧸ c.tiltNearZeros I`, as a map of algebras over the
tilt of the base. -/
noncomputable abbrev tiltQuotientMap (I : Ideal c.GenericRing) :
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
theorem mem_killingMaps_genericRingFunctor_iff (I : Ideal c.GenericRing)
    {d : PadicTest p R} (f : c ⟶ d) :
    f ∈ (killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I).obj d ↔
      I ≤ RingHom.ker (c.genericRingMap f : c.GenericRing →+* d.GenericRing) :=
  (mem_killingMaps_iff (ι := genericRingFunctor (p := p) (R := R)) I f).trans
    (Ideal.map_eq_bot_iff_le_ker _)

/-- A map of tests whose tilt factors through the quotient map kills `I` on generic rings. -/
theorem mem_killingMaps_of_tiltQuotientMap_comp_eq (I : Ideal c.GenericRing)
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

/-- The tilt of a map of tests that kills `I` on generic rings factors uniquely through the
quotient map. -/
theorem existsUnique_tiltQuotientMap_comp_eq [Perfectoid.IsIntegralPerfectoid p R]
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
