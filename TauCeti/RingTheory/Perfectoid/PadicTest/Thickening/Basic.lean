/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.SquareZero
public import TauCeti.RingTheory.Perfectoid.Integral.Map
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic

import TauCeti.RingTheory.Perfectoid.Integral.Tilt

/-!
# The square-zero thickening of the generic ring of a `p`-adic test

Let `S` be a `p`-adic test over a commutative ring `R`, with generic ring `T = S[1/p]`. Its
*thickening* is `B_S = W(S♭)[1/p] ⧸ (ker θ[1/p]) ^ 2`, the second infinitesimal Fontaine thickening
`TauCeti.fontaineThickening S p 2`. A map of tests acts on it through the induced map of Witt
vectors of tilts (`TauCeti.PadicTest.thickeningMap`), and the projection `B_S → T` is natural
(`TauCeti.PadicTest.thickeningProj_thickeningMap`). So is the structure map `B_R → B_S` from the
thickening of the base (`TauCeti.PadicTest.thickeningMap_thickeningStructureMap`).

When `R` is integral perfectoid and `ξ, τ ∈ W(R♭)` are such that `ξ` generates `ker θ_R` and
`θ_R(τ)` becomes a unit in `R[1/p]` (for `R = O_C`: `ξ` and `τ = φ⁻¹(μ)`, so `ξτ = μ`), the image of
`ξτ` in `W(S♭)` makes `B_S` a square-zero extension `0 → T →ι B_S → T → 0`
(`TauCeti.PadicTest.thickeningSquareZero`), whose inclusion `ι` (`TauCeti.PadicTest.thickeningι`)
is natural in `S` (`TauCeti.PadicTest.thickeningMap_thickeningι`).

A ring map `ρ : k →+* B_R` makes every `B_S` a `k`-algebra through `B_R → B_S`, naturally in `S`
(`TauCeti.PadicTest.thickeningFunctor`). If `k` is formally unramified over a ring `A` and `ρ` is
`A`-linear, this is the only family of `A`-linear maps `k → B_S` lifting the maps `k → T` it
induces (`TauCeti.PadicTest.eq_thickeningStructureMap_comp`), for instance for `A = ℤ_p` and `k`
inside an algebraic closure of `ℚ_p`. For `R = O_C`, a lift `ρ` of `k → ℂ_p` exists by
`TauCeti.existsUnique_lift_fontaineThickening`.

## Main definitions

* `TauCeti.PadicTest.Thickening`, `TauCeti.PadicTest.thickeningMap`,
  `TauCeti.PadicTest.thickeningStructureMap`, `TauCeti.PadicTest.thickeningProj`: the thickening
  `B_S` of a test, its functoriality, its structure map from `B_R`, and its projection to `T`.
* `TauCeti.PadicTest.thickeningRingFunctor`: `S ↦ B_S` as a functor to commutative rings.
* `TauCeti.PadicTest.thickeningProjNatTrans`: the projection `B_S → T` as a natural transformation.
* `TauCeti.PadicTest.thickeningFunctor`: `S ↦ B_S` as a functor to `k`-algebras.
* `TauCeti.PadicTest.thickeningSquareZero`, `TauCeti.PadicTest.thickeningι`: `B_S` as a
  square-zero extension of `T` by `T`, and its inclusion `ι : T → B_S`.

## Main results

* `TauCeti.PadicTest.thickeningMap_algebraMap`,
  `TauCeti.PadicTest.thickeningStructureMap_algebraMap`,
  `TauCeti.PadicTest.thickeningProj_algebraMap`: the maps on the image of the Witt vectors.
* `TauCeti.PadicTest.thickeningMap_id`, `TauCeti.PadicTest.thickeningMap_comp`,
  `TauCeti.PadicTest.thickeningMap_thickeningStructureMap`,
  `TauCeti.PadicTest.thickeningProj_thickeningMap`,
  `TauCeti.PadicTest.thickeningProj_thickeningStructureMap`: functoriality and naturality.
* `TauCeti.PadicTest.thickeningProj_surjective`, `TauCeti.PadicTest.ker_thickeningProj_sq_eq_bot`,
  `TauCeti.PadicTest.mul_eq_zero_of_mem_ker_thickeningProj`: `B_S → T` is onto with kernel of
  square zero; in particular `B_S` is nontrivial.
* `TauCeti.PadicTest.existsUnique_lift_thickening`: maps from formally étale algebras to `T` lift
  uniquely to `B_S`.
* `TauCeti.PadicTest.thickeningSquareZero_π_apply`,
  `TauCeti.PadicTest.thickeningSquareZero_ι_apply`: the
  projection and inclusion of the extension are `thickeningProj` and `thickeningι`.
* `TauCeti.PadicTest.thickeningι_fontaineThetaInvertP`, `TauCeti.PadicTest.thickeningι_algebraMap`,
  `TauCeti.PadicTest.exact_thickeningι_thickeningProj`, `TauCeti.PadicTest.mul_thickeningι`,
  `TauCeti.PadicTest.thickeningMap_thickeningι`: the inclusion `ι` sends `θ(x)` to `ξτx`, its image
  is the kernel of the projection, and it is `B_S`-linear and natural.
* `TauCeti.PadicTest.eq_thickeningStructureMap_comp`: uniqueness of the lifts of `k`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
* B. Bhatt, *The Hodge–Tate decomposition via perfectoid spaces*, Arizona Winter School notes
  (2017), §3.4.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean` (`New.Variety.PadicTest.Thickening`,
`New.Variety.PadicTest.mapThickening`, `New.Variety.PadicTest.thickeningProj_mapThickening`,
`New.Variety.PadicTest.uniqueLift`, `New.Variety.PadicTest.mapThickening_uniqueLift`,
`New.Variety.thickeningOver`, `New.Variety.thickeningOver.proj`,
`New.Variety.thickeningOver.mulMu`, `New.Variety.thickeningOver.map_mulMu`,
`New.Variety.thickeningOver.exact_mulMu_proj`). There the base is `O_C` and `k` lies in an
algebraic closure of `ℚ_p`. Here the thickening and its functoriality are defined over any
commutative ring `R`; the structure map `B_R → B_S` and the functor to `k`-algebras, for any
commutative ring `k` with a map to `B_R`, need `p` to be a non-unit and `R` to be `p`-adically
complete; the inclusion `ι` needs `R` to be integral perfectoid.
-/

public section

noncomputable section

universe u v

open CategoryTheory Ideal WittVector

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
variable (c : PadicTest p R) {d e : PadicTest p R}

/-! ### The thickening and its functoriality -/

/-- The thickening `B_S = W(S♭)[1/p] ⧸ (ker θ[1/p]) ^ 2` of the generic ring of a test `S`. -/
abbrev Thickening : Type u :=
  fontaineThickening c.ProdRing p 2

variable {c} in
/-- The map of thickenings `B_S → B_{S'}` induced by a map of tests. -/
def thickeningMap (f : c ⟶ d) : c.Thickening →+* d.Thickening :=
  fontaineThickeningMap p 2 f.toRingHom

variable {c} in
/-- `thickeningMap f` is `fontaineThickeningMap` of the underlying ring map. -/
theorem thickeningMap_def (f : c ⟶ d) : thickeningMap f = fontaineThickeningMap p 2 f.toRingHom :=
  (rfl)

variable {c} in
/-- The map of thickenings sends the class of `x ∈ W(S♭)[1/p]` to the class of its image in
`W(S'♭)[1/p]`. -/
@[simp]
theorem thickeningMap_mk (f : c ⟶ d) (x : Localization.Away (p : WittVector p c.TiltRing)) :
    thickeningMap f (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f.toRingHom)) x) :=
  fontaineThickeningMap_mk p 2 _ x

variable {c} in
/-- The map of thickenings sends the class of `w ∈ W(S♭)` to the class of its image in
`W(S'♭)`. -/
@[simp]
theorem thickeningMap_algebraMap (f : c ⟶ d) (w : WittVector p c.TiltRing) :
    thickeningMap f (algebraMap _ _ w) =
      algebraMap _ _ (WittVector.map (PreTilt.map p f.toRingHom) w) :=
  fontaineThickeningMap_algebraMap p 2 _ w

/-- The map of thickenings of the identity is the identity. -/
@[simp]
theorem thickeningMap_id :
    thickeningMap (c := c) (d := c) (AlgHom.id R c.ProdRing) = RingHom.id c.Thickening := by
  rw [thickeningMap, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom]
  exact fontaineThickeningMap_id p 2

variable {c} in
/-- The map of thickenings of a composite is the composite of the maps. -/
theorem thickeningMap_comp (f : c ⟶ d) (g : d ⟶ e) :
    thickeningMap (f ≫ g) = (thickeningMap g).comp (thickeningMap f) := by
  rw [thickeningMap, comp_def, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]
  exact fontaineThickeningMap_comp p 2 _ _

variable {c} in
/-- The map of thickenings of a composite, on elements. -/
@[simp]
theorem thickeningMap_comp_apply (f : c ⟶ d) (g : d ⟶ e) (x : c.Thickening) :
    thickeningMap (c := c) (d := e) (AlgHom.comp g f) x = thickeningMap g (thickeningMap f x) := by
  rw [← comp_def, thickeningMap_comp, RingHom.comp_apply]

/-- The functor `S ↦ B_S` from `p`-adic tests to commutative rings. -/
@[expose]
def thickeningRingFunctor : PadicTest p R ⥤ CommRingCat.{u} where
  obj c := CommRingCat.of c.Thickening
  map f := CommRingCat.ofHom (thickeningMap f)
  map_id c := CommRingCat.hom_ext (thickeningMap_id c)
  map_comp f g := CommRingCat.hom_ext (thickeningMap_comp f g)

/-- The object of `thickeningRingFunctor` at a test is its thickening `B_S`. -/
@[simp]
theorem thickeningRingFunctor_obj :
    thickeningRingFunctor.obj c = CommRingCat.of c.Thickening :=
  (rfl)

variable {c} in
/-- On elements, `thickeningRingFunctor` acts by `thickeningMap`. -/
@[simp]
theorem thickeningRingFunctor_map_apply (f : c ⟶ d) (x : c.Thickening) :
    (thickeningRingFunctor.map f).hom x = thickeningMap f x :=
  (rfl)

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The structure map `B_R → B_S` of the thickening of a test over `R`. -/
def thickeningStructureMap : fontaineThickening R p 2 →+* c.Thickening :=
  fontaineThickeningMap p 2 c.structureMap

/-- `thickeningStructureMap` is `fontaineThickeningMap` of the structure map. -/
theorem thickeningStructureMap_def :
    c.thickeningStructureMap = fontaineThickeningMap p 2 c.structureMap :=
  (rfl)

/-- The structure map `B_R → B_S` sends the class of `x ∈ W(R♭)[1/p]` to the class of its image
in `W(S♭)[1/p]`. -/
@[simp]
theorem thickeningStructureMap_mk (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    c.thickeningStructureMap (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p c.structureMap)) x) :=
  fontaineThickeningMap_mk p 2 _ x

/-- The structure map `B_R → B_S` sends the class of `w ∈ W(R♭)` to the class of its image in
`W(S♭)`. -/
@[simp]
theorem thickeningStructureMap_algebraMap (w : WittVector p (PreTilt R p)) :
    c.thickeningStructureMap (algebraMap _ _ w) =
      algebraMap _ _ (WittVector.map (PreTilt.map p c.structureMap) w) :=
  fontaineThickeningMap_algebraMap p 2 _ w

variable {c} in
/-- Maps of thickenings commute with the structure maps from `B_R`. -/
@[simp]
theorem thickeningMap_thickeningStructureMap (f : c ⟶ d) (x : fontaineThickening R p 2) :
    thickeningMap f (c.thickeningStructureMap x) = d.thickeningStructureMap x := by
  rw [thickeningMap, thickeningStructureMap, thickeningStructureMap, ← RingHom.comp_apply,
    ← fontaineThickeningMap_comp, toRingHom_comp_structureMap]

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The projection `B_S → T = S[1/p]`, induced by `θ[1/p]`. -/
def thickeningProj : c.Thickening →+* c.GenericRing :=
  fontaineThickeningProj c.ProdRing p 2 two_ne_zero

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- `thickeningProj` is `fontaineThickeningProj`. -/
theorem thickeningProj_def :
    c.thickeningProj = fontaineThickeningProj c.ProdRing p 2 two_ne_zero :=
  (rfl)

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The projection `B_S → T` sends the class of `x ∈ W(S♭)[1/p]` to `θ[1/p](x)`. -/
@[simp]
theorem thickeningProj_mk (x : Localization.Away (p : WittVector p c.TiltRing)) :
    c.thickeningProj (Ideal.Quotient.mk _ x) = fontaineThetaInvertP c.ProdRing p x :=
  fontaineThickeningProj_mk _ p 2 two_ne_zero x

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The projection `B_S → T` sends the class of `w ∈ W(S♭)` to `θ_S(w)`. -/
@[simp]
theorem thickeningProj_algebraMap (w : WittVector p c.TiltRing) :
    c.thickeningProj (algebraMap _ _ w) = algebraMap c.ProdRing _ (fontaineTheta c.ProdRing p w) :=
  fontaineThickeningProj_algebraMap _ p 2 two_ne_zero w

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
variable {c} in
/-- The projection to the generic ring is natural in the test. -/
@[simp]
theorem thickeningProj_thickeningMap (f : c ⟶ d) (x : c.Thickening) :
    d.thickeningProj (thickeningMap f x) = genericRingMap (c := c) f (c.thickeningProj x) := by
  rw [thickeningProj, thickeningProj, thickeningMap, fontaineThickeningProj_fontaineThickeningMap,
    ← genericRingMap_toRingHom_eq_awayNatCastMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
variable {c} in
/-- The projection to the generic ring is natural in the test, as an equation of ring maps. -/
theorem thickeningProj_comp_thickeningMap (f : c ⟶ d) :
    d.thickeningProj.comp (thickeningMap f) =
      (genericRingMap (c := c) f).toRingHom.comp c.thickeningProj :=
  RingHom.ext (thickeningProj_thickeningMap f)

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The projection `B_S → T = S[1/p]`, as a natural transformation of functors from `p`-adic tests
to commutative rings. -/
def thickeningProjNatTrans :
    (thickeningRingFunctor : PadicTest p R ⥤ _) ⟶
      genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} where
  app c := CommRingCat.ofHom c.thickeningProj
  naturality _ _ f := CommRingCat.hom_ext (thickeningProj_comp_thickeningMap f)

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The component of `thickeningProjNatTrans` at a test is `thickeningProj`. -/
@[simp]
theorem thickeningProjNatTrans_app :
    thickeningProjNatTrans.app c = CommRingCat.ofHom c.thickeningProj :=
  (rfl)

/-- The projection of the structure map of the thickening is the structure map of the generic
ring. -/
@[simp]
theorem thickeningProj_thickeningStructureMap (x : fontaineThickening R p 2) :
    c.thickeningProj (c.thickeningStructureMap x) =
      c.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero x) := by
  rw [thickeningProj, thickeningStructureMap, fontaineThickeningProj_fontaineThickeningMap,
    genericStructureMap_eq_awayNatCastMap]

/-- The projection of the structure map of the thickening is the structure map of the generic
ring, as an equation of ring maps. -/
theorem thickeningProj_comp_thickeningStructureMap :
    c.thickeningProj.comp c.thickeningStructureMap =
      c.genericStructureMap.comp (fontaineThickeningProj R p 2 two_ne_zero) :=
  RingHom.ext c.thickeningProj_thickeningStructureMap

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The projection of the thickening onto the generic ring is surjective. -/
theorem thickeningProj_surjective : Function.Surjective c.thickeningProj :=
  fontaineThickeningProj_surjective _ p 2 two_ne_zero
    (surjective_fontaineThetaInvertP _ p Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta)

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- If the projection `B_S → T` is compatible with `A`-algebra structures, every `A`-algebra map
from a formally étale `A`-algebra `K` to `T` lifts uniquely to `B_S`. -/
theorem existsUnique_lift_thickening {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra.FormallyEtale A K] [Algebra A c.Thickening] [Algebra A c.GenericRing]
    (hcomp : ∀ a : A, c.thickeningProj (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] c.GenericRing) :
    ∃! ρ : K →ₐ[A] c.Thickening, ∀ z : K, c.thickeningProj (ρ z) = s z :=
  existsUnique_lift_fontaineThickening p 2 two_ne_zero
    (surjective_fontaineThetaInvertP _ p Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta)
    hcomp s

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The kernel of the projection of the thickening onto the generic ring has square zero. -/
theorem ker_thickeningProj_sq_eq_bot : RingHom.ker c.thickeningProj ^ 2 = ⊥ :=
  ker_fontaineThickeningProj_pow_eq_bot _ p 2 two_ne_zero

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
variable {c} in
/-- The product of two elements of the kernel of the projection `B_S → T` is zero. -/
theorem mul_eq_zero_of_mem_ker_thickeningProj {a b : c.Thickening}
    (ha : a ∈ RingHom.ker c.thickeningProj) (hb : b ∈ RingHom.ker c.thickeningProj) : a * b = 0 :=
  mul_eq_zero_of_mem_ker_fontaineThickeningProj _ p (by rwa [← thickeningProj_def])
    (by rwa [← thickeningProj_def])

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The thickening of a test is a nonzero ring, since it maps onto the generic ring. -/
instance nontrivial_thickening : Nontrivial c.Thickening :=
  have : Nontrivial c.GenericRing := c.algebraMap_genericRing_injective.nontrivial
  c.thickeningProj_surjective.nontrivial

/-! ### The thickening as a functor to `k`-algebras -/

variable {k : Type v} [CommRing k]

/-- For `ρ : k →+* B_R`, the functor `S ↦ B_S` from `p`-adic tests to `k`-algebras, with the
`k`-algebra structure `k → B_R → B_S` on each `B_S`. -/
@[expose]
def thickeningFunctor (ρ : k →+* fontaineThickening R p 2) : PadicTest p R ⥤ CommAlgCat.{u} k where
  obj c :=
    let : Algebra k c.Thickening := (c.thickeningStructureMap.comp ρ).toAlgebra
    CommAlgCat.of k c.Thickening
  map {c d} f :=
    let : Algebra k c.Thickening := (c.thickeningStructureMap.comp ρ).toAlgebra
    letI : Algebra k d.Thickening := (d.thickeningStructureMap.comp ρ).toAlgebra
    CommAlgCat.ofHom
      { thickeningMap f with commutes' := fun t ↦ thickeningMap_thickeningStructureMap f (ρ t) }
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro x
    rw [id_def]
    exact DFunLike.congr_fun (thickeningMap_id c) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    rw [comp_def]
    exact thickeningMap_comp_apply f g x

variable {c} in
/-- On elements, the functor `thickeningFunctor ρ` acts by `thickeningMap`. -/
@[simp]
theorem thickeningFunctor_map_apply (ρ : k →+* fontaineThickening R p 2) (f : c ⟶ d)
    (x : c.Thickening) :
    ((thickeningFunctor ρ).map f).hom x = thickeningMap f x :=
  (rfl)

/-- The object of `thickeningFunctor ρ` at `c` is `B_S` with the `k`-algebra structure
`k → B_R → B_S`. -/
theorem thickeningFunctor_obj (ρ : k →+* fontaineThickening R p 2) :
    (thickeningFunctor ρ).obj c =
      let : Algebra k c.Thickening := (c.thickeningStructureMap.comp ρ).toAlgebra
      CommAlgCat.of k c.Thickening :=
  (rfl)

/-- The `k`-algebra structure of `(thickeningFunctor ρ).obj c` is `k → B_R → B_S`. -/
@[simp]
theorem algebraMap_thickeningFunctor_obj (ρ : k →+* fontaineThickening R p 2) (t : k) :
    algebraMap k ((thickeningFunctor ρ).obj c) t = c.thickeningStructureMap (ρ t) :=
  (rfl)

/-- **Uniqueness of the lifts of `k`.** Let `k` be formally unramified over a ring `A` and let
`ρ : k → B_R` be `A`-linear. A ring map `σ : k →+* B_S` that is `A`-linear for the structure
`A → B_R → B_S` and lifts the map `k → B_R → R[1/p] → T` along the projection `B_S → T` is the
composite of `ρ` with the structure map `B_R → B_S`. This covers `A = ℤ_p` and `k` an algebraic
closure of `ℚ_p`. -/
theorem eq_thickeningStructureMap_comp {A : Type*} [CommRing A] [Algebra A k]
    [Algebra.FormallyUnramified A k] [Algebra A (fontaineThickening R p 2)]
    (ρ : k →ₐ[A] fontaineThickening R p 2) (σ : k →+* c.Thickening)
    (hσA : ∀ a : A, σ (algebraMap A k a) = c.thickeningStructureMap (algebraMap A _ a))
    (hσ : ∀ t : k, c.thickeningProj (σ t) =
      c.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero (ρ t))) :
    σ = c.thickeningStructureMap.comp ρ.toRingHom := by
  -- the `A`-algebra structure `A → B_R → B_S` of `B_S`
  let : Algebra A c.Thickening := (c.thickeningStructureMap.comp (algebraMap A _)).toAlgebra
  refine RingHom.ext fun t ↦ .symm <|
    fontaineThickeningMap_apply_eq_of_formallyUnramified p 2 two_ne_zero c.structureMap
      (fun a ↦ ?_) ρ { σ with commutes' := fun a ↦ ?_ }
      (fun z ↦ by
        rw [← genericStructureMap_eq_awayNatCastMap]
        exact (hσ z).symm) t
  · rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, thickeningStructureMap_def]
  · rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    exact hσA a

/-! ### The square-zero extension `0 → T → B_S → T → 0` -/

variable [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}

/-- The thickening `B_S` as a square-zero extension `0 → T →ι B_S → T → 0`, where `ι` sends
`θ[1/p](x)` to the class of `ξτx`, for `ξ` a generator of `ker θ_R` and `τ` with `θ_R(τ)` a unit
of `R[1/p]` (both mapped to `W(S♭)`). -/
@[expose]
def thickeningSquareZero (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    SquareZeroExtension ℤ c.GenericRing c.GenericRing :=
  fontaineThickeningSquareZero c.ProdRing p
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (WittVector.ker_fontaineTheta_eq_span_map c.structureMap hker)
    (WittVector.isRegular_map_of_ker_fontaineTheta_eq_span c.structureMap hker)
    (isUnit_algebraMap_fontaineTheta_map p c.structureMap hτ)

/-- The projection of `thickeningSquareZero` is `thickeningProj`. -/
@[simp]
theorem thickeningSquareZero_π_apply (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (x : c.Thickening) :
    (c.thickeningSquareZero hker hτ).π x = c.thickeningProj x :=
  fontaineThickeningSquareZero_π_apply _ _ _ _ x

/-- The inclusion `ι : T → B_S` of `thickeningSquareZero`, sending `θ[1/p](x)` to the class of
`ξτx`. -/
def thickeningι (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    c.GenericRing →+ c.Thickening :=
  (c.thickeningSquareZero hker hτ).ι

/-- The inclusion of `thickeningSquareZero` is `thickeningι`. -/
@[simp]
theorem thickeningSquareZero_ι_apply (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (t : c.GenericRing) :
    (c.thickeningSquareZero hker hτ).ι t = c.thickeningι hker hτ t :=
  (rfl)

/-- `thickeningι` sends `θ[1/p](x)` to the class of `ξτx`. -/
@[simp]
theorem thickeningι_fontaineThetaInvertP (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (x : Localization.Away (p : WittVector p c.TiltRing)) :
    c.thickeningι hker hτ (fontaineThetaInvertP c.ProdRing p x) =
      Ideal.Quotient.mk _ (algebraMap (WittVector p c.TiltRing)
        (Localization.Away (p : WittVector p c.TiltRing))
          (WittVector.map (PreTilt.map p c.structureMap) ξ *
            WittVector.map (PreTilt.map p c.structureMap) τ) * x) :=
  fontaineThickeningSquareZero_ι_apply _ _ _ _ x

/-- `thickeningι` sends `θ(w)` to the class of `ξτw`. -/
@[simp]
theorem thickeningι_algebraMap (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (w : WittVector p c.TiltRing) :
    c.thickeningι hker hτ (algebraMap c.ProdRing _ (fontaineTheta c.ProdRing p w)) =
      Ideal.Quotient.mk _ (algebraMap (WittVector p c.TiltRing)
        (Localization.Away (p : WittVector p c.TiltRing))
          (WittVector.map (PreTilt.map p c.structureMap) ξ *
            WittVector.map (PreTilt.map p c.structureMap) τ * w)) :=
  fontaineThickeningSquareZero_ι_algebraMap _ _ _ _ w

/-- The inclusion `ι : T → B_S` is injective. -/
theorem thickeningι_injective (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    Function.Injective (c.thickeningι hker hτ) :=
  (c.thickeningSquareZero hker hτ).ι_injective

/-- The sequence `0 → T → B_S → T → 0` is exact in the middle. -/
theorem exact_thickeningι_thickeningProj (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    Function.Exact (c.thickeningι hker hτ) c.thickeningProj := by
  intro x
  rw [← c.thickeningSquareZero_π_apply hker hτ x]
  exact (c.thickeningSquareZero hker hτ).exact x

/-- The inclusion `ι : T → B_S` lands in the kernel of the projection `B_S → T`. -/
@[simp]
theorem thickeningProj_thickeningι (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (t : c.GenericRing) :
    c.thickeningProj (c.thickeningι hker hτ t) = 0 :=
  (c.exact_thickeningι_thickeningProj hker hτ).apply_apply_eq_zero t

/-- The inclusion `ι` is `B_S`-linear, `B_S` acting on `T` through `thickeningProj`. -/
theorem mul_thickeningι (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (x : c.Thickening) (t : c.GenericRing) :
    x * c.thickeningι hker hτ t = c.thickeningι hker hτ (c.thickeningProj x * t) := by
  have h : x * c.thickeningι hker hτ t =
      c.thickeningι hker hτ ((c.thickeningSquareZero hker hτ).π x • t) :=
    (c.thickeningSquareZero hker hτ).mul_ι x t
  rw [h, smul_eq_mul, thickeningSquareZero_π_apply]

/-- The image of `ι : T → B_S` has square zero. -/
@[simp]
theorem thickeningι_mul_thickeningι (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (s t : c.GenericRing) :
    c.thickeningι hker hτ s * c.thickeningι hker hτ t = 0 :=
  (c.thickeningSquareZero hker hτ).ι_mul_ι s t

variable {c} in
/-- **Naturality of `ι`.** Maps of thickenings carry the inclusion `ι : T → B_S` to that of the
target. -/
@[simp]
theorem thickeningMap_thickeningι (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (f : c ⟶ d) (t : c.GenericRing) :
    thickeningMap f (c.thickeningι hker hτ t) =
      d.thickeningι hker hτ (genericRingMap (c := c) f t) := by
  have hμ : WittVector.map (PreTilt.map p f.toRingHom)
      (WittVector.map (PreTilt.map p c.structureMap) ξ *
        WittVector.map (PreTilt.map p c.structureMap) τ) =
      WittVector.map (PreTilt.map p d.structureMap) ξ *
        WittVector.map (PreTilt.map p d.structureMap) τ := by
    rw [← map_mul, ← map_mul, ← RingHom.comp_apply, ← WittVector.map_comp, ← PreTilt.map_comp,
      toRingHom_comp_structureMap]
  have h := fontaineThickeningMap_ι p f.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (WittVector.ker_fontaineTheta_eq_span_map c.structureMap hker)
    (WittVector.ker_fontaineTheta_eq_span_map d.structureMap hker)
    (WittVector.isRegular_map_of_ker_fontaineTheta_eq_span c.structureMap hker)
    (WittVector.isRegular_map_of_ker_fontaineTheta_eq_span d.structureMap hker)
    (isUnit_algebraMap_fontaineTheta_map p c.structureMap hτ)
    (isUnit_algebraMap_fontaineTheta_map p d.structureMap hτ) hμ t
  rw [← genericRingMap_toRingHom_eq_awayNatCastMap] at h
  exact h

end TauCeti.PadicTest
