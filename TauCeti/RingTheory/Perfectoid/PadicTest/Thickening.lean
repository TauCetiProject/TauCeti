/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.SquareZero
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic

import TauCeti.RingTheory.Perfectoid.Integral.Map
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
(`TauCeti.PadicTest.thickeningFunctor`). If `k` is formally unramified over `ℤ`, this is the only
family of maps `k → B_S` lifting the maps `k → T` it induces
(`TauCeti.PadicTest.eq_thickeningStructureMap_comp`). For `R = O_C` and `k` inside an algebraic
closure of `ℚ_p`, a lift `ρ` of `k → ℂ_p` exists by `TauCeti.existsUnique_lift_fontaineThickening`.

## Main definitions

* `TauCeti.PadicTest.Thickening`, `TauCeti.PadicTest.thickeningMap`,
  `TauCeti.PadicTest.thickeningStructureMap`, `TauCeti.PadicTest.thickeningProj`: the thickening
  `B_S` of a test, its functoriality, its structure map from `B_R`, and its projection to `T`.
* `TauCeti.PadicTest.thickeningFunctor`: `S ↦ B_S` as a functor to `k`-algebras.
* `TauCeti.PadicTest.thickeningSquareZero`, `TauCeti.PadicTest.thickeningι`: `B_S` as a
  square-zero extension of `T` by `T`, and its inclusion `ι : T → B_S`.

## Main results

* `TauCeti.PadicTest.genericRingMap_toRingHom_eq_awayNatCastMap`,
  `TauCeti.PadicTest.genericStructureMap_eq_awayNatCastMap`: the maps of generic rings are the maps
  of localizations away from `p`.
* `TauCeti.PadicTest.thickeningMap_id`, `TauCeti.PadicTest.thickeningMap_comp`,
  `TauCeti.PadicTest.thickeningMap_thickeningStructureMap`,
  `TauCeti.PadicTest.thickeningProj_thickeningMap`,
  `TauCeti.PadicTest.thickeningProj_thickeningStructureMap`: functoriality and naturality.
* `TauCeti.PadicTest.thickeningProj_surjective`, `TauCeti.PadicTest.sq_ker_thickeningProj`:
  `B_S → T` is onto with kernel of square zero; in particular `B_S` is nontrivial.
* `TauCeti.PadicTest.thickeningSquareZero_π`: the projection of the extension is `thickeningProj`.
* `TauCeti.PadicTest.thickeningι_fontaineThetaInvertP`,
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
algebraic closure of `ℚ_p`; here the base is any commutative ring and `k` any commutative ring with
a map to `B_R`.
-/

public section

noncomputable section

universe u v

open CategoryTheory Ideal WittVector

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
variable (c : PadicTest p R) {d e : PadicTest p R}

/-! ### Generic rings as localizations away from `p` -/

variable {c} in
/-- The map of generic rings induced by a map of tests is `Localization.awayNatCastMap`. -/
theorem genericRingMap_toRingHom_eq_awayNatCastMap (f : c ⟶ d) :
    (genericRingMap (c := c) f).toRingHom = Localization.awayNatCastMap p f.toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : c.ProdRing))
  ext x
  simp

/-- The map `R[1/p] → S[1/p]` of a test is `Localization.awayNatCastMap` of its structure map. -/
theorem genericStructureMap_eq_awayNatCastMap :
    c.genericStructureMap = Localization.awayNatCastMap p c.structureMap := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : R))
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, genericStructureMap_algebraMap,
    Localization.awayNatCastMap_algebraMap, IsScalarTower.algebraMap_apply R c.ProdRing,
    algebraMap_prodRing]

/-- `p` is not a unit in the ring of a `p`-adic test. -/
instance fact_not_isUnit_natCast_prodRing : Fact ¬IsUnit (p : c.ProdRing) :=
  ⟨Perfectoid.IsIntegralPerfectoid.not_isUnit_natCast⟩

/-! ### The thickening and its functoriality -/

/-- The thickening `B_S = W(S♭)[1/p] ⧸ (ker θ[1/p]) ^ 2` of the generic ring of a test `S`. -/
abbrev Thickening : Type u :=
  fontaineThickening c.ProdRing p 2

variable {c} in
/-- The map of thickenings `B_S → B_{S'}` induced by a map of tests. -/
def thickeningMap (f : c ⟶ d) : c.Thickening →+* d.Thickening :=
  fontaineThickeningMap p 2 f.toRingHom

variable {c} in
@[simp]
theorem thickeningMap_mk (f : c ⟶ d) (x : Localization.Away (p : WittVector p c.TiltRing)) :
    thickeningMap f (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f.toRingHom)) x) :=
  fontaineThickeningMap_mk p 2 _ x

@[simp]
theorem thickeningMap_id :
    thickeningMap (c := c) (d := c) (AlgHom.id R c.ProdRing) = RingHom.id c.Thickening := by
  rw [thickeningMap, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom]
  exact fontaineThickeningMap_id p 2

variable {c} in
theorem thickeningMap_comp (f : c ⟶ d) (g : d ⟶ e) :
    thickeningMap (f ≫ g) = (thickeningMap g).comp (thickeningMap f) := by
  rw [thickeningMap, comp_def, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]
  exact fontaineThickeningMap_comp p 2 _ _

variable {c} in
@[simp]
theorem thickeningMap_comp_apply (f : c ⟶ d) (g : d ⟶ e) (x : c.Thickening) :
    thickeningMap (c := c) (d := e) (AlgHom.comp g f) x = thickeningMap g (thickeningMap f x) := by
  rw [← comp_def, thickeningMap_comp, RingHom.comp_apply]

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The structure map `B_R → B_S` of the thickening of a test over `R`. -/
def thickeningStructureMap : fontaineThickening R p 2 →+* c.Thickening :=
  fontaineThickeningMap p 2 c.structureMap

@[simp]
theorem thickeningStructureMap_mk (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    c.thickeningStructureMap (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p c.structureMap)) x) :=
  fontaineThickeningMap_mk p 2 _ x

variable {c} in
/-- Maps of thickenings commute with the structure maps from `B_R`. -/
@[simp]
theorem thickeningMap_thickeningStructureMap (f : c ⟶ d) (x : fontaineThickening R p 2) :
    thickeningMap f (c.thickeningStructureMap x) = d.thickeningStructureMap x := by
  rw [thickeningMap, thickeningStructureMap, thickeningStructureMap, ← RingHom.comp_apply,
    ← fontaineThickeningMap_comp, ← algebraMap_prodRing, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap, algebraMap_prodRing]

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The projection `B_S → T = S[1/p]`, induced by `θ[1/p]`. -/
def thickeningProj : c.Thickening →+* c.GenericRing :=
  fontaineThickeningProj c.ProdRing p 2 two_ne_zero

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
@[simp]
theorem thickeningProj_mk (x : Localization.Away (p : WittVector p c.TiltRing)) :
    c.thickeningProj (Ideal.Quotient.mk _ x) = fontaineThetaInvertP c.ProdRing p x :=
  fontaineThickeningProj_mk _ p 2 two_ne_zero x

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
variable {c} in
/-- The projection to the generic ring is natural in the test. -/
@[simp]
theorem thickeningProj_thickeningMap (f : c ⟶ d) (x : c.Thickening) :
    d.thickeningProj (thickeningMap f x) = genericRingMap (c := c) f (c.thickeningProj x) := by
  rw [thickeningProj, thickeningProj, thickeningMap, fontaineThickeningProj_fontaineThickeningMap,
    ← genericRingMap_toRingHom_eq_awayNatCastMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The projection of the structure map of the thickening is the structure map of the generic
ring. -/
@[simp]
theorem thickeningProj_thickeningStructureMap (x : fontaineThickening R p 2) :
    c.thickeningProj (c.thickeningStructureMap x) =
      c.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero x) := by
  rw [thickeningProj, thickeningStructureMap, fontaineThickeningProj_fontaineThickeningMap,
    genericStructureMap_eq_awayNatCastMap]

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The projection of the thickening onto the generic ring is surjective. -/
theorem thickeningProj_surjective : Function.Surjective c.thickeningProj :=
  fontaineThickeningProj_surjective _ p 2 two_ne_zero
    (surjective_fontaineThetaInvertP _ p Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta)

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The kernel of the projection of the thickening onto the generic ring has square zero. -/
theorem sq_ker_thickeningProj : RingHom.ker c.thickeningProj ^ 2 = ⊥ :=
  ker_fontaineThickeningProj_pow_eq_bot _ p 2 two_ne_zero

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

/-- The `k`-algebra structure of `(thickeningFunctor ρ).obj c` is `k → B_R → B_S`. -/
@[simp]
theorem algebraMap_thickeningFunctor_obj (ρ : k →+* fontaineThickening R p 2) (t : k) :
    algebraMap k ((thickeningFunctor ρ).obj c) t = c.thickeningStructureMap (ρ t) :=
  (rfl)

/-- **Uniqueness of the lifts of `k`.** If `k` is formally unramified over `ℤ`, a ring map
`σ : k →+* B_S` lifting the map `k → B_R → R[1/p] → T` along the projection `B_S → T` is the
composite of `ρ` with the structure map `B_R → B_S`. -/
theorem eq_thickeningStructureMap_comp [Algebra.FormallyUnramified ℤ k]
    (ρ : k →+* fontaineThickening R p 2) (σ : k →+* c.Thickening)
    (hσ : ∀ t : k, c.thickeningProj (σ t) =
      c.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero (ρ t))) :
    σ = c.thickeningStructureMap.comp ρ :=
  RingHom.ext fun t ↦ .symm <|
    fontaineThickeningMap_apply_eq_of_formallyUnramified (A := ℤ) p 2 two_ne_zero c.structureMap
      (fun a ↦ by simp [eq_intCast]) { ρ with commutes' := fun a ↦ by simp [eq_intCast] }
      { σ with commutes' := fun a ↦ by simp [eq_intCast] }
      (fun z ↦ by
        rw [← genericStructureMap_eq_awayNatCastMap]
        exact (hσ z).symm) t

/-! ### The square-zero extension `0 → T → B_S → T → 0` -/

variable [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}

/-- The image in `W(S♭)` of a generator of `ker θ_R` generates `ker θ_S`. -/
theorem ker_fontaineTheta_prodRing_eq_span (hker : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    RingHom.ker (fontaineTheta c.ProdRing p) =
      span {WittVector.map (PreTilt.map p c.structureMap) ξ} :=
  WittVector.ker_fontaineTheta_eq_span_map c.structureMap hker

/-- The image in `W(S♭)` of a generator of `ker θ_R` is a non-zero-divisor of `W(S♭)`. -/
theorem isRegular_map_structureMap (hker : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    IsRegular (WittVector.map (PreTilt.map p c.structureMap) ξ) :=
  isRegular_iff_mem_nonZeroDivisors.mpr
    (Perfectoid.IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span
      (c.ker_fontaineTheta_prodRing_eq_span hker))

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- The image in `W(S♭)` of an element `τ` with `θ_R(τ)` a unit of `R[1/p]` has `θ_S` of it a unit
of `T = S[1/p]`. -/
theorem isUnit_algebraMap_fontaineTheta_map
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    IsUnit (algebraMap c.ProdRing c.GenericRing
      (fontaineTheta c.ProdRing p (WittVector.map (PreTilt.map p c.structureMap) τ))) := by
  have h := hτ.map c.genericStructureMap
  rwa [genericStructureMap_algebraMap, IsScalarTower.algebraMap_apply R c.ProdRing,
    algebraMap_prodRing, ← theta_natural] at h

/-- The thickening `B_S` as a square-zero extension `0 → T →ι B_S → T → 0`, where `ι` sends
`θ[1/p](x)` to the class of `ξτx`, for `ξ` a generator of `ker θ_R` and `τ` with `θ_R(τ)` a unit
of `R[1/p]` (both mapped to `W(S♭)`). -/
@[expose]
def thickeningSquareZero (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    SquareZeroExtension ℤ c.GenericRing c.GenericRing :=
  fontaineThickeningSquareZero c.ProdRing p
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (c.ker_fontaineTheta_prodRing_eq_span hker) (c.isRegular_map_structureMap hker)
    (c.isUnit_algebraMap_fontaineTheta_map hτ)

/-- The projection of `thickeningSquareZero` is `thickeningProj`. -/
@[simp]
theorem thickeningSquareZero_π (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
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

/-- `thickeningι` sends `θ[1/p](x)` to the class of `ξτx`. -/
theorem thickeningι_fontaineThetaInvertP (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (x : Localization.Away (p : WittVector p c.TiltRing)) :
    c.thickeningι hker hτ (fontaineThetaInvertP c.ProdRing p x) =
      Ideal.Quotient.mk _ (algebraMap (WittVector p c.TiltRing)
        (Localization.Away (p : WittVector p c.TiltRing))
          (WittVector.map (PreTilt.map p c.structureMap) ξ *
            WittVector.map (PreTilt.map p c.structureMap) τ) * x) :=
  fontaineThickeningSquareZero_ι_apply _ _ _ _ x

theorem thickeningι_injective (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    Function.Injective (c.thickeningι hker hτ) :=
  (c.thickeningSquareZero hker hτ).ι_injective

/-- The sequence `0 → T → B_S → T → 0` is exact in the middle. -/
theorem exact_thickeningι_thickeningProj (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ))) :
    Function.Exact (c.thickeningι hker hτ) c.thickeningProj := by
  intro x
  rw [← c.thickeningSquareZero_π hker hτ x]
  exact (c.thickeningSquareZero hker hτ).exact x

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
  rw [h, smul_eq_mul, thickeningSquareZero_π]

theorem thickeningι_mul_thickeningι (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
    (s t : c.GenericRing) :
    c.thickeningι hker hτ s * c.thickeningι hker hτ t = 0 := by
  rw [mul_thickeningι, thickeningProj_thickeningι, zero_mul, map_zero]

variable {c} in
/-- **Naturality of `ι`.** Maps of thickenings carry the inclusion `ι : T → B_S` to that of the
target. -/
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
      ← algebraMap_prodRing, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, algebraMap_prodRing]
  have h := fontaineThickeningMap_ι p f.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (c.ker_fontaineTheta_prodRing_eq_span hker) (d.ker_fontaineTheta_prodRing_eq_span hker)
    (c.isRegular_map_structureMap hker) (d.isRegular_map_structureMap hker)
    (c.isUnit_algebraMap_fontaineTheta_map hτ) (d.isUnit_algebraMap_fontaineTheta_map hτ) hμ t
  rw [← genericRingMap_toRingHom_eq_awayNatCastMap] at h
  exact h

end TauCeti.PadicTest
