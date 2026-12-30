/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.FontaineThetaReduction
public import TauCeti.RingTheory.Perfectoid.PadicTest.PeriodAlgebra
import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.Perfectoid.Integral.Pi

/-!
# Reduction of period algebras of `p`-adic tests modulo divided powers

When the base Fontaine kernel maps into `𝔡(Λ)`, Fontaine's map induces a natural reduction
`S → P_Λ(S♭) ⧸ 𝔡(P_Λ(S♭))` on tests over an integral perfectoid ring.

From `New.Variety.testToPdReduction`, `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
in [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/
public section
noncomputable section

open CategoryTheory WittVector
open scoped TensorProduct
universe u
namespace TauCeti.PadicTest
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
variable (Λ : Type u) [CommRing Λ] [Algebra (WittVector p (PreTilt R p)) Λ]

private abbrev periodBaseChangeAdj :=
  CommAlgCat.completedExtendRestrictScalarsAdj.{u, u, u} (WittVector p (PreTilt R p)) Λ
    (Ideal.span {(p : WittVector p (PreTilt R p))}) (Submodule.fg_span_singleton _)

variable [Perfectoid.IsIntegralPerfectoid p R]
  (hΛ : RingHom.ker (fontaineTheta R p) ≤
    (factorialDvdPowIdeal Λ).comap (algebraMap (WittVector p (PreTilt R p)) Λ))

include hΛ in
private theorem periodBaseChangeUnit_mapsKer (c : PadicTest p R) :
    let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
    RingHom.ker (fontaineTheta c.ProdRing p) ≤
      (factorialDvdPowIdeal ((periodAlg Λ).obj c)).comap η.hom.toRingHom := by
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  have hpre : RingHom.ker (fontaineTheta R p) ≤
      ((factorialDvdPowIdeal ((periodAlg Λ).obj c)).comap η.hom.toRingHom).comap
        (WittVector.map (PreTilt.map p c.structureMap)) := by
    intro x hx
    refine Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ?_)
    have hscalar : η.hom (WittVector.map (PreTilt.map p c.structureMap) x) =
        algebraMap Λ ((periodAlg Λ).obj c) (algebraMap (WittVector p (PreTilt R p)) Λ x) :=
      (CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom
        (WittVector p (PreTilt R p)) Λ _ _ ((wittVectorTilt p R).obj c) _).trans
        (periodAlg_of_one_tmul_map_structureMap Λ c x)
    exact (congrArg (· ∈ factorialDvdPowIdeal ((periodAlg Λ).obj c)) hscalar).mpr
      (map_mem_factorialDvdPowIdeal (algebraMap Λ ((periodAlg Λ).obj c)) (hΛ hx))
  exact (WittVector.map_ker_fontaineTheta c.structureMap).symm.le.trans
    (Ideal.map_le_iff_le_comap.mpr hpre)

/-- The map from a `p`-adic test ring to the divided-power quotient of its period algebra. -/
def toPeriodAlgFactorialDvdPowQuotient (c : PadicTest p R) :
    c.ProdRing →+* (periodAlg Λ).obj c ⧸ factorialDvdPowIdeal ((periodAlg Λ).obj c) :=
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  toQuotFactorialDvdPowIdealOfFontaineTheta p η.hom.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (periodBaseChangeUnit_mapsKer Λ hΛ c)

/-- On Fontaine representatives, the reduction map sends `θ_S(w)` to the image of `1 ⊗ w`. -/
theorem toPeriodAlgFactorialDvdPowQuotient_fontaineTheta (c : PadicTest p R)
    (w : (wittVectorTilt p R).obj c) :
    toPeriodAlgFactorialDvdPowQuotient Λ hΛ c (fontaineTheta c.ProdRing p w) =
      Ideal.Quotient.mk _
        (AdicCompletion.of _ _ (1 ⊗ₜ[WittVector p (PreTilt R p)] w) : (periodAlg Λ).obj c) := by
  let η := (periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)
  exact (toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta p
    (A := c.ProdRing) (D := (periodAlg Λ).obj c) η.hom.toRingHom
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (periodBaseChangeUnit_mapsKer Λ hΛ c) w
    ).trans <| congrArg (Ideal.Quotient.mk _) <|
      CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom
        (WittVector p (PreTilt R p)) Λ _ _ _ w

/-- The reduction map commutes with maps of `p`-adic tests. -/
theorem toPeriodAlgFactorialDvdPowQuotient_natural {c d : PadicTest p R} (f : c ⟶ d) :
    (Ideal.quotientMap _ ((periodAlg Λ).map f).hom.toRingHom
        (factorialDvdPowIdeal_le_comap ((periodAlg Λ).map f).hom.toRingHom)).comp
        (toPeriodAlgFactorialDvdPowQuotient Λ hΛ c) =
      (toPeriodAlgFactorialDvdPowQuotient Λ hΛ d).comp f.toRingHom := by
  apply (RingHom.cancel_right (f := fontaineTheta _ p)
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta).mp
  refine RingHom.ext fun w ↦ ?_
  let g := (wittVectorTilt p R).map f
  let w' := g.hom w
  have hw := (CommAlgCat.wittVector_map_hom_apply p (tilt.map f) w).trans <|
    congrArg (fun φ ↦ WittVector.map φ w) (c.coe_tiltAlgHom f)
  have hθ := (congrArg (fontaineTheta d.ProdRing p) hw).trans (theta_natural f.toRingHom w)
  simp only [RingHom.comp_apply, ← hθ,
    toPeriodAlgFactorialDvdPowQuotient_fontaineTheta Λ hΛ c w, Ideal.quotientMap_mk]
  have hn := congrArg (fun φ ↦ (CommAlgCat.Hom.hom φ) w)
    ((periodBaseChangeAdj Λ).unit.naturality g).symm
  simp only [CommAlgCat.hom_comp, Functor.id_map] at hn
  have hunit := CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom
    (WittVector p (PreTilt R p)) Λ (Ideal.span {(p : WittVector p (PreTilt R p))})
    (Submodule.fg_span_singleton _)
  refine (congrArg (Ideal.Quotient.mk _) ?_).trans
    (toPeriodAlgFactorialDvdPowQuotient_fontaineTheta Λ hΛ d w').symm
  calc
    _ = _ := congrArg ((periodAlg Λ).map f).hom (hunit ((wittVectorTilt p R).obj c) w).symm
    -- Restriction of scalars keeps the underlying completed-base-change map of `periodAlg`.
    _ = _ := hn
    _ = _ := hunit ((wittVectorTilt p R).obj d) w'

/-- On base scalars, test reduction agrees with reducing `R` into `Λ ⧸ 𝔡(Λ)` and applying the
induced quotient map. -/
theorem toPeriodAlgFactorialDvdPowQuotient_comp_structureMap (c : PadicTest p R) :
    (toPeriodAlgFactorialDvdPowQuotient Λ hΛ c).comp c.structureMap =
      (Ideal.quotientMap _ (algebraMap Λ ((periodAlg Λ).obj c))
        (factorialDvdPowIdeal_le_comap (algebraMap Λ ((periodAlg Λ).obj c)))).comp
        (toQuotFactorialDvdPowIdealOfFontaineTheta p (algebraMap (WittVector p (PreTilt R p)) Λ)
          Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta hΛ) := by
  apply (RingHom.cancel_right (f := fontaineTheta R p)
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta).mp
  refine RingHom.ext fun w ↦ ?_
  simp only [RingHom.comp_apply, ← WittVector.theta_natural c.structureMap w,
    toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta p
      (algebraMap (WittVector p (PreTilt R p)) Λ) _ hΛ w, Ideal.quotientMap_mk]
  exact (toPeriodAlgFactorialDvdPowQuotient_fontaineTheta Λ hΛ c
    (WittVector.map (PreTilt.map p c.structureMap) w)).trans <|
      congrArg (Ideal.Quotient.mk _) (periodAlg_of_one_tmul_map_structureMap Λ c w)

end TauCeti.PadicTest
