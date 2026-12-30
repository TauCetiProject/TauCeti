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

private abbrev periodBaseChangeUnit (c : PadicTest p R) :
    WittVector p (PreTilt c.ProdRing p) →+* (periodAlg Λ).obj c :=
  ((periodBaseChangeAdj Λ).unit.app ((wittVectorTilt p R).obj c)).hom.toRingHom

private theorem periodBaseChangeUnit_comp_structureMap (c : PadicTest p R) :
    (algebraMap Λ ((periodAlg Λ).obj c)).comp (algebraMap (WittVector p (PreTilt R p)) Λ) =
      (periodBaseChangeUnit Λ c).comp (WittVector.map (PreTilt.map p c.structureMap)) := by
  refine RingHom.ext fun x ↦ ?_
  exact ((CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom
    (WittVector p (PreTilt R p)) Λ _ _ ((wittVectorTilt p R).obj c) _).trans
      (periodAlg_of_one_tmul_map_structureMap Λ c x)).symm

variable [Perfectoid.IsIntegralPerfectoid p R]
  (hΛ : RingHom.ker (fontaineTheta R p) ≤
    (factorialDvdPowIdeal Λ).comap (algebraMap (WittVector p (PreTilt R p)) Λ))

include hΛ in
private theorem periodBaseChangeUnit_mapsKer (c : PadicTest p R) :
    RingHom.ker (fontaineTheta c.ProdRing p) ≤
      (factorialDvdPowIdeal ((periodAlg Λ).obj c)).comap (periodBaseChangeUnit Λ c) := by
  have hpre : RingHom.ker (fontaineTheta R p) ≤
      ((factorialDvdPowIdeal ((periodAlg Λ).obj c)).comap (periodBaseChangeUnit Λ c)).comap
        (WittVector.map (PreTilt.map p c.structureMap)) := by
    intro x hx
    refine Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ?_)
    exact (congrArg (· ∈ factorialDvdPowIdeal ((periodAlg Λ).obj c))
      (DFunLike.congr_fun (periodBaseChangeUnit_comp_structureMap Λ c) x)).mp
      (map_mem_factorialDvdPowIdeal (algebraMap Λ ((periodAlg Λ).obj c)) (hΛ hx))
  exact (WittVector.map_ker_fontaineTheta c.structureMap).symm.le.trans
    (Ideal.map_le_iff_le_comap.mpr hpre)

/-- The map from a `p`-adic test ring to the divided-power quotient of its period algebra. -/
def toPeriodAlgFactorialDvdPowQuotient (c : PadicTest p R) :
    c.ProdRing →+* (periodAlg Λ).obj c ⧸ factorialDvdPowIdeal ((periodAlg Λ).obj c) :=
  toQuotFactorialDvdPowIdealOfFontaineTheta p (periodBaseChangeUnit Λ c)
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (periodBaseChangeUnit_mapsKer Λ hΛ c)

/-- On Fontaine representatives, the reduction map sends `θ_S(w)` to the image of `1 ⊗ w`. -/
@[simp]
theorem toPeriodAlgFactorialDvdPowQuotient_fontaineTheta (c : PadicTest p R)
    (w : (wittVectorTilt p R).obj c) :
    dsimp% only [Functor.comp_obj, tilt_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj]
      (toPeriodAlgFactorialDvdPowQuotient Λ hΛ c (fontaineTheta c.ProdRing p w) =
        Ideal.Quotient.mk _
          (AdicCompletion.of _ _ (1 ⊗ₜ[WittVector p (PreTilt R p)] w) : (periodAlg Λ).obj c)) := by
  unfold toPeriodAlgFactorialDvdPowQuotient
  exact (toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta p
    (A := c.ProdRing) (D := (periodAlg Λ).obj c) (periodBaseChangeUnit Λ c)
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
  unfold toPeriodAlgFactorialDvdPowQuotient
  refine toQuotFactorialDvdPowIdealOfFontaineTheta_natural p (periodBaseChangeUnit Λ c)
    _ _ f.toRingHom ((periodAlg Λ).map f).hom.toRingHom (periodBaseChangeUnit Λ d) _ _ ?_
  refine RingHom.ext fun w ↦ ?_
  let g := (wittVectorTilt p R).map f
  have hw := (CommAlgCat.wittVector_map_hom_apply p (tilt.map f) w).trans <|
    congrArg (fun φ ↦ WittVector.map φ w) (c.coe_tiltAlgHom f)
  have hn := congrArg (fun φ ↦ (CommAlgCat.Hom.hom φ) w)
    ((periodBaseChangeAdj Λ).unit.naturality g).symm
  simp only [CommAlgCat.hom_comp, Functor.id_map] at hn
  -- Restriction of scalars keeps the underlying completed-base-change map of `periodAlg`.
  exact hn.trans (congrArg (periodBaseChangeUnit Λ d) hw)

/-- On base scalars, test reduction agrees with reducing `R` into `Λ ⧸ 𝔡(Λ)` and applying the
induced quotient map. -/
theorem toPeriodAlgFactorialDvdPowQuotient_comp_structureMap (c : PadicTest p R) :
    (toPeriodAlgFactorialDvdPowQuotient Λ hΛ c).comp c.structureMap =
      (Ideal.quotientMap _ (algebraMap Λ ((periodAlg Λ).obj c))
        (factorialDvdPowIdeal_le_comap (algebraMap Λ ((periodAlg Λ).obj c)))).comp
        (toQuotFactorialDvdPowIdealOfFontaineTheta p (algebraMap (WittVector p (PreTilt R p)) Λ)
          Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta hΛ) := by
  unfold toPeriodAlgFactorialDvdPowQuotient
  exact (toQuotFactorialDvdPowIdealOfFontaineTheta_natural p
    (algebraMap (WittVector p (PreTilt R p)) Λ) _ hΛ c.structureMap
    (algebraMap Λ ((periodAlg Λ).obj c)) (periodBaseChangeUnit Λ c) _ _
    (periodBaseChangeUnit_comp_structureMap Λ c)).symm

end TauCeti.PadicTest
