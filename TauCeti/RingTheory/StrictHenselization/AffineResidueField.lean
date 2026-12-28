/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.StrictHenselization.ResidueField
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# The strict henselization at a point of an affine scheme

The colimit of the pointed affine étale neighbourhoods of a separable-closure point
has that separable closure as its residue field. More generally, the pointing is surjective
for any commutative target algebra separable over the residue field of the base prime.
Elements outside the prime are units in the colimit, so the localization maps to the
colimit and supplies lifts of the coefficients of a minimal polynomial. A simple root
then lifts on a further pointed étale neighbourhood.

See [Stacks Project, Lemma 10.155.11](https://stacks.math.columbia.edu/tag/04GW).
-/

public section

open IsLocalRing Polynomial TauCeti.Polynomial

namespace TauCeti.StrictHenselization

universe u v

section CommRing

variable (R : Type u) (Ω : Type v) [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- If the point `R → Ω` factors through the residue field of a prime `p`, then the elements of `R`
outside `p` are units in the colimit of pointed étale neighbourhoods, which is therefore an algebra
over the localization of `R` at `p`. -/
theorem isUnit_algebraMap_of_mem_primeCompl (p : Ideal R) [p.IsPrime] [Algebra p.ResidueField Ω]
    [IsScalarTower R p.ResidueField Ω] (s : p.primeCompl) :
    IsUnit (algebraMap R (algebra R Ω) s) := by
  rw [isUnit_iff_isUnit_toTarget R Ω, AlgHom.commutes,
    IsScalarTower.algebraMap_apply R p.ResidueField Ω]
  have hs : algebraMap R p.ResidueField s ≠ 0 :=
    mt Ideal.algebraMap_residueField_eq_zero.mp s.property
  exact (isUnit_iff_ne_zero.mpr hs).map (algebraMap p.ResidueField Ω)

private theorem exists_toTarget_eq_algebraMap_residueField
    (p : Ideal R) [p.IsPrime] [Algebra p.ResidueField Ω] [IsScalarTower R p.ResidueField Ω]
    (k : p.ResidueField) : ∃ a : algebra R Ω, toTarget R Ω a = algebraMap p.ResidueField Ω k := by
  let f : Localization.AtPrime p →ₐ[R] algebra R Ω :=
    IsLocalization.liftAlgHom (f := Algebra.ofId R (algebra R Ω))
      (isUnit_algebraMap_of_mem_primeCompl R Ω p)
  have hcomp : (toTarget R Ω).comp f = (IsScalarTower.toAlgHom R p.ResidueField Ω).comp
      (IsScalarTower.toAlgHom R (Localization.AtPrime p) p.ResidueField) :=
    (IsLocalization.algHom_subsingleton p.primeCompl).elim _ _
  obtain ⟨x, rfl⟩ := residue_surjective k
  refine ⟨f x, ?_⟩
  simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    IsLocalRing.ResidueField.algebraMap_eq] using DFunLike.congr_fun hcomp x

/-- For a commutative target algebra separable over `κ(p)`, every element of the target
comes from a pointed étale neighbourhood. -/
theorem toTarget_surjective_of_residueField (p : Ideal R) [p.IsPrime]
    [Algebra p.ResidueField Ω] [IsScalarTower R p.ResidueField Ω]
    [Algebra.IsSeparable p.ResidueField Ω] :
    Function.Surjective (toTarget R Ω) := by
  intro a
  let K := p.ResidueField
  let f := minpoly K a
  have hm : f.Monic := minpoly.monic (Algebra.IsSeparable.isIntegral K a)
  choose c hc using fun i : Fin f.natDegree ↦
    exists_toTarget_eq_algebraMap_residueField R Ω p (f.coeff i)
  obtain ⟨B, x, hx⟩ := exists_stage_family R Ω c
  let g : Polynomial B.obj.left := monicOfCoeff x
  have hcoef (i : Fin f.natDegree) : B.point (x i) = algebraMap K Ω (f.coeff i) := by
    rw [← toTarget_stage_apply R Ω B, hx, hc]
  have hmap : g.map B.point.toRingHom = f.map (algebraMap K Ω) := by
    rw [← monicOfCoeff_coeff hm rfl, Polynomial.map_monicOfCoeff]
    simp only [Polynomial.map_monicOfCoeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcoef]
  have hroot : g.eval₂ B.point.toRingHom a = 0 := by
    rw [← eval_map, hmap, eval_map_algebraMap]
    exact minpoly.aeval K a
  have hderiv : IsUnit (g.derivative.eval₂ B.point.toRingHom a) := by
    -- Separability of a means its minimal polynomial f is separable.
    have hcop := (Polynomial.separable_def f).mp (Algebra.IsSeparable.isSeparable K a)
    rw [← eval_map, ← derivative_map, hmap, derivative_map, eval_map_algebraMap]
    exact Polynomial.isUnit_aeval_of_isCoprime (minpoly.aeval K a) hcop
  obtain ⟨C, _, y, _, hy⟩ := B.exists_refinement_isRoot g a hroot hderiv
  exact ⟨stage R Ω C y, by rw [toTarget_stage_apply, hy]⟩

end CommRing

variable (R : Type u) (Ω : Type v) [CommRing R] [Field Ω] [Algebra R Ω]

/-- For a separably closed target separable over the residue field of the base prime,
the colimit of pointed étale neighbourhoods is strictly henselian. -/
theorem isStrictlyHenselianLocalRing_algebra_of_residueField (p : Ideal R) [p.IsPrime]
    [Algebra p.ResidueField Ω] [IsScalarTower R p.ResidueField Ω]
    [Algebra.IsSeparable p.ResidueField Ω] [IsSepClosed Ω] :
    IsStrictlyHenselianLocalRing (algebra R Ω) := by
  have : IsSepClosed (ResidueField (algebra R Ω)) :=
    let e := residueFieldAlgEquivOfSurjective (toTarget_surjective_of_residueField R Ω p)
    .of_ringEquiv e.symm.toRingEquiv
  infer_instance

end TauCeti.StrictHenselization
