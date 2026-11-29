/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.StrictHenselization.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

/-!
# The strict henselization at a point of an affine scheme

The colimit of the pointed affine étale neighbourhoods of a separable-closure point
has that separable closure as its residue field. The residue field of the base
prime maps into the residue field of the colimit. Coefficients of a minimal
polynomial can then be represented on a common affine étale neighbourhood, so a
simple root gives a section of a further neighbourhood.

See [Stacks Project, Lemma 10.155.11](https://stacks.math.columbia.edu/tag/04GW).
-/

public section

open IsLocalRing Polynomial TauCeti.Polynomial

namespace TauCeti.StrictHenselization

universe u

variable (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω]

private theorem exists_toTarget_eq_algebraMap_residueField
    (p : Ideal R) [p.IsPrime] [Algebra p.ResidueField Ω] [IsScalarTower R p.ResidueField Ω]
    (k : p.ResidueField) : ∃ a : algebra R Ω, toTarget R Ω a = algebraMap p.ResidueField Ω k := by
  let T := algebra R Ω
  let t := (toTarget R Ω).toRingHom
  let r := (residue T).comp (algebraMap R T)
  have : IsLocalHom t := isLocalHom_toRingHom (f := toTarget R Ω)
  let t' : ResidueField T →+* Ω := ResidueField.lift t
  have ht (a : T) : t' (residue T a) = t a := ResidueField.lift_residue_apply t a
  have hr (x : R) : t' (r x) = algebraMap R Ω x :=
    (ht (algebraMap R T x)).trans ((toTarget R Ω).commutes x)
  have hzero (x : R) : r x = 0 ↔ x ∈ p := by
    rw [← map_eq_zero t', hr, IsScalarTower.algebraMap_apply R p.ResidueField Ω,
      map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  have hp₁ : p ≤ RingHom.ker r := fun x hx ↦ (hzero x).2 hx
  have hp₂ : p.primeCompl ≤ (IsUnit.submonoid (ResidueField T)).comap r :=
    fun x hx ↦ isUnit_iff_ne_zero.mpr fun h ↦ hx ((hzero x).1 h)
  let h := Ideal.ResidueField.lift p r hp₁ hp₂
  have hcomp : t'.comp h = algebraMap p.ResidueField Ω := by
    apply Ideal.ResidueField.ringHom_ext
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.ResidueField.lift_algebraMap, hr,
      IsScalarTower.algebraMap_apply R p.ResidueField Ω]
    rfl
  obtain ⟨a, ha⟩ := residue_surjective (h k)
  exact ⟨a, (ht a).symm.trans ((congrArg t' ha).trans (DFunLike.congr_fun hcomp k))⟩

/-- At a point lying over `p` with separable algebraic values over `κ(p)`, every element
of the target field comes from a pointed étale neighbourhood. -/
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
    rw [← eval_map, hmap, eval_map]
    exact minpoly.aeval K a
  have hderiv : g.derivative.eval₂ B.point.toRingHom a ≠ 0 := by
    rw [← eval_map, ← derivative_map, hmap, derivative_map, eval_map]
    exact (Algebra.IsSeparable.isSeparable K a).aeval_derivative_ne_zero (minpoly.aeval K a)
  have hmap' (q : Polynomial B.obj.left) :
      (q.eval₂ B.obj.hom.hom.toRingHom (ULift.up a)).down = q.eval₂ B.point.toRingHom a := by
    let down : ULift.{u} Ω →+* Ω := ULift.ringEquiv.toRingHom
    have h : down.comp B.obj.hom.hom.toRingHom = B.point.toRingHom :=
      RingHom.ext fun x ↦ (Neighbourhood.point_apply B x).symm
    exact (Polynomial.hom_eval₂ q _ down (ULift.up a)).trans
      (congrArg (fun f ↦ q.eval₂ f a) h)
  obtain ⟨C, _, y, _, hy⟩ := B.exists_refinement_isRoot R Ω g (monic_monicOfCoeff _)
    (ULift.up a) (ULift.ext (by rw [hmap', hroot]; rfl)) (by
      apply (MulEquiv.isUnit_map (ULift.ringEquiv (R := Ω))).mp
      change IsUnit ((g.derivative.eval₂ B.obj.hom.hom.toRingHom (ULift.up a)).down)
      rw [hmap']
      exact isUnit_iff_ne_zero.mpr hderiv)
  refine ⟨stage R Ω C y, ?_⟩
  rw [toTarget_stage_apply, Neighbourhood.point_apply, hy]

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
