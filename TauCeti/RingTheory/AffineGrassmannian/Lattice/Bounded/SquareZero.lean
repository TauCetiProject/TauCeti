/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded
public import TauCeti.RingTheory.HahnSeries.Map
public import Mathlib.Algebra.DualNumber

/-!
# Square-zero deformations of the standard Laurent lattice

For a square-zero element `a` of any commutative ring, multiplication by `1 + a X⁻¹` carries
the standard lattice to a lattice bounded by `1`. In positive rank, this lattice is different from
the standard one when `a ≠ 0`. In every rank, it becomes standard under every coefficient map
killing `a`. In particular, in positive rank this gives a nonconstant infinitesimal lattice over
the dual numbers of any nonzero commutative ring.

The Laurent-series algebra over power series is Mathlib's localization algebra structure.
Reduction is expressed by the span of the coefficientwise image, the underlying submodule
in `TauCeti.ProjectiveLattice.baseChange`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open scoped LaurentSeries PowerSeries DualNumber
open HahnSeries

namespace TauCeti.ProjectiveLattice

open TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι]

private noncomputable def squareZeroLoopUnit (a : R) (ha : a * a = 0) : R⸨X⸩ˣ :=
  Units.mkOfMulEqOne (1 + single (-1) a) (1 - single (-1) a) (by
    rw [← mul_self_sub_mul_self, mul_one, single_mul_single, ha, single_eq_zero, sub_zero])

variable (ι) in
/-- The image of the standard lattice under multiplication by `1 + a X⁻¹`, for `a² = 0`. -/
noncomputable def squareZeroLattice (a : R) (ha : a * a = 0) :
    ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) :=
  (standard R⟦X⟧ R⸨X⸩ ι).map (LinearEquiv.smulOfUnit (squareZeroLoopUnit a ha))

/-- The square-zero deformation is spanned by `(1 + a X⁻¹)eᵢ`. -/
theorem toSubmodule_squareZeroLattice [DecidableEq ι] (a : R) (ha : a * a = 0) :
    (squareZeroLattice ι a ha).toSubmodule =
      Submodule.span R⟦X⟧ (Set.range fun i : ι ↦ Pi.single i (1 + single (-1) a : R⸨X⸩)) := by
  rw [squareZeroLattice, toSubmodule_map, toSubmodule_standard_eq_span,
    Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  simp [LinearEquiv.smulOfUnit, Units.smul_def, ← Pi.single_smul,
    squareZeroLoopUnit, Units.mkOfMulEqOne]

/-- The square-zero deformation lies between `X R⟦X⟧ⁿ` and `X⁻¹ R⟦X⟧ⁿ`. -/
theorem isBounded_squareZeroLattice (a : R) (ha : a * a = 0) :
    (squareZeroLattice ι a ha).IsBounded 1 := by
  classical
  have h1 : (1 : R⸨X⸩) ∈ lattice R R (-1) := by
    simpa only [map_one] using lattice_antitone (by omega : (-1 : ℤ) ≤ 0)
      (coe_powerSeries_mem_lattice_zero (1 : R⟦X⟧))
  have hu : (1 - single (-1) a : R⸨X⸩) ∈ lattice R R (-1) :=
    sub_mem h1 (single_mem_lattice le_rfl a)
  rw [isBounded_iff]
  constructor
  · intro v hv
    rw [mem_toSubmodule, squareZeroLattice, mem_map, mem_standard]
    intro i
    obtain ⟨p, hp⟩ := mem_lattice_zero_iff.mp
      (mul_mem_lattice hu (mem_piLattice_iff.mp hv i))
    refine ⟨p, ?_⟩
    simpa [LinearEquiv.smulOfUnit, Units.smul_def, squareZeroLoopUnit, Units.mkOfMulEqOne,
      _root_.LaurentSeries.coe_algebraMap] using hp
  · rw [toSubmodule_squareZeroLattice]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine mem_piLattice_iff.mpr fun j ↦ ?_
    by_cases h : j = i
    · subst j
      simpa using add_mem h1 (single_mem_lattice (R := R) le_rfl a)
    · simp [h]

/-- In positive rank, a nonzero square-zero parameter gives a lattice distinct from the standard
lattice. -/
theorem squareZeroLattice_ne_standard [Nonempty ι] {a : R} (ha : a * a = 0) (ha0 : a ≠ 0) :
    squareZeroLattice ι a ha ≠ standard R⟦X⟧ R⸨X⸩ ι := by
  classical
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hv : Pi.single i (1 + single (-1) a : R⸨X⸩) ∈ squareZeroLattice ι a ha := by
    rw [← mem_toSubmodule, toSubmodule_squareZeroLattice]
    exact Submodule.subset_span ⟨i, rfl⟩
  rw [h, mem_standard] at hv
  obtain ⟨p, hp⟩ := hv i
  have hc := congrArg (fun f : R⸨X⸩ ↦ f.coeff (-1)) hp
  apply ha0
  simpa [_root_.LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe, Pi.single_eq_same]
    using hc.symm

/-- Every coefficient map killing the square-zero parameter makes the lattice standard.
The span on the left is the submodule defining base change of the lattice. -/
theorem _root_.RingHom.span_image_squareZeroLattice {A : Type*} [CommRing A]
    (f : R →+* A) (a : R) (ha : a * a = 0) (hfa : f a = 0) :
    Submodule.span A⟦X⟧
      ((fun v : ι → R⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom f (v i)) '' squareZeroLattice ι a ha) =
        (standard A⟦X⟧ A⸨X⸩ ι).toSubmodule := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe]
    rw [← coe_toSubmodule, SetLike.mem_coe, toSubmodule_squareZeroLattice] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      convert (mem_toSubmodule.mpr
        (single_one_mem_standard (B := A⟦X⟧) (K := A⸨X⸩) i)) using 1
      ext j
      simp [Pi.single_apply, apply_ite, hfa, mapRingHom_single]
    | zero =>
      convert (standard A⟦X⟧ A⸨X⸩ ι).toSubmodule.zero_mem using 1
      ext i
      simp
    | add x y hx hy ihx ihy => simpa using add_mem ihx ihy
    | smul p x _ ih =>
      have h := Submodule.smul_mem (standard A⟦X⟧ A⸨X⸩ ι).toSubmodule (PowerSeries.map f p) ih
      convert h using 1
      apply funext
      intro i
      simp only [Pi.smul_apply, Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap,
        map_mul, mapRingHom_apply, map_ofPowerSeries]
  · rw [toSubmodule_standard_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hv : Pi.single i (1 + single (-1) a : R⸨X⸩) ∈ squareZeroLattice ι a ha := by
      rw [← mem_toSubmodule, toSubmodule_squareZeroLattice]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h := Submodule.subset_span (R := A⟦X⟧)
      (s := (fun v : ι → R⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom f (v i)) '' squareZeroLattice ι a ha)
      ⟨_, hv, rfl⟩
    convert h using 1
    ext j
    simp [Pi.single_apply, apply_ite, hfa, mapRingHom_single]

/-- Over the dual numbers of any nonzero commutative ring, the lattice of `1 + ε X⁻¹`
is bounded by `1`, is nonstandard, and reduces to the standard lattice. -/
example (F : Type*) [CommRing F] [Nontrivial F] :
    let Λ := squareZeroLattice (Fin 1) (DualNumber.eps : F[ε]) DualNumber.eps_mul_eps
    Λ.IsBounded 1 ∧ Λ ≠ standard F[ε]⟦X⟧ F[ε]⸨X⸩ (Fin 1) ∧
      Submodule.span F⟦X⟧
        ((fun v : Fin 1 → F[ε]⸨X⸩ ↦ fun i ↦
          HahnSeries.mapRingHom (TrivSqZeroExt.fstHom F F F).toRingHom (v i)) '' Λ) =
        (standard F⟦X⟧ F⸨X⸩ (Fin 1)).toSubmodule := by
  have heps : (DualNumber.eps : F[ε]) ≠ 0 := by
    intro h
    have h1 := congrArg TrivSqZeroExt.snd h
    exact one_ne_zero (by simpa only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] using h1)
  exact ⟨isBounded_squareZeroLattice _ _,
    squareZeroLattice_ne_standard DualNumber.eps_mul_eps heps,
    RingHom.span_image_squareZeroLattice _ _ _ DualNumber.fst_eps⟩

end TauCeti.ProjectiveLattice
