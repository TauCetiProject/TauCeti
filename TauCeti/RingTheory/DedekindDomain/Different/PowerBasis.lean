/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The trace-dual power basis of a monogenic order

When an integral power basis generator also generates an order, the field trace-dual basis
spans its complementary module over the base ring. This is the monogenic specialization of
`Submodule.traceDual_span_of_basis` (see Neukirch, *Algebraic Number Theory*, III §2).
-/

public section

open Polynomial

namespace PowerBasis

/-- If `B = A[x]` and the image of `x` in `L` is an integral power basis generator, then
its trace-dual power basis spans the complementary module of the image of `B`. -/
theorem traceDual_span_of_adjoin_eq_top {A K B L : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing B] [Field L] [Algebra A B] [Algebra A L] [Algebra K L] [Algebra B L]
    [IsScalarTower A K L] [IsScalarTower A B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (pb : PowerBasis K L) (hInt : IsIntegral A pb.gen) {x : B}
    (hx : algebraMap B L x = pb.gen) (hgen : Algebra.adjoin A {x} = ⊤) :
    (Submodule.traceDual A K (1 : Submodule B L)).restrictScalars A =
      Submodule.span A (Set.range pb.basis.traceDual) := by
  classical
  apply Submodule.traceDual_span_of_basis A _ pb.basis
  let ϕ := IsScalarTower.toAlgHom A B L
  have hϕ : ϕ x = pb.gen := hx
  have hdim : (minpoly A pb.gen).natDegree = pb.dim := by
    simpa only [minpoly.isIntegrallyClosed_eq_field_fractions' K hInt,
      (minpoly.monic hInt).natDegree_map] using pb.natDegree_minpoly
  have hspan : ((Finset.range pb.dim).image (pb.gen ^ ·) : Set L) = Set.range pb.basis := by
    ext z
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Set.mem_range, pb.basis_eq_pow]
    exact ⟨fun ⟨j, hj, eq⟩ ↦ ⟨⟨j, hj⟩, eq⟩, fun ⟨j, hj⟩ ↦ ⟨j, j.isLt, hj⟩⟩
  -- Both modules are the image of `A[x]` in `L`.
  rw [Submodule.one_eq_range]
  have hadjoin : (Algebra.adjoin A {pb.gen}).toSubmodule =
      (LinearMap.range (Algebra.linearMap B L)).restrictScalars A := by
    rw [← hϕ, ← AlgHom.map_adjoin_singleton, hgen, Algebra.map_top]
    rfl
  rw [← hadjoin, ← Submodule.span_range_natDegree_eq_adjoin
    (minpoly.monic hInt) (minpoly.aeval A pb.gen), hdim, hspan]

end PowerBasis
