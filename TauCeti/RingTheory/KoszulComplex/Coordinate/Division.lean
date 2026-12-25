/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Projection
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Division by one equation on the Koszul complex

Write `P` for the substitution setting one coordinate and its generator to zero.
The difference `x - P x` need not be divisible by that coordinate. After wedging on
the left by the corresponding generator it is divisible, since the terms already
containing that generator disappear. Regularity then makes this quotient unique.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex

/-- A substitution admitting division of coefficient differences by a regular equation. -/
structure CoordinateDivision {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (φ : Module.Dual R M) (i : ι)
    extends CoordinateProjection b φ i where
  /-- Multiplication by the selected coordinate is injective. -/
  regular : IsRegular (φ (b i))
  /-- A coefficient minus its restriction is a multiple of the coordinate. -/
  dvd_sub : ∀ r, φ (b i) ∣ r - subst r

namespace CoordinateDivision

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M} {i : ι} (p : CoordinateDivision b φ i)

include p in
theorem regular_smul (n : ℕ) {x y : ⋀[R]^n M} (h : φ (b i) • x = φ (b i) • y) : x = y := by
  let _ := Module.Free.of_basis b
  exact (show IsSMulRegular (⋀[R]^n M) (φ (b i)) from p.regular.isSMulRegular) h

/-- The wedge of the difference has a quotient by the equation in every degree. -/
theorem exists_quotient (n : ℕ) (x : ⋀[R]^n M) :
    ∃ y : ⋀[R]^(n + 1) M, φ (b i) • y =
      ExteriorAlgebra.wedgeLeft (b i) n (x - p.project n x) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let f := LinearMap.lsmul R (⋀[R]^(n + 1) M) (φ (b i))
  change _ ∈ LinearMap.range f
  rw [← (b.exteriorPower n).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, ← Finset.sum_sub_distrib, map_sum]
  apply Submodule.sum_mem
  intro s _
  rw [map_smulₛₗ, map_sub, map_smul, map_smul, p.wedgeLeft_project_basis]
  erw [← sub_smul]
  obtain ⟨d, hd⟩ := p.dvd_sub ((b.exteriorPower n).repr x s)
  rw [hd, mul_smul]
  exact ⟨_, rfl⟩

/-- Wedging by the selected generator and dividing the difference. This is additive
and is linear over the coefficients fixed by the substitution. -/
def homotopy (n : ℕ) : ⋀[R]^n M →+ ⋀[R]^(n + 1) M where
  toFun x := (p.exists_quotient n x).choose
  map_zero' := by
    apply p.regular_smul (n + 1)
    rw [(p.exists_quotient n 0).choose_spec]
    simp
  map_add' x y := by
    apply p.regular_smul (n + 1)
    rw [smul_add, (p.exists_quotient n (x + y)).choose_spec,
      (p.exists_quotient n x).choose_spec, (p.exists_quotient n y).choose_spec]
    simp only [map_sub, map_add]
    abel

/-- The division identity characterizing the operator. -/
theorem smul_homotopy (n : ℕ) (x : ⋀[R]^n M) :
    φ (b i) • p.homotopy n x = ExteriorAlgebra.wedgeLeft (b i) n (x - p.project n x) :=
  (p.exists_quotient n x).choose_spec

theorem homotopy_smul (n : ℕ) {r : R} (h : p.subst r = r) (x : ⋀[R]^n M) :
    p.homotopy n (r • x) = r • p.homotopy n x := by
  apply p.regular_smul (n + 1)
  rw [p.smul_homotopy, smul_comm (φ (b i)), p.smul_homotopy, map_smulₛₗ, h]
  erw [← smul_sub]
  rw [map_smul]

end CoordinateDivision

end TauCeti.koszulComplex
