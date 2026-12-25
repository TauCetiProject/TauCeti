/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Division

/-!
# Homotopy for a single Koszul coordinate

The operator obtained by dividing the wedged difference satisfies
`d H + H d = 1 - P`. The proof first multiplies by the selected equation and
then uses the anticommutator for left exterior multiplication. The homotopy
on a multiple of an equation is simply a wedge product.

The identities for wedge multiplication are
`koszulDifferential_comp_wedgeLeft_zero` and `wedgeLeft_comp_koszulDifferential_add`
from `TauCeti.RingTheory.KoszulComplex.Basic`.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex.CoordinateDivision

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M} {i : ι} (p : CoordinateDivision b φ i)

/-- On a multiple of the selected equation, the quotient is just left multiplication
by the matching odd generator. -/
@[simp] theorem homotopy_eqn_smul (n : ℕ) (x : ⋀[R]^n M) :
    p.homotopy n (φ (b i) • x) = ExteriorAlgebra.wedgeLeft (b i) n x := by
  apply p.regular_smul (n + 1)
  rw [p.smul_homotopy, map_smulₛₗ, p.subst_self, zero_smul, sub_zero, map_smul]

/-- On a basis product, apply the scalar divided difference to its coefficient. -/
theorem homotopy_basis [LinearOrder ι] {n : ℕ} (s : Set.powersetCard ι n) {r d : R}
    (hd : r - p.subst r = φ (b i) * d) :
    p.homotopy n (r • b.exteriorPower n s) =
      d • ExteriorAlgebra.wedgeLeft (b i) n (b.exteriorPower n s) := by
  apply p.regular_smul (n + 1)
  rw [p.smul_homotopy, map_smulₛₗ, map_sub, map_smul, map_smul,
    p.wedgeLeft_project_basis]
  erw [← sub_smul]
  rw [hd, mul_smul]

theorem differential_homotopy_zero (x : ⋀[R]^0 M) :
    koszulDifferential φ 0 (p.homotopy 0 x) = x - p.project 0 x := by
  apply p.regular_smul 0
  rw [← map_smul, p.smul_homotopy]
  exact LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero φ (b i)) _

theorem homotopy_identity (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    p.homotopy n (koszulDifferential φ n x) +
      koszulDifferential φ (n + 1) (p.homotopy (n + 1) x) =
    x - p.project (n + 1) x := by
  apply p.regular_smul (n + 1)
  rw [smul_add, p.smul_homotopy, ← map_smul, p.smul_homotopy,
    ← p.differential_project, ← map_sub]
  exact LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add φ (b i) n) _

end TauCeti.koszulComplex.CoordinateDivision
