/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Lang's theorem over formal power series

Let `k` be an algebraically closed field of characteristic `p > 0`, let `q = p ^ f` with `f > 0`,
and let `σ` be the `q`-power Frobenius of `k`, acting on `k⟦X⟧` coefficientwise. This file proves
that every invertible matrix `A` over `k⟦X⟧` is `B σ(B)⁻¹` for an invertible matrix `B` over
`k⟦X⟧`, where `σ` acts entrywise: `A σ(B) = B`.

In module terms: a free `k⟦X⟧`-module of finite rank with a `σ`-semilinear map whose matrix in
some basis is invertible has a basis of fixed vectors, the columns of `B` in that basis. With `X`
playing the uniformizer `π` of `k((π))`, a Frobenius module over `k((π))` with a lattice that the
Frobenius maps onto itself is therefore a direct sum of copies of the unit object: unit-root
Frobenius modules are trivial. This is the slope-zero input of the equal-characteristic
Dieudonné–Manin classification.

The ring `k⟦X⟧` is a complete local ring with residue field `k`, and `σ` lifts the `q`-power
Frobenius of `k`. So this is a case of Lang's theorem for `GLₙ` over a complete local ring,
`TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul`.

## Main results

* `PowerSeries.exists_isUnit_mul_map_iterateFrobenius_eq`: every invertible matrix `A` over
  `k⟦X⟧` has an invertible `B` over `k⟦X⟧` with `A σ(B) = B`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1, for fixed vectors of
  unit-root Frobenius modules.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), §4.5, for the
  Dieudonné–Manin classification over a coefficient field with algebraically closed residue
  field.
-/

public section

namespace PowerSeries

open IsLocalRing Matrix

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]
  {p f : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k]

/-- **Lang's theorem over `k⟦X⟧`.** Over an algebraically closed field `k` of characteristic `p`,
let `σ x = x ^ p ^ f` with `f ≠ 0` be the Frobenius, acting on `k⟦X⟧` coefficientwise and on
matrices entrywise. Then every invertible matrix `A` over `k⟦X⟧` is `B σ(B)⁻¹` for an invertible
matrix `B` over `k⟦X⟧`: `A σ(B) = B`. -/
theorem exists_isUnit_mul_map_iterateFrobenius_eq (hf : f ≠ 0) {A : Matrix n n k⟦X⟧}
    (hA : IsUnit A) :
    ∃ B : Matrix n n k⟦X⟧, IsUnit B ∧ A * B.map (map (iterateFrobenius k p f)) = B := by
  -- `k⟦X⟧` is a complete local ring with residue field `k`
  have : IsAdicComplete (maximalIdeal k⟦X⟧) k⟦X⟧ := by
    rw [maximalIdeal_eq_span_X]
    infer_instance
  have : CharP (ResidueField k⟦X⟧) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have : IsAlgClosed (ResidueField k⟦X⟧) := .of_ringEquiv k _ residueFieldOfPowerSeries.symm
  -- and `σ` lifts the Frobenius of `k`
  have hσ (x : k⟦X⟧) :
      residue _ (map (iterateFrobenius k p f) x) = residue _ x ^ p ^ f := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ker_coeff_eq_max_ideal,
      RingHom.mem_ker]
    simp [iterateFrobenius_def]
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, hB⟩ := TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul
    (IsNoetherian.noetherian _) hf hσ A⁻¹
  refine ⟨B, B.isUnit, ?_⟩
  rw [← GeneralLinearGroup.val_map_apply, hB, ← Units.val_mul, mul_inv_cancel_left]

end PowerSeries
