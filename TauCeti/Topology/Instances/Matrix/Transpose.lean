/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Star
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The transpose of matrices, topologically

For the entrywise product topologies, `Matrix.transpose` is continuous in both directions, so it is
a homeomorphism `Matrix m n R ≃ₜ Matrix n m R`.

An `m × n` matrix `x` over a commutative star semiring, written as a vector `x : m × n → R`, has
the conjugate transpose `p ↦ star (x p.swap)` on `n × m`. For a unit `c`, the scaled conjugate
transpose `z ↦ c zᴴ` is a continuous additive equivalence, with inverse `z ↦ star c⁻¹ zᴴ`, and it
scales and conjugates the hermitian pairing: `(c yᴴ)* (c xᴴ) = c* c conj (y* x)`.

## Main definitions

* `Matrix.transposeHomeomorph`: `Matrix.transpose` as a homeomorphism.
* `TauCeti.mulStarSwapEquiv`: the continuous additive equivalence
  `(m × n → R) ≃ₜ+ (n × m → R)`, `z ↦ ((i, j) ↦ c * star (z (j, i)))`, for a unit `c`.

## Main results

* `TauCeti.star_mulStarSwapEquiv_dotProduct`: the scaled conjugate transpose multiplies the
  conjugate of the hermitian pairing by `star c * c`.

## Attribution

`TauCeti.mulStarSwapEquiv` and `TauCeti.star_mulStarSwapEquiv_dotProduct` generalise the finite
part `finEquiv` of `New.flipCoords` and its pairing identity `dot_finEquiv`, in
`src/Lib/Weil/DualPair/Flip.lean` of https://github.com/leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean), from a unit `c` of
the integral finite adeles of a CM field with `star c * c = -1` to a unit of any topological
commutative star semiring.
-/

public section

namespace Matrix

variable (m n R : Type*) [TopologicalSpace R]

/-- `Matrix.transpose` as a homeomorphism `Matrix m n R ≃ₜ Matrix n m R`, for the entrywise
product topologies. -/
def transposeHomeomorph : Matrix m n R ≃ₜ Matrix n m R where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose
  continuous_toFun := continuous_id.matrix_transpose
  continuous_invFun := continuous_id.matrix_transpose

/-- The inverse of `Matrix.transposeHomeomorph` is again the transpose. -/
@[simp]
theorem transposeHomeomorph_symm :
    (transposeHomeomorph m n R).symm = transposeHomeomorph n m R :=
  (rfl)

variable {m n R}

/-- `Matrix.transposeHomeomorph` is the transpose. -/
@[simp]
theorem transposeHomeomorph_apply (A : Matrix m n R) : transposeHomeomorph m n R A = Aᵀ :=
  (rfl)

end Matrix

namespace TauCeti

open Matrix

variable {R : Type*} [CommSemiring R] [StarRing R] [TopologicalSpace R] [ContinuousMul R]
  [ContinuousStar R] {m n : Type*}

/-- The **scaled conjugate transpose** `z ↦ ((i, j) ↦ c * star (z (j, i)))` of vectorised
matrices, for a unit `c`, as a continuous additive equivalence: reindexing along `Equiv.prodComm`,
then `star`, then multiplication by `c`. Its inverse is
`z ↦ ((i, j) ↦ star c⁻¹ * star (z (j, i)))`. -/
def mulStarSwapEquiv (c : Rˣ) : (m × n → R) ≃ₜ+ (n × m → R) :=
  ((ContinuousLinearEquiv.piCongrLeft ℕ (fun _ : n × m ↦ R) (Equiv.prodComm m n)).trans
    ((starL' ℕ).trans (ContinuousLinearEquiv.smulLeft c))).toContinuousAddEquiv

@[simp]
theorem mulStarSwapEquiv_apply (c : Rˣ) (z : m × n → R) (p : n × m) :
    mulStarSwapEquiv c z p = c * star (z p.swap) :=
  (rfl)

@[simp]
theorem mulStarSwapEquiv_symm_apply (c : Rˣ) (z : n × m → R) (p : m × n) :
    (mulStarSwapEquiv c).symm z p = star (↑c⁻¹ : R) * star (z p.swap) := by
  have h : mulStarSwapEquiv c (fun q ↦ star (↑c⁻¹ : R) * star (z q.swap)) = z := by
    ext q
    simp [star_mul']
  conv_lhs => rw [← h, ContinuousAddEquiv.symm_apply_apply]

/-- The scaled conjugate transpose multiplies the conjugate of the hermitian pairing by
`star c * c`: `(c yᴴ)* (c xᴴ) = c* c conj (y* x)`. -/
@[simp]
theorem star_mulStarSwapEquiv_dotProduct [Fintype m] [Fintype n] (c : Rˣ) (x y : m × n → R) :
    star (mulStarSwapEquiv c y) ⬝ᵥ mulStarSwapEquiv c x =
      star (c : R) * c * star (star y ⬝ᵥ x) := by
  have h (z : m × n → R) : mulStarSwapEquiv c z = (c : R) • (star z ∘ Equiv.prodComm n m) := by
    ext p
    simp
  have hs : star (star y ∘ Equiv.prodComm n m) = y ∘ Equiv.prodComm n m := by
    ext p
    simp
  rw [h, h, star_smul_dotProduct_smul, hs, comp_equiv_dotProduct_comp_equiv, mul_comm (c : R),
    star_dotProduct, star_star, dotProduct_comm]

end TauCeti
