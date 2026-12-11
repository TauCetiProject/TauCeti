/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import TauCeti.RingTheory.Derivation.PCurvature.RankOne

/-!
# The `p`-curvature in a basis

Let `∇` be a connection on an `A`-module `M` with a finite basis `b`, and `D` an `R`-derivation
of `A`. In coordinates, the covariant derivative is `∇_D = D + Γ(D)`: `D` acts on coordinates
entry by entry and `Γ(D)` is the connection matrix of `∇` in `b`, whose `j`-th column holds the
coordinates of `∇_D (b j)` (`TauCeti.ModuleConnection.repr_evalDerivation_apply`). Its iterates
act on the basis vectors through the matrices `Γ_k(D)` with

`Γ_0 = 1`, `Γ_{k + 1} = D(Γ_k) + Γ(D) Γ_k`,

where `D(Γ_k)` is `D` applied entrywise (`Derivation.connectionMatrixIterate`). Hence the matrix
of the `p`-curvature `ψ(D) = (∇_D)^p - ∇_{D^[p]}` in `b` is `Γ_p(D) - Γ(D^[p])`
(`TauCeti.ModuleConnection.toMatrix_pCurvature`). The recursion multiplies by `Γ(D)` on the
left: for the Airy connection `Γ = !![0, 1; x, 0]` on `𝔽₃[x]` it gives
`ψ = !![-1, x; x ^ 2, 1]`, whereas multiplying on the right would exchange the diagonal entries.

In rank one, on `A` itself, `∇_D` is the operator `D + a` with `a = ∇_D 1`, and Jacobson's formula
in rank one (`Derivation.rankOne_pCurvature_eq`) makes `ψ(D)` the multiplication by
`a ^ p + D^[p - 1] a - ∇_{D^[p]} 1` (`TauCeti.ModuleConnection.pCurvature_eq_mulLeft`). A
connection on `A` with a horizontal unit, such as `d - du/u` with horizontal section `u`, has
vanishing `p`-curvature (`TauCeti.ModuleConnection.pCurvature_eq_zero_of_isUnit`).

## Main definitions

* `Derivation.connectionMatrixIterate`: the matrices `Γ_k` of the iterates of `D + Γ` on the
  standard basis.
* `TauCeti.ModuleConnection.connectionMatrix`: the connection matrix `Γ(D)` of a connection in a
  basis, `A`-linear in `D`.

## Main statements

* `TauCeti.ModuleConnection.repr_evalDerivation_apply`: `∇_D = D + Γ(D)` in coordinates.
* `TauCeti.ModuleConnection.repr_evalDerivation_pow_basis`: `(∇_D)^k (b j)` has coordinates the
  `j`-th column of `Γ_k(D)`.
* `TauCeti.ModuleConnection.toMatrix_pCurvature`: the matrix of `ψ(D)` is `Γ_p(D) - Γ(D^[p])`.
* `TauCeti.ModuleConnection.pCurvature_eq_mulLeft`: the `p`-curvature of a connection on `A`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §5.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace Derivation

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  [DecidableEq ι]

/-- The matrices `Γ_k` of the iterates of the operator `D + Γ` on `ι → A` on the standard basis:
`Γ_0 = 1` and `Γ_{k + 1} = D(Γ_k) + Γ * Γ_k`, where `D(Γ_k)` is `D` applied entrywise. The
`j`-th column of `Γ_k` is `(D + Γ)^k` applied to the `j`-th standard basis vector. -/
def connectionMatrixIterate (D : Derivation R A A) (Γ : Matrix ι ι A) (k : ℕ) :
    Matrix ι ι A :=
  (fun N : Matrix ι ι A ↦ N.map D + Γ * N)^[k] 1

variable (D : Derivation R A A) (Γ : Matrix ι ι A)

@[simp]
theorem connectionMatrixIterate_zero : D.connectionMatrixIterate Γ 0 = 1 :=
  (rfl)

theorem connectionMatrixIterate_succ (k : ℕ) :
    D.connectionMatrixIterate Γ (k + 1) =
      (D.connectionMatrixIterate Γ k).map D + Γ * D.connectionMatrixIterate Γ k :=
  Function.iterate_succ_apply' _ k 1

@[simp]
theorem connectionMatrixIterate_one : D.connectionMatrixIterate Γ 1 = Γ := by
  ext i j
  by_cases hij : i = j <;>
    simp [connectionMatrixIterate_succ, hij]

/-- Without connection matrix, the iterates of `D` kill the standard basis vectors. -/
@[simp]
theorem connectionMatrixIterate_zero_succ (k : ℕ) :
    D.connectionMatrixIterate (0 : Matrix ι ι A) (k + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [connectionMatrixIterate_succ, ih]; simp

/-- For a connection matrix with a single off-diagonal entry `a` at `(i, j)`, the iterate
`Γ_{k + 1}` has the single entry `D^[k] a` there. For instance, for `D = d/dx` on `𝔽_p[x]` and
`a = x ^ (p - 1)`, Wilson's theorem `(p - 1)! = -1` gives `Γ_p = Matrix.single i j (-1)`. -/
theorem connectionMatrixIterate_single_succ {i j : ι} (hij : i ≠ j) (a : A) (k : ℕ) :
    D.connectionMatrixIterate (Matrix.single i j a) (k + 1) = Matrix.single i j (D^[k] a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [connectionMatrixIterate_succ, ih, Matrix.map_single,
      Matrix.single_mul_single_of_ne (h := hij.symm), add_zero, Function.iterate_succ_apply']

end Derivation

namespace TauCeti.ModuleConnection

variable {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

section ConnectionMatrix

variable [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  (c : ModuleConnection (KaehlerDifferential.D R A) M) (b : Module.Basis ι A M)

/-- The connection matrix `Γ(D)` of a connection in a basis `b`: its `j`-th column holds the
coordinates of the covariant derivative `∇_D (b j)`. It is `A`-linear in `D`. -/
noncomputable def connectionMatrix : Derivation R A A →ₗ[A] Matrix ι ι A where
  toFun D := Matrix.of fun i j ↦ b.repr (c.evalDerivation D (b j)) i
  map_add' D E := by
    ext i j
    simp
  map_smul' a D := by
    ext i j
    simp

@[simp]
theorem connectionMatrix_apply (D : Derivation R A A) (i j : ι) :
    c.connectionMatrix b D i j = b.repr (c.evalDerivation D (b j)) i :=
  (rfl)

variable [Fintype ι]

/-- In coordinates, the covariant derivative is `∇_D = D + Γ(D)`: the coordinates of `∇_D m` are
the derivatives of the coordinates of `m` plus the connection matrix applied to them. -/
theorem repr_evalDerivation_apply (D : Derivation R A A) (m : M) (i : ι) :
    b.repr (c.evalDerivation D m) i =
      D (b.repr m i) + (c.connectionMatrix b D).mulVec (b.repr m) i := by
  classical
  conv_lhs => rw [← b.sum_repr m]
  rw [map_sum, map_sum, Finset.sum_apply']
  simp only [c.evalDerivation_leibniz, map_add, map_smul, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mulVec, dotProduct, connectionMatrix_apply]
  rw [add_comm]
  simp only [mul_comm]

/-- The coordinates of `(∇_D)^k (b j)` are the `j`-th column of `Γ_k(D)`, the `k`-th iterate of
the connection matrix `Γ(D)` (`Derivation.connectionMatrixIterate`). -/
theorem repr_evalDerivation_pow_basis [DecidableEq ι] (D : Derivation R A A) (k : ℕ)
    (i j : ι) :
    b.repr ((c.evalDerivation D ^ k) (b j)) i =
      D.connectionMatrixIterate (c.connectionMatrix b D) k i j := by
  induction k generalizing i with
  | zero =>
    simp [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, repr_evalDerivation_apply, ih,
      Derivation.connectionMatrixIterate_succ]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      ih]

end ConnectionMatrix

section PCurvature

variable [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ)

/-- **The `p`-curvature in a basis.** The matrix of `ψ(D) = (∇_D)^p - ∇_{D^[p]}` in a finite
basis `b` is `Γ_p(D) - Γ(D^[p])`, where `Γ` is the connection matrix in `b` and `Γ_p(D)` its
`p`-th iterate along `D`. -/
theorem toMatrix_pCurvature [Fintype ι] [DecidableEq ι] [ExpChar A p] (b : Module.Basis ι A M)
    (D : Derivation R A A) :
    LinearMap.toMatrix b b (c.pCurvature p D) =
      D.connectionMatrixIterate (c.connectionMatrix b D) p - c.connectionMatrix b (D.pPow p) := by
  ext i j
  rw [LinearMap.toMatrix_apply, pCurvature_apply, map_sub, Finsupp.sub_apply,
    repr_evalDerivation_pow_basis, Matrix.sub_apply, connectionMatrix_apply]

/-- The `p`-curvature along `D` vanishes exactly when `Γ_p(D) = Γ(D^[p])` in a finite basis. -/
theorem pCurvature_eq_zero_iff_connectionMatrixIterate_eq [Fintype ι] [DecidableEq ι] [ExpChar A p]
    (b : Module.Basis ι A M) (D : Derivation R A A) :
    c.pCurvature p D = 0 ↔
      D.connectionMatrixIterate (c.connectionMatrix b D) p = c.connectionMatrix b (D.pPow p) := by
  rw [← (LinearMap.toMatrix b b).map_eq_zero_iff, toMatrix_pCurvature, sub_eq_zero]

end PCurvature

section RankOne

variable (c : ModuleConnection (KaehlerDifferential.D R A) A)

/-- On `A` itself, the covariant derivative along `D` is the operator `D + a`, with `a = ∇_D 1`
acting by multiplication. -/
theorem evalDerivation_eq_add_mulLeft (D : Derivation R A A) :
    c.evalDerivation D = D.toLinearMap + LinearMap.mulLeft R (c.evalDerivation D 1) := by
  ext x
  have h := c.evalDerivation_leibniz D x 1
  simp only [smul_eq_mul, mul_one] at h
  simp only [LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply, h]
  ring

/-- **The `p`-curvature of a connection on `A`.** With `a = ∇_D 1` and `b = ∇_{D^[p]} 1`, the
`p`-curvature along `D` is multiplication by `a ^ p + D^[p - 1] a - b`. -/
theorem pCurvature_eq_mulLeft (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) :
    c.pCurvature p D = LinearMap.mulLeft A
      ((c.evalDerivation D 1) ^ p + D^[p - 1] (c.evalDerivation D 1) -
        c.evalDerivation (D.pPow p) 1) := by
  have h := Derivation.rankOne_pCurvature_eq (R := R) p D (c.evalDerivation D 1)
    (c.evalDerivation (D.pPow p) 1)
  rw [← evalDerivation_eq_add_mulLeft, ← evalDerivation_eq_add_mulLeft] at h
  apply LinearMap.restrictScalars_injective R
  rw [pCurvature_restrictScalars, h]
  ext
  simp

/-- A connection on `A` with a horizontal unit has vanishing `p`-curvature. -/
theorem pCurvature_eq_zero_of_isUnit (p : ℕ) [ExpChar A p] {u : A} (hu : IsUnit u) (hc : c u = 0)
    (D : Derivation R A A) : c.pCurvature p D = 0 := by
  ext
  have h := c.pCurvature_apply_eq_zero_of_apply_eq_zero p D hc
  rw [← mul_one u, ← smul_eq_mul, map_smul, hu.smul_eq_zero] at h
  simpa using h

end RankOne

end TauCeti.ModuleConnection
