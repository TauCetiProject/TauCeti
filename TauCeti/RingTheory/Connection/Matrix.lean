/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Derivation.Matrix

/-!
# Connections in a basis

Let `∇` be a connection on an `A`-module `M` with a finite basis `b`, and `D` an `R`-derivation
of `A`. In coordinates, the covariant derivative is `∇_D = D + Γ(D)`: `D` acts on coordinates
entry by entry and `Γ(D)` is the connection matrix of `∇` in `b`, whose `j`-th column holds the
coordinates of `∇_D (b j)` (`TauCeti.ModuleConnection.repr_evalDerivation_apply`). Hence the
powers of `∇_D` act on the basis vectors through the matrices `Γ_k(D)` with
`Γ_0 = 1` and `Γ_{k + 1} = D(Γ_k) + Γ(D) Γ_k` (`Derivation.connectionMatrixIterate`), in any
characteristic (`TauCeti.ModuleConnection.repr_evalDerivation_pow_basis`).

## Main definitions

* `TauCeti.ModuleConnection.connectionMatrix`: the connection matrix `Γ(D)` of a connection in a
  basis, `A`-linear in `D`.

## Main statements

* `TauCeti.ModuleConnection.repr_evalDerivation_apply`: `∇_D = D + Γ(D)` in coordinates.
* `TauCeti.ModuleConnection.repr_evalDerivation_pow_basis`: `(∇_D)^k (b j)` has coordinates the
  `j`-th column of `Γ_k(D)`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §5.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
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
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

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

end TauCeti.ModuleConnection
