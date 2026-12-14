/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Matrix
public import TauCeti.RingTheory.Derivation.PCurvature.Basic

/-!
# The `p`-curvature in a basis

Let `∇` be a connection on an `A`-module `M` with a finite basis `b`, and `D` an `R`-derivation
of `A`. In coordinates, the covariant derivative is `∇_D = D + Γ(D)`, where `Γ(D)` is the
connection matrix of `∇` in `b` (`TauCeti.ModuleConnection.connectionMatrix`), and its powers act
on the basis vectors through the matrices `Γ_k(D)` with

`Γ_0 = 1`, `Γ_{k + 1} = D(Γ_k) + Γ(D) Γ_k`,

where `D(Γ_k)` is `D` applied entrywise (`Derivation.connectionMatrixIterate`). Hence the matrix
of the `p`-curvature `ψ(D) = (∇_D)^p - ∇_{D^[p]}` in `b` is `Γ_p(D) - Γ(D^[p])`
(`TauCeti.ModuleConnection.toMatrix_pCurvature`). The recursion multiplies by `Γ(D)` on the
left: for the Airy connection `Γ = !![0, 1; x, 0]` on `𝔽₃[x]` it gives
`ψ = !![-1, x; x ^ 2, 1]`, whereas multiplying on the right would exchange the diagonal entries.

## Main statements

* `TauCeti.ModuleConnection.toMatrix_pCurvature`: the matrix of `ψ(D)` is `Γ_p(D) - Γ(D^[p])`.
* `TauCeti.ModuleConnection.pCurvature_eq_zero_iff_connectionMatrixIterate_eq`: `ψ(D) = 0` if and
  only if `Γ_p(D) = Γ(D^[p])`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §5.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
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

end TauCeti.ModuleConnection
