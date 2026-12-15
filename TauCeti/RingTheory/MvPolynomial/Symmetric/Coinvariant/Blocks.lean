/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Basic

/-!
# Splitting the coinvariants of `n + m` variables into two blocks

`TauCeti.PolynomialCoinvariant.splitBlocks` is the surjective algebra map from the coinvariant
algebra of `n + m` variables to the tensor product of the coinvariant algebras of the first `n`
and of the last `m` variables. It is `TauCeti.PolynomialCoinvariant.sumTensor` after renaming the
variables along `finSumFinEquiv`.

## Main definitions

* `TauCeti.PolynomialCoinvariant.splitBlocks`: the algebra map
  `R[x₀, …, x_{n+m-1}]_coinv → R[x₀, …, x_{n-1}]_coinv ⊗ R[x₀, …, x_{m-1}]_coinv`, and
  `TauCeti.PolynomialCoinvariant.splitBlocks_surjective`.
-/

public section

noncomputable section

namespace TauCeti.PolynomialCoinvariant

open _root_.MvPolynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] {n m : ℕ}

variable (R n m) in
/-- **Splitting the coinvariants of `n + m` variables into two blocks.** The algebra map from
the coinvariant algebra of `n + m` variables to the tensor product of those of the first `n` and
of the last `m` variables, sending `xᵢ` to `xᵢ ⊗ 1` for `i < n` and to `1 ⊗ xᵢ₋ₙ` otherwise. -/
def splitBlocks : PolynomialCoinvariant R (Fin (n + m)) →ₐ[R]
    PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m) :=
  (sumTensor R (Fin n) (Fin m)).comp (renameEquiv R finSumFinEquiv.symm).toAlgHom

/-- The splitting map renames a representative into the disjoint union of the two blocks and
splits it there. -/
theorem splitBlocks_mk (p : MvPolynomial (Fin (n + m)) R) :
    splitBlocks R n m (mk R _ p) =
      sumTensor R (Fin n) (Fin m) (mk R _ (rename finSumFinEquiv.symm p)) := by
  rw [splitBlocks, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, renameEquiv_mk]

/-- The splitting map sends a variable of the first block to its class in the first factor. -/
@[simp]
theorem splitBlocks_mk_X_castAdd (i : Fin n) :
    splitBlocks R n m (mk R _ (X (Fin.castAdd m i))) = mk R (Fin n) (X i) ⊗ₜ 1 := by
  simp [splitBlocks_mk]

/-- The splitting map sends a variable of the last block to its class in the second factor. -/
@[simp]
theorem splitBlocks_mk_X_natAdd (j : Fin m) :
    splitBlocks R n m (mk R _ (X (Fin.natAdd n j))) = 1 ⊗ₜ mk R (Fin m) (X j) := by
  simp [splitBlocks_mk]

/-- The splitting map sends a polynomial in the first `n` variables to its class in the first
factor. -/
@[simp]
theorem splitBlocks_mk_rename_castAdd (p : MvPolynomial (Fin n) R) :
    splitBlocks R n m (mk R (Fin (n + m)) (rename (Fin.castAdd m) p)) = mk R (Fin n) p ⊗ₜ 1 := by
  have hp : rename finSumFinEquiv.symm (rename (Fin.castAdd m) p) =
      rename Sum.inl (R := R) p := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f p) (funext fun i ↦ by simp)
  rw [splitBlocks_mk, hp, sumTensor_mk_rename_inl]

/-- The splitting map sends a polynomial in the last `m` variables to its class in the second
factor. -/
@[simp]
theorem splitBlocks_mk_rename_natAdd (q : MvPolynomial (Fin m) R) :
    splitBlocks R n m (mk R (Fin (n + m)) (rename (Fin.natAdd n) q)) = 1 ⊗ₜ mk R (Fin m) q := by
  have hq : rename finSumFinEquiv.symm (rename (Fin.natAdd n) q) =
      rename Sum.inr (R := R) q := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f q) (funext fun i ↦ by simp)
  rw [splitBlocks_mk, hq, sumTensor_mk_rename_inr]

/-- The splitting map sends a product of polynomials in the two blocks to the pure tensor of
their classes. -/
theorem splitBlocks_mk_rename_mul_rename (p : MvPolynomial (Fin n) R)
    (q : MvPolynomial (Fin m) R) :
    splitBlocks R n m (mk R (Fin (n + m)) (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q)) =
      mk R (Fin n) p ⊗ₜ mk R (Fin m) q := by
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The splitting map is surjective. -/
theorem splitBlocks_surjective : Function.Surjective (splitBlocks R n m) :=
  sumTensor_surjective.comp (renameEquiv R finSumFinEquiv.symm).surjective

end TauCeti.PolynomialCoinvariant
