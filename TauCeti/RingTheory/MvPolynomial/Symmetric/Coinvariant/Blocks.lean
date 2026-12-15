/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# Splitting the coinvariants of `n + m` variables into two blocks

`TauCeti.PolynomialCoinvariant.splitBlocks` is the surjective algebra map from the coinvariant
algebra of `n + m` variables to the tensor product of the coinvariant algebras of the first `n`
and of the last `m` variables. It is `TauCeti.PolynomialCoinvariant.sumTensor` after renaming the
variables along `finSumFinEquiv`.

Renaming the variables along a bijection gives `PolynomialCoinvariant.renameEquiv`. For a
disjoint union `σ ⊕ τ` of two finite alphabets, a polynomial symmetric in all the variables is
symmetric in each alphabet, so `PolynomialCoinvariant.sumTensor` maps the coinvariant algebra of
`σ ⊕ τ` onto the tensor product of those of `σ` and of `τ`; it is well defined because
`e_n(x, y) = ∑_{i + j = n} e_i(x) e_j(y)` (`TauCeti.esymm_sum_type`). Over a field, for the
nilHecke algebra this is the passage to the head of a parabolic restriction, in
`TauCeti.Algebra.NilHecke.Restriction.OuterTensor`.

## Main definitions

* `TauCeti.PolynomialCoinvariant.splitBlocks`: the algebra map
  `R[x₀, …, x_{n+m-1}]_coinv → R[x₀, …, x_{n-1}]_coinv ⊗ R[x₀, …, x_{m-1}]_coinv`, and
  `TauCeti.PolynomialCoinvariant.splitBlocks_surjective`.
-/

public section

noncomputable section

namespace TauCeti.PolynomialCoinvariant

open _root_.MvPolynomial

section SumAlphabet

/-! ### Coinvariants of a disjoint union of two alphabets

A polynomial symmetric in the alphabet `σ ⊕ τ` is symmetric in each alphabet separately, so the
coinvariant algebra of `σ ⊕ τ` maps onto the tensor product of those of `σ` and of `τ`. -/

open scoped TensorProduct

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- The class of an elementary symmetric polynomial of positive degree is zero. -/
@[simp]
theorem mk_esymm_eq_zero [Fintype σ] {n : ℕ} (hn : n ≠ 0) : mk R σ (esymm σ R n) = 0 := by
  simp [mk_of_isSymmetric (esymm_isSymmetric σ R n), hn]

private theorem aeval_sum_elim_rename_inl (p : MvPolynomial σ R) :
    aeval (Sum.elim (fun i ↦ mk R σ (X i) ⊗ₜ[R] (1 : PolynomialCoinvariant R τ))
      (fun j ↦ 1 ⊗ₜ mk R τ (X j))) (rename Sum.inl p) = mk R σ p ⊗ₜ 1 := by
  rw [aeval_rename]
  exact AlgHom.congr_fun (algHom_ext (A := PolynomialCoinvariant R σ ⊗[R]
    PolynomialCoinvariant R τ) (f := aeval _)
    (g := Algebra.TensorProduct.includeLeft.comp (mk R σ)) fun i ↦ by simp) p

private theorem aeval_sum_elim_rename_inr (p : MvPolynomial τ R) :
    aeval (Sum.elim (fun i ↦ mk R σ (X i) ⊗ₜ[R] (1 : PolynomialCoinvariant R τ))
      (fun j ↦ 1 ⊗ₜ mk R τ (X j))) (rename Sum.inr p) = 1 ⊗ₜ mk R τ p := by
  rw [aeval_rename]
  exact AlgHom.congr_fun (algHom_ext (A := PolynomialCoinvariant R σ ⊗[R]
    PolynomialCoinvariant R τ) (f := aeval _)
    (g := Algebra.TensorProduct.includeRight.comp (mk R τ)) fun j ↦ by simp) p

section Rename

/-- Renaming the variables along a bijection maps the symmetric augmentation ideal onto the
symmetric augmentation ideal. -/
theorem map_rename_symmetricAugmentationIdeal (e : σ ≃ τ) :
    (symmetricAugmentationIdeal R σ).map (rename e : MvPolynomial σ R →ₐ[R] _) =
      symmetricAugmentationIdeal R τ := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 <| symmetricAugmentationIdeal_le_iff.2
    fun p hp h0 ↦ mk_eq_zero_iff.mp (by
      simpa only [AlgHom.coe_toRingHom] using
        (mk_of_isSymmetric (hp.rename e)).trans (by simp [constantCoeff_rename, h0])))
    (symmetricAugmentationIdeal_le_iff.2 fun q hq h0 ↦ ?_)
  have hq' : rename e (rename e.symm q) = q := by simp [rename_rename]
  rw [← hq']
  exact Ideal.mem_map_of_mem _
    (mk_eq_zero_iff.mp (by
      rw [mk_of_isSymmetric (hq.rename e.symm), constantCoeff_rename, h0, map_zero]))

variable (R) in
/-- **Renaming the variables of the coinvariant algebra** along a bijection `e : σ ≃ τ`. -/
def renameEquiv (e : σ ≃ τ) : PolynomialCoinvariant R σ ≃ₐ[R] PolynomialCoinvariant R τ :=
  Ideal.quotientEquivAlg _ _ (MvPolynomial.renameEquiv R e)
    (map_rename_symmetricAugmentationIdeal e).symm

/-- Renaming coinvariants renames their polynomial representatives. -/
@[simp]
theorem renameEquiv_mk (e : σ ≃ τ) (p : MvPolynomial σ R) :
    renameEquiv R e (mk R σ p) = mk R τ (rename e p) := by
  rw [mk_def, mk_def]
  rfl

/-- The inverse of renaming along `e` renames representatives along `e.symm`. -/
@[simp]
theorem renameEquiv_symm_mk (e : σ ≃ τ) (p : MvPolynomial τ R) :
    (renameEquiv R e).symm (mk R τ p) = mk R σ (rename e.symm p) := by
  rw [mk_def, mk_def]
  rfl

end Rename

private theorem aeval_sum_elim_esymm [Fintype σ] [Fintype τ] (r : ℕ) :
    aeval (Sum.elim (fun i ↦ mk R σ (X i) ⊗ₜ[R] (1 : PolynomialCoinvariant R τ))
      (fun j ↦ 1 ⊗ₜ mk R τ (X j))) (esymm (σ ⊕ τ) R (r + 1)) = 0 := by
  rw [esymm_sum_type, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [map_mul, aeval_sum_elim_rename_inl, aeval_sum_elim_rename_inr]
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · have h2 : p.2 ≠ 0 := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [mk_esymm_eq_zero h2, TensorProduct.tmul_zero]
    exact mul_zero (M₀ := PolynomialCoinvariant R σ ⊗[R] PolynomialCoinvariant R τ) _
  · rw [mk_esymm_eq_zero h.ne', TensorProduct.zero_tmul]
    exact zero_mul (M₀ := PolynomialCoinvariant R σ ⊗[R] PolynomialCoinvariant R τ) _

variable [Finite σ] [Finite τ]

variable (R σ τ)

/-- **Splitting the coinvariants of a disjoint union of alphabets.** The algebra map from the
coinvariant algebra of `σ ⊕ τ` to the tensor product of those of `σ` and of `τ` sending the class
of `xᵢ` to `xᵢ ⊗ 1` for `i ∈ σ` and to `1 ⊗ xᵢ` for `i ∈ τ`. -/
def sumTensor : PolynomialCoinvariant R (σ ⊕ τ) →ₐ[R]
    PolynomialCoinvariant R σ ⊗[R] PolynomialCoinvariant R τ :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim (fun i ↦ mk R σ (X i) ⊗ₜ[R] 1)
    (fun j ↦ 1 ⊗ₜ[R] mk R τ (X j))))
    fun _ hp ↦ by
      let := Fintype.ofFinite σ
      let := Fintype.ofFinite τ
      exact (symmetricAugmentationIdeal_le_ker_iff).mpr aeval_sum_elim_esymm hp

variable {R σ τ}

/-- The splitting map evaluates representatives at `xᵢ ⊗ 1` and `1 ⊗ xᵢ`. -/
theorem sumTensor_mk (p : MvPolynomial (σ ⊕ τ) R) :
    sumTensor R σ τ (mk R (σ ⊕ τ) p) =
      aeval (Sum.elim (fun i ↦ mk R σ (X i) ⊗ₜ[R] 1) (fun j ↦ 1 ⊗ₜ[R] mk R τ (X j))) p := by
  rw [mk_def]
  rfl

/-- The splitting map sends a polynomial in the first alphabet to its class in the first
factor. -/
@[simp]
theorem sumTensor_mk_rename_inl (p : MvPolynomial σ R) :
    sumTensor R σ τ (mk R (σ ⊕ τ) (rename Sum.inl p)) = mk R σ p ⊗ₜ 1 := by
  rw [sumTensor_mk, aeval_sum_elim_rename_inl]

/-- The splitting map sends a polynomial in the second alphabet to its class in the second
factor. -/
@[simp]
theorem sumTensor_mk_rename_inr (p : MvPolynomial τ R) :
    sumTensor R σ τ (mk R (σ ⊕ τ) (rename Sum.inr p)) = 1 ⊗ₜ mk R τ p := by
  rw [sumTensor_mk, aeval_sum_elim_rename_inr]

/-- The splitting map sends a variable of the first alphabet to its class in the first factor. -/
@[simp]
theorem sumTensor_mk_X_inl (i : σ) :
    sumTensor R σ τ (mk R (σ ⊕ τ) (X (Sum.inl i))) = mk R σ (X i) ⊗ₜ 1 := by
  rw [sumTensor_mk, aeval_X, Sum.elim_inl]

/-- The splitting map sends a variable of the second alphabet to its class in the second
factor. -/
@[simp]
theorem sumTensor_mk_X_inr (j : τ) :
    sumTensor R σ τ (mk R (σ ⊕ τ) (X (Sum.inr j))) = 1 ⊗ₜ mk R τ (X j) := by
  rw [sumTensor_mk, aeval_X, Sum.elim_inr]

/-- The splitting map is surjective. -/
theorem sumTensor_surjective : Function.Surjective (sumTensor R σ τ) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨p, rfl⟩ := mk_surjective a
    obtain ⟨q, rfl⟩ := mk_surjective b
    exact ⟨mk R (σ ⊕ τ) (rename Sum.inl p * rename Sum.inr q), by simp⟩
  | add y z hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ _ _⟩

omit [Finite σ] [Finite τ] in
/-- **Linear maps out of the coinvariants of a disjoint union of alphabets** agree once they
agree on the classes of products `p(x) q(y)` of polynomials in the two alphabets, here the images
of `σ` and of `τ` under a bijection `e : σ ⊕ τ ≃ υ`. -/
theorem linearMap_ext_mk_rename_mul_rename {υ M : Type*} [AddCommMonoid M] [Module R M]
    (e : σ ⊕ τ ≃ υ) {f g : PolynomialCoinvariant R υ →ₗ[R] M}
    (h : ∀ (p : MvPolynomial σ R) (q : MvPolynomial τ R),
      f (mk R υ (rename (e ∘ Sum.inl) p * rename (e ∘ Sum.inr) q)) =
        g (mk R υ (rename (e ∘ Sum.inl) p * rename (e ∘ Sum.inr) q))) :
    f = g := by
  let φ : MvPolynomial σ R ⊗[R] MvPolynomial τ R →ₗ[R] PolynomialCoinvariant R υ :=
    ((mk R υ).comp ((MvPolynomial.renameEquiv R e).toAlgHom.comp
      (tensorEquivSum R σ τ R).toAlgHom)).toLinearMap
  have hφ : Function.Surjective φ :=
    (mk_surjective (R := R) (σ := υ)).comp ((MvPolynomial.renameEquiv R e).surjective.comp
      (tensorEquivSum R σ τ R).surjective)
  have hl : (tensorEquivSum R σ τ R).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      rename Sum.inl := algHom_ext fun i ↦ by simp
  have hr : ((tensorEquivSum R σ τ R).toAlgHom.restrictScalars R).comp
      Algebra.TensorProduct.includeRight = rename Sum.inr := algHom_ext fun j ↦ by simp
  refine (LinearMap.cancel_right hφ).1 (TensorProduct.ext' fun p q ↦ ?_)
  have hpq : tensorEquivSum R σ τ R (p ⊗ₜ q) = rename Sum.inl p * rename Sum.inr q := by
    rw [← AlgHom.congr_fun hl p, ← AlgHom.congr_fun hr q]
    simp [← map_mul]
  simpa [φ, hpq, rename_rename] using h p q

end SumAlphabet

end TauCeti.PolynomialCoinvariant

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
