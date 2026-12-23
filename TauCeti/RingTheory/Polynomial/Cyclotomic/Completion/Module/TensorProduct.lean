/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Exact
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module.TensorProduct

/-!
# The tensor comparison for the cyclotomic completion of polynomial modules

For an `R`-module `M` and a set `S` of orders, the tensor comparison
`TauCeti.PolyFamilyLimitModule.ofTensorProduct` is the `R[q]^S`-linear map
`R[q]^S ⊗[R] M → M[q]^S` that sends `a ⊗ m` to `a` times the image of the constant vector `m`. It
commutes with the maps induced by linear maps `M → M'` and with restriction to a smaller set of
orders. For `M = R` it is multiplication `R[q]^S ⊗[R] R ≃ R[q]^S`, under the identification of the
completion of `R[q]` as a module with the ring completion.

It is bijective for every finitely presented module `M`, over every commutative ring and for every
set of orders, and surjective for every finitely generated `M`. In general, its image consists of
the elements that come from `P[q]^S` for a finitely generated submodule `P` of `M`. For the set of
all positive orders, the factorial series `∑ P_n • b n` with `b n ∈ M` converges for every sequence
`b`, and lies in the image exactly when the `b n` lie in a common finitely generated submodule. So
`∑ P_n • (1 / n!)` is not in the image for the `ℤ`-module `ℚ`, and `∑ P_n • e_n` is not in the image
for the free `ℤ`-module with basis `e_0, e_1, …`.

## Main definitions

* `TauCeti.CycloCompletionModule.ofTensorProductEquiv R S M`: the isomorphism
  `R[q]^S ⊗[R] M ≃ M[q]^S` for `M` finitely presented.

## Main results

* `TauCeti.CycloCompletionModule.ofTensorProduct_bijective`,
  `TauCeti.CycloCompletionModule.ofTensorProduct_surjective`: bijectivity for `M` finitely
  presented, and surjectivity for `M` finitely generated.
* `TauCeti.CycloCompletionModule.map_ofTensorProduct`,
  `TauCeti.CycloCompletionModule.restrict_ofTensorProduct`: naturality in `M` and in `S`.
* `TauCeti.CycloCompletionModule.scalarEquiv_ofTensorProduct`: the case `M = R`.
* `TauCeti.CycloCompletionModule.mem_range_ofTensorProduct_iff`: the image.
* `TauCeti.CycloCompletionModule.mem_range_ofTensorProduct_iff_of_hasSum_factorialPoly`: the
  factorial series in the image.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.3,
  and the proof of Lemma 3.1 for the monic coefficient blocks.
-/

public section

open Polynomial PolynomialModule
open scoped TensorProduct

namespace TauCeti.CycloCompletionModule

open PolyFamilyLimitModule (of ofTensorProduct ofTensorProduct_tmul)

variable {R : Type*} [CommRing R] {S : Set ℕ}
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-! ### Naturality -/

/-- The tensor comparison is natural in `M`. -/
@[simp]
theorem map_ofTensorProduct (φ : M →ₗ[R] M') (t : CycloCompletion R S ⊗[R] M) :
    map φ (ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M t) =
      ofTensorProduct _ M' (φ.baseChange (CycloCompletion R S) t) := by
  rw [map_def, PolyFamilyLimitModule.map_ofTensorProduct]

/-- The tensor comparison commutes with restriction to a smaller set of orders. -/
@[simp]
theorem restrict_ofTensorProduct {T : Set ℕ} (hTS : T ⊆ S) (t : CycloCompletion R S ⊗[R] M) :
    restrict hTS (ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M t) =
      ofTensorProduct _ M ((CycloCompletion.restrict R hTS).toLinearMap.rTensor M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    rw [ofTensorProduct_tmul, map_smulₛₗ, restrict_of, LinearMap.rTensor_tmul,
      ofTensorProduct_tmul, AlgHom.toLinearMap_apply, AlgHom.coe_toRingHom]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For `M = R`, the tensor comparison is the isomorphism `R[q]^S ⊗[R] R ≃ R[q]^S`, under the
identification of the completion of the module `R[q]` with the ring `R[q]^S`. -/
@[simp]
theorem scalarEquiv_ofTensorProduct (t : CycloCompletion R S ⊗[R] R) :
    scalarEquiv (ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) R t) =
      TensorProduct.AlgebraTensorModule.rid R (CycloCompletion R S) (CycloCompletion R S) t := by
  rw [scalarEquiv_def, PolyFamilyLimitModule.polyFamilyLimitModuleEquiv_symm_ofTensorProduct]

/-! ### Bijectivity -/

variable (R S M) in
/-- The tensor comparison `R[q]^S ⊗[R] M → M[q]^S` is surjective for a finitely generated
module `M`. -/
theorem ofTensorProduct_surjective [Module.Finite R M] :
    Function.Surjective (ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M) :=
  PolyFamilyLimitModule.ofTensorProduct_surjective cycloIndex.directed_dvd
    exists_dvd_cycloChainIndex

variable (R S M) in
/-- **The tensor comparison** `R[q]^S ⊗[R] M → M[q]^S` is bijective for a finitely presented
module `M`. -/
theorem ofTensorProduct_bijective [Module.FinitePresentation R M] :
    Function.Bijective (ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M) :=
  PolyFamilyLimitModule.ofTensorProduct_bijective (isMonicCofinalChain_cycloChain R S)

variable (R S M) in
/-- For a finitely presented module `M`, the completion `M[q]^S` is the base change
`R[q]^S ⊗[R] M`, by the tensor comparison. -/
noncomputable def ofTensorProductEquiv [Module.FinitePresentation R M] :
    CycloCompletion R S ⊗[R] M ≃ₗ[CycloCompletion R S] CycloCompletionModule R S M :=
  .ofBijective _ (ofTensorProduct_bijective R S M)

@[simp]
theorem ofTensorProductEquiv_apply [Module.FinitePresentation R M]
    (t : CycloCompletion R S ⊗[R] M) :
    ofTensorProductEquiv R S M t = ofTensorProduct _ M t :=
  LinearEquiv.ofBijective_apply _ _

/-- The tensor comparison cancels its inverse. -/
@[simp]
theorem ofTensorProduct_ofTensorProductEquiv_symm [Module.FinitePresentation R M]
    (x : CycloCompletionModule R S M) :
    ofTensorProduct _ M ((ofTensorProductEquiv R S M).symm x) = x := by
  rw [← ofTensorProductEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The inverse of the tensor comparison cancels it. -/
@[simp]
theorem ofTensorProductEquiv_symm_ofTensorProduct [Module.FinitePresentation R M]
    (t : CycloCompletion R S ⊗[R] M) :
    (ofTensorProductEquiv R S M).symm (ofTensorProduct _ M t) = t := by
  rw [← ofTensorProductEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The inverse of the tensor comparison sends the image of the constant vector `m` to `1 ⊗ m`. -/
@[simp]
theorem ofTensorProductEquiv_symm_of_single_zero [Module.FinitePresentation R M] (m : M) :
    (ofTensorProductEquiv R S M).symm (of _ _ (single R 0 m)) = 1 ⊗ₜ m := by
  rw [LinearEquiv.symm_apply_eq, ofTensorProductEquiv_apply, ofTensorProduct_tmul, one_smul]

/-! ### The image -/

/-- **The image of the tensor comparison** `R[q]^S ⊗[R] M → M[q]^S` consists of the elements that
come from `P[q]^S` for some finitely generated submodule `P` of `M`. -/
theorem mem_range_ofTensorProduct_iff {x : CycloCompletionModule R S M} :
    x ∈ LinearMap.range (ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M) ↔
      ∃ P : Submodule R M, P.FG ∧ x ∈ LinearMap.range (map (S := S) P.subtype) := by
  simp only [PolyFamilyLimitModule.mem_range_ofTensorProduct_iff cycloIndex.directed_dvd
    exists_dvd_cycloChainIndex, map_def]

/-- For the set of all positive orders, the sum of a factorial series `∑ P_n • b n` with constant
vectors `b n ∈ M` lies in the image of the tensor comparison exactly when the `b n` lie in a common
finitely generated submodule of `M`. -/
theorem mem_range_ofTensorProduct_iff_of_hasSum_factorialPoly {b : ℕ → M}
    {x : CycloCompletionModule R {n | 0 < n} M}
    (hx : HasSum (fun n ↦ of _ _ (factorialPoly R n • single R 0 (b n))) x) :
    x ∈ LinearMap.range (ofTensorProduct (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) M) ↔
      ∃ P : Submodule R M, P.FG ∧ ∀ n, b n ∈ P := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R M
    have := Module.subsingleton R (CycloCompletionModule R {n | 0 < n} M)
    exact iff_of_true ⟨0, Subsingleton.elim _ _⟩
      ⟨⊥, Submodule.fg_bot, fun n ↦ (Submodule.mem_bot R).2 (Subsingleton.elim _ _)⟩
  -- The series is `∑ (-1) ^ n P_n • ((-1) ^ n • b n)`, along the chain of the `(-1) ^ n P_n`.
  have hdeg (n : ℕ) : (factorialIndex R n : R[X]).natDegree = n * (n + 1) / 2 := by
    rw [coe_factorialIndex]
    rcases neg_one_pow_eq_or R[X] n with h | h <;> simp [h, natDegree_factorialPoly]
  have hb (n : ℕ) (P : Submodule R M) : (-1 : R) ^ n • b n ∈ P ↔ b n ∈ P :=
    P.smul_mem_iff_of_isUnit (isUnit_neg_one.pow n)
  simp only [← hb]
  refine PolyFamilyLimitModule.mem_range_ofTensorProduct_iff_of_hasSum
    (isMonicCofinalChain_factorialIndex R) (fun n ↦ ?_) ?_
  · have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hdeg, hdeg, h]
    lia
  · refine hx.congr_fun fun n ↦ ?_
    rw [coe_factorialIndex, single_smul]
    rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]

end TauCeti.CycloCompletionModule
