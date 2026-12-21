/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.Algebra.GradedFunLike

/-!
# Tensor products and splittings of free graded-commutative algebras

If `A` is free graded-commutative on generators `x i`, `i : ι`, and `B` on generators `y j`,
`j : κ`, then the Koszul-signed tensor product `A ᵍ⊗ B` is free graded-commutative on the
generators `x i ᵍ⊗ₜ 1` and `1 ᵍ⊗ₜ y j`, indexed by the ordered sum `ι ⊕ₗ κ` in which every
generator of `A` precedes every generator of `B`: `ΛV ⊗ ΛW ≅ Λ(V ⊕ W)`. No hypothesis on the
ground ring is needed. Ordering the generators of `A` first makes each standard monomial of
`A ᵍ⊗ B` the pure tensor of a standard monomial of `A` and one of `B`, so the standard monomials
form the tensor product of the two bases.

Conversely, partition the generators of a free graded-commutative algebra into a subset and its
complement. When multiplication by 2 is injective on the coefficient ring, multiplication
identifies the Koszul-signed tensor product of the two generated subalgebras with the original
algebra, preserving total degree.

These describe the algebra underlying a Hirsch extension `B ⊗ ΛW` of a Sullivan algebra `B`,
separating its old and new generators, and the model `ΛV ⊗ ΛW` of a product of spaces.
The splitting uses the universal properties of the presentation and of the graded tensor
product, as in `TauCeti.SignedSym.prodEquiv` for signed symmetric algebras.

## Main results

* `TauCeti.IsFreeGradedCommutative.gradedTensorProduct`: the Koszul-signed tensor product of free
  graded-commutative algebras is free graded-commutative on the two families of generators.
* `TauCeti.IsFreeGradedCommutative.adjoinComplTensorEquiv`: when multiplication by 2 is
  injective, the algebra equivalence from the tensor product of the subalgebras on `S` and on
  `Sᶜ`, which is multiplication (`TauCeti.IsFreeGradedCommutative.adjoinComplTensorEquiv_tmul`).

## References

* Y. Félix, S. Halperin, J.-C. Thomas, *Rational homotopy theory*, Graduate Texts in Mathematics
  205, Springer, 2001, §3.
* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Publ. Math. IHÉS 48
  (1978), Definition 5.1, for Hirsch extensions.
-/

public section

open scoped TensorProduct

namespace TauCeti

section TensorProduct

open Finsupp

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {degx : ι → ℕ} {degy : κ → ℕ}

omit [LinearOrder ι] [LinearOrder κ] in
/-- An exponent vector over `ι ⊕ₗ κ` is a pair of exponent vectors over `ι` and `κ`: the splitting
`Finsupp.sumLexFinsuppEquivProdFinsupp`, restricted to exponent vectors. -/
private noncomputable def exponentVectorSumEquiv :
    ExponentVector degx × ExponentVector degy ≃ ExponentVector (Sum.elim degx degy ∘ ofLex) :=
  Equiv.subtypeProdEquivProd.symm.trans <|
    (sumLexFinsuppEquivProdFinsupp.symm.subtypeEquiv fun p ↦ by
      refine ⟨fun h a ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · obtain ⟨i | j, rfl⟩ := toLex.surjective a
        · simpa only [sumLexFinsuppEquivProdFinsupp_symm_toLex_inl, Function.comp_apply,
            ofLex_toLex, Sum.elim_inl] using h.1 i
        · simpa only [sumLexFinsuppEquivProdFinsupp_symm_toLex_inr, Function.comp_apply,
            ofLex_toLex, Sum.elim_inr] using h.2 j
      · simpa only [sumLexFinsuppEquivProdFinsupp_symm_toLex_inl, Function.comp_apply,
          ofLex_toLex, Sum.elim_inl] using h (toLex (Sum.inl i))
      · simpa only [sumLexFinsuppEquivProdFinsupp_symm_toLex_inr, Function.comp_apply,
          ofLex_toLex, Sum.elim_inr] using h (toLex (Sum.inr j)))

omit [LinearOrder ι] [LinearOrder κ] in
private theorem coe_exponentVectorSumEquiv (p : ExponentVector degx × ExponentVector degy) :
    (exponentVectorSumEquiv p).val =
      p.1.val.mapDomain (toLex ∘ Sum.inl) + p.2.val.mapDomain (toLex ∘ Sum.inr) := by
  simp only [exponentVectorSumEquiv, Equiv.subtypeProdEquivProd, Equiv.trans_apply,
    Equiv.coe_fn_symm_mk, Equiv.subtypeEquiv_apply, sumLexFinsuppEquivProdFinsupp_symm_apply]

variable {K A B : Type*} [CommRing K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {x : ι → A} {y : κ → B}

namespace IsFreeGradedCommutative

/-- Under the splitting of exponent vectors, the standard monomials in the generators of the
tensor product are the tensor product of the two bases of standard monomials. -/
private theorem standardMonomial_comp_sumEquiv
    (hx : IsFreeGradedCommutative 𝒜 x degx) (hy : IsFreeGradedCommutative ℬ y degy) :
    (fun f : ExponentVector (Sum.elim degx degy ∘ ofLex) ↦ standardMonomial
      (Sum.elim (fun i ↦ x i ᵍ⊗ₜ[K] (1 : B)) (fun j ↦ (1 : A) ᵍ⊗ₜ[K] y j) ∘ ofLex) f.val) ∘
        exponentVectorSumEquiv =
      (hx.basis.tensorProduct hy.basis).map (GradedTensorProduct.of K 𝒜 ℬ) := by
  ext p
  have hl : (fun i ↦ x i ᵍ⊗ₜ[K] (1 : B)) = GradedTensorProduct.includeLeft 𝒜 ℬ ∘ x :=
    funext fun i ↦ (GradedTensorProduct.includeLeft_apply 𝒜 ℬ (x i)).symm
  have hr : (fun j ↦ (1 : A) ᵍ⊗ₜ[K] y j) = GradedTensorProduct.includeRight 𝒜 ℬ ∘ y :=
    funext fun j ↦ (GradedTensorProduct.includeRight_apply 𝒜 ℬ (y j)).symm
  rw [Function.comp_apply, coe_exponentVectorSumEquiv, hl, hr, standardMonomial_sumElim_ofLex,
    ← map_standardMonomial, ← map_standardMonomial, GradedTensorProduct.includeLeft_apply,
    GradedTensorProduct.includeRight_apply, GradedTensorProduct.tmul_one_mul_one_tmul,
    Module.Basis.map_apply, Module.Basis.tensorProduct_apply', basis_apply, basis_apply]

/-- **`ΛV ⊗ ΛW = Λ(V ⊕ W)`.** The Koszul-signed tensor product of a free graded-commutative
algebra on the `x i` and one on the `y j` is free graded-commutative on the `x i ᵍ⊗ₜ 1` and the
`1 ᵍ⊗ₜ y j`, indexed by the ordered sum `ι ⊕ₗ κ`, for the total-degree grading. -/
theorem gradedTensorProduct (hx : IsFreeGradedCommutative 𝒜 x degx)
    (hy : IsFreeGradedCommutative ℬ y degy) :
    IsFreeGradedCommutative (gradedTensorGrading 𝒜 ℬ)
      (Sum.elim (fun i ↦ x i ᵍ⊗ₜ[K] (1 : B)) (fun j ↦ (1 : A) ᵍ⊗ₜ[K] y j) ∘ ofLex)
      (Sum.elim degx degy ∘ ofLex) where
  mem a := by
    obtain ⟨i | j, rfl⟩ := toLex.surjective a
    · simpa using tmul_mem_gradedTensorGrading 𝒜 ℬ (hx.mem i) (SetLike.one_mem_graded ℬ)
    · simpa using tmul_mem_gradedTensorGrading 𝒜 ℬ (SetLike.one_mem_graded 𝒜) (hy.mem j)
  mul_comm a b := by
    obtain ⟨i | j, rfl⟩ := toLex.surjective a <;> obtain ⟨i' | j', rfl⟩ := toLex.surjective b
    · simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inl,
        ← GradedTensorProduct.includeLeft_apply, ← map_mul, hx.mul_comm i i', Units.smul_def,
        map_zsmul]
    · simpa only [Function.comp_apply, ofLex_toLex, Sum.elim_inl, Sum.elim_inr,
        Int.negOnePow_def] using gradedTensor_tmul_one_mul_one_tmul_comm (hx.mem i) (hy.mem j')
    · simpa only [Function.comp_apply, ofLex_toLex, Sum.elim_inl, Sum.elim_inr,
        Int.negOnePow_def, smul_smul, _root_.mul_comm (degy j : ℤ), Int.units_mul_self,
        one_smul] using
        congrArg (((-1 : ℤˣ) ^ ((degx i' : ℤ) * degy j)) • ·)
          (gradedTensor_tmul_one_mul_one_tmul_comm (hx.mem i') (hy.mem j)).symm
    · simp only [Function.comp_apply, ofLex_toLex, Sum.elim_inr,
        ← GradedTensorProduct.includeRight_apply, ← map_mul, hy.mul_comm j j', Units.smul_def,
        map_zsmul]
  linearIndependent := by
    rw [← linearIndependent_equiv exponentVectorSumEquiv,
      standardMonomial_comp_sumEquiv hx hy]
    exact Module.Basis.linearIndependent _
  span_eq_top := by
    rw [← exponentVectorSumEquiv.surjective.range_comp,
      standardMonomial_comp_sumEquiv hx hy]
    exact Module.Basis.span_eq _

end IsFreeGradedCommutative

end TensorProduct

end TauCeti

namespace TauCeti.IsFreeGradedCommutative

variable {K A ι : Type*} [CommRing K] [Ring A] [Algebra K A] [LinearOrder ι]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {x : ι → A} {deg : ι → ℕ}
  (hx : IsFreeGradedCommutative 𝒜 x deg)

variable (S : Set ι) (h₂ : IsSMulRegular K (2 : K))

local notation "𝒮" => Subalgebra.grading (Algebra.adjoin K (x '' S)) 𝒜
local notation "𝒯" => Subalgebra.grading (Algebra.adjoin K (x '' Sᶜ)) 𝒜

section Construction

variable [GradedAlgebra ((Algebra.adjoin K (x '' S)).grading 𝒜)]
  [GradedAlgebra ((Algebra.adjoin K (x '' Sᶜ)).grading 𝒜)]

/-- Multiplication of the two complementary subalgebras as a graded algebra map. -/
private noncomputable def adjoinMul : gradedTensorGrading 𝒮 𝒯 →ₐᵍ[K] 𝒜 :=
  gradedTensorLift 𝒮 𝒯 𝒜 ((Algebra.adjoin K (x '' S)).gradedVal 𝒜)
    ((Algebra.adjoin K (x '' Sᶜ)).gradedVal 𝒜) fun i j a b ↦ by
      rw [_root_.mul_comm j i, ← Int.negOnePow_def]
      simp only [Subalgebra.coe_gradedVal]
      exact hx.mul_comm_of_mem ((Subalgebra.mem_grading_iff _ 𝒜).mp a.property)
        ((Subalgebra.mem_grading_iff _ 𝒜).mp b.property)

private theorem adjoinMul_tmul (a : Algebra.adjoin K (x '' S)) (b : Algebra.adjoin K (x '' Sᶜ)) :
    hx.adjoinMul S (a ᵍ⊗ₜ[K] b) = (a : A) * b := by
  simp [adjoinMul, Subalgebra.coe_gradedVal]

/-- Place each generator in its own tensor factor. -/
private noncomputable def splitGen (i : ι) : 𝒮 ᵍ⊗[K] 𝒯 := by
  classical
  exact if h : i ∈ S then
    GradedTensorProduct.includeLeft 𝒮 𝒯 (Algebra.adjoinImageGen K x S ⟨i, h⟩)
  else
    GradedTensorProduct.includeRight 𝒮 𝒯 (Algebra.adjoinImageGen K x Sᶜ ⟨i, h⟩)

omit [GradedAlgebra 𝒜] in
include hx in
private theorem splitGen_mul_comm (i j : ι) :
    splitGen (𝒜 := 𝒜) (x := x) S i * splitGen S j =
      ((deg i : ℤ) * deg j).negOnePow • (splitGen S j * splitGen S i) := by
  classical
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [splitGen, hi, hj, dite_true,
    dite_false]
  · rw [← map_mul, hx.adjoinImageGen_mul_comm, AlgHom.map_smul_of_tower, map_mul]
  · rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
      Int.negOnePow_def]
    exact gradedTensor_tmul_one_mul_one_tmul_comm (hx.adjoinImageGen_mem S ⟨i, hi⟩)
      (hx.adjoinImageGen_mem Sᶜ ⟨j, hj⟩)
  · rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
      Int.negOnePow_def]
    exact gradedTensor_one_tmul_mul_tmul_one_comm (hx.adjoinImageGen_mem Sᶜ ⟨i, hi⟩)
      (hx.adjoinImageGen_mem S ⟨j, hj⟩)
  · rw [← map_mul, hx.adjoinImageGen_mul_comm, AlgHom.map_smul_of_tower, map_mul]

omit [GradedAlgebra 𝒜] [LinearOrder ι] in
private theorem splitGen_mul_self (i : ι) (hsq : x i * x i = 0) :
    splitGen (𝒜 := 𝒜) (x := x) S i * splitGen S i = 0 := by
  classical
  have h (T : Set ι) (hi : i ∈ T) :
      Algebra.adjoinImageGen K x T ⟨i, hi⟩ * Algebra.adjoinImageGen K x T ⟨i, hi⟩ = 0 :=
    Subtype.ext (by simpa using hsq)
  by_cases hi : i ∈ S
  · simp only [splitGen, dite_eq_left hi, ← map_mul, h S hi, map_zero]
  · simp only [splitGen, dite_eq_right hi, ← map_mul, h Sᶜ hi, map_zero]

/-- Extend the placement of the generators to an algebra homomorphism. -/
private noncomputable def adjoinSplit : A →ₐ[K] (𝒮 ᵍ⊗[K] 𝒯) :=
  hx.liftOfOddSqZero (splitGen (𝒜 := 𝒜) (x := x) S) (hx.splitGen_mul_comm S)
    (fun _ hi ↦ hx.mul_self_eq_zero_of_isSMulRegular h₂ hi)
    (fun i hi ↦ splitGen_mul_self S i (hx.mul_self_eq_zero_of_isSMulRegular h₂ hi))

private theorem adjoinMul_comp_adjoinSplit :
    (hx.adjoinMul S).toAlgHom.comp (hx.adjoinSplit S h₂) = AlgHom.id K A := by
  apply hx.algHom_ext
  intro i
  by_cases hi : i ∈ S <;> simp [adjoinSplit, splitGen, hi, adjoinMul_tmul]

private theorem adjoinSplit_comp_adjoinMul :
    (hx.adjoinSplit S h₂).comp (hx.adjoinMul S).toAlgHom = AlgHom.id K (𝒮 ᵍ⊗[K] 𝒯) := by
  refine GradedTensorProduct.algHom_ext 𝒮 𝒯
    (AlgHom.ext_of_adjoin_eq_top (Algebra.adjoin_adjoin_coe_preimage (R := K) (s := x '' S)) ?_)
    (AlgHom.ext_of_adjoin_eq_top (Algebra.adjoin_adjoin_coe_preimage (R := K) (s := x '' Sᶜ)) ?_)
  · rintro ⟨a, ha⟩ ⟨i, hi, rfl⟩
    have h : Algebra.adjoinImageGen K x S ⟨i, hi⟩ = ⟨x i, ha⟩ :=
      Subtype.ext (Algebra.coe_adjoinImageGen x S ⟨i, hi⟩)
    simp [adjoinSplit, splitGen, hi, adjoinMul_tmul, h]
  · rintro ⟨a, ha⟩ ⟨i, hi, rfl⟩
    have hni : i ∉ S := hi
    have h : Algebra.adjoinImageGen K x Sᶜ ⟨i, hi⟩ = ⟨x i, ha⟩ :=
      Subtype.ext (Algebra.coe_adjoinImageGen x Sᶜ ⟨i, hi⟩)
    simp [adjoinSplit, splitGen, hni, adjoinMul_tmul, h]

end Construction

-- Instance search cannot recover `deg` or `hx` from the induced grading. Capture them in
-- the family and inline its instances wherever a tensor product or pure tensor is formed.
local notation "adjoinGradings" =>
  (fun T : Set ι ↦ Subalgebra.gradedAlgebra (isHomogeneous_adjoin_image hx T))
local notation "withAdjoinGrading " e:arg => (letI := adjoinGradings; e)

/-- Multiplication identifies the graded tensor product of the subalgebras generated by
complementary subsets with the original free graded-commutative algebra. -/
noncomputable def adjoinComplTensorEquiv : withAdjoinGrading (𝒮 ᵍ⊗[K] 𝒯) ≃ₐ[K] A :=
  withAdjoinGrading (AlgEquiv.ofAlgHom (hx.adjoinMul S).toAlgHom (hx.adjoinSplit S h₂)
    (hx.adjoinMul_comp_adjoinSplit S h₂) (hx.adjoinSplit_comp_adjoinMul S h₂))

private theorem adjoinComplTensorEquiv_toAlgHom :
    (hx.adjoinComplTensorEquiv S h₂).toAlgHom = withAdjoinGrading ((hx.adjoinMul S).toAlgHom) :=
  rfl

/-- The equivalence sends a pure tensor to the product in the given order. -/
@[simp]
theorem adjoinComplTensorEquiv_tmul (a : Algebra.adjoin K (x '' S))
    (b : Algebra.adjoin K (x '' Sᶜ)) :
    hx.adjoinComplTensorEquiv S h₂ (withAdjoinGrading (a ᵍ⊗ₜ[K] b)) = (a : A) * b := by
  rw [← AlgEquiv.toAlgHom_apply, adjoinComplTensorEquiv_toAlgHom,
    GradedAlgHom.coe_toAlgHom, adjoinMul_tmul]

/-- An element of the left subalgebra splits as `a ⊗ 1`. -/
@[simp]
theorem adjoinComplTensorEquiv_symm_coe_left (a : Algebra.adjoin K (x '' S)) :
    (hx.adjoinComplTensorEquiv S h₂).symm (a : A) = withAdjoinGrading (a ᵍ⊗ₜ[K] 1) := by
  apply (hx.adjoinComplTensorEquiv S h₂).injective
  simp

/-- An element of the right subalgebra splits as `1 ⊗ b`. -/
@[simp]
theorem adjoinComplTensorEquiv_symm_coe_right (b : Algebra.adjoin K (x '' Sᶜ)) :
    (hx.adjoinComplTensorEquiv S h₂).symm (b : A) = withAdjoinGrading (1 ᵍ⊗ₜ[K] b) := by
  apply (hx.adjoinComplTensorEquiv S h₂).injective
  simp

/-- The inverse places a generator indexed by the subset in the left tensor factor. -/
@[simp]
theorem adjoinComplTensorEquiv_symm_x_of_mem {i : ι} (hi : i ∈ S) :
    (hx.adjoinComplTensorEquiv S h₂).symm (x i) =
      withAdjoinGrading (Algebra.adjoinImageGen K x S ⟨i, hi⟩ ᵍ⊗ₜ[K] 1) := by
  simpa only [Algebra.coe_adjoinImageGen] using
    hx.adjoinComplTensorEquiv_symm_coe_left S h₂ (Algebra.adjoinImageGen K x S ⟨i, hi⟩)

/-- The inverse places a generator indexed by the complement in the right tensor factor. -/
@[simp]
theorem adjoinComplTensorEquiv_symm_x_of_notMem {i : ι} (hi : i ∉ S) :
    (hx.adjoinComplTensorEquiv S h₂).symm (x i) =
      withAdjoinGrading (1 ᵍ⊗ₜ[K] Algebra.adjoinImageGen K x Sᶜ ⟨i, hi⟩) := by
  simpa only [Algebra.coe_adjoinImageGen] using
    hx.adjoinComplTensorEquiv_symm_coe_right S h₂ (Algebra.adjoinImageGen K x Sᶜ ⟨i, hi⟩)

/-- The tensor decomposition identifies the homogeneous pieces in every total degree. -/
@[simp]
theorem adjoinComplTensorEquiv_mem_iff {p : ℤ} {z} :
    hx.adjoinComplTensorEquiv S h₂ z ∈ 𝒜 p ↔
      z ∈ withAdjoinGrading (gradedTensorGrading 𝒮 𝒯 p) := by
  have hinj := (hx.adjoinComplTensorEquiv S h₂).injective
  rw [← AlgEquiv.coe_toAlgHom, adjoinComplTensorEquiv_toAlgHom] at hinj
  rw [← AlgEquiv.toAlgHom_apply, adjoinComplTensorEquiv_toAlgHom]
  exact withAdjoinGrading (Graded.map_mem_iff_of_injective (hx.adjoinMul S) hinj)

end TauCeti.IsFreeGradedCommutative
