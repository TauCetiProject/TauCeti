/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.RingTheory.AlgebraicIndependent.Basic
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Algebraic independence and automorphisms

## Eigenvectors

Let `A` be a commutative integral domain that is a faithful algebra over a commutative ring `R`,
and let `σ : A →ₐ[R] A` be an `R`-algebra endomorphism. Suppose `(yᵢ)` is a family of nonzero
elements of `A` satisfying `σ (yᵢ) = algebraMap R A (uᵢ) * yᵢ` for scalars `uᵢ : R`. If the
monomial-eigenvalue map `d ↦ ∏ᵢ uᵢ ^ (d i)` on finitely supported exponent tuples `ι →₀ ℕ` is
injective, then distinct monomials in the `yᵢ` are nonzero `σ`-eigenvectors with distinct
eigenvalues, hence `R`-linearly independent by `Module.End.eigenvectors_linearIndependent'`, so
`(yᵢ)` is algebraically independent over `R`
(`AlgHom.algebraicIndependent_of_algHom_eigenvectors`).

## Gluing automorphisms

Let `A` and `B` be extensions of a field `k` in an algebraically closed field `Ω`. If the
multiplication `A ⊗[k] B → Ω` is injective, then automorphisms of `A` and `B` over `k` have a common
extension to `Ω` (`exists_algEquiv_of_injective_productMap`). When `k` is algebraically closed, the
multiplication is injective as soon as some transcendence basis of `A` over `k` is algebraically
independent over `B` (`IsTranscendenceBasis.injective_productMap_of_isAlgClosed`).

## Main results

* `AlgHom.algebraicIndependent_of_algHom_eigenvectors`: nonzero `σ`-eigenvectors whose eigenvalues
  have injective monomial products are algebraically independent over `R`.
* `IsTranscendenceBasis.injective_productMap_of_isAlgClosed`: a criterion for linear disjointness
  over an algebraically closed field.
* `exists_algEquiv_of_injective_productMap`: automorphisms of linearly disjoint extensions glue.
-/

public section

namespace AlgHom

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Algebraic independence of eigenvectors with multiplicatively independent eigenvalues.**
Let `σ : A →ₐ[R] A` be an `R`-algebra endomorphism of a domain `A` faithful over `R`, and let
`y : ι → A` be nonzero elements satisfying `σ (y i) = algebraMap R A (u i) * y i`. If distinct
monomial exponent tuples `d : ι →₀ ℕ` produce distinct products `∏ i, u i ^ d i` in `R`, then `y`
is algebraically independent over `R`. -/
theorem algebraicIndependent_of_algHom_eigenvectors [IsDomain A] [FaithfulSMul R A]
    (σ : A →ₐ[R] A) {u : ι → R} {y : ι → A}
    (hy0 : ∀ i, y i ≠ 0) (hσ : ∀ i, σ (y i) = algebraMap R A (u i) * y i)
    (hu : Function.Injective fun d : ι →₀ ℕ ↦ d.prod fun i k ↦ u i ^ k) :
    AlgebraicIndependent R y := by
  classical
  have : IsDomain R := Function.Injective.isDomain _ (FaithfulSMul.algebraMap_injective R A)
  let f : Module.End R A := σ.toLinearMap
  let μ : (ι →₀ ℕ) → R := fun d ↦ d.prod fun i k ↦ u i ^ k
  let v : (ι →₀ ℕ) → A := fun d ↦ d.prod fun i k ↦ y i ^ k
  have heig (d : ι →₀ ℕ) : f.HasEigenvector (μ d) (v d) := by
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · rw [AlgHom.toLinearMap_apply, Algebra.smul_def, map_finsuppProd, map_finsuppProd,
        ← Finsupp.prod_mul]
      exact Finsupp.prod_congr fun i _ ↦ by rw [map_pow, hσ, mul_pow, map_pow]
    · exact d.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hy0 i)
  exact algebraicIndependent_iff_linearIndependent_monomial.2 <|
    f.eigenvectors_linearIndependent' μ hu v heig

end AlgHom

section Gluing

open TensorProduct

variable {k A B Ω : Type*} [Field k] [Field A] [Field B] [Field Ω] [Algebra k A] [Algebra k B]
  [Algebra k Ω] [Algebra A Ω] [Algebra B Ω] [IsScalarTower k A Ω] [IsScalarTower k B Ω]

/-- Let `A` and `B` be extensions of an algebraically closed field `k` in a field `Ω`. If a
transcendence basis of `A` over `k` is algebraically independent over `B`, then `A` and `B` are
linearly disjoint over `k`: the multiplication `A ⊗[k] B → Ω` is injective. -/
theorem IsTranscendenceBasis.injective_productMap_of_isAlgClosed {ι : Type*} [IsAlgClosed k]
    {x : ι → A} (hx : IsTranscendenceBasis k x)
    (hB : AlgebraicIndependent B fun i ↦ algebraMap A Ω (x i)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k A Ω)
      (IsScalarTower.toAlgHom k B Ω)) := by
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k A Ω)
      (IsScalarTower.toAlgHom k B Ω)
  -- `A ⊗[k] B` is a domain, algebraic over the polynomial ring `B[x]`
  let g : MvPolynomial ι B →+* A ⊗[k] B := MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom fun i ↦ x i ⊗ₜ 1
  let : Algebra (MvPolynomial ι B) (A ⊗[k] B) := g.toAlgebra
  have hμg : μ.toRingHom.comp g =
      (MvPolynomial.aeval (R := B) fun i ↦ algebraMap A Ω (x i)).toRingHom :=
    MvPolynomial.ringHom_ext (fun b ↦ by simp [g, μ]) fun i ↦ by simp [g, μ]
  have hA : Algebra.IsAlgebraic (MvPolynomial ι B) (A ⊗[k] B) := by
    let : Algebra (MvPolynomial ι k) A := (MvPolynomial.aeval (R := k) x).toAlgebra
    have halg : Algebra.IsAlgebraic (MvPolynomial ι k) A := by
      have := hx.isAlgebraic
      exact .of_ringHom_of_comp_eq hx.1.aevalEquiv (RingHom.id A) hx.1.aevalEquiv.surjective
        Function.injective_id (RingHom.ext fun P ↦ by simp [RingHom.algebraMap_toAlgebra])
    refine ⟨fun z ↦ ?_⟩
    induction z with
    | add z w hz hw => exact hz.add hw
    | tmul a b =>
      have ha : IsAlgebraic (MvPolynomial ι B) (a ⊗ₜ[k] (1 : B)) :=
        (halg.isAlgebraic a).ringHom_of_comp_eq (MvPolynomial.map (algebraMap k B))
          (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] B)
          (MvPolynomial.map_injective _ (algebraMap k B).injective)
          (MvPolynomial.ringHom_ext
            (fun c ↦ by
              simp [RingHom.algebraMap_toAlgebra, g, Algebra.TensorProduct.algebraMap_apply])
            fun i ↦ by simp [RingHom.algebraMap_toAlgebra, g])
      have hb : IsAlgebraic (MvPolynomial ι B) ((1 : A) ⊗ₜ[k] b) := by
        convert isAlgebraic_algebraMap (R := MvPolynomial ι B) (A := A ⊗[k] B) (MvPolynomial.C b)
        simp [RingHom.algebraMap_toAlgebra, g]
      simpa using ha.mul hb
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hz0
  refine Ideal.under_ne_bot_of_algebraic_mem (I := RingHom.ker μ.toRingHom) hz0 hz
    (hA.isAlgebraic z) ?_
  rw [Ideal.under_def, RingHom.algebraMap_toAlgebra, RingHom.comap_ker, hμg]
  exact (RingHom.injective_iff_ker_eq_bot _).1 hB

/-- **Gluing automorphisms.** Let `A` and `B` be extensions of a field `k` in an algebraically
closed field `Ω` which are linearly disjoint over `k`. Then any two automorphisms of `A` and of `B`
over `k` are the restrictions of one automorphism of `Ω`. -/
theorem exists_algEquiv_of_injective_productMap [IsAlgClosed Ω]
    (h : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k A Ω)
      (IsScalarTower.toAlgHom k B Ω)))
    (f : A ≃ₐ[k] A) (g : B ≃ₐ[k] B) :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ a : A, σ (algebraMap A Ω a) = algebraMap A Ω (f a)) ∧
      ∀ b : B, σ (algebraMap B Ω b) = algebraMap B Ω (g b) := by
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k A Ω)
      (IsScalarTower.toAlgHom k B Ω)
  let : Algebra (A ⊗[k] B) Ω := μ.toRingHom.toAlgebra
  have : IsScalarTower k (A ⊗[k] B) Ω := .of_algebraMap_eq fun c ↦ (μ.commutes c).symm
  have : FaithfulSMul (A ⊗[k] B) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  obtain ⟨σ, hσ⟩ := (Algebra.TensorProduct.congr f g).exists_algEquiv_apply_algebraMap (Ω := Ω)
  refine ⟨σ, fun a ↦ ?_, fun b ↦ ?_⟩
  · simpa [RingHom.algebraMap_toAlgebra, μ] using hσ (a ⊗ₜ 1)
  · simpa [RingHom.algebraMap_toAlgebra, μ] using hσ (1 ⊗ₜ b)

end Gluing
