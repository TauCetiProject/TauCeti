/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.CompositionSeries.InclusionMatrix
import TauCeti.RingTheory.Semisimple.Multiplicity
import TauCeti.RingTheory.Semisimple.Trace.Basic

/-!
# Inclusion matrices: uniqueness of trace vectors and spaces of homomorphisms

Let `φ : A → B` be a homomorphism of algebras over a field `K`, and let `W j` be finite-dimensional
`B`-modules. This file complements `TauCeti.RingTheory.CompositionSeries.InclusionMatrix` with two
statements about the inclusion matrix `φ.inclusionMatrix V W` that use simple `A`-modules on which
`A` acts through all `K`-linear endomorphisms, or semisimplicity of the `W j` over `A`.

* Let `V` be a complete finite family of pairwise non-isomorphic finite-dimensional simple
  `A`-modules, and suppose that `A` maps onto each `End_K(V i)`. Then the trace vector relative to
  `V` of the restriction to `A` of a functional on `B` is unique, so it is the one given by the
  inclusion matrix.
* If `W j` is semisimple over `A` and `V i` is simple, then the space of `A`-linear maps from `V i`
  to `W j` has dimension `Λ j i * dim End_A(V i)`, for `Λ` the inclusion matrix.

Over an algebraically closed field every finite-dimensional simple `A`-module satisfies the
surjectivity hypothesis, and `End_A(V i) = K`.

## Main results

* `AlgHom.eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace_of_surjective`: with `V` as in the
  first item, if a functional on `B` has trace vector `t` and its restriction to `A` has trace
  vector `s`, then `s = t ᵥ* Λ`. The case of an algebraically closed field is
  `AlgHom.eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace`. When `A` is semisimple, every
  tracial functional on `A` has a trace vector relative to such a family, by
  `IsSemisimpleRing.existsUnique_apply_eq_sum_mul_trace_lsmul_of_surjective`.
* `AlgHom.finrank_linearMap_eq_inclusionMatrix_mul_finrank_end`: the dimension of the space of
  `A`-linear maps from `V i` to `W j` over any field. Over an algebraically closed field it is the
  entry of the inclusion matrix, by `AlgHom.inclusionMatrix_apply_eq_finrank_linearMap`.

## References

The trace vector of a restricted functional and the entries of the inclusion matrix as
multiplicities are classical for inclusions of finite-dimensional semisimple algebras:

* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, Chapter 2, §2.3 (inclusion matrices and
  Bratteli diagrams) and §2.5 (traces).
* V. F. R. Jones and V. S. Sunder, *Introduction to subfactors*, LMS Lecture Note Series 234,
  Cambridge University Press, 1997.

The inclusion matrix used here is the generalisation through Jordan-Hölder multiplicities of
`TauCeti.RingTheory.CompositionSeries.InclusionMatrix`.
-/

public section

open Module TauCeti

namespace AlgHom

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] {ι κ : Type*}

section TraceVector

variable (φ : A →ₐ[K] B) [Fintype ι] [Fintype κ]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module A (V i)]
  [∀ i, IsScalarTower K A (V i)] [∀ i, IsSimpleModule A (V i)] [∀ i, FiniteDimensional K (V i)]
  (W : κ → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]

/-- **Uniqueness in the trace-vector equation.** Let `V` be a complete finite family of pairwise
non-isomorphic finite-dimensional simple `A`-modules such that `A` maps onto each `End_K(V i)`. If a
functional `τ` on `B` has trace vector `t` and its restriction to `A` along `φ` has trace vector `s`
relative to `V`, then `s = t ᵥ* Λ`, where `Λ` is the inclusion matrix. -/
theorem eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace_of_surjective
    (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hV' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] V i))
    (hsurj : ∀ i, Function.Surjective (Algebra.lsmul K K (V i) : A →ₐ[K] Module.End K (V i)))
    {τ : B → K} {t : κ → K}
    (hτ : ∀ b, τ b = ∑ j, t j * LinearMap.trace K (W j) (Algebra.lsmul K K (W j) b)) {s : ι → K}
    (hs : ∀ a, τ (φ a) = ∑ i, s i * LinearMap.trace K (V i) (Algebra.lsmul K K (V i) a)) :
    s = Matrix.vecMul t ((φ.inclusionMatrix V W).map (↑)) :=
  IsSemisimpleModule.eq_of_forall_sum_mul_trace_lsmul_eq_of_surjective hV hsurj fun a ↦
    (hs a).symm.trans (φ.apply_eq_sum_vecMul_inclusionMatrix_mul_trace V W hV hV' hτ a)

/-- **Uniqueness in the trace-vector equation, over an algebraically closed field.** Let `V` be a
complete finite family of pairwise non-isomorphic finite-dimensional simple `A`-modules. If a
functional `τ` on `B` has trace vector `t` and its restriction to `A` along `φ` has trace vector `s`
relative to `V`, then `s = t ᵥ* Λ`, where `Λ` is the inclusion matrix. -/
theorem eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace [IsAlgClosed K]
    (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hV' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] V i)) {τ : B → K} {t : κ → K}
    (hτ : ∀ b, τ b = ∑ j, t j * LinearMap.trace K (W j) (Algebra.lsmul K K (W j) b)) {s : ι → K}
    (hs : ∀ a, τ (φ a) = ∑ i, s i * LinearMap.trace K (V i) (Algebra.lsmul K K (V i) a)) :
    s = Matrix.vecMul t ((φ.inclusionMatrix V W).map (↑)) :=
  φ.eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace_of_surjective V W hV hV'
    (fun _ ↦ IsSimpleModule.lsmul_surjective_of_isAlgClosed K) hτ hs

end TraceVector

section Hom

variable (φ : A →ₐ[K] B) (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
  {W : κ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]

/-- If `V i` is simple and the restriction of `W j` to `A` is semisimple, then the dimension of the
space of `A`-linear maps from `V i` to `W j` is the `(j, i)` entry of the inclusion matrix times the
dimension of `End_A(V i)`. If `V i` is infinite-dimensional, then both sides are zero. -/
theorem finrank_linearMap_eq_inclusionMatrix_mul_finrank_end (j : κ) [Module A (W j)]
    [IsScalarTower K A (W j)] [IsSemisimpleModule A (W j)]
    (h : ∀ (a : A) (w : W j), a • w = φ a • w) (i : ι) [Module K (V i)] [IsScalarTower K A (V i)]
    [IsSimpleModule A (V i)] :
    finrank K (V i →ₗ[A] W j) = φ.inclusionMatrix V W j i * finrank K (Module.End A (V i)) := by
  by_cases hfin : FiniteDimensional K (V i)
  · have : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
    have : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
    obtain ⟨n, Q, hQ, ⟨e⟩⟩ := IsSemisimpleModule.exists_linearEquiv_pi_submodule (R := A) (W j)
    rw [φ.inclusionMatrix_apply V j h, jordanHolderMultiplicity_eq_of_linearEquiv e,
      jordanHolderMultiplicity_pi_eq_natCard]
    exact e.finrank_linearMap_eq_natCard_mul_finrank_end
  · -- An infinite-dimensional simple module does not map to `W j` nontrivially.
    have : Subsingleton (V i →ₗ[A] W j) := subsingleton_of_forall_eq 0 fun f ↦
      f.injective_or_eq_zero.resolve_left fun hf ↦
        hfin (.of_injective (f.restrictScalars K) hf)
    rw [φ.inclusionMatrix_apply_eq_zero_of_not_finiteDimensional V W j hfin, zero_mul,
      finrank_zero_of_subsingleton]

/-- Over an algebraically closed field, if `V i` is simple and the restriction of `W j` to `A` is
semisimple, then the `(j, i)` entry of the inclusion matrix is the dimension of the space of
`A`-linear maps from `V i` to `W j`. The restriction is semisimple for every `W j` when `A` is
semisimple. -/
theorem inclusionMatrix_apply_eq_finrank_linearMap [IsAlgClosed K] (j : κ)
    [Module A (W j)] [IsScalarTower K A (W j)] [IsSemisimpleModule A (W j)]
    (h : ∀ (a : A) (w : W j), a • w = φ a • w) (i : ι) [IsSimpleModule A (V i)] :
    φ.inclusionMatrix V W j i = finrank K (V i →ₗ[A] W j) := by
  let : Module K (V i) := Module.compHom (V i) (algebraMap K A)
  have : IsScalarTower K A (V i) := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [φ.finrank_linearMap_eq_inclusionMatrix_mul_finrank_end V j h i]
  by_cases hfin : FiniteDimensional K (V i)
  · rw [(LinearEquiv.refl A (V i)).finrank_linearMap_eq_one, mul_one]
  · rw [φ.inclusionMatrix_apply_eq_zero_of_not_finiteDimensional V W j hfin, zero_mul]

end Hom

end AlgHom
