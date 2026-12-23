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
# Inclusion matrices over an algebraically closed field

Let `φ : A → B` be a homomorphism of algebras over an algebraically closed field `K`, let `V i` be
simple `A`-modules and `W j` finite-dimensional `B`-modules. This file describes the entries of the
inclusion matrix `φ.inclusionMatrix V W` as dimensions of spaces of `A`-linear maps when the
restrictions of the `W j` are semisimple, and proves that trace vectors are unique, so that the
trace vector of the restriction of a functional is determined by the inclusion matrix.

## Main results

* `AlgHom.eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace`: if a functional on `B` has trace
  vector `t` and its restriction to `A` has trace vector `s`, then `s = t ᵥ* Λ`, for `Λ` the
  inclusion matrix. Every tracial functional on a semisimple algebra has a trace vector, by
  `IsSemisimpleRing.existsUnique_apply_eq_sum_mul_trace_lsmul`.
* `AlgHom.inclusionMatrix_apply_eq_finrank_linearMap`: the entries as dimensions of spaces of maps.
-/

public section

open Module TauCeti

namespace AlgHom

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] {ι κ : Type*}

section TraceVector

variable (φ : A →ₐ[K] B) [Fintype ι]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module A (V i)]
  [∀ i, IsScalarTower K A (V i)]
  (W : κ → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]

/-- **Uniqueness in the trace-vector equation.** Over an algebraically closed field, if a functional
`τ` on `B` has trace vector `t` and its restriction to `A` along `φ` has trace vector `s`, then
`s = t ᵥ* Λ`, where `Λ` is the inclusion matrix. -/
theorem eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace [Fintype κ] [IsAlgClosed K]
    [∀ i, IsSimpleModule A (V i)] [∀ i, FiniteDimensional K (V i)]
    (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hV' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] V i)) {τ : B → K} {t : κ → K}
    (hτ : ∀ b, τ b = ∑ j, t j * LinearMap.trace K (W j) (Algebra.lsmul K K (W j) b)) {s : ι → K}
    (hs : ∀ a, τ (φ a) = ∑ i, s i * LinearMap.trace K (V i) (Algebra.lsmul K K (V i) a)) :
    s = Matrix.vecMul t ((φ.inclusionMatrix V W).map (↑)) := by
  refine funext fun i ↦ sub_eq_zero.mp ?_
  refine Fintype.linearIndependent_iff.mp (IsSemisimpleModule.linearIndependent_trace_lsmul
    (k := K) hV) (fun i ↦ s i - Matrix.vecMul t ((φ.inclusionMatrix V W).map (↑)) i)
    (LinearMap.ext fun a ↦ ?_) i
  simpa [sub_mul, sub_eq_zero] using
    (hs a).symm.trans (φ.apply_eq_sum_vecMul_inclusionMatrix_mul_trace V W hV hV' hτ a)

end TraceVector

section Hom

variable (φ : A →ₐ[K] B) (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, Module A (V i)] [∀ i, IsScalarTower K A (V i)] [∀ i, IsSimpleModule A (V i)]
  {W : κ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]

/-- Over an algebraically closed field, if the restriction of `W j` to `A` is semisimple, then the
`(j, i)` entry of the inclusion matrix is the dimension of the space of `A`-linear maps from `V i`
to `W j`. This applies to every `W j` when `A` is semisimple. -/
theorem inclusionMatrix_apply_eq_finrank_linearMap [IsAlgClosed K] (j : κ)
    [Module A (W j)] [IsScalarTower K A (W j)] [IsSemisimpleModule A (W j)]
    (h : ∀ (a : A) (w : W j), a • w = φ a • w) (i : ι) :
    φ.inclusionMatrix V W j i = finrank K (V i →ₗ[A] W j) := by
  have : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
  have : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
  obtain ⟨n, Q, hQ, ⟨e⟩⟩ := IsSemisimpleModule.exists_linearEquiv_pi_submodule (R := A) (W j)
  rw [φ.inclusionMatrix_apply V j h, jordanHolderMultiplicity_eq_of_linearEquiv e,
    jordanHolderMultiplicity_pi_eq_natCard]
  by_cases hfin : FiniteDimensional K (V i)
  · exact (finrank_linearMap_eq_natCard_of_linearEquiv_pi e).symm
  -- An infinite-dimensional simple module neither embeds in `W j` nor maps to it nontrivially.
  have hinj (f : V i →ₗ[A] W j) (hf : Function.Injective f) : False :=
    hfin (.of_injective (f.restrictScalars K) hf)
  have : IsEmpty {x // Nonempty (V i ≃ₗ[A] Q x)} := ⟨fun ⟨x, ⟨f⟩⟩ ↦
    hinj ((Q x).subtype ∘ₗ f.toLinearMap) ((Q x).subtype_injective.comp f.injective)⟩
  have : Subsingleton (V i →ₗ[A] W j) := subsingleton_of_forall_eq 0 fun f ↦
    f.injective_or_eq_zero.resolve_left (hinj f)
  rw [Nat.card_of_isEmpty, finrank_zero_of_subsingleton]

end Hom

end AlgHom
