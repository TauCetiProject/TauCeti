/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Topology.Algebra.Module.Basic
public import TauCeti.LinearAlgebra.End.Preserving

/-!
# Closedness of submodule-preserving endomorphism subalgebras

For a scalar tower `R → S → M`, an `R`-submodule `p : Submodule R M`, and an `R`-algebra action
`φ : A →ₐ[R] Module.End S M` from a topological algebra `A`, when `p` is cut out by closed
conditions `ev i x ∈ C i` in topological spaces `E i` with continuous orbit maps
`a ↦ ev i (φ a x)`, the pullback subalgebra `(p.endPreserving S).comap φ` is closed in `A`
(`AlgHom.isClosed_comap_endPreserving_of_eval`), requiring no topology on `M`.

## Main results

* `AlgHom.isClosed_comap_endPreserving_of_eval`: closedness of `(p.endPreserving S).comap φ` when
  `p` is cut out by closed conditions `ev i x ∈ C i` with continuous orbit maps.
* `AlgHom.isClosed_comap_endPreserving`: special case where `p` is closed in a topological module
  `M` and `a ↦ φ a x` is continuous for `x ∈ p`.
* `AlgHom.isClosed_comap_endPreserving_of_eval_sum`: specialization to product algebras `X → K`
  whose evaluations are finite `K`-linear combinations of coordinates.

## Attribution

Adapted and generalized from `New.Patching.BaseLevel.isClosed_heckeAlgebra` in
`src/Lib/GaloisRep/TaylorWiles.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace AlgHom

section Topology

variable {R S A M : Type*} [CommSemiring R] [Semiring S] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M]
  [IsScalarTower R S M] [TopologicalSpace A]

/-- If `p : Submodule R M` is cut out by closed conditions `ev i x ∈ C i` and each orbit map
`a ↦ ev i (φ a x)` is continuous for `x ∈ p`, then `(p.endPreserving S).comap φ` is closed
in `A`. -/
theorem isClosed_comap_endPreserving_of_eval {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (φ : A →ₐ[R] Module.End S M) (p : Submodule R M)
    (ev : ∀ i, M → E i) (C : ∀ i, Set (E i))
    (hp : ∀ x : M, x ∈ p ↔ ∀ i, ev i x ∈ C i) (hC : ∀ i, IsClosed (C i))
    (hcont : ∀ x ∈ p, ∀ i, Continuous fun a : A ↦ ev i (φ a x)) :
    IsClosed (((p.endPreserving S).comap φ) : Set A) := by
  have hset : (((p.endPreserving S).comap φ) : Set A) =
      ⋂ (x : p) (i : ι), (fun a : A ↦ ev i (φ a x)) ⁻¹' C i := by
    ext a
    simp only [SetLike.mem_coe, Subalgebra.mem_comap, Submodule.mem_endPreserving, hp,
      Set.mem_iInter, Set.mem_preimage, Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun i ↦ (hC i).preimage (hcont x x.prop i)

/-- If `p : Submodule R M` is closed in `M` and `a ↦ φ a x` is continuous for every `x ∈ p`, then
`(p.endPreserving S).comap φ` is closed in `A`. -/
theorem isClosed_comap_endPreserving [TopologicalSpace M] (φ : A →ₐ[R] Module.End S M)
    (p : Submodule R M) (hp : IsClosed (p : Set M))
    (hcont : ∀ x ∈ p, Continuous fun a : A ↦ φ a x) :
    IsClosed (((p.endPreserving S).comap φ) : Set A) :=
  isClosed_comap_endPreserving_of_eval φ p (fun _ : Unit ↦ id) (fun _ ↦ (p : Set M))
    (fun _ ↦ by simp) (fun _ ↦ hp) (fun x hx _ ↦ hcont x hx)

end Topology

section EvalSum

variable {R S M : Type*} [CommSemiring R] [Semiring S] [AddCommMonoid M]
  [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M] [IsScalarTower R S M]

/-- If `φ : (X → K) →ₐ[R] Module.End S M` evaluates under each `ev i` as a finite `K`-linear
combination `∑ j ∈ s, t j • c j` and `p` is cut out by closed conditions `ev i x ∈ C i`, then
`(p.endPreserving S).comap φ` is closed in `X → K`. -/
theorem isClosed_comap_endPreserving_of_eval_sum {X K ι : Type*} {E : ι → Type*}
    [Semiring K] [Algebra R K] [TopologicalSpace K]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module K (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul K (E i)]
    (φ : (X → K) →ₐ[R] Module.End S M) (p : Submodule R M)
    (ev : ∀ i, M → E i) (C : ∀ i, Set (E i))
    (hp : ∀ x : M, x ∈ p ↔ ∀ i, ev i x ∈ C i) (hC : ∀ i, IsClosed (C i))
    (heval : ∀ x ∈ p, ∀ i, ∃ (s : Finset X) (c : X → E i),
      ∀ t : X → K, ev i (φ t x) = ∑ j ∈ s, t j • c j) :
    IsClosed (((p.endPreserving S).comap φ) : Set (X → K)) := by
  refine isClosed_comap_endPreserving_of_eval φ p ev C hp hC fun x hx i ↦ ?_
  obtain ⟨s, c, hs⟩ := heval x hx i
  rw [funext hs]
  exact continuous_finsetSum s fun j _ ↦ (continuous_apply j).smul continuous_const

end EvalSum

end AlgHom
