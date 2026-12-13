/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.Topology.VectorBundle.ContinuousSection.Action
public import TauCeti.Topology.VectorBundle.Riemannian.Adjoint
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Equivariant embeddings of vector bundles into trivial bundles

Let a compact group `G` act continuously on a compact Hausdorff space `M`, and on a vector bundle
`E → M` of finite rank by isometries of a continuous metric (`TauCeti.IsometricBundleAction`). This
file shows that `E` is equivariantly a subbundle of a trivial bundle `M × V`, where `V` is a
finite-dimensional unitary representation of `G` and `G` acts on `M × V` diagonally.

The construction has two steps.

* **A surjection `M × V → E`.** A finite-dimensional subrepresentation of the continuous sections
  whose values fill every fibre (provided by
  `TauCeti.IsometricBundleAction.exists_finiteDimensional_subrepresentation_forall_exists_apply_eq`)
  is, after the unitarian trick, a unitary representation `σ` on `V = EuclideanSpace 𝕜 (Fin n)`,
  and evaluation of sections is a bundle map `A y : V →L[𝕜] E y` which is surjective on every
  fibre and intertwines `σ` with the action on `E`:
  `A y (σ g v) = Φ g y (A (g⁻¹ • y) v)`
  (`TauCeti.IsometricBundleAction.exists_surjective_equivariant_bundleMap`).
* **Its adjoint `E → M × V`.** When the fibres of `E` carry inner products with a continuous norm,
  the fibrewise adjoints `(A y)† : E y →L[𝕜] V` are again continuous in charts
  (`TauCeti.IsContinuousBundleMap.adjoint`). Since `σ` is unitary and `G` acts on `E` by
  isometries, they are equivariant (`TauCeti.IsometricBundleAction.adjoint_apply_apply`), and they
  are injective because `A y` is surjective
  (`TauCeti.IsometricBundleAction.exists_injective_equivariant_bundleMap`). By Mathlib's
  `ContinuousLinearMap.orthogonal_ker`, and since `V` is finite-dimensional, the range of `(A y)†`
  is the orthogonal complement of the kernel of `A y`: the embedding identifies `E` with the
  Hermitian complement of the kernel of `M × V → E`, an invariant subbundle.

This is Segal's embedding of a `G`-vector bundle over a compact `G`-space into a trivial bundle
with a representation as fibre; the representation `V` need not be trivial.

## Main results

* `TauCeti.IsometricBundleAction.adjoint_apply_apply`: the adjoint of an equivariant bundle map
  `M × V → E` is equivariant.
* `TauCeti.IsometricBundleAction.exists_surjective_equivariant_bundleMap`: an equivariant bundle
  map from a trivial bundle with a unitary representation as fibre onto `E`.
* `TauCeti.IsometricBundleAction.exists_injective_equivariant_bundleMap`: an equivariant bundle map
  from `E` into such a trivial bundle, injective on every fibre: the adjoint of such a surjection,
  whose range is the orthogonal complement of its kernel.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2 (Proposition 2.4: a
  `G`-vector bundle over a compact `G`-space embeds in a trivial bundle with a representation of
  `G` as fibre).
* M. F. Atiyah, *K-Theory*, Benjamin, 1967, §1.4 (the non-equivariant case, through the adjoint of
  evaluation of finitely many sections).
-/

public section

open Bundle Set
open scoped InnerProductSpace

namespace TauCeti

/-! ### The adjoint of an equivariant bundle map -/

section Adjoint

variable {𝕜 M F V : Type*} [RCLike 𝕜] [TopologicalSpace M] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [∀ x, CompleteSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

namespace IsometricBundleAction

variable {G : Type*} [Group G] [MulAction G M] (Φ : IsometricBundleAction 𝕜 F E G)

/-- **The adjoint of an equivariant bundle map is equivariant.** Let `σ` be a unitary
representation of `G` on `V`, and let a bundle map `A y : V →L[𝕜] E y` from the trivial bundle
`M × V` intertwine the diagonal action `g • (x, v) = (g • x, σ g v)` with an isometric action `Φ`
on `E`: `A y (σ g v) = Φ g y (A (g⁻¹ • y) v)`. Then the fibrewise adjoints intertwine them in the
other direction: `(A y)† (Φ g y u) = σ g ((A (g⁻¹ • y))† u)`. -/
theorem adjoint_apply_apply {σ : ContRepresentation 𝕜 G V} (hσ : σ.IsUnitary)
    {A : ∀ y, V →L[𝕜] E y} (hA : ∀ g y v, A y (σ g v) = Φ g y (A (g⁻¹ • y) v)) (g : G) (y : M)
    (u : E (g⁻¹ • y)) :
    ContinuousLinearMap.adjoint (A y) (Φ g y u) =
      σ g (ContinuousLinearMap.adjoint (A (g⁻¹ • y)) u) := by
  refine ext_inner_right 𝕜 fun v ↦ ?_
  -- Both sides pair with `v` to `⟪u, Φ g⁻¹ (g⁻¹ • y) (A (g • g⁻¹ • y) v)⟫`: on the left since
  -- `Φ g y` is an isometry inverse to `Φ g⁻¹`, on the right since `σ g` is unitary.
  have hinv := Φ.apply_inv_apply g (fun x ↦ A x v) y
  rw [ContinuousLinearMap.adjoint_inner_left, hσ.inner_map_left,
    ContinuousLinearMap.adjoint_inner_left, hA, ← hinv, LinearIsometry.inner_map_map]

end IsometricBundleAction

end Adjoint

/-! ### The equivariant embedding -/

namespace IsometricBundleAction

variable {𝕜 M F : Type*} [RCLike 𝕜] [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **An equivariant surjection from a trivial bundle with a unitary representation as fibre.**
For a compact group acting continuously on a vector bundle `E` of finite rank over a compact
Hausdorff space, by isometries of a continuous metric, there are a continuous unitary
representation `σ` of `G` on some `EuclideanSpace 𝕜 (Fin n)` and a bundle map
`A y : EuclideanSpace 𝕜 (Fin n) →L[𝕜] E y` from the trivial bundle, continuous in charts,
surjective on every fibre, and intertwining the diagonal action `g • (x, v) = (g • x, σ g v)` with
the action on `E`. The maps `A y` are evaluation at `y` of a finite-dimensional space of continuous
sections. -/
theorem exists_surjective_equivariant_bundleMap [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] (Φ : IsometricBundleAction 𝕜 F E G)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    ∃ (n : ℕ) (σ : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (A : ∀ y, EuclideanSpace 𝕜 (Fin n) →L[𝕜] E y),
      Continuous σ ∧ σ.IsUnitary ∧
      IsContinuousBundleMap 𝕜 (EuclideanSpace 𝕜 (Fin n)) F id
        (E := Trivial M (EuclideanSpace 𝕜 (Fin n))) A ∧
      (∀ y, Function.Surjective (A y)) ∧ ∀ g y v, A y (σ g v) = Φ g y (A (g⁻¹ • y) v) := by
  obtain ⟨W, hW, hval⟩ := Φ.exists_finiteDimensional_subrepresentation_forall_exists_apply_eq hcont
  -- The action on the finite-dimensional subrepresentation `W` of the continuous sections is
  -- continuous for the operator norm, so the unitarian trick conjugates it to a unitary
  -- representation `σ` on a standard model, through `e : W ≃L[𝕜] EuclideanSpace 𝕜 (Fin n)`.
  let ρ := Φ.continuousSectionRepresentation.subrepresentation W.toSubmodule
    W.contRepresentation_apply_mem_toSubmodule
  have hρ : Continuous ρ := ContRepresentation.continuous_subrepresentation_of_finiteDimensional
    (Φ.continuous_continuousSectionRepresentation_apply hcont)
  obtain ⟨e, he⟩ := ρ.exists_isUnitary_congr_euclideanSpace hρ
  refine ⟨_, ContinuousLinearEquiv.congr e ρ, fun y ↦ (ContinuousSection.evalCLM 𝕜 y).comp
      (W.toSubmodule.subtypeL.comp (e.symm : _ →L[𝕜] W.toSubmodule)),
    ContinuousLinearEquiv.continuous_congr e hρ, he,
    isContinuousBundleMap_of_continuous_apply fun v ↦ ?_, fun y u ↦ ?_, fun g y v ↦ ?_⟩
  · -- Each vector of the model is a continuous section.
    simpa using ((e.symm v : W.toSubmodule) : ContinuousSection 𝕜 F E).continuous
  · -- Every vector of every fibre is the value of a section of `W`.
    obtain ⟨s, hs, rfl⟩ := hval y u
    exact ⟨e ⟨s, hs⟩, by simp⟩
  · simp [ρ, continuousSectionRepresentation_apply]

/-- **The equivariant embedding of a vector bundle into a trivial bundle with a unitary
representation as fibre.** For a compact group acting continuously on a vector bundle `E` of finite
rank over a compact Hausdorff space, by isometries of a continuous Hermitian metric, there are a
continuous unitary representation `σ` of `G` on some `EuclideanSpace 𝕜 (Fin n)`, an equivariant
surjection `A` from the trivial bundle onto `E` as in `exists_surjective_equivariant_bundleMap`, and
its fibrewise adjoint `j y = (A y)† : E y →L[𝕜] EuclideanSpace 𝕜 (Fin n)`, characterized by
`⟪j y u, v⟫ = ⟪u, A y v⟫`. The bundle map `j` is
continuous in charts, injective on every fibre, and intertwines the action on `E` with the diagonal
action `g • (x, v) = (g • x, σ g v)`: `j y (Φ g y u) = σ g (j (g⁻¹ • y) u)`. Its range is the
orthogonal complement of the kernel of `A y`, so `j` identifies `E` with the Hermitian complement of
the kernel of `A`. -/
theorem exists_injective_equivariant_bundleMap [∀ x, InnerProductSpace 𝕜 (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
    (Φ : IsometricBundleAction 𝕜 F E G)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    ∃ (n : ℕ) (σ : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (A : ∀ y, EuclideanSpace 𝕜 (Fin n) →L[𝕜] E y) (j : ∀ y, E y →L[𝕜] EuclideanSpace 𝕜 (Fin n)),
      Continuous σ ∧ σ.IsUnitary ∧
      IsContinuousBundleMap 𝕜 (EuclideanSpace 𝕜 (Fin n)) F id
        (E := Trivial M (EuclideanSpace 𝕜 (Fin n))) A ∧
      (∀ y, Function.Surjective (A y)) ∧ (∀ g y v, A y (σ g v) = Φ g y (A (g⁻¹ • y) v)) ∧
      (∀ y u v, ⟪j y u, v⟫_𝕜 = ⟪u, A y v⟫_𝕜) ∧
      IsContinuousBundleMap 𝕜 F (EuclideanSpace 𝕜 (Fin n)) id
        (E' := Trivial M (EuclideanSpace 𝕜 (Fin n))) j ∧
      (∀ y, Function.Injective (j y)) ∧ (∀ g y u, j y (Φ g y u) = σ g (j (g⁻¹ • y) u)) ∧
      ∀ y, (j y).range = (A y).kerᗮ := by
  -- The fibres have finite dimension, hence are complete, so the adjoints are defined.
  have (x : M) : CompleteSpace (E x) :=
    have := VectorBundle.finiteDimensional 𝕜 F E x
    FiniteDimensional.completeSpace 𝕜 (E x)
  obtain ⟨n, σ, A, hσ, hunit, hA, hsurj, hequiv⟩ :=
    Φ.exists_surjective_equivariant_bundleMap hcont
  refine ⟨n, σ, A, fun y ↦ ContinuousLinearMap.adjoint (A y), hσ, hunit, hA, hsurj, hequiv,
    fun y u v ↦ (A y).adjoint_inner_left v u, hA.adjoint, fun y ↦ ?_,
    Φ.adjoint_apply_apply hunit hequiv, fun y ↦ ?_⟩
  · -- The kernel of the adjoint is the orthogonal complement of the range, which is everything.
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot,
      ← ContinuousLinearMap.orthogonal_range, LinearMap.range_eq_top.2 (hsurj y),
      Submodule.top_orthogonal_eq_bot]
  · -- The range of the adjoint is closed, being finite-dimensional.
    rw [ContinuousLinearMap.orthogonal_ker,
      (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

end IsometricBundleAction

end TauCeti
