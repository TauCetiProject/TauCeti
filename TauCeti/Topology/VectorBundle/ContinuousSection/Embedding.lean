/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.Topology.VectorBundle.ContinuousSection.Action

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

* `TauCeti.IsContinuousBundleMap.adjoint`: the adjoint of a bundle map out of a trivial bundle with
  finite-dimensional inner product fibre is continuous in charts.
* `TauCeti.IsometricBundleAction.adjoint_apply_apply`: the adjoint of an equivariant bundle map
  `M × V → E` is equivariant.
* `TauCeti.IsometricBundleAction.exists_surjective_equivariant_bundleMap`: an equivariant bundle
  map from a trivial bundle with a unitary representation as fibre onto `E`.
* `TauCeti.IsometricBundleAction.exists_injective_equivariant_bundleMap`: an equivariant bundle map
  from `E` into such a trivial bundle, injective on every fibre.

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

/-! ### The adjoint of a bundle map out of a trivial bundle -/

section Adjoint

variable {𝕜 M F V : Type*} [RCLike 𝕜] [TopologicalSpace M] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [∀ x, CompleteSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- **The adjoint of a bundle map out of a trivial bundle.** Let `A y : V →L[𝕜] E y` be a bundle map
from the trivial bundle `M × V`, whose fibre `V` is a finite-dimensional inner product space, to a
vector bundle `E` whose fibres are inner product spaces with a continuous norm. If `A` is continuous
in charts, so are the fibrewise adjoints `(A y)† : E y →L[𝕜] V`, a bundle map from `E` to `M × V`.
-/
theorem IsContinuousBundleMap.adjoint [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 V]
    {A : ∀ y, V →L[𝕜] E y} (hA : IsContinuousBundleMap 𝕜 V F id (E := Trivial M V) A) :
    IsContinuousBundleMap 𝕜 F V id (E' := Trivial M V)
      fun y ↦ ContinuousLinearMap.adjoint (A y) := by
  -- In the chart `e` of `E` and the chart of the trivial bundle, the chart expression applied to
  -- `u` is `y ↦ (A y)† (e.symm y u)`. In an orthonormal basis `b` of `V` its coordinates are the
  -- inner products `⟪A y (b i), e.symm y u⟫` of two families of vectors continuous into the total
  -- space of `E`, which are continuous since the fibre norm is.
  refine isContinuousBundleMap_iff.2 fun e _ e' _ u ↦ ?_
  obtain rfl := Trivial.eq_trivialization M V e'
  simp only [Trivial.trivialization_baseSet, preimage_id_eq, id_eq, inter_univ,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  have hu : ContinuousOn (fun y ↦ TotalSpace.mk' F y (e.symmL 𝕜 y u)) e.baseSet :=
    (e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy, mem_univ u⟩).congr fun y hy ↦ by
        simp only [Function.comp_apply, id_eq, e.symmL_apply (R := 𝕜) hy]
  let b := stdOrthonormalBasis 𝕜 V
  have hb (i : Fin (Module.finrank 𝕜 V)) :
      Continuous fun y ↦ TotalSpace.mk' F y (A y (b i)) :=
    hA.continuous_section continuous_id
      (Trivial.continuous_section_iff.2 (continuous_const (y := b i)))
  refine (continuousOn_finsetSum Finset.univ fun i _ ↦
    (ContinuousOn.inner_bundle_of_continuousFiberNorm (𝕜 := 𝕜) (b := id)
      (hb i).continuousOn hu).smul (continuousOn_const (c := b i))).congr
    fun y _ ↦ ?_
  conv_lhs => rw [← b.sum_repr' (ContinuousLinearMap.adjoint (A y) (e.symmL 𝕜 y u))]
  simp only [ContinuousLinearMap.adjoint_inner_right, Pi.smul_apply']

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
continuous unitary representation `σ` of `G` on some `EuclideanSpace 𝕜 (Fin n)` and a bundle map
`j y : E y →L[𝕜] EuclideanSpace 𝕜 (Fin n)` into the trivial bundle, continuous in charts, injective
on every fibre, and intertwining the action on `E` with the diagonal action
`g • (x, v) = (g • x, σ g v)`: `j y (Φ g y u) = σ g (j (g⁻¹ • y) u)`. -/
theorem exists_injective_equivariant_bundleMap [∀ x, InnerProductSpace 𝕜 (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
    (Φ : IsometricBundleAction 𝕜 F E G)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    ∃ (n : ℕ) (σ : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (j : ∀ y, E y →L[𝕜] EuclideanSpace 𝕜 (Fin n)),
      Continuous σ ∧ σ.IsUnitary ∧
      IsContinuousBundleMap 𝕜 F (EuclideanSpace 𝕜 (Fin n)) id
        (E' := Trivial M (EuclideanSpace 𝕜 (Fin n))) j ∧
      (∀ y, Function.Injective (j y)) ∧ ∀ g y u, j y (Φ g y u) = σ g (j (g⁻¹ • y) u) := by
  -- The fibres have finite dimension, hence are complete, so the adjoints are defined.
  have (x : M) : CompleteSpace (E x) :=
    have := ((trivializationAt F E x).continuousLinearEquivAt 𝕜 x
      (FiberBundle.mem_baseSet_trivializationAt' x)).symm.toLinearEquiv.finiteDimensional
    FiniteDimensional.completeSpace 𝕜 (E x)
  obtain ⟨n, σ, A, hσ, hunit, hA, hsurj, hequiv⟩ :=
    Φ.exists_surjective_equivariant_bundleMap hcont
  refine ⟨n, σ, fun y ↦ ContinuousLinearMap.adjoint (A y), hσ, hunit, hA.adjoint, fun y ↦ ?_,
    Φ.adjoint_apply_apply hunit hequiv⟩
  -- The kernel of the adjoint is the orthogonal complement of the range, which is everything.
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, ← ContinuousLinearMap.orthogonal_range,
    LinearMap.range_eq_top.2 (hsurj y), Submodule.top_orthogonal_eq_bot]

end IsometricBundleAction

end TauCeti
