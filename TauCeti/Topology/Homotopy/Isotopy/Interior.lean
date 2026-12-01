/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.PunctureRealization
public import TauCeti.Topology.Homotopy.Isotopy.Extend
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Connected
public import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# Realizing permutations of interior points of a manifold with corners

Let `M` be a preconnected Hausdorff charted space modelled with corners on a finite-dimensional
real space of dimension greater than one, for instance a compact connected surface with boundary.
Its interior is a preconnected manifold without boundary
(`ModelWithCorners.isPreconnected_interior_of_finiteDimensional`,
`ModelWithCorners.instChartedSpaceInterior`), so every permutation of a finite set of interior
points is realized there by a compactly supported ambient isotopy
(`TauCeti.exists_ambientIsotopy_final_eq_perm`), which extends by the identity to `M`
(`Topology.IsOpenEmbedding.exists_ambientIsotopy_extend`).

## Main results

* `TauCeti.exists_ambientIsotopy_final_eq_perm_of_subset_interior`: every permutation of a finite
  set of interior points of a preconnected Hausdorff manifold with corners of finite real
  dimension greater than one is the end of an ambient isotopy which is the identity outside a
  compact subset of the interior.
-/

public section

open Set

namespace TauCeti

/-- **Realizing a permutation of finitely many interior points.** In a preconnected Hausdorff
charted space modelled with corners on a finite-dimensional real space of dimension greater than
one, every permutation of a finite set `P` of interior points is the restriction to `P` of the
final map of an ambient isotopy which is the identity outside a compact subset of the
interior. -/
theorem exists_ambientIsotopy_final_eq_perm_of_subset_interior {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [PreconnectedSpace M] (hdim : 1 < Module.rank ℝ E) {P : Set M} (hP : P.Finite)
    (hPI : P ⊆ I.interior M) (σ : Equiv.Perm P) :
    ∃ Ψ : AmbientIsotopy M, ∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M ∧
      (∀ p : P, Ψ.final p = σ p) ∧ ∀ t x, x ∉ K → Ψ.toContinuousMap (t, x) = x := by
  have : PreconnectedSpace (I.interior M) :=
    Subtype.preconnectedSpace I.isPreconnected_interior_of_finiteDimensional
  let Q : Set (I.interior M) := Subtype.val ⁻¹' P
  have hQ : Q.Finite := hP.preimage Subtype.val_injective.injOn
  let e : Q ≃ P := Equiv.subtypeSubtypeEquivSubtype fun h ↦ hPI h
  obtain ⟨Φ, K, hK, hΦ, hfix⟩ :=
    exists_ambientIsotopy_final_eq_perm (E := E) hdim hQ (e.symm.permCongr σ)
  have hJ : Topology.IsOpenEmbedding (Subtype.val : I.interior M → M) :=
    (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal
  have hKM : IsCompact (Subtype.val '' K) := hK.image continuous_subtypeVal
  obtain ⟨Ψ, hΨ, hΨfix⟩ := hJ.exists_ambientIsotopy_extend hKM.isClosed
    (image_subset_range _ _) Φ fun t x hx ↦ hfix t x fun hxK ↦ hx ⟨x, hxK, rfl⟩
  refine ⟨Ψ, Subtype.val '' K, hKM, image_subset_iff.2 fun x _ ↦ x.property, fun p ↦ ?_,
    hΨfix⟩
  have hp (q : P) : ((e.symm q : I.interior M) : M) = q :=
    Equiv.subtypeSubtypeEquivSubtype_symm_apply_coe_coe _ q
  have h := hΨ 1 (e.symm p)
  have h' := hΦ (e.symm p)
  rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    AmbientIsotopy.final_apply] at h'
  rw [hp] at h
  rw [AmbientIsotopy.final_apply, h, h', hp]

end TauCeti
