/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.Group.Separation

/-!
# Compact exhaustions from contracting conjugations

Let `U` be a closed subgroup of a topological group, and let `J` be a compact totally disconnected
subgroup of pro-order invertible in a semiring `A`. Suppose that conjugation by `t ^ k`, for some
fixed element `t`, carries each element of `U` into `J` for all large `k`. Then `U` is the union of
an increasing sequence of compact subgroups of pro-order invertible in `A`. In the construction, the
`m`-th subgroup consists of the elements of `U` that are carried into `J` for all `k ≥ m`, and
conjugation by `t ^ m` embeds it into `J`. This exhaustion is the hypothesis of Jacquet's lemma,
`Representation.mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero`.

The element `t` is allowed to lie in a larger group `G`, into which the ambient group `Γ` of `U` is
embedded as a closed subgroup. For example, `U` may be a closed subgroup of the upper unitriangular
matrices over a nonarchimedean local field and `t` a diagonal matrix.

## Main results

* `Subgroup.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq`: the exhaustion.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.3.
-/

public section

open Filter Topology

variable {Γ G : Type*} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Let `f : Γ → G` be a closed embedding of topological groups, `U` a closed subgroup of `Γ`, and
`J` a compact totally disconnected subgroup of `G` of pro-order invertible in `A`. If conjugation by
`t ^ k` carries `f u` into `J` for all large `k`, for each `u ∈ U`, then `U` is the union of an
increasing sequence of compact subgroups of pro-order invertible in `A`. -/
theorem Subgroup.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq {A : Type*} [Semiring A]
    (U : Subgroup Γ) (hU : IsClosed (U : Set Γ)) {f : Γ →* G} (hf : IsClosedEmbedding f)
    {J : Subgroup G} [CompactSpace J] [TotallyDisconnectedSpace J]
    (hJ : TauCeti.HasUnitProOrder A J) {t : G}
    (ht : ∀ u ∈ U, ∀ᶠ k : ℕ in atTop, t ^ k * f u * (t ^ k)⁻¹ ∈ J) :
    ∃ K : ℕ → Subgroup Γ, Monotone K ∧ U = ⨆ i, K i ∧ ∀ i, CompactSpace (K i) ∧
      TauCeti.HasUnitProOrder A (K i) := by
  have : T2Space G := by
    refine IsTopologicalGroup.t2Space_of_forall_mem_closure_exists_conj_mem
      (totallyDisconnectedSpace_subtype_iff.mp ‹TotallyDisconnectedSpace J›) fun x hx ↦ ?_
    -- The closed set `f '' U` contains `1`, hence the closure of `1`.
    have h1 : (1 : G) ∈ f '' U := ⟨1, U.one_mem, map_one f⟩
    obtain ⟨u, hu, rfl⟩ :=
      closure_minimal (Set.singleton_subset_iff.mpr h1) (hf.isClosedMap _ hU) hx
    exact (ht u hu).exists.imp' (t ^ ·) fun _ hk ↦ hk
  -- `c k` is conjugation by `t ^ k`, and `K m` is the set of `u` with `c k u ∈ J` for all `k ≥ m`.
  let c (k : ℕ) : Γ →* G := (TauCeti.ContinuousAut.conj (t ^ k)).toMulEquiv.toMonoidHom.comp f
  have hc (k : ℕ) (x : Γ) : c k x = t ^ k * f x * (t ^ k)⁻¹ := TauCeti.ContinuousAut.conj_apply _ _
  have hcemb (k : ℕ) : IsClosedEmbedding (c k) :=
    (TauCeti.ContinuousAut.conj (t ^ k)).toHomeomorph.isClosedEmbedding.comp hf
  have hJc : IsCompact (J : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let K (m : ℕ) : Subgroup Γ := U ⊓ ⨅ k ≥ m, J.comap (c k)
  have hK (m : ℕ) (x : Γ) : x ∈ K m ↔ x ∈ U ∧ ∀ k ≥ m, c k x ∈ J := by
    simp [K, Subgroup.mem_iInf]
  have hmono : Monotone K := fun m n hmn x hx ↦
    (hK n x).mpr ⟨((hK m x).mp hx).1, fun k hk ↦ ((hK m x).mp hx).2 k (hmn.trans hk)⟩
  refine ⟨K, hmono, le_antisymm (fun u hu ↦ ?_) (iSup_le fun m ↦ inf_le_left), fun m ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := eventually_atTop.mp (ht u hu)
    exact Subgroup.mem_iSup_of_mem m ((hK m u).mpr ⟨hu, fun k hk ↦ (hc k u).symm ▸ hm k hk⟩)
  · have hclosed : IsClosed (K m : Set Γ) := by
      have : (K m : Set Γ) = (U : Set Γ) ∩ ⋂ k ≥ m, c k ⁻¹' (J : Set G) := by
        ext x
        simp [hK]
      rw [this]
      exact hU.inter (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        hJc.isClosed.preimage (hcemb k).continuous)
    exact isCompact_iff_compactSpace.mp <|
      ((hcemb m).isCompact_preimage hJc).of_isClosed_subset hclosed
        fun x hx ↦ ((hK m x).mp hx).2 m le_rfl
  · exact hJ.of_isEmbedding
      (f := ((c m).comp (K m).subtype).codRestrict J fun x ↦ ((hK m x).mp x.property).2 m le_rfl)
      (((hcemb m).isEmbedding.comp .subtypeVal).codRestrict _ _)
