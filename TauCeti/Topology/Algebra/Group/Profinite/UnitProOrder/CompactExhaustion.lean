/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.Group.Separation
import TauCeti.Topology.Separation.Hausdorff

/-!
# Compact exhaustions from contracting conjugations

Let `Γ` be a closed subgroup of a topological group `G`, and let `J` be a compact totally
disconnected subgroup of `G` of pro-order invertible in a semiring `A`. Suppose that conjugation by
`t ^ k`, for some fixed `t ∈ G`, carries each element of `Γ` into `J` for all large `k`. Then `Γ` is
the union of an increasing sequence of compact subgroups of pro-order invertible in `A`. In the
construction, the `m`-th subgroup consists of the elements that are carried into `J` for all
`k ≥ m`, and conjugation by `t ^ m` embeds it into `J`. This exhaustion is the hypothesis of
Jacquet's lemma, `Representation.mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero`.

The group `Γ` is given by a closed embedding into `G`. For example, `Γ` may be a closed subgroup of
the upper unitriangular matrices over a nonarchimedean local field and `t` a diagonal matrix.

## Main results

* `Topology.IsClosedEmbedding.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq_top`: the
  exhaustion.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.3.
-/

public section

open Filter Topology

variable {Γ G : Type*} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Let `f : Γ → G` be a closed embedding of topological groups, and `J` a compact totally
disconnected subgroup of `G` of pro-order invertible in `A`. If conjugation by `t ^ k` carries `f u`
into `J` for all large `k`, for each `u : Γ`, then `Γ` is the union of an increasing sequence of
compact subgroups of pro-order invertible in `A`. -/
theorem Topology.IsClosedEmbedding.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq_top
    {A : Type*} [Semiring A] {f : Γ →* G} (hf : IsClosedEmbedding f)
    {J : Subgroup G} [CompactSpace J] [TotallyDisconnectedSpace J]
    (hJ : TauCeti.HasUnitProOrder A J) {t : G}
    (ht : ∀ u, ∀ᶠ k : ℕ in atTop, t ^ k * f u * (t ^ k)⁻¹ ∈ J) :
    ∃ K : ℕ → Subgroup Γ, Monotone K ∧ ⨆ i, K i = ⊤ ∧ ∀ i, CompactSpace (K i) ∧
      TauCeti.HasUnitProOrder A (K i) := by
  have : T2Space G := by
    have : T0Space (J : Set G) := inferInstanceAs (T0Space J)
    refine IsTopologicalGroup.t2Space_of_forall_mem_closure_exists_conj_mem (J := (J : Set G))
      fun x hx ↦ ?_
    -- The closed set `Set.range f` contains `1`, hence the closure of `1`.
    have h1 : (1 : G) ∈ Set.range f := ⟨1, map_one f⟩
    obtain ⟨u, rfl⟩ := closure_minimal (Set.singleton_subset_iff.mpr h1) hf.isClosed_range hx
    exact (ht u).exists.imp' (t ^ ·) fun _ hk ↦ hk
  -- `c k` is conjugation by `t ^ k`, and `K m` is the set of `u` with `c k u ∈ J` for all `k ≥ m`.
  -- The function underlying `c k` is by definition the composite of `f` with `ContinuousAut.conj`.
  let c (k : ℕ) : Γ →* G := (TauCeti.ContinuousAut.conj (t ^ k)).toMulEquiv.toMonoidHom.comp f
  have hc (k : ℕ) (x : Γ) : c k x = t ^ k * f x * (t ^ k)⁻¹ := TauCeti.ContinuousAut.conj_apply _ _
  have hcemb (k : ℕ) : IsClosedEmbedding (c k) :=
    (TauCeti.ContinuousAut.conj (t ^ k)).toHomeomorph.isClosedEmbedding.comp hf
  have hJc : IsCompact (J : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let K (m : ℕ) : Subgroup Γ := ⨅ k ≥ m, J.comap (c k)
  have hK (m : ℕ) (x : Γ) : x ∈ K m ↔ ∀ k ≥ m, c k x ∈ J := by
    simp [K, Subgroup.mem_iInf]
  have hmono : Monotone K := fun m n hmn x hx ↦
    (hK n x).mpr fun k hk ↦ (hK m x).mp hx k (hmn.trans hk)
  refine ⟨K, hmono, eq_top_iff.mpr fun u _ ↦ ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := eventually_atTop.mp (ht u)
    exact Subgroup.mem_iSup_of_mem m ((hK m u).mpr fun k hk ↦ (hc k u).symm ▸ hm k hk)
  · have : T2Space Γ := hf.isEmbedding.t2Space
    refine isCompact_iff_compactSpace.mp ?_
    simp only [K, Subgroup.coe_iInf, Subgroup.coe_comap]
    exact TauCeti.isCompact_biInter (s := Set.Ici m) Set.nonempty_Ici
      fun k _ ↦ (hcemb k).isCompact_preimage hJc
  · exact hJ.of_isEmbedding
      (f := ((c m).comp (K m).subtype).codRestrict J fun x ↦ (hK m x).mp x.property m le_rfl)
      (((hcemb m).isEmbedding.comp .subtypeVal).codRestrict _ _)
