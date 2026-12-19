/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import TauCeti.Topology.UnitInterval.PathConnected
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Topology.Category.TopCat.Limits.Basic

/-!
# Compact subsets of colimits in `TopCat`

A space built as a sequential colimit of `T1` spaces along injective maps, such as the skeletal
filtration of the realization of a simplicial space, carries the final topology of its stages.
This file shows that compact subsets of such a colimit cannot spread over infinitely many stages,
and that the final topology is compactly generated as soon as the stages are.

* In the colimit of any diagram of `T1` spaces, a set whose preimage in every stage is finite is
  closed (`CategoryTheory.Limits.IsColimit.isClosed_of_forall_finite_preimage`), and since the
  same holds for all of its subsets, it is discrete
  (`TauCeti.TopCat.isDiscrete_of_forall_finite_preimage`).
* For a sequence of `T1` spaces along injective maps, every compact subset of the colimit lies in
  the image of one stage (`TauCeti.TopCat.exists_subset_range_ι_of_isCompact`). If the maps from
  the stages to the colimit are embeddings, the maps of the sequence are injective
  (`TauCeti.TopCat.injective_map_of_injective_ι_app`), and every continuous map from a compact
  space into the colimit therefore factors continuously through one stage
  (`TauCeti.TopCat.exists_lift_of_compactSpace`). This supplies the compact-support hypothesis
  of `TauCeti.isColimitMapCoconeToSSet` and `TauCeti.isColimitMapCoconeSingularHomology`, so
  that singular chains and singular homology of such a colimit are computed stagewise. A compact
  path-connected subset of the path component of a base point even lies in the image of the path
  component of the base point of one stage
  (`TauCeti.TopCat.exists_subset_image_pathComponent_of_isCompact`), so the same holds for the
  parts of the stages over these path components.
* A colimit of compactly generated spaces in `TopCat` is compactly generated
  (`TauCeti.TopCat.uCompactlyGeneratedSpace_of_isColimit`), so such a colimit needs no
  replacement of its topology by the associated compactly generated one.

For the compactness statement, a compact set `K` meeting points outside every stage contains a
sequence of points `x k` lying in a stage of strictly increasing index `n (k + 1)` but outside the
stage of index `n k`. Every stage meets the set of these points in finitely many of them, so the
set is closed and discrete in the colimit, and as a closed subset of `K` it is compact, hence
finite, which is impossible.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition A.1, that a compact subset of a CW complex meets only finitely many cells.
* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 2.4, on compact spaces and sequential colimits of `T1` spaces.
-/

public section

open CategoryTheory Limits Topology Set

universe w w' v u

namespace TauCeti.TopCat

section Colimit

variable {J : Type w} [Category.{w'} J] {F : J ⥤ TopCat.{u}} {c : Cocone F}

/-- In the colimit of a diagram of `T1` spaces in `TopCat`, a set meeting every stage in
finitely many points is discrete. -/
theorem isDiscrete_of_forall_finite_preimage [∀ j, T1Space (F.obj j)] (hc : IsColimit c)
    {S : Set c.pt} (hS : ∀ j, (c.ι.app j ⁻¹' S).Finite) : IsDiscrete S :=
  isDiscrete_iff_forall_mem_exists_isClosed.2 fun t ht ↦
    ⟨t, hc.isClosed_of_forall_finite_preimage fun j ↦ (hS j).subset (preimage_mono ht),
      inter_eq_left.2 ht⟩

/-- If the maps from the objects of a diagram in `TopCat` to the vertex of a cocone are injective,
then so are the maps of the diagram. -/
theorem injective_map_of_injective_ι_app (hι : ∀ j, Function.Injective (c.ι.app j)) {i j : J}
    (f : i ⟶ j) : Function.Injective (F.map f) :=
  ((hι j).of_comp_iff _).1 (by rw [← TopCat.coe_comp, c.w]; exact hι i)

/-- A colimit of compactly generated spaces in `TopCat` is compactly generated. -/
theorem uCompactlyGeneratedSpace_of_isColimit [∀ j, UCompactlyGeneratedSpace.{v} (F.obj j)]
    (hc : IsColimit c) : UCompactlyGeneratedSpace.{v} c.pt :=
  uCompactlyGeneratedSpace_of_isClosed fun s hs ↦ (TopCat.isClosed_iff_of_isColimit _ hc s).2
    fun j ↦ UCompactlyGeneratedSpace.isClosed fun S f ↦ hs S ((c.ι.app j).hom.comp f)

end Colimit

section Sequential

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F}

/-- In a sequential colimit of `T1` spaces in `TopCat` along injective maps, every compact subset
lies in the image of a single stage. -/
theorem exists_subset_range_ι_of_isCompact
    (hF : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j), Function.Injective (F.map (homOfLE hij)))
    [∀ n, T1Space (F.obj n)] (hc : IsColimit c) {K : Set c.pt} (hK : IsCompact K) :
    ∃ n, K ⊆ range (c.ι.app n) := by
  by_contra! h
  -- For each stage `n`, a point `pt n` of `K` outside stage `n`, and a stage `next n` containing
  -- it, as the stages cover the colimit; necessarily `n < next n`.
  choose pt hptK hpt using fun n ↦ not_subset.1 (h n)
  choose next hnext using fun n ↦ iUnion_eq_univ_iff.1 (iUnion_range_ι_of_isColimit hc) (pt n)
  have hlt (n : ℕ) : n < next n := by
    by_contra! hle
    exact hpt n (monotone_range_ι c hle (hnext n))
  -- Iterating `next` gives strictly increasing stages `idx k`, and points `x k` outside stage
  -- `idx k` but inside stage `idx (k + 1)`.
  let idx (k : ℕ) : ℕ := next^[k] 0
  have hidx_succ (k : ℕ) : idx (k + 1) = next (idx k) := Function.iterate_succ_apply' next k 0
  have hidx : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ hidx_succ k ▸ hlt (idx k)
  let x (k : ℕ) : c.pt := pt (idx k)
  have hx {k n : ℕ} (hk : x k ∈ range (c.ι.app n)) : idx k < n := by
    by_contra! hle
    exact hpt _ (monotone_range_ι c hle hk)
  have hle {j k : ℕ} (hjk : x j = x k) : k ≤ j :=
    Nat.lt_succ_iff.1 <| hidx.lt_iff_lt.1 <| hx <| hjk ▸ hidx_succ j ▸ hnext (idx j)
  have hinj : Function.Injective x := fun j k hjk ↦ le_antisymm (hle hjk.symm) (hle hjk)
  -- Stage `n` meets the points `x k` only for `k < n`, so their set is closed and discrete.
  have hfin (n : ℕ) : (c.ι.app n ⁻¹' range x).Finite := by
    refine (((finite_Iio n).image x).preimage
      (injective_ι_of_isColimit (fun _ _ f ↦ hF (leOfHom f)) hc n).injOn).subset ?_
    rintro y ⟨k, hk⟩
    exact ⟨k, (hidx.id_le k).trans_lt (hx ⟨y, hk.symm⟩), hk⟩
  have hcpt : IsCompact (range x) :=
    hK.of_isClosed_subset (hc.isClosed_of_forall_finite_preimage hfin)
      (range_subset_iff.2 fun k ↦ hptK _)
  exact infinite_range_of_injective hinj
    (hcpt.finite (isDiscrete_of_forall_finite_preimage hc hfin))

/-- In a sequential colimit of `T1` spaces in `TopCat` whose maps from the stages are embeddings,
every continuous map from a compact space factors continuously through a single stage. -/
theorem exists_lift_of_compactSpace [∀ n, T1Space (F.obj n)] (hc : IsColimit c)
    (hι : ∀ n, IsEmbedding (c.ι.app n)) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : C(X, c.pt)) : ∃ n, ∃ g' : C(X, F.obj n), (c.ι.app n).hom.comp g' = g := by
  obtain ⟨n, hn⟩ := exists_subset_range_ι_of_isCompact
    (fun _ _ hij ↦ injective_map_of_injective_ι_app (fun n ↦ (hι n).injective) (homOfLE hij)) hc
    (isCompact_range g.continuous)
  choose f hf using fun p ↦ hn ⟨p, rfl⟩
  have hfg : c.ι.app n ∘ f = g := funext hf
  exact ⟨n, ⟨f, (hι n).isInducing.continuous_iff.2 (hfg ▸ g.continuous)⟩, ContinuousMap.ext hf⟩

/-- In a sequential colimit of `T1` spaces in `TopCat` whose maps from the stages are embeddings,
let `b n` be points of the stages with a common image `x` in the colimit. Then every compact
path-connected subset of the path component of `x` lies in the image of the path component of
`b n` in a single stage `n`. -/
theorem exists_subset_image_pathComponent_of_isCompact [∀ n, T1Space (F.obj n)]
    (hc : IsColimit c) (hι : ∀ n, IsEmbedding (c.ι.app n)) {b : ∀ n, F.obj n} {x : c.pt}
    (hb : ∀ n, c.ι.app n (b n) = x) {K : Set c.pt} (hK : IsCompact K) (hK' : IsPathConnected K)
    (hKx : K ⊆ pathComponent x) : ∃ n, K ⊆ c.ι.app n '' pathComponent (b n) := by
  -- Join a point of `K` to `x` by a path `γ`; `L = K ∪ range γ` is compact and path connected.
  obtain ⟨a, haK⟩ := hK'.nonempty
  obtain ⟨γ⟩ := mem_pathComponent_iff.1 (hKx haK)
  have hL : IsPathConnected (K ∪ range γ) :=
    hK'.union (isPathConnected_range γ.continuous) ⟨a, haK, 1, γ.target⟩
  -- `L` lies in a single stage, where its preimage is path connected and contains `b n`.
  obtain ⟨n, hn⟩ := exists_subset_range_ι_of_isCompact
    (fun _ _ hij ↦ injective_map_of_injective_ι_app (fun n ↦ (hι n).injective) (homOfLE hij)) hc
    (hK.union (isCompact_range γ.continuous))
  have hS : IsPathConnected (c.ι.app n ⁻¹' (K ∪ range γ)) := by
    rwa [(hι n).isInducing.isPathConnected_iff, image_preimage_eq_of_subset hn]
  have hbS : b n ∈ c.ι.app n ⁻¹' (K ∪ range γ) := Or.inr ⟨0, γ.source.trans (hb n).symm⟩
  refine ⟨n, fun z hz ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hn (Or.inl hz)
  exact ⟨y, mem_pathComponent_iff.2 (hS.joinedIn _ hbS y (Or.inl hz)).joined, rfl⟩

end Sequential

end TauCeti.TopCat
