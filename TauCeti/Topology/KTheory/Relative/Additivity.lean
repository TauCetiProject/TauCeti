/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.Cube
public import TauCeti.Topology.WedgeSum

import TauCeti.Topology.KTheory.Relative.LongExact

/-!
# Additivity of relative topological `K`-theory

Let `(Pᵢ, Vᵢ)` be a finite family of compact pairs and `fᵢ : (Pᵢ, Vᵢ) → (X, Z)` maps of pairs into a
compact Hausdorff pair, with `Z` closed, that together map the disjoint union of the complements
`Pᵢ ∖ Vᵢ` bijectively onto `X ∖ Z`. This file proves that pullback along the maps `fᵢ` identifies
`K⁻ⁿ(X, Z)` with the product of the groups `K⁻ⁿ(Pᵢ, Vᵢ)`, for real and complex bundles and every
`n`. For one pair this is excision.

There are two special cases. If a compact Hausdorff space `X` is the union of `Z` and finitely many
closed subspaces `Aᵢ` whose pairwise intersections lie in `Z`, then `K⁻ⁿ(X, Z)` is the product of
the groups `K⁻ⁿ(Aᵢ, Aᵢ ∩ Z)`. For a finite wedge sum of compact Hausdorff spaces, the
group of the wedge sum relative to the wedge point is the product of the groups of the summands
relative to their base points. This is the wedge axiom for the reduced groups `K⁻ⁿ(X, x₀)`, for
finite wedges.

## Main definitions

* `TauCeti.RelativeTopologicalKNeg.piAddEquiv`: the isomorphism `K⁻ⁿ(X, Z) ≃+ Πᵢ K⁻ⁿ(Pᵢ, Vᵢ)`.
* `TauCeti.RelativeTopologicalKNeg.wedgeSumAddEquiv`: the isomorphism for a finite wedge sum.

## Main results

* `TauCeti.RelativeTopologicalKNeg.pi_pullback_bijective`: additivity.
* `TauCeti.RelativeTopologicalKNeg.pi_pullback_subtypeVal_bijective`: additivity for a finite
  closed cover.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.2.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §4.
-/

public section

open Topology

namespace TauCeti.RelativeTopologicalKNeg

open RelativeTopologicalKZero

universe u v w

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Z : Set X} {ι : Type*} [Finite ι]

section Family

variable {P : ι → Type w} [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)]
  [∀ i, R1Space (P i)] {V : ∀ i, Set (P i)} {f : ∀ i, C(P i, X)}

omit [CompactSpace X] [Finite ι] [∀ i, CompactSpace (P i)] [∀ i, R1Space (P i)] [T2Space X] in
/-- The space `X` is the union of `Z` and the images of the spaces `Pᵢ`. -/
private theorem union_iUnion_range_eq_univ
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ) :
    Z ∪ ⋃ j ∈ Set.univ, Set.range (f j) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ or_iff_not_imp_left.2 fun hx ↦ ?_
  obtain ⟨⟨i, p⟩, -, rfl⟩ := hbij.surjOn hx
  exact Set.mem_biUnion (Set.mem_univ i) ⟨p, rfl⟩

omit [CompactSpace X] [Finite ι] [∀ i, CompactSpace (P i)] [∀ i, R1Space (P i)] [T2Space X] in
/-- The set `Pᵢ ∖ Vᵢ` is what the image of `Pᵢ` adds to the union of `Z` and the images of some of
the other spaces. -/
private theorem bijOn_union_iUnion_range {s : Set ι} (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ) {i : ι} (hi : i ∉ s) :
    Set.BijOn (f i) (V i)ᶜ
      ((Z ∪ ⋃ j ∈ insert i s, Set.range (f j)) \ (Z ∪ ⋃ j ∈ s, Set.range (f j))) := by
  refine ⟨fun x hx ↦ ⟨.inr (Set.mem_biUnion (Set.mem_insert i s) ⟨x, rfl⟩), ?_⟩,
    fun x hx y hy h ↦ eq_of_heq (Sigma.mk.inj (hbij.injOn (x₁ := ⟨i, x⟩) (x₂ := ⟨i, y⟩) hx hy h)).2,
    ?_⟩
  · have hxZ : f i x ∉ Z := hbij.mapsTo (x := ⟨i, x⟩) hx
    rintro (h | h)
    · exact hxZ h
    obtain ⟨j, hj, y, hy⟩ := Set.mem_iUnion₂.1 h
    obtain rfl : j = i := congrArg Sigma.fst
      (hbij.injOn (x₁ := ⟨j, y⟩) (x₂ := ⟨i, x⟩) (fun h ↦ hxZ (hy ▸ hf j h)) hx hy)
    exact hi hj
  · rintro x ⟨hx | hx, hxs⟩
    · exact absurd (.inl hx) hxs
    obtain ⟨j, hj, p, rfl⟩ := Set.mem_iUnion₂.1 hx
    obtain rfl : j = i := hj.resolve_right fun h ↦ hxs (.inr (Set.mem_biUnion h ⟨p, rfl⟩))
    exact ⟨p, fun hp ↦ hxs (.inl (hf j hp)), rfl⟩

omit [CompactSpace X] [∀ i, R1Space (P i)] in
/-- The unions of `Z` with the images of some of the spaces `Pᵢ` are closed. -/
private theorem isClosed_union_iUnion_range (hZ : IsClosed Z) (s : Set ι) :
    IsClosed (Z ∪ ⋃ j ∈ s, Set.range (f j)) :=
  hZ.union (s.toFinite.isClosed_biUnion fun j _ ↦ (isCompact_range (f j).continuous).isClosed)

/-- A class whose pullbacks to all the pairs `(Pᵢ, Vᵢ)` vanish is zero. -/
private theorem eq_zero_of_forall_pullback_eq_zero (n : ℕ) (hZ : IsClosed Z)
    (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ)
    {z : RelativeTopologicalKNeg 𝕜 n X Z} (hz : ∀ i, pullback 𝕜 n (f i) (hf i) z = 0) : z = 0 := by
  let Y (s : Set ι) : Set X := Z ∪ ⋃ j ∈ s, Set.range (f j)
  -- Lift `z` along `K⁻ⁿ(X, Y s) → K⁻ⁿ(X, Z)`, adding one index to `s` at a time.
  have key (s : Set ι) : z ∈ Set.range (mapOfSubset 𝕜 (relativeCubeBoundary_mono (n := n)
      (Set.subset_union_left : Z ⊆ Y s))) := by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty =>
      have h : Y ∅ ⊆ Z := by simp [Y]
      exact ⟨mapOfSubset 𝕜 (relativeCubeBoundary_mono h) z,
        (mapOfSubset_mapOfSubset _ _ z).trans (DFunLike.congr_fun mapOfSubset_rfl z)⟩
    | @insert i s hi _ ih =>
      obtain ⟨y, rfl⟩ := ih
      have hs : Y s ⊆ Y (insert i s) :=
        Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left (Set.subset_insert i s))
      have hb := bijOn_union_iUnion_range hf hbij hi
      let k : C(P i, Y (insert i s)) :=
        ⟨fun x ↦ ⟨f i x, .inr (Set.mem_biUnion (Set.mem_insert i s) ⟨x, rfl⟩)⟩, by fun_prop⟩
      have hk : Set.BijOn k (V i)ᶜ (Subtype.val ⁻¹' Y s)ᶜ :=
        ⟨fun x hx ↦ (hb.mapsTo hx).2, fun x hx y hy h ↦ hb.injOn hx hy (congrArg Subtype.val h),
          fun x hx ↦ (hb.surjOn ⟨x.property, hx⟩).imp fun p hp ↦ ⟨hp.1, Subtype.ext hp.2⟩⟩
      obtain ⟨w, rfl⟩ := (exact_mapOfSubset_pullback_of_bijOn n (isClosed_union_iUnion_range hZ _)
        (isClosed_union_iUnion_range hZ s) hs k ((hf i).mono_right Set.subset_union_left) hk y).1
          ((pullback_mapOfSubset 𝕜 n Set.subset_union_left (f i) (hf i) y).symm.trans (hz i))
      exact ⟨w, (mapOfSubset_mapOfSubset _ _ w).symm⟩
  obtain ⟨y, rfl⟩ := key Set.univ
  have : Subsingleton (RelativeTopologicalKNeg 𝕜 n X (Y Set.univ)) := by
    rw [show Y Set.univ = Set.univ from union_iUnion_range_eq_univ hbij]
    infer_instance
  rw [Subsingleton.elim y 0, map_zero]

/-- Every class of `K⁻ⁿ(Pᵢ, Vᵢ)` extends to a class of `K⁻ⁿ(X, Z)` that vanishes on the other
pairs. -/
private theorem exists_pullback_eq_single [DecidableEq ι] (n : ℕ) (hZ : IsClosed Z)
    (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ) (i : ι)
    (y : RelativeTopologicalKNeg 𝕜 n (P i) (V i)) :
    ∃ z : RelativeTopologicalKNeg 𝕜 n X Z, (fun j ↦ pullback 𝕜 n (f j) (hf j) z) =
      Pi.single i y := by
  -- Extend by zero over the union `C` of `Z` and the images of the other spaces.
  let C : Set X := Z ∪ ⋃ j ∈ ({i}ᶜ : Set ι), Set.range (f j)
  have hb : Set.BijOn (f i) (V i)ᶜ Cᶜ := by
    have hb := bijOn_union_iUnion_range (s := {i}ᶜ) hf hbij (Set.notMem_compl_iff.2 rfl)
    rwa [Set.insert_eq, Set.union_compl_self, union_iUnion_range_eq_univ hbij,
      ← Set.compl_eq_univ_sdiff] at hb
  obtain ⟨w, rfl⟩ := (pullback_bijective_of_bijOn (𝕜 := 𝕜) n (f i)
    ((hf i).mono_right Set.subset_union_left) (isClosed_union_iUnion_range hZ _) hb).2 y
  refine ⟨mapOfSubset 𝕜 (relativeCubeBoundary_mono Set.subset_union_left) w, funext fun j ↦ ?_⟩
  refine (pullback_mapOfSubset 𝕜 n Set.subset_union_left (f j) (hf j) w).trans ?_
  obtain rfl | hj := eq_or_ne j i
  · rw [Pi.single_eq_same]
  · have h0 : Set.MapsTo (f j) Set.univ C := fun x _ ↦ .inr (Set.mem_biUnion hj ⟨x, rfl⟩)
    rw [Pi.single_eq_of_ne hj, pullback_eq_zero_of_mapsTo_univ 𝕜 n (f j) _ h0,
      zero_apply]

/-- **Additivity.** Let `fᵢ : (Pᵢ, Vᵢ) → (X, Z)` be finitely many maps of compact pairs, with `Pᵢ`
R₁, `X` Hausdorff and `Z` closed, that together map the disjoint union of the complements `Pᵢ ∖ Vᵢ`
bijectively onto `X ∖ Z`. Then pullback along the `fᵢ` is a bijection from `K⁻ⁿ(X, Z)` onto the
product of the groups `K⁻ⁿ(Pᵢ, Vᵢ)`. -/
theorem pi_pullback_bijective (n : ℕ) (hZ : IsClosed Z) (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ) :
    Function.Bijective (AddMonoidHom.pi fun i ↦ pullback 𝕜 n (f i) (hf i)) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦
    eq_zero_of_forall_pullback_eq_zero n hZ hf hbij (congrFun hz), fun y ↦ ?_⟩
  choose z hz using fun i ↦ exists_pullback_eq_single n hZ hf hbij i (y i)
  exact ⟨∑ i, z i, (map_sum _ z _).trans
    ((Finset.sum_congr rfl fun i _ ↦ hz i).trans (Finset.univ_sum_single y))⟩

variable (𝕜) in
/-- The isomorphism `K⁻ⁿ(X, Z) ≃+ Πᵢ K⁻ⁿ(Pᵢ, Vᵢ)` given by pullback along finitely many maps of
compact pairs `fᵢ : (Pᵢ, Vᵢ) → (X, Z)` that together map the disjoint union of the complements
`Pᵢ ∖ Vᵢ` bijectively onto `X ∖ Z`. -/
noncomputable def piAddEquiv (n : ℕ) (hZ : IsClosed Z) (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ) :
    RelativeTopologicalKNeg 𝕜 n X Z ≃+ ∀ i, RelativeTopologicalKNeg 𝕜 n (P i) (V i) :=
  .ofBijective (AddMonoidHom.pi fun i ↦ pullback 𝕜 n (f i) (hf i))
    (pi_pullback_bijective n hZ hf hbij)

@[simp]
theorem piAddEquiv_apply (n : ℕ) (hZ : IsClosed Z) (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ)
    (z : RelativeTopologicalKNeg 𝕜 n X Z) (i : ι) :
    piAddEquiv 𝕜 n hZ hf hbij z i = pullback 𝕜 n (f i) (hf i) z := (rfl)

end Family
/-- **Additivity for a finite closed cover.** If a compact Hausdorff space `X` is the union of `Z`
and finitely many closed subspaces `Aᵢ`, and the pairwise intersections of the `Aᵢ` lie in the
closed subspace `Z`, then restriction is a bijection from `K⁻ⁿ(X, Z)` onto the product of the groups
`K⁻ⁿ(Aᵢ, Aᵢ ∩ Z)`. -/
theorem pi_pullback_subtypeVal_bijective {A : ι → Set X} (n : ℕ) (hA : ∀ i, IsClosed (A i))
    (hZ : IsClosed Z) (hcover : Z ∪ ⋃ i, A i = Set.univ)
    (hinter : Pairwise fun i j ↦ A i ∩ A j ⊆ Z) :
    Function.Bijective (AddMonoidHom.pi fun i ↦
      pullback 𝕜 n (.subtypeVal (A i)) (Set.mapsTo_preimage Subtype.val Z)) := by
  have (i : ι) : CompactSpace (A i) := isCompact_iff_compactSpace.1 (hA i).isCompact
  refine pi_pullback_bijective n hZ _ ⟨fun p hp ↦ hp, ?_, fun x hx ↦ ?_⟩
  · rintro ⟨i, x⟩ hx ⟨j, y⟩ - hxy
    obtain rfl : i = j := by_contra fun h ↦
      hx (hinter h ⟨x.property, (congrArg (· ∈ A j) hxy).mpr y.property⟩)
    exact congrArg (Sigma.mk i) (Subtype.ext hxy)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((hcover.superset (Set.mem_univ x)).resolve_left hx)
    exact ⟨⟨i, x, hi⟩, hx, rfl⟩

section WedgeSum

variable {P : ι → Type w} [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)]
  [∀ i, T2Space (P i)]

omit [Finite ι] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)] in
private theorem bijOn_incl (x : ∀ i, P i) : Set.BijOn
    (fun p : Σ i, P i ↦ WedgeSum.incl x p.1 p.2) {p | p.2 ∈ ({x p.1} : Set (P p.1))}ᶜ
      {WedgeSum.base x}ᶜ := by
  refine ⟨fun p hp h ↦ hp (WedgeSum.incl_eq_base_iff.1 h), ?_, fun w hw ↦ ?_⟩
  · rintro ⟨i, y⟩ hy ⟨j, z⟩ - h
    obtain rfl | hij := eq_or_ne i j
    · exact congrArg (Sigma.mk i) (WedgeSum.incl_inj.1 h)
    · exact absurd ((WedgeSum.incl_eq_incl_iff_of_ne hij).1 h).1 hy
  · induction w using WedgeSum.ind with
    | base => exact absurd rfl hw
    | incl i y => exact ⟨⟨i, y⟩, fun h ↦ hw (WedgeSum.incl_eq_base_iff.2 h), rfl⟩

variable (𝕜) in
/-- **The wedge axiom for finite wedges.** For a finite family of compact Hausdorff spaces `Pᵢ` with
base points `xᵢ`, pullback along the inclusions of the summands identifies the group
`K⁻ⁿ(⋁ᵢ Pᵢ, *)` of the wedge sum relative to the wedge point with the product of the groups
`K⁻ⁿ(Pᵢ, xᵢ)`. -/
noncomputable def wedgeSumAddEquiv (n : ℕ) (x : ∀ i, P i) :
    RelativeTopologicalKNeg 𝕜 n (WedgeSum x) {WedgeSum.base x} ≃+
      ∀ i, RelativeTopologicalKNeg 𝕜 n (P i) {x i} :=
  piAddEquiv 𝕜 n isClosed_singleton (f := WedgeSum.incl x)
    (fun _ _ h ↦ WedgeSum.incl_eq_base_iff.2 h) (bijOn_incl x)

@[simp]
theorem wedgeSumAddEquiv_apply (n : ℕ) (x : ∀ i, P i)
    (z : RelativeTopologicalKNeg 𝕜 n (WedgeSum x) {WedgeSum.base x}) (i : ι) :
    wedgeSumAddEquiv 𝕜 n x z i =
      pullback 𝕜 n (WedgeSum.incl x i) (fun _ h ↦ WedgeSum.incl_eq_base_iff.2 h) z := (rfl)

end WedgeSum

end TauCeti.RelativeTopologicalKNeg
