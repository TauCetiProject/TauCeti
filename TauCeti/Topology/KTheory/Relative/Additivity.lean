/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.Cube
public import TauCeti.Topology.WedgeSum

import TauCeti.Data.Set.BijOnCompl
import TauCeti.Topology.KTheory.Relative.LongExact

/-!
# Additivity of relative topological `K`-theory

Let `(Pᵢ, Vᵢ)` be a finite family of pairs with `Pᵢ` compact and R₁, and let
`fᵢ : (Pᵢ, Vᵢ) → (X, Z)` be maps of pairs into a compact Hausdorff space `X` with a closed subspace
`Z`, that together map the disjoint union of the complements `Pᵢ ∖ Vᵢ` bijectively onto `X ∖ Z`.
This file proves that pullback along the maps `fᵢ` identifies `K⁻ⁿ(X, Z)` with the product of the
groups `K⁻ⁿ(Pᵢ, Vᵢ)`, for real and complex bundles and every `n`. For one pair this is excision.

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
      have hb := hbij.bijOn_union_biUnion_range_sdiff hf hi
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
    rw [show Y Set.univ = Set.univ by
      simpa only [Y, Set.biUnion_univ] using hbij.surjOn.union_iUnion_range_eq_univ]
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
    have hb := hbij.bijOn_union_biUnion_range_sdiff (s := {i}ᶜ) hf (Set.notMem_compl_iff.2 rfl)
    rwa [Set.insert_eq, Set.union_compl_self, Set.biUnion_univ,
      hbij.surjOn.union_iUnion_range_eq_univ, ← Set.compl_eq_univ_sdiff] at hb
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
compact pairs `fᵢ : (Pᵢ, Vᵢ) → (X, Z)`, with `Pᵢ` R₁, `X` Hausdorff and `Z` closed, that together
map the disjoint union of the complements `Pᵢ ∖ Vᵢ` bijectively onto `X ∖ Z`. -/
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

@[simp]
theorem piAddEquiv_symm_pullback (n : ℕ) (hZ : IsClosed Z) (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ)
    (z : RelativeTopologicalKNeg 𝕜 n X Z) :
    (piAddEquiv 𝕜 n hZ hf hbij).symm (fun i ↦ pullback 𝕜 n (f i) (hf i) z) = z :=
  (piAddEquiv 𝕜 n hZ hf hbij).symm_apply_apply z

/-- The class with given pullbacks `yᵢ`, obtained from the inverse of the additivity isomorphism,
pulls back to `yᵢ` along `fᵢ`. -/
@[simp]
theorem pullback_piAddEquiv_symm (n : ℕ) (hZ : IsClosed Z) (hf : ∀ i, Set.MapsTo (f i) (V i) Z)
    (hbij : Set.BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ)
    (y : ∀ i, RelativeTopologicalKNeg 𝕜 n (P i) (V i)) (i : ι) :
    pullback 𝕜 n (f i) (hf i) ((piAddEquiv 𝕜 n hZ hf hbij).symm y) = y i :=
  congrFun ((piAddEquiv 𝕜 n hZ hf hbij).apply_symm_apply y) i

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

variable (𝕜) in
/-- **The wedge axiom for finite wedges.** For a finite family of compact Hausdorff spaces `Pᵢ` with
base points `xᵢ`, pullback along the inclusions of the summands identifies the group
`K⁻ⁿ(⋁ᵢ Pᵢ, *)` of the wedge sum relative to the wedge point with the product of the groups
`K⁻ⁿ(Pᵢ, xᵢ)`. -/
noncomputable def wedgeSumAddEquiv (n : ℕ) (x : ∀ i, P i) :
    RelativeTopologicalKNeg 𝕜 n (WedgeSum x) {WedgeSum.base x} ≃+
      ∀ i, RelativeTopologicalKNeg 𝕜 n (P i) {x i} :=
  piAddEquiv 𝕜 n isClosed_singleton (f := WedgeSum.incl x)
    (fun _ _ h ↦ WedgeSum.incl_eq_base_iff.2 h) (WedgeSum.bijOn_incl x)

@[simp]
theorem wedgeSumAddEquiv_apply (n : ℕ) (x : ∀ i, P i)
    (z : RelativeTopologicalKNeg 𝕜 n (WedgeSum x) {WedgeSum.base x}) (i : ι) :
    wedgeSumAddEquiv 𝕜 n x z i =
      pullback 𝕜 n (WedgeSum.incl x i) (fun _ h ↦ WedgeSum.incl_eq_base_iff.2 h) z := (rfl)

@[simp]
theorem wedgeSumAddEquiv_symm_pullback (n : ℕ) (x : ∀ i, P i)
    (z : RelativeTopologicalKNeg 𝕜 n (WedgeSum x) {WedgeSum.base x}) :
    (wedgeSumAddEquiv 𝕜 n x).symm (fun i ↦
      pullback 𝕜 n (WedgeSum.incl x i) (fun _ h ↦ WedgeSum.incl_eq_base_iff.2 h) z) = z :=
  (wedgeSumAddEquiv 𝕜 n x).symm_apply_apply z

/-- The class of the wedge sum with given restrictions `yᵢ` to the summands, obtained from the
inverse of the isomorphism of the wedge axiom, restricts to `yᵢ`. -/
@[simp]
theorem pullback_wedgeSumAddEquiv_symm (n : ℕ) (x : ∀ i, P i)
    (y : ∀ i, RelativeTopologicalKNeg 𝕜 n (P i) {x i}) (i : ι) :
    pullback 𝕜 n (WedgeSum.incl x i) (fun _ h ↦ WedgeSum.incl_eq_base_iff.2 h)
      ((wedgeSumAddEquiv 𝕜 n x).symm y) = y i :=
  congrFun ((wedgeSumAddEquiv 𝕜 n x).apply_symm_apply y) i

end WedgeSum

end TauCeti.RelativeTopologicalKNeg
