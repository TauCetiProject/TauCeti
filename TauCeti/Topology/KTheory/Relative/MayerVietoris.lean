/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.LongExact

import TauCeti.Algebra.Exact.Ladder
import TauCeti.Data.Set.BijOnCompl
import TauCeti.Data.Set.Function
import TauCeti.Topology.KTheory.Clutching
import TauCeti.Topology.KTheory.Relative.Excision

/-!
# The Mayer–Vietoris sequence of relative topological `K`-theory

Let a compact Hausdorff space `X` be the union of closed subspaces `A` and `B`, and let `Z` be a
closed subspace of `X`. Write `K⁻ⁿ(S, Z)` for the relative group of the pair `(S, S ∩ Z)`, for
`S ⊆ X`. This file constructs, for real and complex bundles, the relative Mayer–Vietoris sequence

```text
⋯ ──▶ K⁻⁽ⁿ⁺¹⁾(A, Z) × K⁻⁽ⁿ⁺¹⁾(B, Z) ──▶ K⁻⁽ⁿ⁺¹⁾(A ∩ B, Z)
  ──∂──▶ K⁻ⁿ(X, Z) ──▶ K⁻ⁿ(A, Z) × K⁻ⁿ(B, Z) ──▶ K⁻ⁿ(A ∩ B, Z)
```

and proves that it is exact at its three middle terms for every `n`, and that the connecting map `∂`
is natural. The map to the product is the pair of restrictions, and the map to `K⁻ⁿ(A ∩ B, Z)` sends
`(a, b)` to `a|_{A ∩ B} - b|_{A ∩ B}`. For `Z = ∅` this is the absolute sequence, and for a point
`Z = {x₀}` of `A ∩ B` the sequence of reduced groups.

The connecting map is `K⁻⁽ⁿ⁺¹⁾(A ∩ B, Z) → K⁻ⁿ(A, B ∪ Z) ≅ K⁻ⁿ(X, B ∪ Z) → K⁻ⁿ(X, Z)`: the
connecting map of the triple `(A, A ∩ (B ∪ Z), A ∩ Z)`, whose source is identified by excision,
followed by the excision isomorphism of the cover and restriction to a smaller subspace. So the sign
of `∂` is that of `TauCeti.RelativeTopologicalKNeg.connecting` for the triple
`(A, A ∩ (B ∪ Z), A ∩ Z)`.

Away from the end of the sequence, exactness is the Barratt–Whitehead lemma for the map from the
long exact sequence of `(X, B ∪ Z, Z)` to that of `(A, A ∩ (B ∪ Z), A ∩ Z)`. At the end of the
sequence, exactness at `K⁻⁰(A, Z) × K⁻⁰(B, Z)` is proved by gluing instead, as the long exact
sequences stop there: bundles on `A` and `B` that are stably isomorphic on `A ∩ B` are, after adding
trivial bundles, restricted from `X`. This gives the absolute sequence, the reduced sequence follows
by splitting off the base point, and the relative one by collapsing `Z` to a point.

## Main definitions

* `TauCeti.RelativeTopologicalKNeg.mayerVietorisSub`: the difference of the restrictions to `A ∩ B`.
* `TauCeti.RelativeTopologicalKNeg.interInclusion`: the inclusion of `A ∩ B` in `A ∩ (B ∪ Z)`, which
  identifies the groups of these spaces relative to `Z` by excision.
* `TauCeti.RelativeTopologicalKNeg.mayerVietorisConnecting`: the connecting map.

## Main results

* `TauCeti.RelativeTopologicalKNeg.exact_prod_mayerVietorisSub`,
  `TauCeti.RelativeTopologicalKNeg.exact_mayerVietorisSub_mayerVietorisConnecting`,
  `TauCeti.RelativeTopologicalKNeg.exact_mayerVietorisConnecting_prod`: the sequence is exact.
* `TauCeti.RelativeTopologicalKNeg.mayerVietorisConnecting_pullback`: the connecting map in terms of
  the connecting map of a triple.
* `TauCeti.RelativeTopologicalKNeg.mayerVietorisConnecting_naturality`: naturality.
* `TauCeti.RelativeTopologicalKZero.exact_pullback_prod_pullback_sub`: the end of the sequence, for
  the relative groups `K(X, Z)`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.2.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §4.
* M. G. Barratt and J. H. C. Whitehead, *The first nonvanishing group of an `(n+1)`-ad*,
  Proc. London Math. Soc. (3) 6 (1956), 417–439.
-/

public section

open CategoryTheory Topology

namespace TauCeti

universe u u' v

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {A B Z : Set X}

namespace RelativeTopologicalKZero

omit [CompactSpace X] [T2Space X] in
/-- The group of `S` relative to a point embeds in `K⁰(S)`: the point is a retract of `S`, or it
does not lie in `S`. -/
private theorem toTopologicalKZero_singleton_injective (S : Set X) (x₀ : X) :
    Function.Injective (toTopologicalKZero 𝕜 S (Subtype.val ⁻¹' {x₀})) := by
  by_cases hx : x₀ ∈ S
  · exact toTopologicalKZero_injective_of_retraction (.const _ ⟨⟨x₀, hx⟩, rfl⟩)
      (ContinuousMap.ext fun y ↦ Subtype.ext (Subtype.ext y.property.symm))
  · have : IsEmpty ↥(Subtype.val ⁻¹' {x₀} : Set S) :=
      ⟨fun y ↦ hx (Set.mem_of_eq_of_mem y.property.symm y.val.property)⟩
    exact bijective_toTopologicalKZero_of_isEmpty.1

/-- Relative to a point, classes on `A` and `B` that agree on `A ∩ B` come from `X`. -/
private theorem exists_of_eq_singleton (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) {x₀ : X}
    {a : RelativeTopologicalKZero 𝕜 A (Subtype.val ⁻¹' {x₀})}
    {b : RelativeTopologicalKZero 𝕜 B (Subtype.val ⁻¹' {x₀})}
    (hab : pullback 𝕜 (Y := Subtype.val ⁻¹' {x₀})
      (.inclusion Set.inter_subset_left : C(↥(A ∩ B), A)) (fun _ h ↦ h) a =
      pullback 𝕜 (.inclusion Set.inter_subset_right) (fun _ h ↦ h) b) :
    ∃ c : RelativeTopologicalKZero 𝕜 X {x₀},
      pullback 𝕜 (.subtypeVal A) (Set.mapsTo_preimage _ _) c = a ∧
      pullback 𝕜 (.subtypeVal B) (Set.mapsTo_preimage _ _) c = b := by
  have hab' := ((toTopologicalKZero_pullback _ _ a).symm.trans
    (congrArg (toTopologicalKZero 𝕜 _ _) hab)).trans (toTopologicalKZero_pullback _ _ b)
  obtain ⟨c, hc⟩ := (TopologicalKZero.exact_pullback_prod_pullback_sub_of_union_eq_univ hA hB h
    (toTopologicalKZero 𝕜 _ _ a, toTopologicalKZero 𝕜 _ _ b)).1 (sub_eq_zero.2 hab')
  have hcA : TopologicalKZero.pullback 𝕜 (.subtypeVal A) c = toTopologicalKZero 𝕜 _ _ a :=
    congrArg Prod.fst hc
  have hcB : TopologicalKZero.pullback 𝕜 (.subtypeVal B) c = toTopologicalKZero 𝕜 _ _ b :=
    congrArg Prod.snd hc
  -- The restriction of `c` to `x₀` factors through `A` or through `B`, where it vanishes.
  have hc {S : Set X} (hx : x₀ ∈ S) {s : RelativeTopologicalKZero 𝕜 S (Subtype.val ⁻¹' {x₀})}
      (hs : TopologicalKZero.pullback 𝕜 (.subtypeVal S) c = toTopologicalKZero 𝕜 _ _ s) :
      TopologicalKZero.pullback 𝕜 (.subtypeVal {x₀}) c = 0 := by
    let k : C(({x₀} : Set X), ↥(Subtype.val ⁻¹' {x₀} : Set S)) :=
      .const _ ⟨⟨x₀, hx⟩, rfl⟩
    have hk : (ContinuousMap.subtypeVal S).comp ((ContinuousMap.subtypeVal _).comp k) =
        .subtypeVal {x₀} := ContinuousMap.ext fun x ↦ x.property.symm
    rw [← hk, ← TopologicalKZero.pullback_pullback, hs, ← TopologicalKZero.pullback_pullback,
      topologicalKZeroPullback_subtypeVal_toTopologicalKZero_eq_zero, map_zero]
  obtain ⟨z, rfl⟩ := (exact_toTopologicalKZero_topologicalKZeroPullback c).1 <|
    (h.superset (Set.mem_univ x₀)).elim (hc · hcA) (hc · hcB)
  exact ⟨z,
    toTopologicalKZero_singleton_injective A x₀ ((toTopologicalKZero_pullback _ _ z).trans hcA),
    toTopologicalKZero_singleton_injective B x₀ ((toTopologicalKZero_pullback _ _ z).trans hcB)⟩

omit [CompactSpace X] [T2Space X] in
/-- Let `q : X → W` send `Z` to the point `w` and be injective off `Z`, with values other than `w`.
Pullback along the restriction `S → S'` of `q` to a compact subset `S` and its image `S'`, to which
`w` may be added, is an isomorphism of relative groups. -/
private theorem pullback_restrict_bijective {W : Type u} [TopologicalSpace W] [T2Space W]
    [R1Space X] {q : C(X, W)} {w : W} (hq : Set.MapsTo q Z {w}) (hqc : Set.MapsTo q Zᶜ {w}ᶜ)
    (hinj : Set.InjOn q Zᶜ) {S : Set X} {S' : Set W} [CompactSpace S] (hS : Set.MapsTo q S S')
    (hsurj : S' ⊆ insert w (q '' S)) :
    Function.Bijective (pullback 𝕜 (Y := Subtype.val ⁻¹' Z) (Y' := Subtype.val ⁻¹' {w})
      (⟨hS.restrict, q.continuous.restrict hS⟩ : C(S, S')) fun _ h ↦ hq h) := by
  have : CompactSpace S' := by
    rw [← isCompact_iff_compactSpace, ← Set.inter_eq_left.2 hsurj, Set.insert_eq,
      Set.inter_union_distrib_left, Set.inter_eq_right.2 hS.image_subset]
    exact ((Set.finite_singleton w).inter_of_right S').isCompact.union
      ((isCompact_iff_compactSpace.2 ‹CompactSpace S›).image q.continuous)
  refine pullback_bijective_of_bijOn _ _ (isClosed_singleton.preimage continuous_subtypeVal)
    ⟨fun x hx ↦ hqc hx, fun x hx y hy hxy ↦
      Subtype.ext (hinj hx hy (congrArg Subtype.val hxy)), fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := (hsurj y.property).resolve_left hy
  exact ⟨⟨x, hx⟩, fun hxZ ↦ hy (hxy.symm.trans (hq hxZ)), Subtype.ext hxy⟩

/-- A closed subspace of a compact Hausdorff space can be collapsed to a point, which is a new point
if the subspace is empty. -/
private theorem exists_collapse (hZ : IsClosed Z) : ∃ (W : Type u) (_ : TopologicalSpace W)
    (_ : CompactSpace W) (_ : T2Space W) (w : W) (q : C(X, W)),
    Set.MapsTo q Z {w} ∧ Set.BijOn q Zᶜ {w}ᶜ :=
  let P := TopPair.ofSubset (X := .of X) Z
  -- The ambient space of `P` is `X` only after unfolding, which instance search does not do.
  have : CompactSpace P.fst := ‹CompactSpace X›
  ⟨P.ordinaryPairQuotient, inferInstance, inferInstance, hZ.t2Space_ordinaryPairQuotient,
    P.ordinaryPairQuotientBasepoint, P.ordinaryPairQuotientπ.hom,
    TopPair.mapsTo_ordinaryPairQuotientπ_ofSubset (X := .of X) Z,
    TopPair.bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X) Z⟩

/-- Relative to a closed subspace `Z`, classes on `A` and `B` that agree on `A ∩ B` come from
`X`. -/
private theorem exists_of_eq (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z)
    {a : RelativeTopologicalKZero 𝕜 A (Subtype.val ⁻¹' Z)}
    {b : RelativeTopologicalKZero 𝕜 B (Subtype.val ⁻¹' Z)}
    (hab : pullback 𝕜 (Y := Subtype.val ⁻¹' Z)
      (.inclusion Set.inter_subset_left : C(↥(A ∩ B), A)) (fun _ h ↦ h) a =
      pullback 𝕜 (.inclusion Set.inter_subset_right) (fun _ h ↦ h) b) :
    ∃ c : RelativeTopologicalKZero 𝕜 X Z,
      pullback 𝕜 (.subtypeVal A) (Set.mapsTo_preimage _ _) c = a ∧
      pullback 𝕜 (.subtypeVal B) (Set.mapsTo_preimage _ _) c = b := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  -- Collapse `Z` to a point, which is added to the images of `A` and `B`.
  obtain ⟨W, _, _, _, w, q, hq, hbij⟩ := exists_collapse hZ
  have hS (S : Set X) (hS : IsClosed S) : IsClosed (insert w (q '' S)) :=
    (hS.isCompact.image q.continuous).isClosed.insert w
  have hm (S : Set X) : Set.MapsTo q S (insert w (q '' S)) := fun x hx ↦ .inr ⟨x, hx, rfl⟩
  have hunion : insert w (q '' A) ∪ insert w (q '' B) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    by_cases hy : y = w
    · exact .inl (.inl hy)
    obtain ⟨x, -, rfl⟩ := hbij.surjOn hy
    exact (h.superset (Set.mem_univ x)).imp (hm A ·) (hm B ·)
  obtain ⟨a, rfl⟩ := (pullback_restrict_bijective hq hbij.mapsTo hbij.injOn (hm A) subset_rfl).2 a
  obtain ⟨b, rfl⟩ := (pullback_restrict_bijective hq hbij.mapsTo hbij.injOn (hm B) subset_rfl).2 b
  have hab' := (pullback_restrict_bijective (𝕜 := 𝕜) hq hbij.mapsTo hbij.injOn
    ((hm A).inter_inter (hm B))
      (Set.insert_image_inter (hbij.injOn.mono (Set.compl_subset_compl.2 hq)) A B).superset).1
  obtain ⟨c, rfl, rfl⟩ := exists_of_eq_singleton (hS A hA) (hS B hB) hunion
    (a := a) (b := b) <| hab' <| by
      refine Eq.trans ?_ (hab.trans ?_)
      · exact pullback_pullback_congr _ _ _ _ (fun _ ↦ by rfl) a
      · exact pullback_pullback_congr _ _ _ _ (fun _ ↦ by rfl) b
  refine ⟨pullback 𝕜 q hq c, ?_, ?_⟩
  · exact pullback_pullback_congr _ _ _ _ (fun _ ↦ by rfl) c
  · exact pullback_pullback_congr _ _ _ _ (fun _ ↦ by rfl) c

/-- **The relative Mayer–Vietoris sequence in degree zero.** Let a compact Hausdorff space `X` be
the union of closed subspaces `A` and `B`, and let `Z` be a closed subspace. Then
`K(X, Z) → K(A, A ∩ Z) × K(B, B ∩ Z) → K(A ∩ B, A ∩ B ∩ Z)` is exact. -/
theorem exact_pullback_prod_pullback_sub (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    Function.Exact
      ((pullback 𝕜 (.subtypeVal A) (Set.mapsTo_preimage Subtype.val Z)).prod
        (pullback 𝕜 (.subtypeVal B) (Set.mapsTo_preimage Subtype.val Z)))
      ((pullback 𝕜 (Y := Subtype.val ⁻¹' Z) (Y' := Subtype.val ⁻¹' Z)
          (.inclusion Set.inter_subset_left : C(↥(A ∩ B), A)) fun _ h ↦ h).comp
            (AddMonoidHom.fst _ (RelativeTopologicalKZero 𝕜 B (Subtype.val ⁻¹' Z))) -
        (pullback 𝕜 (Y := Subtype.val ⁻¹' Z) (Y' := Subtype.val ⁻¹' Z)
          (.inclusion Set.inter_subset_right : C(↥(A ∩ B), B)) fun _ h ↦ h).comp
            (AddMonoidHom.snd (RelativeTopologicalKZero 𝕜 A (Subtype.val ⁻¹' Z)) _)) := by
  rintro ⟨a, b⟩
  simp only [sub_apply, sub_eq_zero, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd]
  refine ⟨fun hab ↦ ?_, ?_⟩
  · obtain ⟨c, rfl, rfl⟩ := exists_of_eq hA hB h hZ hab
    exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hc
    exact pullback_pullback_congr _ _ _ _ (fun _ ↦ by rfl) c

end RelativeTopologicalKZero

namespace RelativeTopologicalKNeg

open RelativeTopologicalKZero

/-- The inclusion of `A ∩ B` in the subset `A ∩ (B ∪ Z)` of `A`. By excision, pullback along it
identifies the groups of these spaces relative to `Z`. -/
def interInclusion (A B Z : Set X) : C(↥(A ∩ B), ↥(Subtype.val ⁻¹' (B ∪ Z) : Set A)) :=
  ⟨fun x ↦ ⟨⟨x, x.property.1⟩, .inl x.property.2⟩, by fun_prop⟩

omit [CompactSpace X] [T2Space X] in
-- This lemma and the next are not `simp` lemmas: `simp` rewrites `Subtype.val ⁻¹' (B ∪ Z)` in the
-- type of `interInclusion A B Z` by `Set.preimage_union`, so they would not apply.
theorem interInclusion_apply (x : ↥(A ∩ B)) :
    interInclusion A B Z x = ⟨⟨x, x.property.1⟩, .inl x.property.2⟩ := (rfl)

omit [CompactSpace X] [T2Space X] in
/-- Followed by the inclusion in `A`, the map `interInclusion` is the inclusion of `A ∩ B`. -/
theorem subtypeVal_comp_interInclusion :
    (ContinuousMap.subtypeVal _).comp (interInclusion A B Z) =
      .inclusion (Set.inter_subset_left : A ∩ B ⊆ A) := (rfl)

omit [CompactSpace X] [T2Space X] in
theorem mapsTo_interInclusion : Set.MapsTo (interInclusion A B Z) (Subtype.val ⁻¹' Z)
    (Subtype.val ⁻¹' (Subtype.val ⁻¹' Z)) :=
  fun _ h ↦ h

omit [CompactSpace X] [T2Space X] in
/-- The inclusion of `A ∩ B` in `A ∩ (B ∪ Z)` is a bijection off `Z`. This is the excision
hypothesis for `(A ∩ B, Z) → (A ∩ (B ∪ Z), Z)`. -/
theorem bijOn_interInclusion : Set.BijOn (interInclusion A B Z) (Subtype.val ⁻¹' Z)ᶜ
    (Subtype.val ⁻¹' (Subtype.val ⁻¹' Z))ᶜ :=
  ⟨fun _ h ↦ h, fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.val.val) h),
    fun x hx ↦ ⟨⟨x, x.val.property, x.property.resolve_right hx⟩, hx, rfl⟩⟩

omit [CompactSpace X] [T2Space X] in
/-- Excision data for `(B, Z) → (B ∪ Z, Z)`. -/
private theorem bijOn_inclusion_union : Set.BijOn
    (ContinuousMap.inclusion (Set.subset_union_left : B ⊆ B ∪ Z)) (Subtype.val ⁻¹' Z)ᶜ
      (Subtype.val ⁻¹' Z)ᶜ :=
  (Set.bijOn_preimage_iff (t := (Subtype.val ⁻¹' Z)ᶜ)).2
    ⟨(Set.inclusion_injective Set.subset_union_left).injOn,
      fun x hx ↦ ⟨⟨x, x.property.resolve_right hx⟩, rfl⟩⟩

omit [CompactSpace X] [T2Space X] in
/-- Excision data for `(A, B ∪ Z) → (X, B ∪ Z)`. -/
private theorem bijOn_subtypeVal_union (h : A ∪ B = Set.univ) :
    Set.BijOn (ContinuousMap.subtypeVal A) (Subtype.val ⁻¹' (B ∪ Z))ᶜ (B ∪ Z)ᶜ :=
  (Set.bijOn_preimage_iff (t := (B ∪ Z)ᶜ)).2 ⟨Subtype.val_injective.injOn, fun x hx ↦
    ⟨⟨x, (h.superset (Set.mem_univ x)).resolve_right fun hB ↦ hx (.inl hB)⟩, rfl⟩⟩

variable (𝕜) in
/-- The excision isomorphism `K⁻ⁿ(X, B ∪ Z) ≃+ K⁻ⁿ(A, A ∩ (B ∪ Z))` of a closed cover. -/
private noncomputable def coverExcision (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    RelativeTopologicalKNeg 𝕜 n X (B ∪ Z) ≃+
      RelativeTopologicalKNeg 𝕜 n A (Subtype.val ⁻¹' (B ∪ Z)) :=
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  excisionAddEquiv 𝕜 n (.subtypeVal A) (Set.mapsTo_preimage _ _) (hB.union hZ)
    (bijOn_subtypeVal_union h)

/-- The connecting map of the triple `(A, A ∩ (B ∪ Z), A ∩ Z)`, as a map
`K⁻⁽ⁿ⁺¹⁾(A ∩ B, Z) → K⁻ⁿ(A, B ∪ Z)`. -/
private noncomputable def connectingInter (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (hZ : IsClosed Z) :
    RelativeTopologicalKNeg 𝕜 (n + 1) ↥(A ∩ B) (Subtype.val ⁻¹' Z) →+
      RelativeTopologicalKNeg 𝕜 n A (Subtype.val ⁻¹' (B ∪ Z)) :=
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  connectingOfBijOn n ((hB.union hZ).preimage continuous_subtypeVal)
    (hZ.preimage continuous_subtypeVal) (Set.preimage_mono Set.subset_union_right)
    (interInclusion A B Z) mapsTo_interInclusion bijOn_interInclusion

/-- The connecting map of the triple `(X, B ∪ Z, Z)`, as a map `K⁻⁽ⁿ⁺¹⁾(B, Z) → K⁻ⁿ(X, B ∪ Z)`. -/
private noncomputable def connectingUnion (n : ℕ) (hB : IsClosed B) (hZ : IsClosed Z) :
    RelativeTopologicalKNeg 𝕜 (n + 1) B (Subtype.val ⁻¹' Z) →+
      RelativeTopologicalKNeg 𝕜 n X (B ∪ Z) :=
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  connectingOfBijOn n (hB.union hZ) hZ Set.subset_union_right (.inclusion Set.subset_union_left)
    (fun _ h ↦ h) bijOn_inclusion_union

/-! The long exact sequences of the triples `(A, A ∩ (B ∪ Z), A ∩ Z)` and `(X, B ∪ Z, Z)`, with the
groups of `(A ∩ (B ∪ Z), A ∩ Z)` and `(B ∪ Z, Z)` replaced by those of `(A ∩ B, Z)` and `(B, Z)`. -/

private theorem exact_mapOfSubset_pullback_inter (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (hZ : IsClosed Z) :
    Function.Exact
      (mapOfSubset 𝕜 (relativeCubeBoundary_mono (n := n)
        (Set.preimage_mono (f := (Subtype.val : A → X)) (Set.subset_union_right : Z ⊆ B ∪ Z))))
      (pullback 𝕜 n (Y := Subtype.val ⁻¹' Z)
        (.inclusion (Set.inter_subset_left : A ∩ B ⊆ A)) fun _ h ↦ h) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  rw [← pullback_congr 𝕜 n (subtypeVal_comp_interInclusion (Z := Z))
    ((Set.mapsTo_preimage _ _).comp mapsTo_interInclusion) fun _ h ↦ h]
  exact exact_mapOfSubset_pullback_of_bijOn n (hZ.preimage continuous_subtypeVal)
    (Set.preimage_mono Set.subset_union_right) (interInclusion A B Z) mapsTo_interInclusion
    bijOn_interInclusion

private theorem exact_connectingInter_mapOfSubset (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (hZ : IsClosed Z) :
    Function.Exact (connectingInter (𝕜 := 𝕜) n hA hB hZ) (mapOfSubset 𝕜
      (relativeCubeBoundary_mono (Set.preimage_mono Set.subset_union_right))) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  unfold connectingInter
  exact exact_connectingOfBijOn_mapOfSubset n _ _ _ (interInclusion A B Z) _ _

private theorem exact_pullback_connectingInter (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (hZ : IsClosed Z) :
    Function.Exact (pullback 𝕜 (n + 1) (Y := Subtype.val ⁻¹' Z) (Y' := Subtype.val ⁻¹' Z)
      (.inclusion (Set.inter_subset_left : A ∩ B ⊆ A)) fun _ h ↦ h)
      (connectingInter (𝕜 := 𝕜) n hA hB hZ) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  rw [← pullback_congr 𝕜 (n + 1) (subtypeVal_comp_interInclusion (Z := Z))
    ((Set.mapsTo_preimage _ _).comp mapsTo_interInclusion) fun _ h ↦ h]
  unfold connectingInter
  exact exact_pullback_connectingOfBijOn n _ _ _ (interInclusion A B Z) _ _

private theorem exact_mapOfSubset_pullback_union (n : ℕ) (hB : IsClosed B) (hZ : IsClosed Z) :
    Function.Exact (mapOfSubset 𝕜 (relativeCubeBoundary_mono (Set.subset_union_right : Z ⊆ B ∪ Z)))
      (pullback 𝕜 n (.subtypeVal B) (Set.mapsTo_preimage Subtype.val Z)) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  rw [← pullback_congr 𝕜 n
    (ContinuousMap.subtypeVal_comp_inclusion (Set.subset_union_left : B ⊆ B ∪ Z)) (fun _ h ↦ h)
    (Set.mapsTo_preimage Subtype.val Z)]
  exact exact_mapOfSubset_pullback_of_bijOn n hZ Set.subset_union_right
    (.inclusion Set.subset_union_left) (fun _ h ↦ h) bijOn_inclusion_union

private theorem exact_connectingUnion_mapOfSubset (n : ℕ) (hB : IsClosed B) (hZ : IsClosed Z) :
    Function.Exact (connectingUnion (𝕜 := 𝕜) n hB hZ)
      (mapOfSubset 𝕜 (relativeCubeBoundary_mono Set.subset_union_right)) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  unfold connectingUnion
  exact exact_connectingOfBijOn_mapOfSubset n _ _ _ (.inclusion Set.subset_union_left) _ _

private theorem exact_pullback_connectingUnion (n : ℕ) (hB : IsClosed B) (hZ : IsClosed Z) :
    Function.Exact (pullback 𝕜 (n + 1) (.subtypeVal B) (Set.mapsTo_preimage Subtype.val Z))
      (connectingUnion (𝕜 := 𝕜) n hB hZ) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  rw [← pullback_congr 𝕜 (n + 1)
    (ContinuousMap.subtypeVal_comp_inclusion (Set.subset_union_left : B ⊆ B ∪ Z)) (fun _ h ↦ h)
    (Set.mapsTo_preimage Subtype.val Z)]
  unfold connectingUnion
  exact exact_pullback_connectingOfBijOn n _ _ _ (.inclusion Set.subset_union_left) _ _

private theorem coverExcision_apply (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) (z : RelativeTopologicalKNeg 𝕜 n X (B ∪ Z)) :
    coverExcision 𝕜 n hA hB h hZ z =
      pullback 𝕜 n (.subtypeVal A) (Set.mapsTo_preimage Subtype.val (B ∪ Z)) z := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  unfold coverExcision
  exact excisionAddEquiv_apply _ _ _ _ _ z

/-- The excision isomorphism of a closed cover is compatible with passing to the subspace `Z`. -/
private theorem pullback_comp_mapOfSubset_eq (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    (pullback 𝕜 n (.subtypeVal A) (Set.mapsTo_preimage Subtype.val Z)).comp
        (mapOfSubset 𝕜 (relativeCubeBoundary_mono Set.subset_union_right)) =
      (mapOfSubset 𝕜 (relativeCubeBoundary_mono (Set.preimage_mono Set.subset_union_right))).comp
        (coverExcision 𝕜 n hA hB h hZ).toAddMonoidHom := by
  ext z
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    coverExcision_apply]
  exact (pullback_mapOfSubset 𝕜 n Set.subset_union_right (.subtypeVal A) _ z).trans
    (mapOfSubset_pullback 𝕜 n (Set.preimage_mono Set.subset_union_right)
      (.subtypeVal A) (Set.mapsTo_preimage _ _) z).symm

variable (𝕜 A B Z) in
/-- The map `K⁻ⁿ(A, A ∩ Z) × K⁻ⁿ(B, B ∩ Z) → K⁻ⁿ(A ∩ B, A ∩ B ∩ Z)` of the Mayer–Vietoris sequence:
the difference `a|_{A ∩ B} - b|_{A ∩ B}` of the restrictions. -/
noncomputable def mayerVietorisSub (n : ℕ) :
    RelativeTopologicalKNeg 𝕜 n A (Subtype.val ⁻¹' Z) ×
        RelativeTopologicalKNeg 𝕜 n B (Subtype.val ⁻¹' Z) →+
      RelativeTopologicalKNeg 𝕜 n ↥(A ∩ B) (Subtype.val ⁻¹' Z) :=
  (pullback 𝕜 n (.inclusion Set.inter_subset_left) fun _ h ↦ h).comp (AddMonoidHom.fst _ _) -
    (pullback 𝕜 n (.inclusion Set.inter_subset_right) fun _ h ↦ h).comp (AddMonoidHom.snd _ _)

omit [CompactSpace X] [T2Space X] in
@[simp]
theorem mayerVietorisSub_apply (n : ℕ) (z : RelativeTopologicalKNeg 𝕜 n A (Subtype.val ⁻¹' Z) ×
    RelativeTopologicalKNeg 𝕜 n B (Subtype.val ⁻¹' Z)) :
    mayerVietorisSub 𝕜 A B Z n z =
      pullback 𝕜 n (.inclusion Set.inter_subset_left) (fun _ h ↦ h) z.1 -
        pullback 𝕜 n (.inclusion Set.inter_subset_right) (fun _ h ↦ h) z.2 := (rfl)

/-- **The connecting map of the Mayer–Vietoris sequence**,
`K⁻⁽ⁿ⁺¹⁾(A ∩ B, A ∩ B ∩ Z) → K⁻ⁿ(X, Z)`, for a compact Hausdorff space `X` that is the union of
closed subspaces `A` and `B`. It is the connecting map of the triple `(A, A ∩ (B ∪ Z), A ∩ Z)`,
followed by the excision isomorphism `K⁻ⁿ(A, A ∩ (B ∪ Z)) ≅ K⁻ⁿ(X, B ∪ Z)` and by restriction to
`(X, Z)`; see
`TauCeti.RelativeTopologicalKNeg.mayerVietorisConnecting_pullback`. -/
noncomputable def mayerVietorisConnecting (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    RelativeTopologicalKNeg 𝕜 (n + 1) ↥(A ∩ B) (Subtype.val ⁻¹' Z) →+
      RelativeTopologicalKNeg 𝕜 n X Z :=
  (mapOfSubset 𝕜 (relativeCubeBoundary_mono Set.subset_union_right)).comp
    ((coverExcision 𝕜 n hA hB h hZ).symm.toAddMonoidHom.comp (connectingInter n hA hB hZ))

private theorem mayerVietorisConnecting_apply (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z)
    (z : RelativeTopologicalKNeg 𝕜 (n + 1) ↥(A ∩ B) (Subtype.val ⁻¹' Z)) :
    mayerVietorisConnecting n hA hB h hZ z =
      mapOfSubset 𝕜 (relativeCubeBoundary_mono Set.subset_union_right)
        ((coverExcision 𝕜 n hA hB h hZ).symm (connectingInter n hA hB hZ z)) := (rfl)

/-- Naturality of the connecting map for the inclusion of the triple `(A, A ∩ (B ∪ Z), A ∩ Z)` in
`(X, B ∪ Z, Z)`. -/
private theorem coverExcision_symm_comp_connectingInter_comp_pullback (n : ℕ)
    (hA : IsClosed A) (hB : IsClosed B) (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    ((coverExcision 𝕜 n hA hB h hZ).symm.toAddMonoidHom.comp (connectingInter n hA hB hZ)).comp
      (pullback 𝕜 (n + 1) (.inclusion (Set.inter_subset_right : A ∩ B ⊆ B)) fun _ h ↦ h) =
        connectingUnion n hB hZ := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  ext z
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_eq, coverExcision_apply]
  unfold connectingInter connectingUnion
  exact connectingOfBijOn_naturality n _ _ _ _ _ _ _ _ _ _ (.subtypeVal A) _
    (Set.mapsTo_preimage _ _) _ _ (fun _ ↦ rfl) z

/-- **Exactness of the Mayer–Vietoris sequence at `K⁻⁽ⁿ⁺¹⁾(A ∩ B, A ∩ B ∩ Z)`.** -/
theorem exact_mayerVietorisSub_mayerVietorisConnecting (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    Function.Exact (mayerVietorisSub 𝕜 A B Z (n + 1))
      (mayerVietorisConnecting (𝕜 := 𝕜) n hA hB h hZ) := by
  unfold mayerVietorisSub mayerVietorisConnecting
  refine Function.Exact.sub_comp (fun z ↦ ?_) (exact_connectingUnion_mapOfSubset n hB hZ)
    (coverExcision_symm_comp_connectingInter_comp_pullback n hA hB h hZ)
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, EmbeddingLike.map_eq_zero_iff]
  exact exact_pullback_connectingInter n hA hB hZ z

/-- **Exactness of the Mayer–Vietoris sequence at `K⁻ⁿ(X, Z)`.** -/
theorem exact_mayerVietorisConnecting_prod (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    Function.Exact (mayerVietorisConnecting (𝕜 := 𝕜) n hA hB h hZ)
      ((pullback 𝕜 n (.subtypeVal A) (Set.mapsTo_preimage Subtype.val Z)).prod
        (pullback 𝕜 n (.subtypeVal B) (Set.mapsTo_preimage Subtype.val Z))) := by
  unfold mayerVietorisConnecting
  refine Function.Exact.addMonoidHom_comp_prod (fun z ↦ ?_)
    (exact_mapOfSubset_pullback_union n hB hZ) (pullback_comp_mapOfSubset_eq n hA hB h hZ)
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    exact_connectingInter_mapOfSubset n hA hB hZ]
  exact exists_congr fun y ↦ (coverExcision 𝕜 n hA hB h hZ).symm_apply_eq.symm

/-- Exactness at the product in degrees below zero. -/
private theorem exact_prod_mayerVietorisSub_succ (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    Function.Exact ((pullback 𝕜 (n + 1) (.subtypeVal A) (Set.mapsTo_preimage Subtype.val Z)).prod
        (pullback 𝕜 (n + 1) (.subtypeVal B) (Set.mapsTo_preimage Subtype.val Z)))
      (mayerVietorisSub 𝕜 A B Z (n + 1)) := by
  unfold mayerVietorisSub
  refine Function.Exact.prod_sub (exact_pullback_connectingUnion n hB hZ) (fun z ↦ ?_)
    (exact_mapOfSubset_pullback_union (n + 1) hB hZ).addMonoidHom_comp_eq_zero ?_
    (pullback_comp_mapOfSubset_eq (n + 1) hA hB h hZ) ?_
    (coverExcision_symm_comp_connectingInter_comp_pullback n hA hB h hZ)
  · rw [exact_mapOfSubset_pullback_inter (n + 1) hA hB hZ z]
    exact (coverExcision 𝕜 (n + 1) hA hB h hZ).surjective.exists
  · rw [AddMonoidHom.comp_assoc,
      (exact_pullback_connectingInter n hA hB hZ).addMonoidHom_comp_eq_zero, AddMonoidHom.comp_zero]
  · ext z
    exact pullback_pullback_congr 𝕜 (n + 1) _ _ _ _ (fun _ ↦ by rfl) z

/-- **Exactness of the Mayer–Vietoris sequence at `K⁻ⁿ(A, A ∩ Z) × K⁻ⁿ(B, B ∩ Z)`.** Classes on `A`
and `B` with equal restrictions to `A ∩ B` come from a class on `X`. -/
theorem exact_prod_mayerVietorisSub (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) :
    Function.Exact ((pullback 𝕜 n (.subtypeVal A) (Set.mapsTo_preimage Subtype.val Z)).prod
        (pullback 𝕜 n (.subtypeVal B) (Set.mapsTo_preimage Subtype.val Z)))
      (mayerVietorisSub 𝕜 A B Z n) := by
  cases n with
  | succ n => exact exact_prod_mayerVietorisSub_succ n hA hB h hZ
  | zero =>
    let e := zeroEquiv 𝕜 (X := ↥(A ∩ B)) (Subtype.val ⁻¹' Z)
    refine (Function.Exact.iff_of_ladder_addEquiv (zeroEquiv 𝕜 Z)
      ((zeroEquiv 𝕜 (X := A) (Subtype.val ⁻¹' Z)).prodCongr
        (zeroEquiv 𝕜 (X := B) (Subtype.val ⁻¹' Z))) e ?_ ?_).1
      (RelativeTopologicalKZero.exact_pullback_prod_pullback_sub hA hB h hZ)
    · exact AddMonoidHom.ext fun z ↦
        Prod.ext (zeroEquiv_pullback 𝕜 _ _ z).symm (zeroEquiv_pullback 𝕜 _ _ z).symm
    · refine AddMonoidHom.ext fun z ↦ Eq.symm ?_
      rw [AddMonoidHom.comp_apply, mayerVietorisSub_apply, map_sub]
      exact congrArg₂ _ (zeroEquiv_pullback 𝕜 _ _ z.1) (zeroEquiv_pullback 𝕜 _ _ z.2)

/-- On a class of `A ∩ B` that is restricted from `K⁻⁽ⁿ⁺¹⁾(A ∩ (B ∪ Z), A ∩ Z)`, the connecting map
of the Mayer–Vietoris sequence is computed by the connecting map of the triple
`(A, A ∩ (B ∪ Z), A ∩ Z)`, by extending its value from `(A, A ∩ (B ∪ Z))` to `(X, B ∪ Z)`. Every
class is so restricted, and every value so extended, by excision. -/
theorem mayerVietorisConnecting_pullback [CompactSpace A] (n : ℕ) (hA : IsClosed A)
    (hB : IsClosed B) (h : A ∪ B = Set.univ) (hZ : IsClosed Z)
    (z : RelativeTopologicalKNeg 𝕜 (n + 1) ↥(Subtype.val ⁻¹' (B ∪ Z) : Set A)
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Z))) (y : RelativeTopologicalKNeg 𝕜 n X (B ∪ Z))
    (hy : pullback 𝕜 n (.subtypeVal A) (Set.mapsTo_preimage Subtype.val (B ∪ Z)) y =
      connecting n ((hB.union hZ).preimage continuous_subtypeVal)
        (hZ.preimage continuous_subtypeVal) (Set.preimage_mono Set.subset_union_right) z) :
    mayerVietorisConnecting n hA hB h hZ
      (pullback 𝕜 (n + 1) (Y := Subtype.val ⁻¹' Z)
        (interInclusion A B Z) mapsTo_interInclusion z) =
      mapOfSubset 𝕜 (relativeCubeBoundary_mono Set.subset_union_right) y := by
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  have key : connectingInter n hA hB hZ (pullback 𝕜 (n + 1) (Y := Subtype.val ⁻¹' Z)
      (interInclusion A B Z) mapsTo_interInclusion z) = coverExcision 𝕜 n hA hB h hZ y := by
    rw [coverExcision_apply, hy]
    unfold connectingInter
    exact connectingOfBijOn_pullback ..
  rw [mayerVietorisConnecting_apply, key, AddEquiv.symm_apply_apply]

/-- **Naturality of the Mayer–Vietoris connecting map.** A map `f : X → X'` with `f(A) ⊆ A'`,
`f(B) ⊆ B'` and `f(Z) ⊆ Z'` carries the connecting map of `(X'; A', B'; Z')` to the one of
`(X; A, B; Z)`. -/
theorem mayerVietorisConnecting_naturality {X' : Type u'} [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] {A' B' Z' : Set X'} (n : ℕ) (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∪ B = Set.univ) (hZ : IsClosed Z) (hA' : IsClosed A') (hB' : IsClosed B')
    (h' : A' ∪ B' = Set.univ) (hZ' : IsClosed Z') (f : C(X, X')) (hfA : Set.MapsTo f A A')
    (hfB : Set.MapsTo f B B') (hfZ : Set.MapsTo f Z Z')
    (z : RelativeTopologicalKNeg 𝕜 (n + 1) ↥(A' ∩ B') (Subtype.val ⁻¹' Z')) :
    mayerVietorisConnecting n hA hB h hZ
      (pullback 𝕜 (n + 1) (Y := Subtype.val ⁻¹' Z)
        (⟨_, f.continuous.restrict (hfA.inter_inter hfB)⟩ : C(↥(A ∩ B), ↥(A' ∩ B')))
        (fun _ h ↦ hfZ h) z) =
      pullback 𝕜 n f hfZ (mayerVietorisConnecting n hA' hB' h' hZ' z) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace A' := isCompact_iff_compactSpace.1 hA'.isCompact
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  have : CompactSpace ↥(A' ∩ B') := isCompact_iff_compactSpace.1 (hA'.inter hB').isCompact
  have hfBZ : Set.MapsTo f (B ∪ Z) (B' ∪ Z') := hfB.union_union hfZ
  let fA : C(A, A') := ⟨_, f.continuous.restrict hfA⟩
  -- `y` is the class on `(X', B' ∪ Z')` from which the connecting map of `X'` is computed.
  let y := (coverExcision 𝕜 n hA' hB' h' hZ').symm (connectingInter n hA' hB' hZ' z)
  have hy : pullback 𝕜 n (.subtypeVal A') (Set.mapsTo_preimage Subtype.val (B' ∪ Z')) y =
      connectingInter n hA' hB' hZ' z :=
    (coverExcision_apply n hA' hB' h' hZ' y).symm.trans (AddEquiv.apply_symm_apply _ _)
  have key : connectingInter n hA hB hZ (pullback 𝕜 (n + 1) (Y := Subtype.val ⁻¹' Z)
        (⟨_, f.continuous.restrict (hfA.inter_inter hfB)⟩ : C(↥(A ∩ B), ↥(A' ∩ B')))
        (fun _ h ↦ hfZ h) z) =
      coverExcision 𝕜 n hA hB h hZ (pullback 𝕜 n f hfBZ y) := by
    rw [coverExcision_apply]
    have hnat : connectingInter n hA hB hZ (pullback 𝕜 (n + 1) (Y := Subtype.val ⁻¹' Z)
          (⟨_, f.continuous.restrict (hfA.inter_inter hfB)⟩ : C(↥(A ∩ B), ↥(A' ∩ B')))
          (fun _ h ↦ hfZ h) z) =
        pullback 𝕜 n fA (fun _ h ↦ hfBZ h) (connectingInter n hA' hB' hZ' z) := by
      unfold connectingInter
      exact connectingOfBijOn_naturality n _ _ _ _ _ _ _ _ _ _ fA _ (fun _ h ↦ hfZ h) _ _
        (fun _ ↦ rfl) z
    rw [hnat, ← hy]
    exact pullback_pullback_congr 𝕜 n _ _ _ _ (fun _ ↦ by rfl) y
  rw [mayerVietorisConnecting_apply, mayerVietorisConnecting_apply, key, AddEquiv.symm_apply_apply]
  exact (mapOfSubset_pullback 𝕜 n Set.subset_union_right f hfBZ y).trans
    (pullback_mapOfSubset 𝕜 n Set.subset_union_right f hfZ y).symm

end RelativeTopologicalKNeg

end TauCeti
