/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.KTheory.Relative.Connecting

import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.KTheory.Relative.Excision

/-!
# The long exact sequence of a pair in topological `K`-theory, in nonpositive degrees

For a pair `(X, Y)` the group `K⁻ⁿ(X, Y)` is the relative group
`K(X × [0, 1]ⁿ, Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ)`. When `X` is compact Hausdorff and `Y` is closed, the
comparison `TauCeti.RelativeTopologicalKZero.addEquivReducedQuotient` identifies it with the reduced
group of the quotient of `X × [0, 1]ⁿ` by this subspace. The absolute group `K⁻ⁿ(X)` is the case
`Y = ∅`.

For closed subspaces `Z ⊆ Y` of a compact Hausdorff space `X`, this file constructs connecting maps
`δ : K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` for real and complex bundles, natural in `(X, Y, Z)`, and proves
that the sequence

```text
⋯ ──▶ K⁻⁽ⁿ⁺¹⁾(X, Z) ──▶ K⁻⁽ⁿ⁺¹⁾(Y, Z) ──δ──▶ K⁻ⁿ(X, Y) ──▶ K⁻ⁿ(X, Z) ──▶ K⁻ⁿ(Y, Z)
```

is exact at its three middle terms for every `n`. This is the long exact sequence of the triple
`(X, Y, Z)`; for `Z = ∅` it is the long exact sequence of the pair `(X, Y)`. In degree `0` the
groups are the relative groups `K(X, Y)`, by `TauCeti.RelativeTopologicalKNeg.zeroEquiv`.

The coordinate that `K⁻⁽ⁿ⁺¹⁾` adds to `K⁻ⁿ` is the last one. It is the cone parameter of `δ`, which
is `TauCeti.RelativeTopologicalKZero.connecting` for the subspaces `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` and
`Z × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` of `X × [0, 1]ⁿ`. So the end `1` of that coordinate contributes to `δ`
with sign `+` and the end `0` with sign `−`. The source of `δ` is identified with `K⁻⁽ⁿ⁺¹⁾(Y, Z)` by
excision.

## Main definitions

* `TauCeti.cubeBoundary`: the subspace `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` of `X × [0, 1]ⁿ`.
* `TauCeti.RelativeTopologicalKNeg`: the group `K⁻ⁿ(X, Y)`, with functoriality
  `TauCeti.RelativeTopologicalKNeg.pullback`.
* `TauCeti.RelativeTopologicalKNeg.connecting`: the connecting map.

## Main results

* `TauCeti.RelativeTopologicalKNeg.exact_mapOfSubset_pullback`,
  `TauCeti.RelativeTopologicalKNeg.exact_connecting_mapOfSubset`,
  `TauCeti.RelativeTopologicalKNeg.exact_pullback_connecting`: the long exact sequence.
* `TauCeti.RelativeTopologicalKNeg.connecting_naturality`: naturality of the connecting map.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9 and Lemma 2.10.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §4.
-/

public section

open CategoryTheory Topology

namespace TauCeti

universe u u' u'' v

/-- The subset `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` of `X × [0, 1]ⁿ`. -/
def cubeBoundary {X : Type u} (n : ℕ) (Y : Set X) : Set (X × (Fin n → unitInterval)) :=
  {p | p.1 ∈ Y ∨ p.2 ∈ Cube.boundary (Fin n)}

section Cube

variable {X : Type u} {n : ℕ} {Y Z : Set X}

@[simp]
theorem mem_cubeBoundary {p : X × (Fin n → unitInterval)} :
    p ∈ cubeBoundary n Y ↔ p.1 ∈ Y ∨ p.2 ∈ Cube.boundary (Fin n) := Iff.rfl

theorem cubeBoundary_mono (h : Z ⊆ Y) : cubeBoundary n Z ⊆ cubeBoundary n Y :=
  fun _ ↦ Or.imp_left fun hp ↦ h hp

/-- Splitting off the last coordinate of the cube: `Y × [0, 1]ⁿ⁺¹ ∪ X × ∂[0, 1]ⁿ⁺¹` is
`B × [0, 1] ∪ (X × [0, 1]ⁿ) × {0, 1}`, for `B = Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`. -/
theorem mem_cubeBoundary_succ {p : X × (Fin (n + 1) → unitInterval)} :
    p ∈ cubeBoundary (n + 1) Y ↔
      ((p.1, Fin.init p.2), p.2 (Fin.last n)) ∈
        relativeCylinderBoundary (cubeBoundary n Y) := by
  simp only [mem_cubeBoundary, mem_relativeCylinderBoundary, Cube.boundary,
    Set.mem_ofPred_eq, Fin.exists_fin_succ', Fin.init]
  rw [← or_assoc, or_comm, or_assoc]

theorem isClosed_cubeBoundary [TopologicalSpace X] (hY : IsClosed Y) :
    IsClosed (cubeBoundary n Y) :=
  (hY.preimage continuous_fst).union (Cube.isClosed_boundary.preimage continuous_snd)

theorem mapsTo_prodMap_cubeBoundary [TopologicalSpace X] {X' : Type u'} [TopologicalSpace X']
    {Y' : Set X'} {f : C(X, X')} (hf : Set.MapsTo f Y Y') :
    Set.MapsTo (f.prodMap (.id (Fin n → unitInterval))) (cubeBoundary n Y) (cubeBoundary n Y') :=
  fun _ ↦ Or.imp_left fun hp ↦ hf hp

/-- The homeomorphism `x ↦ (x, default)` of `X` with `X × [0, 1]⁰` is a map of pairs. -/
theorem mapsTo_prodUnique_symm_cubeBoundary [TopologicalSpace X] :
    Set.MapsTo (Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm.toContinuousMap Y
      (cubeBoundary 0 Y) :=
  fun _ h ↦ .inl h

end Cube

/-- The relative topological `K`-group `K⁻ⁿ(X, Y) = K(X × [0, 1]ⁿ, Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ)` in
the nonpositive degree `-n`. -/
abbrev RelativeTopologicalKNeg (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ) (X : Type u)
    [TopologicalSpace X] (Y : Set X) : Type (max u v) :=
  RelativeTopologicalKZero 𝕜 (X × (Fin n → unitInterval)) (cubeBoundary n Y)

namespace RelativeTopologicalKNeg

open RelativeTopologicalKZero

section Functoriality

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ) {X : Type u} [TopologicalSpace X]
  {X' : Type u'} [TopologicalSpace X'] {X'' : Type u''} [TopologicalSpace X'']
  {Y Z : Set X} {Y' : Set X'} {Y'' : Set X''}

/-- The homomorphism `K⁻ⁿ(X', Y') → K⁻ⁿ(X, Y)` induced by a map of pairs `(X, Y) → (X', Y')`:
pullback along its product with the identity of the cube. -/
noncomputable def pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y') :
    RelativeTopologicalKNeg 𝕜 n X' Y' →+ RelativeTopologicalKNeg 𝕜 n X Y :=
  RelativeTopologicalKZero.pullback 𝕜 (f.prodMap (.id _)) (mapsTo_prodMap_cubeBoundary hf)

/-- The defining formula of `TauCeti.RelativeTopologicalKNeg.pullback`. -/
theorem pullback_def (f : C(X, X')) (hf : Set.MapsTo f Y Y') :
    pullback 𝕜 n f hf =
      RelativeTopologicalKZero.pullback 𝕜 (f.prodMap (.id _)) (mapsTo_prodMap_cubeBoundary hf) :=
  (rfl)

@[simp]
theorem pullback_id : pullback 𝕜 n (.id X) (Set.mapsTo_id Y) = AddMonoidHom.id _ :=
  RelativeTopologicalKZero.pullback_id 𝕜 _ _

@[simp]
theorem pullback_pullback (g : C(X', X'')) (hg : Set.MapsTo g Y' Y'') (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') (z : RelativeTopologicalKNeg 𝕜 n X'' Y'') :
    pullback 𝕜 n f hf (pullback 𝕜 n g hg z) = pullback 𝕜 n (g.comp f) (hg.comp hf) z :=
  RelativeTopologicalKZero.pullback_pullback _ _ _ _ z

variable (Y) in
/-- In degree `0` the group `K⁻⁰(X, Y)` is `K(X, Y)`, by pullback along `x ↦ (x, default)`. -/
noncomputable def zeroEquiv :
    RelativeTopologicalKNeg 𝕜 0 X Y ≃+ RelativeTopologicalKZero 𝕜 X Y :=
  pullbackAddEquiv 𝕜 (Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm
    fun _ ↦ or_iff_left fun ⟨i, _⟩ ↦ i.elim0

/-- The identification `K⁻⁰(X, Y) ≃ K(X, Y)` is pullback along `x ↦ (x, default)`. -/
theorem zeroEquiv_apply (z : RelativeTopologicalKNeg 𝕜 0 X Y) :
    zeroEquiv 𝕜 Y z = RelativeTopologicalKZero.pullback 𝕜
      (Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm.toContinuousMap
      mapsTo_prodUnique_symm_cubeBoundary z :=
  pullbackAddEquiv_apply _ _ z

/-- The identification `K⁻⁰(X, Y) ≃ K(X, Y)` is natural for maps of pairs. -/
@[simp]
theorem zeroEquiv_pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (z : RelativeTopologicalKNeg 𝕜 0 X' Y') :
    zeroEquiv 𝕜 Y (pullback 𝕜 0 f hf z) =
      RelativeTopologicalKZero.pullback 𝕜 f hf (zeroEquiv 𝕜 Y' z) := by
  rw [zeroEquiv_apply, zeroEquiv_apply, pullback_def]
  -- Both composites `X → X' × [0, 1]⁰` are `x ↦ (f x, default)`.
  exact (RelativeTopologicalKZero.pullback_pullback _ _ _ _ z).trans
    (RelativeTopologicalKZero.pullback_pullback _ mapsTo_prodUnique_symm_cubeBoundary f hf z).symm

/-- The identification `K⁻⁰(X, Y) ≃ K(X, Y)` is compatible with passing to a smaller subset. -/
@[simp]
theorem zeroEquiv_mapOfSubset (h : Z ⊆ Y) (z : RelativeTopologicalKNeg 𝕜 0 X Y) :
    zeroEquiv 𝕜 Z (mapOfSubset 𝕜 (cubeBoundary_mono h) z) = mapOfSubset 𝕜 h (zeroEquiv 𝕜 Y z) := by
  rw [zeroEquiv_apply, zeroEquiv_apply, pullback_mapOfSubset, mapOfSubset_pullback]

end Functoriality

section Sets

variable (X : Type u) [TopologicalSpace X] (n : ℕ)

/-- The homeomorphism `X × [0, 1]ⁿ⁺¹ ≃ (X × [0, 1]ⁿ) × [0, 1]` that splits off the last coordinate
of the cube. -/
def cubeSplitLast :
    X × (Fin (n + 1) → unitInterval) ≃ₜ (X × (Fin n → unitInterval)) × unitInterval where
  toFun p := ((p.1, Fin.init p.2), p.2 (Fin.last n))
  invFun p := (p.1.1, Fin.snoc p.1.2 p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by unfold Fin.init; fun_prop
  continuous_invFun := by fun_prop

variable {X n}

@[simp]
theorem cubeSplitLast_apply (p : X × (Fin (n + 1) → unitInterval)) :
    cubeSplitLast X n p = ((p.1, Fin.init p.2), p.2 (Fin.last n)) := (rfl)

@[simp]
theorem cubeSplitLast_symm_apply (p : (X × (Fin n → unitInterval)) × unitInterval) :
    (cubeSplitLast X n).symm p = (p.1.1, Fin.snoc p.1.2 p.2) := (rfl)

theorem cubeSplitLast_mem_relativeCylinderBoundary_iff {Y : Set X}
    (p : X × (Fin (n + 1) → unitInterval)) :
    cubeSplitLast X n p ∈ relativeCylinderBoundary (cubeBoundary n Y) ↔
      p ∈ cubeBoundary (n + 1) Y :=
  mem_cubeBoundary_succ.symm

variable (Y : Set X) (n)

/-- For `B = Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`, the inclusion `Y × [0, 1]ⁿ⁺¹ → B × [0, 1]` that splits off
the last coordinate of the cube. -/
def cubeSplitLastSubset :
    C(Y × (Fin (n + 1) → unitInterval), cubeBoundary n Y × unitInterval) :=
  ⟨fun p ↦ (⟨(p.1.val, Fin.init p.2), .inl p.1.property⟩, p.2 (Fin.last n)),
    by unfold Fin.init; fun_prop⟩

@[simp]
theorem cubeSplitLastSubset_apply (p : Y × (Fin (n + 1) → unitInterval)) :
    cubeSplitLastSubset n Y p =
      (⟨(p.1.val, Fin.init p.2), mem_cubeBoundary.2 (.inl p.1.property)⟩, p.2 (Fin.last n)) := (rfl)

theorem cylinderInclusion_comp_cubeSplitLastSubset :
    (cylinderInclusion (cubeBoundary n Y)).comp (cubeSplitLastSubset n Y) =
      (cubeSplitLast X n).toContinuousMap.comp ((ContinuousMap.subtypeVal Y).prodMap (.id _)) :=
  ContinuousMap.ext fun p ↦ cylinderInclusion_apply (cubeSplitLastSubset n Y p)

variable {Y n}

theorem cubeSplitLastSubset_mem_relativeCylinderBoundary_iff {Z : Set X}
    {p : Y × (Fin (n + 1) → unitInterval)} :
    cubeSplitLastSubset n Y p ∈ relativeCylinderBoundary (Subtype.val ⁻¹' cubeBoundary n Z) ↔
      p ∈ cubeBoundary (n + 1) (Subtype.val ⁻¹' Z) := by
  have h := (mem_cubeBoundary_succ (p := p) (Y := Subtype.val ⁻¹' Z)).trans
    mem_relativeCylinderBoundary
  exact mem_relativeCylinderBoundary.trans h.symm

theorem mapsTo_cubeSplitLastSubset {Z : Set X} :
    Set.MapsTo (cubeSplitLastSubset n Y) (cubeBoundary (n + 1) (Subtype.val ⁻¹' Z))
      (relativeCylinderBoundary (Subtype.val ⁻¹' cubeBoundary n Z)) :=
  fun _ ↦ cubeSplitLastSubset_mem_relativeCylinderBoundary_iff.2

end Sets

section LongExact

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Y Z : Set X}

/-- Exactness of the long exact sequence at `K⁻ⁿ(X, Z)`: for closed `Z ⊆ Y`, the sequence
`K⁻ⁿ(X, Y) → K⁻ⁿ(X, Z) → K⁻ⁿ(Y, Z)` is exact. -/
theorem exact_mapOfSubset_pullback (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (mapOfSubset 𝕜 (cubeBoundary_mono hZY))
      (pullback 𝕜 n (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z)) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have : CompactSpace (cubeBoundary n Y) :=
    isCompact_iff_compactSpace.1 (isClosed_cubeBoundary hY).isCompact
  let j : C(Y × (Fin n → unitInterval), cubeBoundary n Y) :=
    ⟨fun p ↦ ⟨(p.1.val, p.2), .inl p.1.property⟩, by fun_prop⟩
  have hj : Set.MapsTo j (cubeBoundary n (Subtype.val ⁻¹' Z)) (Subtype.val ⁻¹' cubeBoundary n Z) :=
    fun _ h ↦ h
  have hj' : Function.Bijective (RelativeTopologicalKZero.pullback 𝕜 j hj) := by
    refine pullback_bijective_of_bijOn j hj
      ((isClosed_cubeBoundary hZ).preimage continuous_subtypeVal) ⟨fun _ h ↦ h, fun p _ q _ h ↦
        (Subtype.val_injective.prodMap Function.injective_id) (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, hp⟩ h
    exact ⟨(⟨p.1, hp.resolve_right fun h' ↦ h (.inr h')⟩, p.2), h, rfl⟩
  intro z
  rw [← exact_mapOfSubset_pullback_subtypeVal (isClosed_cubeBoundary hZ)
    (cubeBoundary_mono hZY) z, ← map_eq_zero_iff _ hj'.1]
  exact Iff.of_eq <| congrArg (· = 0) <|
    (RelativeTopologicalKZero.pullback_pullback (.subtypeVal _) (Set.mapsTo_preimage _ _)
      j hj z).symm

/-- Excision: for `B = Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`, pullback along `Y × [0, 1]ⁿ⁺¹ → B × [0, 1]`
identifies the source of the connecting map of `X × [0, 1]ⁿ` with `K⁻⁽ⁿ⁺¹⁾(Y, Z)`. -/
theorem pullback_cubeSplitLastSubset_bijective (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) :
    Function.Bijective (RelativeTopologicalKZero.pullback 𝕜 (cubeSplitLastSubset n Y)
      (mapsTo_cubeSplitLastSubset (Z := Z))) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have : CompactSpace (cubeBoundary n Y) :=
    isCompact_iff_compactSpace.1 (isClosed_cubeBoundary hY).isCompact
  refine pullback_bijective_of_bijOn _ _ (isClosed_relativeCylinderBoundary
    ((isClosed_cubeBoundary hZ).preimage continuous_subtypeVal))
      ⟨fun _ h h' ↦ h (cubeSplitLastSubset_mem_relativeCylinderBoundary_iff.1 h'),
        fun p _ q _ h ↦ ?_, ?_⟩
  · exact (Subtype.val_injective.prodMap Function.injective_id) <| (cubeSplitLast X n).injective <|
      congrArg (fun q ↦ (q.1.val, q.2)) h
  · rintro ⟨⟨⟨x, c⟩, hx⟩, t⟩ h
    have hxY : x ∈ Y := hx.resolve_right fun h' ↦
      h (mem_relativeCylinderBoundary.2 (.inr (.inr (.inr h'))))
    have hp : cubeSplitLastSubset n Y (⟨x, hxY⟩, Fin.snoc c t) = (⟨(x, c), hx⟩, t) :=
      Prod.ext (Subtype.ext (congrArg Prod.fst ((cubeSplitLast X n).apply_symm_apply ((x, c), t))))
        (Fin.snoc_last (α := fun _ ↦ unitInterval) _ _)
    exact ⟨_, fun h' ↦ h (hp ▸ mapsTo_cubeSplitLastSubset h'), hp⟩

/-- The connecting map `δ : K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` for closed subspaces `Z ⊆ Y` of a compact
Hausdorff space `X`. Its cone parameter is the last coordinate of the cube, and the ends `0` and `1`
of that coordinate contribute with signs `−` and `+`. It is characterized by
`TauCeti.RelativeTopologicalKNeg.connecting_pullback_cubeSplitLastSubset`. -/
noncomputable def connecting (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    RelativeTopologicalKNeg 𝕜 (n + 1) Y (Subtype.val ⁻¹' Z) →+ RelativeTopologicalKNeg 𝕜 n X Y :=
  (RelativeTopologicalKZero.connecting (isClosed_cubeBoundary hY) (isClosed_cubeBoundary hZ)
    (cubeBoundary_mono hZY)).comp (AddEquiv.ofBijective _
      (pullback_cubeSplitLastSubset_bijective n hY hZ)).symm.toAddMonoidHom

/-- Up to the excision isomorphism of
`TauCeti.RelativeTopologicalKNeg.pullback_cubeSplitLastSubset_bijective`, the connecting map in
degree `-n` is `TauCeti.RelativeTopologicalKZero.connecting` for the space `X × [0, 1]ⁿ`. -/
@[simp]
theorem connecting_pullback_cubeSplitLastSubset (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) (w : RelativeTopologicalKZero 𝕜 (cubeBoundary n Y × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' cubeBoundary n Z))) :
    connecting n hY hZ hZY (RelativeTopologicalKZero.pullback 𝕜 (cubeSplitLastSubset n Y)
      mapsTo_cubeSplitLastSubset w) =
      RelativeTopologicalKZero.connecting (isClosed_cubeBoundary hY) (isClosed_cubeBoundary hZ)
        (cubeBoundary_mono hZY) w :=
  congrArg (RelativeTopologicalKZero.connecting _ _ _) ((AddEquiv.ofBijective _
    (pullback_cubeSplitLastSubset_bijective n hY hZ)).symm_apply_apply w)

/-- Exactness of the long exact sequence at `K⁻ⁿ(X, Y)`: the sequence
`K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y) → K⁻ⁿ(X, Z)` is exact. -/
theorem exact_connecting_mapOfSubset (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (connecting (𝕜 := 𝕜) n hY hZ hZY)
      (mapOfSubset 𝕜 (cubeBoundary_mono hZY)) := by
  intro a
  rw [RelativeTopologicalKZero.exact_connecting_mapOfSubset
    (isClosed_cubeBoundary hY) (isClosed_cubeBoundary hZ) (cubeBoundary_mono hZY) a,
    ← (pullback_cubeSplitLastSubset_bijective n hY hZ).2.range_comp]
  simp only [Function.comp_def, connecting_pullback_cubeSplitLastSubset]

/-- Exactness of the long exact sequence at `K⁻⁽ⁿ⁺¹⁾(Y, Z)`: the sequence
`K⁻⁽ⁿ⁺¹⁾(X, Z) → K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` is exact. -/
theorem exact_pullback_connecting (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (pullback 𝕜 (n + 1) (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z))
      (connecting (𝕜 := 𝕜) n hY hZ hZY) := by
  let e₁ := pullbackAddEquiv 𝕜 (cubeSplitLast X n)
    (cubeSplitLast_mem_relativeCylinderBoundary_iff (Y := Z))
  let e₂ := AddEquiv.ofBijective _ (pullback_cubeSplitLastSubset_bijective (𝕜 := 𝕜) n hY hZ)
  refine (Function.Exact.iff_of_ladder_addEquiv e₁ e₂ (.refl _) ?_ ?_).2
    (exact_pullback_cylinderInclusion_connecting (isClosed_cubeBoundary hY)
      (isClosed_cubeBoundary hZ) (cubeBoundary_mono hZY))
  · refine AddMonoidHom.ext fun z ↦ (congrArg (pullback 𝕜 (n + 1) _ _)
      (pullbackAddEquiv_apply _ cubeSplitLast_mem_relativeCylinderBoundary_iff z)).trans ?_
    exact (RelativeTopologicalKZero.pullback_pullback _ _ _ _ z).trans <|
      (DFunLike.congr_fun
        (pullback_congr (cylinderInclusion_comp_cubeSplitLastSubset n Y).symm _ _) z).trans <|
          (RelativeTopologicalKZero.pullback_pullback (cylinderInclusion (cubeBoundary n Y))
            (mapsTo_cylinderInclusion.mono_right coneBoundary_subset_relativeCylinderBoundary) _
              mapsTo_cubeSplitLastSubset z).symm
  · exact AddMonoidHom.ext fun w ↦ connecting_pullback_cubeSplitLastSubset n hY hZ hZY w

/-- The connecting map is natural for maps of triples `(X, Y, Z) → (X', Y', Z')`. -/
theorem connecting_naturality (n : ℕ) {X' : Type u'} [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] {Y' Z' : Set X'} (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    (hY' : IsClosed Y') (hZ' : IsClosed Z') (hZY' : Z' ⊆ Y') (f : C(X, X'))
    (hfY : Set.MapsTo f Y Y') (hfZ : Set.MapsTo f Z Z')
    (w : RelativeTopologicalKNeg 𝕜 (n + 1) Y' (Subtype.val ⁻¹' Z')) :
    connecting n hY hZ hZY (pullback 𝕜 (n + 1)
        ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩ (fun _ h ↦ hfZ h) w) =
      pullback 𝕜 n f hfY (connecting n hY' hZ' hZY' w) := by
  obtain ⟨w, rfl⟩ := (pullback_cubeSplitLastSubset_bijective n hY' hZ').2 w
  rw [connecting_pullback_cubeSplitLastSubset]
  -- Both composites `Y × [0, 1]ⁿ⁺¹ → cubeBoundary n Y' × [0, 1]` are
  -- `(y, c) ↦ ((f y, Fin.init c), c (Fin.last n))`.
  have hf := mapsTo_prodMap_cubeBoundary (n := n) hfY
  let g : C(cubeBoundary n Y, cubeBoundary n Y') :=
    ⟨hf.restrict _ _ _, (ContinuousMap.continuous _).restrict hf⟩
  have hg : Set.MapsTo g (Subtype.val ⁻¹' cubeBoundary n Z) (Subtype.val ⁻¹' cubeBoundary n Z') :=
    fun _ h ↦ mapsTo_prodMap_cubeBoundary hfZ h
  refine (congrArg (connecting n hY hZ hZY) <|
    (RelativeTopologicalKZero.pullback_pullback (cubeSplitLastSubset n Y')
      mapsTo_cubeSplitLastSubset _ (mapsTo_prodMap_cubeBoundary
        (f := ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩) fun _ h ↦ hfZ h) w).trans
      (RelativeTopologicalKZero.pullback_pullback _ (mapsTo_prodMap_relativeCylinderBoundary hg)
        _ mapsTo_cubeSplitLastSubset w).symm).trans ?_
  rw [connecting_pullback_cubeSplitLastSubset]
  exact RelativeTopologicalKZero.connecting_naturality _ _ _ _ _ _ _ _
    (mapsTo_prodMap_cubeBoundary hfZ) w

end LongExact

end RelativeTopologicalKNeg

end TauCeti
