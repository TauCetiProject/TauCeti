/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair

/-!
# Affinoid systems of Tate pairs

An `AffinoidSystem` over a Huber pair `U` is a nonempty directed system of complete Hausdorff
Tate pairs `(Aᵢ, Aᵢ⁺)` with compatible morphisms to `U`. It records compatible rings of definition
`Aᵢ,₀` and pseudouniformizers `ϖᵢ`, the density of the union of the images, the closure of the
union of the images of the plus rings, and the detection of congruences: if a stage element maps
into `ϖⁿ A₀`, its image at some later stage lies in `ϖⱼⁿ Aⱼ,₀`. The fields are the data of a
completed direct limit in the sense of Kedlaya and Liu; `U` itself is not assumed to be complete.
No field asks for injective transitions or injective maps to `U`.

## Main results

* `AffinoidSystem`: the structure of a system over `U`.
* `AffinoidSystem.closure_iUnion_image_ringOfDefinition`: `A₀` is the closure of the union of the
  images of the stage rings of definition.
* `AffinoidSystem.exists_eq_toBase_add_pow_mul`: every element of `A₀` is congruent modulo `ϖⁿ A₀`
  to the image of an element of a stage ring of definition.

The last example of the file is the system with one stage given by a complete Hausdorff Tate pair.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.6, Definition 2.6.1 and Lemma 2.6.2.
-/

public section

namespace TauCeti.Huber

universe v w

/-- A nonempty directed system of complete Hausdorff Tate pairs over the Huber pair `U`, with
compatible rings of definition and pseudouniformizers, dense image and detection of congruences.
The pair `U` itself is not assumed to be complete. -/
structure AffinoidSystem {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
    [IsHuberRing C] (U : Pair C) where
  /-- The index type. -/
  Index : Type w
  /-- The preorder of the index type. -/
  [preorder : Preorder Index]
  /-- The index type is directed. -/
  [isDirectedOrder : IsDirectedOrder Index]
  /-- The index type is nonempty. -/
  [nonempty : Nonempty Index]
  /-- The stage rings `Aᵢ`. -/
  Stage : Index → Type v
  /-- The stages are commutative rings. -/
  [commRing : ∀ i, CommRing (Stage i)]
  /-- The stages are uniform spaces. -/
  [uniformSpace : ∀ i, UniformSpace (Stage i)]
  /-- The uniformity of a stage is the one of its additive group. -/
  [isUniformAddGroup : ∀ i, IsUniformAddGroup (Stage i)]
  /-- The stages are topological rings. -/
  [isTopologicalRing : ∀ i, IsTopologicalRing (Stage i)]
  /-- The stages are Tate rings. -/
  [isTateRing : ∀ i, IsTateRing (Stage i)]
  /-- The stages are complete. -/
  [completeSpace : ∀ i, CompleteSpace (Stage i)]
  /-- The stages are Hausdorff. -/
  [t2Space : ∀ i, T2Space (Stage i)]
  /-- The stage pairs `(Aᵢ, Aᵢ⁺)`. -/
  pair : ∀ i, Pair (Stage i)
  /-- The transition morphisms. -/
  map : ∀ {i j}, i ≤ j → Pair.Hom (pair i) (pair j)
  /-- The transition for `i ≤ i` is the identity. -/
  map_refl : ∀ i, map (le_refl i) = Pair.Hom.id (pair i)
  /-- The transitions compose. -/
  map_comp_map : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k), (map h').comp (map h) = map (h.trans h')
  /-- The morphisms to the base pair. -/
  toBase : ∀ i, Pair.Hom (pair i) U
  /-- The morphisms to the base are compatible with the transitions. -/
  toBase_comp_map : ∀ {i j} (h : i ≤ j), (toBase j).comp (map h) = toBase i
  /-- The union of the images of the stages is dense. -/
  dense_iUnion_range : Dense (⋃ i, Set.range (toBase i))
  /-- The plus ring of the base is the closure of the union of the images of the plus rings. -/
  closure_iUnion_image_plus : closure (⋃ i, toBase i '' (pair i).plus) = U.plus
  /-- The stage rings of definition `Aᵢ,₀`. -/
  ringOfDefinition : ∀ i, Subring (Stage i)
  /-- The stage rings of definition are open. -/
  isOpen_ringOfDefinition : ∀ i, IsOpen (ringOfDefinition i : Set (Stage i))
  /-- The stage rings of definition are bounded. -/
  isBounded_ringOfDefinition : ∀ i, IsBounded (ringOfDefinition i : Set (Stage i))
  /-- The transitions preserve the rings of definition. -/
  map_mem_ringOfDefinition : ∀ {i j} (h : i ≤ j), ∀ x ∈ ringOfDefinition i,
    (map h).toRingHom x ∈ ringOfDefinition j
  /-- The ring of definition `A₀` of the base. -/
  baseRingOfDefinition : Subring C
  /-- The ring of definition of the base is open. -/
  isOpen_baseRingOfDefinition : IsOpen (baseRingOfDefinition : Set C)
  /-- The ring of definition of the base is bounded. -/
  isBounded_baseRingOfDefinition : IsBounded (baseRingOfDefinition : Set C)
  /-- The morphisms to the base preserve the rings of definition. -/
  toBase_mem_baseRingOfDefinition : ∀ i, ∀ x ∈ ringOfDefinition i,
    (toBase i).toRingHom x ∈ baseRingOfDefinition
  /-- The pseudouniformizers `ϖᵢ` of the stages. -/
  pseudoUniformizer : ∀ i, Stage i
  /-- The element `ϖᵢ` is a pseudouniformizer. -/
  isPseudoUniformizer : ∀ i, IsPseudoUniformizer (pseudoUniformizer i)
  /-- The pseudouniformizers lie in the rings of definition. -/
  pseudoUniformizer_mem : ∀ i, pseudoUniformizer i ∈ ringOfDefinition i
  /-- The transitions preserve the pseudouniformizers. -/
  map_pseudoUniformizer : ∀ {i j} (h : i ≤ j),
    (map h).toRingHom (pseudoUniformizer i) = pseudoUniformizer j
  /-- The pseudouniformizer `ϖ` of the base. -/
  basePseudoUniformizer : C
  /-- The morphisms to the base preserve the pseudouniformizers. -/
  toBase_pseudoUniformizer : ∀ i, (toBase i).toRingHom (pseudoUniformizer i) = basePseudoUniformizer
  /-- A stage element that maps into `ϖⁿ A₀` lies in `ϖⱼⁿ Aⱼ,₀` at some later stage. -/
  detect_small : ∀ (i) (x : Stage i) (n : ℕ),
    (∃ b ∈ baseRingOfDefinition, (toBase i).toRingHom x = basePseudoUniformizer ^ n * b) →
      ∃ j, ∃ h : i ≤ j, ∃ y ∈ ringOfDefinition j,
        (map h).toRingHom x = pseudoUniformizer j ^ n * y

namespace AffinoidSystem

attribute [instance] preorder isDirectedOrder nonempty commRing uniformSpace isUniformAddGroup
  isTopologicalRing isTateRing completeSpace t2Space

attribute [simp] map_refl map_comp_map toBase_comp_map closure_iUnion_image_plus
  map_pseudoUniformizer toBase_pseudoUniformizer

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {U : Pair C} (𝒜 : AffinoidSystem.{v, w} U)

/-- The transition for `i ≤ i` fixes each element. -/
-- Not `@[simp]`: `simp` proves it from `map_refl`.
theorem map_refl_apply {i : 𝒜.Index} (h : i ≤ i) (x : 𝒜.Stage i) :
    (𝒜.map h).toRingHom x = x := by
  rw [𝒜.map_refl, Pair.Hom.toRingHom_id, RingHom.id_apply]

/-- Two successive transitions of an element give the transition for the composite. -/
@[simp]
theorem map_comp_map_apply {i j k : 𝒜.Index} (h : i ≤ j) (h' : j ≤ k) (x : 𝒜.Stage i) :
    (𝒜.map h').toRingHom ((𝒜.map h).toRingHom x) = (𝒜.map (h.trans h')).toRingHom x := by
  rw [← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, 𝒜.map_comp_map]

/-- The maps to the base agree on a stage element and on its transition. -/
@[simp]
theorem toBase_comp_map_apply {i j : 𝒜.Index} (h : i ≤ j) (x : 𝒜.Stage i) :
    (𝒜.toBase j).toRingHom ((𝒜.map h).toRingHom x) = (𝒜.toBase i).toRingHom x := by
  rw [← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, 𝒜.toBase_comp_map]

/-- The common image of the stage pseudouniformizers is a pseudouniformizer of the base. -/
theorem isPseudoUniformizer_basePseudoUniformizer :
    IsPseudoUniformizer 𝒜.basePseudoUniformizer := by
  obtain ⟨i⟩ := 𝒜.nonempty
  exact 𝒜.toBase_pseudoUniformizer i ▸
    (𝒜.isPseudoUniformizer i).map (𝒜.toBase i).continuous_toRingHom

/-- The pseudouniformizer of the base lies in its ring of definition. -/
theorem basePseudoUniformizer_mem : 𝒜.basePseudoUniformizer ∈ 𝒜.baseRingOfDefinition := by
  obtain ⟨i⟩ := 𝒜.nonempty
  exact 𝒜.toBase_pseudoUniformizer i ▸
    𝒜.toBase_mem_baseRingOfDefinition i _ (𝒜.pseudoUniformizer_mem i)

/-- A stage element that maps into the ring of definition of the base lies in the ring of
definition of a later stage. -/
theorem exists_map_mem_ringOfDefinition {i : 𝒜.Index} {x : 𝒜.Stage i}
    (hx : (𝒜.toBase i).toRingHom x ∈ 𝒜.baseRingOfDefinition) :
    ∃ j, ∃ h : i ≤ j, (𝒜.map h).toRingHom x ∈ 𝒜.ringOfDefinition j := by
  obtain ⟨j, h, y, hy, hxy⟩ := 𝒜.detect_small i x 0 ⟨_, hx, by rw [pow_zero, one_mul]⟩
  exact ⟨j, h, by rwa [hxy, pow_zero, one_mul]⟩

/-- The ring of definition of the base is the closure of the union of the images of the stage
rings of definition. -/
@[simp]
theorem closure_iUnion_image_ringOfDefinition :
    closure (⋃ i, 𝒜.toBase i '' (𝒜.ringOfDefinition i : Set (𝒜.Stage i))) =
      𝒜.baseRingOfDefinition := by
  refine Set.Subset.antisymm (closure_minimal (Set.iUnion_subset fun i ↦ ?_)
    (𝒜.baseRingOfDefinition.toAddSubgroup.isClosed_of_isOpen 𝒜.isOpen_baseRingOfDefinition)) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact 𝒜.toBase_mem_baseRingOfDefinition i x hx
  · intro a ha
    refine mem_closure_iff.mpr fun V hV haV ↦ ?_
    obtain ⟨y, hy, hyV⟩ := 𝒜.dense_iUnion_range.inter_open_nonempty
      (V ∩ 𝒜.baseRingOfDefinition) (hV.inter 𝒜.isOpen_baseRingOfDefinition) ⟨a, haV, ha⟩
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hyV
    obtain ⟨j, h, hj⟩ := 𝒜.exists_map_mem_ringOfDefinition hy.2
    exact ⟨_, hy.1, Set.mem_iUnion.mpr ⟨j, _, hj, 𝒜.toBase_comp_map_apply h x⟩⟩

/-- Every element of the ring of definition of the base is congruent modulo `ϖⁿ A₀` to the image
of an element of a stage ring of definition. -/
theorem exists_eq_toBase_add_pow_mul {a : C} (ha : a ∈ 𝒜.baseRingOfDefinition) (n : ℕ) :
    ∃ i, ∃ x ∈ 𝒜.ringOfDefinition i, ∃ b ∈ 𝒜.baseRingOfDefinition,
      a = (𝒜.toBase i).toRingHom x + 𝒜.basePseudoUniformizer ^ n * b := by
  obtain ⟨u, hu⟩ := 𝒜.isPseudoUniformizer_basePseudoUniformizer.isUnit
  have hV : IsOpen ((fun y ↦ (((u ^ n)⁻¹ : Cˣ) : C) * (a - y)) ⁻¹'
      (𝒜.baseRingOfDefinition : Set C)) := 𝒜.isOpen_baseRingOfDefinition.preimage (by fun_prop)
  rw [← SetLike.mem_coe, ← closure_iUnion_image_ringOfDefinition] at ha
  obtain ⟨_, hyV, hy⟩ := mem_closure_iff.mp ha _ hV (by simp)
  obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
  refine ⟨i, x, hx, _, hyV, ?_⟩
  rw [← hu, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left, Pair.Hom.coe_toRingHom,
    add_sub_cancel]

/-- A complete Hausdorff Tate pair is an affinoid system over itself with one stage. -/
example {C : Type v} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C] [T2Space C] (U : Pair C) (A₀ : Subring C)
    (ho : IsOpen (A₀ : Set C)) (hb : IsBounded (A₀ : Set C)) (ϖ : C) (hϖ : IsPseudoUniformizer ϖ)
    (hm : ϖ ∈ A₀) : AffinoidSystem.{v, 0} U where
  Index := Unit
  Stage _ := C
  pair _ := U
  map _ := .id U
  map_refl _ := rfl
  map_comp_map _ _ := Pair.Hom.comp_id _
  toBase _ := .id U
  toBase_comp_map _ := Pair.Hom.comp_id _
  dense_iUnion_range := dense_univ.mono fun x _ ↦ Set.mem_iUnion.mpr ⟨(), x, by simp⟩
  closure_iUnion_image_plus := by
    have h : (⋃ _ : Unit, Pair.Hom.id U '' (U.plus : Set C)) = U.plus := by
      rw [Set.iUnion_const, Pair.Hom.coe_id, Set.image_id]
    exact (congrArg closure h).trans
      (U.plus.toAddSubgroup.isClosed_of_isOpen U.isRingOfIntegralElements.isOpen).closure_eq
  ringOfDefinition _ := A₀
  isOpen_ringOfDefinition _ := ho
  isBounded_ringOfDefinition _ := hb
  map_mem_ringOfDefinition _ _ h := by simpa using h
  baseRingOfDefinition := A₀
  isOpen_baseRingOfDefinition := ho
  isBounded_baseRingOfDefinition := hb
  toBase_mem_baseRingOfDefinition _ _ h := by simpa using h
  pseudoUniformizer _ := ϖ
  isPseudoUniformizer _ := hϖ
  pseudoUniformizer_mem _ := hm
  map_pseudoUniformizer _ := by simp
  basePseudoUniformizer := ϖ
  toBase_pseudoUniformizer _ := by simp
  detect_small i _ _ := fun ⟨b, hb, h⟩ ↦ ⟨i, le_rfl, b, hb, h⟩

end AffinoidSystem

end TauCeti.Huber
