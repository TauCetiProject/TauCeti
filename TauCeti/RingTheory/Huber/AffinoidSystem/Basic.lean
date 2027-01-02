/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.DirectedInverseSystem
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
* `AffinoidSystem.constant`: a complete Hausdorff Tate pair, with an open bounded subring and a
  pseudouniformizer in this subring, as a system over itself with one stage.
* `AffinoidSystem.closure_iUnion_image_ringOfDefinition`: `A₀` is the closure of the union of the
  images of the stage rings of definition.
* `AffinoidSystem.exists_eq_toBase_add_pow_mul`: every element of `A₀` is congruent modulo `ϖⁿ A₀`
  to the image of an element of a stage ring of definition.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.6, Definition 2.6.1 and Lemma 2.6.2.
-/

public section

open scoped Pointwise Topology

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

/-- The stages with their transitions form a directed system. -/
instance : DirectedSystem 𝒜.Stage (fun _ _ h ↦ ⇑(𝒜.map h).toRingHom) where
  map_self i x := by rw [𝒜.map_refl, Pair.Hom.toRingHom_id, RingHom.id_apply]
  map_map _ _ _ h h' x := by rw [← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, 𝒜.map_comp_map]

/-- Two successive transitions of an element give the transition for the composite. -/
@[simp]
theorem map_comp_map_apply {i j k : 𝒜.Index} (h : i ≤ j) (h' : j ≤ k) (x : 𝒜.Stage i) :
    (𝒜.map h').toRingHom ((𝒜.map h).toRingHom x) = (𝒜.map (h.trans h')).toRingHom x :=
  DirectedSystem.map_map (f := fun _ _ h ↦ ⇑(𝒜.map h).toRingHom) h h' x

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
  · refine (𝒜.dense_iUnion_range.open_subset_closure_inter 𝒜.isOpen_baseRingOfDefinition).trans
      (closure_mono ?_)
    rintro _ ⟨hy, hyV⟩
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hyV
    obtain ⟨j, h, hj⟩ := 𝒜.exists_map_mem_ringOfDefinition hy
    exact Set.mem_iUnion.mpr ⟨j, _, hj, 𝒜.toBase_comp_map_apply h x⟩

/-- Every element of the ring of definition of the base is congruent modulo `ϖⁿ A₀` to the image
of an element of a stage ring of definition. -/
theorem exists_eq_toBase_add_pow_mul {a : C} (ha : a ∈ 𝒜.baseRingOfDefinition) (n : ℕ) :
    ∃ i, ∃ x ∈ 𝒜.ringOfDefinition i, ∃ b ∈ 𝒜.baseRingOfDefinition,
      a = (𝒜.toBase i).toRingHom x + 𝒜.basePseudoUniformizer ^ n * b := by
  have hV : 𝒜.basePseudoUniformizer ^ n • (𝒜.baseRingOfDefinition : Set C) ∈ 𝓝 0 := by
    rw [← smul_zero (𝒜.basePseudoUniformizer ^ n),
      (𝒜.isPseudoUniformizer_basePseudoUniformizer.isUnit.pow n).smul_mem_nhds_smul_iff]
    exact 𝒜.isOpen_baseRingOfDefinition.mem_nhds (zero_mem _)
  rw [← SetLike.mem_coe, ← closure_iUnion_image_ringOfDefinition] at ha
  obtain ⟨_, hy, _, ⟨b, hb, rfl⟩, rfl⟩ := closure_subset_add_right_of_mem_nhds_zero _ hV ha
  obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
  exact ⟨i, x, hx, b, hb, by simp only [Pair.Hom.coe_toRingHom, smul_eq_mul]⟩

section Constant

variable {C : Type v} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] (U : Pair C) {A₀ : Subring C}
  (ho : IsOpen (A₀ : Set C)) (hb : IsBounded (A₀ : Set C)) {ϖ : C} (hϖ : IsPseudoUniformizer ϖ)
  (hm : ϖ ∈ A₀)

/-- A complete Hausdorff Tate pair `U`, with an open bounded subring `A₀` and a pseudouniformizer
`ϖ ∈ A₀`, is an affinoid system over itself with one stage and identity maps. -/
-- The body is exposed because the types of the field lemmas need the values of `Index` and `Stage`.
@[expose]
def constant : AffinoidSystem.{v, w} U where
  Index := PUnit.{w + 1}
  Stage _ := C
  pair _ := U
  map _ := .id U
  map_refl _ := rfl
  map_comp_map _ _ := Pair.Hom.comp_id _
  toBase _ := .id U
  toBase_comp_map _ := Pair.Hom.comp_id _
  dense_iUnion_range := dense_univ.mono fun x _ ↦ Set.mem_iUnion.mpr ⟨⟨⟩, x, by simp⟩
  closure_iUnion_image_plus := by
    have h : (⋃ _ : PUnit.{w + 1}, Pair.Hom.id U '' (U.plus : Set C)) = U.plus := by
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

/-- The only stage ring of the constant system is the base ring. -/
-- Not `@[simp]`: rewriting this type would take terms out of reach of the lemmas on the fields.
theorem stage_constant (i : (constant U ho hb hϖ hm).Index) :
    (constant U ho hb hϖ hm).Stage i = C := rfl

/-- The only stage pair of the constant system is the base pair. -/
@[simp]
theorem pair_constant (i : (constant U ho hb hϖ hm).Index) :
    (constant U ho hb hϖ hm).pair i = U := rfl

/-- The transitions of the constant system are the identity. -/
@[simp]
theorem map_constant {i j : (constant U ho hb hϖ hm).Index} (h : i ≤ j) :
    (constant U ho hb hϖ hm).map h = Pair.Hom.id U := rfl

/-- The map of the constant system to the base is the identity. -/
@[simp]
theorem toBase_constant (i : (constant U ho hb hϖ hm).Index) :
    (constant U ho hb hϖ hm).toBase i = Pair.Hom.id U := rfl

/-- The stage ring of definition of the constant system is the given subring. -/
@[simp]
theorem ringOfDefinition_constant (i : (constant U ho hb hϖ hm).Index) :
    (constant U ho hb hϖ hm).ringOfDefinition i = A₀ := rfl

/-- The ring of definition of the base in the constant system is the given subring. -/
@[simp]
theorem baseRingOfDefinition_constant :
    (constant U ho hb hϖ hm).baseRingOfDefinition = A₀ := rfl

/-- The stage pseudouniformizer of the constant system is the given one. -/
@[simp]
theorem pseudoUniformizer_constant (i : (constant U ho hb hϖ hm).Index) :
    (constant U ho hb hϖ hm).pseudoUniformizer i = ϖ := rfl

/-- The pseudouniformizer of the base in the constant system is the given one. -/
@[simp]
theorem basePseudoUniformizer_constant :
    (constant U ho hb hϖ hm).basePseudoUniformizer = ϖ := rfl

end Constant

end AffinoidSystem

end TauCeti.Huber
