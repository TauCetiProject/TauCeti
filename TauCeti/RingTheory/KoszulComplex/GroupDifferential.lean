/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.GroupEvaluation
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Group differentials and Koszul evaluation

Evaluate inhomogeneous cochains on commuting elements. In degree two,
alternating the six terms of the next group differential cancels all
products of adjacent elements. This gives the Koszul differential of the
antisymmetrized two-cochain and in particular preserves cocycles.
-/

public section

noncomputable section

open Function groupCohomology

universe u

namespace TauCeti

variable {R G : Type u} [CommRing R] [Group G] {ι : Type*}
  (V : Rep R G) (g : ι → G) (hg : Pairwise (Commute on g))

/-- Differences of the group action along the chosen directions. -/
def koszulGroupDifference (i : ι) : Module.End R V := V.ρ (g i) - LinearMap.id

lemma koszulGroupDifference_apply (i : ι) (a : V) :
    koszulGroupDifference V g i a = V.ρ (g i) a - a :=
  (rfl)

include hg in
lemma koszulGroupDifference_commute : Pairwise (Commute on koszulGroupDifference V g) := by
  intro i j hij
  exact ((Commute.map (hg hij) V.ρ).sub_right (Commute.one_right _)).sub_left
    (Commute.one_left _)

variable [LinearOrder ι]

local notation "D" => koszulGroupDifference V g

lemma koszulEvalOne_d₀₁ (a : V) :
    koszulEvalOne R g ((d₀₁ V).hom a) =
      koszulCochainDifferential D (Pi.single ∅ a) := by
  have ha : Pi.single (∅ : Finset ι) a ∈ koszulCochains R ι V 0 := by
    rw [mem_koszulCochains]
    intro J hJ
    exact Pi.single_eq_of_ne (fun h ↦ hJ (by rw [h, Finset.card_empty])) _
  refine koszulCochains_ext_one (koszulEvalOne_mem _ _ _)
    (koszulCochainDifferential_mem_koszulCochains D ha) fun i ↦ ?_
  rw [koszulEvalOne_singleton, koszulCochainDifferential_singleton, Pi.single_eq_same]
  rfl

include hg in
lemma koszulEvalTwo_d₁₂ (a : G → V) :
    koszulEvalTwo R g ((d₁₂ V).hom a) =
      koszulCochainDifferential D (koszulEvalOne R g a) := by
  refine koszulCochains_ext_two (koszulEvalTwo_mem _ _ _)
    (koszulCochainDifferential_mem_koszulCochains D (koszulEvalOne_mem R g a)) fun i j hij ↦ ?_
  rw [koszulEvalTwo_pair R g _ hij, koszulCochainDifferential_pair _ _ hij,
    koszulEvalOne_singleton, koszulEvalOne_singleton, d₁₂_hom_apply, d₁₂_hom_apply,
    koszulGroupDifference_apply, koszulGroupDifference_apply]
  dsimp only
  rw [(hg hij.ne).eq]
  abel

include hg in
theorem koszulEvalTwo_differential_triple (a : G × G → V) {i j k : ι}
    (h : i < j) (l : j < k) :
    koszulCochainDifferential D (koszulEvalTwo R g a) {i, j, k} =
      (d₂₃ V).hom a (g i, g j, g k) - (d₂₃ V).hom a (g i, g k, g j) -
      (d₂₃ V).hom a (g j, g i, g k) + (d₂₃ V).hom a (g j, g k, g i) +
      (d₂₃ V).hom a (g k, g i, g j) - (d₂₃ V).hom a (g k, g j, g i) := by
  rw [koszulCochainDifferential_triple _ _ h l, koszulEvalTwo_pair R g _ h,
    koszulEvalTwo_pair R g _ l, koszulEvalTwo_pair R g _ (h.trans l)]
  simp only [koszulGroupDifference_apply, map_sub, d₂₃_hom_apply,
    (hg h.ne).eq, (hg l.ne).eq, (hg (h.trans l).ne).eq]
  abel

include hg in
lemma koszulEvalOne_cocycle (a : cocycles₁ V) :
    koszulEvalOne R g a.val ∈ koszulCocycles D 1 := by
  rw [mem_koszulCocycles, ← koszulEvalTwo_d₁₂ V g hg]
  exact ⟨koszulEvalOne_mem _ _ _, by rw [show (d₁₂ V).hom a.val = 0 from a.property, map_zero]⟩

include hg in
lemma koszulEvalTwo_cocycle (a : cocycles₂ V) :
    koszulEvalTwo R g a.val ∈ koszulCocycles D 2 := by
  refine (mem_koszulCocycles _).mpr ⟨koszulEvalTwo_mem _ _ _, ?_⟩
  refine koszulCochains_ext_three (koszulCochainDifferential_mem_koszulCochains D
    (koszulEvalTwo_mem _ _ _)) (Submodule.zero_mem _) fun i j k h l ↦ ?_
  rw [koszulEvalTwo_differential_triple V g hg _ h l,
    show (d₂₃ V).hom a.val = (0 : G × G × G → V) from a.property]
  simp

lemma koszulEvalOne_boundary {a : G → V} (ha : a ∈ coboundaries₁ V) :
    koszulEvalOne R g a ∈ koszulCoboundaries D 1 := by
  obtain ⟨b, rfl⟩ := ha
  rw [koszulEvalOne_d₀₁]
  refine (mem_koszulCoboundaries_succ D).mpr ⟨_, ?_, rfl⟩
  rw [mem_koszulCochains]
  intro J hJ
  exact Pi.single_eq_of_ne (fun h ↦ hJ (by rw [h, Finset.card_empty])) _

include hg in
lemma koszulEvalTwo_boundary {a : G × G → V} (ha : a ∈ coboundaries₂ V) :
    koszulEvalTwo R g a ∈ koszulCoboundaries D 2 := by
  obtain ⟨b, rfl⟩ := ha
  rw [koszulEvalTwo_d₁₂ V g hg]
  exact (mem_koszulCoboundaries_succ D).mpr ⟨_, koszulEvalOne_mem _ _ _, rfl⟩

end TauCeti
