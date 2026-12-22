/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.Topology.MetricSpace.Coarse.Close

/-!
# Bornologous maps and coarse equivalences

A map is bornologous if it sends uniformly bounded distances to uniformly bounded distances.
A coarse embedding also reflects uniform boundedness of distances. A coarse equivalence is
a bornologous map admitting a bornologous inverse up to coarse closeness.

A coarse embedding with coarsely dense image admits such an inverse, obtained by choosing
uniformly close preimages.

## References

* J. Spakula and R. Willett, *On rigidity of Roe algebras*, Definition 1.1.
* A. Leitner and F. Vigolo, *An invitation to coarse groups* (2023), Lemma 2.4.9.
-/

public section

namespace Metric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map sends pairs at uniformly bounded distance to pairs at uniformly bounded distance. -/
def Bornologous (f : X → Y) : Prop :=
  ∀ R : ℝ, ∃ S : ℝ, ∀ x x', dist x x' ≤ R → dist (f x) (f x') ≤ S

/-- A coarse embedding preserves and reflects uniform bounds on distances. -/
structure IsCoarseEmbedding (f : X → Y) : Prop where
  /-- The map preserves uniform distance bounds. -/
  bornologous : Bornologous f
  /-- The map reflects uniform distance bounds. -/
  exists_dist_le (S : ℝ) : ∃ R : ℝ, ∀ x x', dist (f x) (f x') ≤ S → dist x x' ≤ R

/-- A coarse equivalence has a bornologous inverse up to closeness in both directions. -/
def IsCoarseEquivalence (f : X → Y) : Prop :=
  Bornologous f ∧ ∃ g : Y → X, Bornologous g ∧
    CoarselyClose (g ∘ f) id ∧ CoarselyClose (f ∘ g) id

/-- A characterization of bornologous maps in terms of distance bounds. -/
@[grind =]
theorem bornologous_iff {f : X → Y} :
    Bornologous f ↔
      ∀ R : ℝ, ∃ S : ℝ, ∀ x x', dist x x' ≤ R → dist (f x) (f x') ≤ S := Iff.rfl

/-- The two distance-bound conditions defining a coarse embedding. -/
@[grind =]
theorem isCoarseEmbedding_iff {f : X → Y} :
    IsCoarseEmbedding f ↔ Bornologous f ∧
      ∀ S : ℝ, ∃ R : ℝ, ∀ x x', dist (f x) (f x') ≤ S → dist x x' ≤ R :=
  ⟨fun h ↦ ⟨h.bornologous, h.exists_dist_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An isometry preserves all distance bounds and hence is a coarse embedding. -/
theorem _root_.Isometry.isCoarseEmbedding {f : X → Y} (hf : Isometry f) :
    IsCoarseEmbedding f where
  bornologous R := ⟨R, fun x x' hx ↦ by rwa [hf.dist_eq]⟩
  exists_dist_le S := ⟨S, fun x x' hx ↦ by rwa [hf.dist_eq] at hx⟩

/-- A characterization of coarse equivalences in terms of inverses up to closeness. -/
@[grind =]
theorem isCoarseEquivalence_def {f : X → Y} :
    IsCoarseEquivalence f ↔ Bornologous f ∧ ∃ g : Y → X, Bornologous g ∧
      CoarselyClose (g ∘ f) id ∧ CoarselyClose (f ∘ g) id := Iff.rfl

/-- The identity map is a coarse embedding. -/
@[simp]
theorem isCoarseEmbedding_id : IsCoarseEmbedding (id : X → X) :=
  isometry_id.isCoarseEmbedding

/-- The identity map is bornologous. -/
@[simp]
theorem bornologous_id : Bornologous (id : X → X) :=
  isCoarseEmbedding_id.bornologous

/-- The identity map is a coarse equivalence, with itself as coarse inverse. -/
@[simp]
theorem isCoarseEquivalence_id : IsCoarseEquivalence (id : X → X) := by
  have hclose : CoarselyClose (id : X → X) id := coarselyClose_iff.mpr ⟨0, CloseWith.refl id⟩
  exact isCoarseEquivalence_def.mpr ⟨bornologous_id, id, bornologous_id, hclose, hclose⟩

/-- Composing bornologous maps preserves uniform distance bounds. -/
theorem Bornologous.comp {f : X → Y} {g : Y → Z} (hg : Bornologous g)
    (hf : Bornologous f) : Bornologous (g ∘ f) := by
  intro R
  obtain ⟨S, hS⟩ := hf R
  obtain ⟨T, hT⟩ := hg S
  exact ⟨T, fun x x' hx ↦ hT _ _ (hS _ _ hx)⟩

/-- Composing coarse embeddings gives a coarse embedding. -/
theorem IsCoarseEmbedding.comp {f : X → Y} {g : Y → Z} (hg : IsCoarseEmbedding g)
    (hf : IsCoarseEmbedding f) : IsCoarseEmbedding (g ∘ f) where
  bornologous := hg.bornologous.comp hf.bornologous
  exists_dist_le S := by
    obtain ⟨T, hT⟩ := hg.exists_dist_le S
    obtain ⟨R, hR⟩ := hf.exists_dist_le T
    exact ⟨R, fun x x' hx ↦ hR _ _ (hT _ _ hx)⟩

/-- A bornologous map preserves closeness under postcomposition. -/
theorem CoarselyClose.comp_left {T : Type*} {f g : T → X} {h : X → Y}
    (hfg : CoarselyClose f g) (hh : Bornologous h) : CoarselyClose (h ∘ f) (h ∘ g) := by
  obtain ⟨C, hC⟩ := coarselyClose_iff.mp hfg
  obtain ⟨S, hS⟩ := hh C
  exact coarselyClose_iff.mpr ⟨S, closeWith_iff.mpr fun x ↦ hS _ _ (closeWith_iff.mp hC x)⟩

/-- A coarse equivalence is a coarse embedding with coarsely dense image, and conversely. -/
theorem isCoarseEquivalence_iff {f : X → Y} :
    IsCoarseEquivalence f ↔ IsCoarseEmbedding f ∧ ∃ D : ℝ, ∀ y, ∃ x, dist (f x) y ≤ D := by
  constructor
  · rintro ⟨hf, g, hg, hgf, hfg⟩
    obtain ⟨C, hC⟩ := coarselyClose_iff.mp hgf
    obtain ⟨D, hD⟩ := coarselyClose_iff.mp hfg
    have hC' := closeWith_iff.mp hC
    refine ⟨⟨hf, fun S ↦ ?_⟩, D, fun y ↦ ⟨g y, closeWith_iff.mp hD y⟩⟩
    obtain ⟨R, hR⟩ := hg S
    refine ⟨C + R + C, fun x x' hx ↦ ?_⟩
    calc
      dist x x' ≤ dist x (g (f x)) + dist (g (f x)) (g (f x')) +
          dist (g (f x')) x' := dist_triangle4 _ _ _ _
      _ ≤ C + R + C :=
        add_le_add (add_le_add (by rw [dist_comm]; exact hC' x) (hR _ _ hx)) (hC' x')
  · rintro ⟨hf, D, hD⟩
    choose g hg using hD
    refine ⟨hf.bornologous, g, ?_, ?_, coarselyClose_iff.mpr ⟨D, closeWith_iff.mpr hg⟩⟩
    · intro S
      obtain ⟨R, hR⟩ := hf.exists_dist_le (D + S + D)
      refine ⟨R, fun y y' hy ↦ hR _ _ ?_⟩
      calc
        dist (f (g y)) (f (g y')) ≤ dist (f (g y)) y + dist y y' +
            dist y' (f (g y')) := dist_triangle4 _ _ _ _
        _ ≤ D + S + D := add_le_add (add_le_add (hg y) hy) (by rw [dist_comm]; exact hg y')
    · obtain ⟨R, hR⟩ := hf.exists_dist_le D
      exact coarselyClose_iff.mpr ⟨R, closeWith_iff.mpr fun x ↦ hR _ _ (hg (f x))⟩

/-- Every coarse equivalence is a coarse embedding. -/
theorem IsCoarseEquivalence.isCoarseEmbedding {f : X → Y} (hf : IsCoarseEquivalence f) :
    IsCoarseEmbedding f := (isCoarseEquivalence_iff.mp hf).1

/-- Every coarse equivalence is bornologous. -/
theorem IsCoarseEquivalence.bornologous {f : X → Y} (hf : IsCoarseEquivalence f) :
    Bornologous f := hf.isCoarseEmbedding.bornologous

/-- A coarse equivalence has coarsely dense image. -/
theorem IsCoarseEquivalence.exists_dist_le {f : X → Y} (hf : IsCoarseEquivalence f) :
    ∃ D : ℝ, ∀ y, ∃ x, dist (f x) y ≤ D := (isCoarseEquivalence_iff.mp hf).2

/-- Composing coarse equivalences gives a coarse equivalence. -/
theorem IsCoarseEquivalence.comp {f : X → Y} {g : Y → Z} (hg : IsCoarseEquivalence g)
    (hf : IsCoarseEquivalence f) : IsCoarseEquivalence (g ∘ f) := by
  obtain ⟨D, hD⟩ := hf.exists_dist_le
  obtain ⟨E, hE⟩ := hg.exists_dist_le
  obtain ⟨S, hS⟩ := hg.bornologous D
  refine isCoarseEquivalence_iff.mpr ⟨hg.isCoarseEmbedding.comp hf.isCoarseEmbedding,
    S + E, fun z ↦ ?_⟩
  obtain ⟨y, hy⟩ := hE z
  obtain ⟨x, hx⟩ := hD y
  exact ⟨x, (dist_triangle (g (f x)) (g y) z).trans (add_le_add (hS _ _ hx) hy)⟩

end Metric
