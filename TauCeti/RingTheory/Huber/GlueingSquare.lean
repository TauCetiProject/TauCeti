/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Maps.Strict.Basic
public import TauCeti.RingTheory.Patching.Ideals

/-!
# Glueing squares of rings with topologies

A *glueing square* is an exact square `R → R₁, R₂ → R₁₂` (`TauCeti.ExactSquare`) of commutative
rings equipped with topologies, with continuous maps, such that

* `R` carries the subspace topology of `R₁ × R₂`;
* the difference map `R₁ × R₂ → R₁₂` is open;
* `R₂ → R₁₂` has dense range;
* every maximal ideal of `R` is the contraction of a prime ideal of `R₁` or of `R₂`
  (`TauCeti.ExactSquare.CoversMaximal`).

These are the squares along which Kedlaya and Liu glue finite projective modules. The definition
is a condition on the four rings, their topologies and their algebra maps. The ring operations need
not be continuous, and the rings need not be complete, Hausdorff or Tate; theorems that need such
properties assume them.

Kedlaya–Liu, Definition 2.7.3 (c), asks for surjectivity of the map of Gelfand spectra
`M(R₁ ⊕ R₂) → M(R)`. The condition on maximal ideals used here is its algebraic consequence,
which is what their proof of Proposition 2.7.5 uses.

Glueing data on such a square are the objects of `TauCeti.PatchingData R R₁ R₂ R₁₂`, and the
underlying exact square gives access to their theory.

## Main definitions

* `TauCeti.Huber.GlueingSquare R R₁ R₂ R₁₂`: the square is a glueing square.

## Main results

* `TauCeti.Huber.GlueingSquare.isStrictMap_sub`: the difference map is strict when subtraction on
  `R₁₂` is continuous.
* `TauCeti.Huber.GlueingSquare.exists_prime_comap_eq`: every maximal ideal of `R` is the
  contraction of a prime ideal of `R₁ × R₂`.
* `TauCeti.Huber.glueingSquare_self`: the identity square of a commutative ring with a topology
  in which the translations are continuous is a glueing square.
* `TauCeti.Huber.GlueingSquare.symm`: the two sides can be exchanged when negation on `R₁₂` is
  continuous and `R₁ → R₁₂` also has dense range.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 2.7.3 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

open Topology

namespace TauCeti.Huber

variable (R R₁ R₂ R₁₂ : Type*) [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₁₂]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ R₁₂] [Algebra R₂ R₁₂]
  [TopologicalSpace R] [TopologicalSpace R₁] [TopologicalSpace R₂] [TopologicalSpace R₁₂]

/-- A *glueing square* of commutative rings equipped with topologies: an exact square
`R → R₁, R₂ → R₁₂` of continuous maps in which `R` carries the subspace topology of `R₁ × R₂`, the
difference map `R₁ × R₂ → R₁₂` is open, `R₂ → R₁₂` has dense range, and the spectra of `R₁` and
`R₂` cover the maximal ideals of `R` (Kedlaya–Liu, Definition 2.7.3). The ring operations need not
be continuous. -/
structure GlueingSquare : Prop extends ExactSquare R R₁ R₂ R₁₂ where
  /-- The map `R → R₁` is continuous. -/
  continuous_algebraMap_left : Continuous (algebraMap R R₁)
  /-- The map `R → R₂` is continuous. -/
  continuous_algebraMap_right : Continuous (algebraMap R R₂)
  /-- The map `R₁ → R₁₂` is continuous. -/
  continuous_algebraMap_left_overlap : Continuous (algebraMap R₁ R₁₂)
  /-- The map `R₂ → R₁₂` is continuous. -/
  continuous_algebraMap_right_overlap : Continuous (algebraMap R₂ R₁₂)
  /-- `R` carries the subspace topology of `R₁ × R₂`. -/
  isInducing : IsInducing fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r)
  /-- The difference map `R₁ × R₂ → R₁₂` is open. -/
  isOpenMap_sub : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ R₁₂ x.1 - algebraMap R₂ R₁₂ x.2
  /-- The map `R₂ → R₁₂` has dense range. -/
  denseRange : DenseRange (algebraMap R₂ R₁₂)
  /-- Every maximal ideal of `R` is the contraction of a prime ideal of `R₁` or of `R₂`. -/
  coversMaximal : ExactSquare.CoversMaximal R R₁ R₂

variable {R R₁ R₂ R₁₂}

/-- The diagonal map `R → R₁ × R₂` of a glueing square is a topological embedding. -/
theorem GlueingSquare.isEmbedding (h : GlueingSquare R R₁ R₂ R₁₂) :
    IsEmbedding fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r) :=
  ⟨h.isInducing, h.injective⟩

/-- The difference map `R₁ × R₂ → R₁₂` of a glueing square is strict when subtraction on `R₁₂` is
continuous. -/
theorem GlueingSquare.isStrictMap_sub [ContinuousSub R₁₂] (h : GlueingSquare R R₁ R₂ R₁₂) :
    IsStrictMap fun x : R₁ × R₂ ↦ algebraMap R₁ R₁₂ x.1 - algebraMap R₂ R₁₂ x.2 :=
  h.isOpenMap_sub.isStrictMap <|
    (h.continuous_algebraMap_left_overlap.comp continuous_fst).sub
      (h.continuous_algebraMap_right_overlap.comp continuous_snd)

/-- In a glueing square every maximal ideal of `R` is the contraction of a prime ideal of
`R₁ × R₂`. -/
theorem GlueingSquare.exists_prime_comap_eq (h : GlueingSquare R R₁ R₂ R₁₂) {m : Ideal R}
    (hm : m.IsMaximal) :
    ∃ p : Ideal (R₁ × R₂), p.IsPrime ∧
      p.comap ((algebraMap R R₁).prod (algebraMap R R₂)) = m :=
  ExactSquare.coversMaximal_iff_exists_prod.mp h.coversMaximal m hm

/-- In a glueing square in which negation on `R₁₂` is continuous and `R₁ → R₁₂` also has dense
range, the two sides can be exchanged. -/
theorem GlueingSquare.symm [ContinuousNeg R₁₂] (h : GlueingSquare R R₁ R₂ R₁₂)
    (hd : DenseRange (algebraMap R₁ R₁₂)) : GlueingSquare R R₂ R₁ R₁₂ where
  toExactSquare := h.toExactSquare.symm
  continuous_algebraMap_left := h.continuous_algebraMap_right
  continuous_algebraMap_right := h.continuous_algebraMap_left
  continuous_algebraMap_left_overlap := h.continuous_algebraMap_right_overlap
  continuous_algebraMap_right_overlap := h.continuous_algebraMap_left_overlap
  isInducing := (Homeomorph.prodComm R₁ R₂).isInducing.comp h.isInducing
  isOpenMap_sub := by
    have := (Homeomorph.neg R₁₂).isOpenMap.comp <|
      h.isOpenMap_sub.comp (Homeomorph.prodComm R₂ R₁).isOpenMap
    simpa [Function.comp_def] using this
  denseRange := hd
  coversMaximal := h.coversMaximal.symm

variable (R) in
/-- The identity square of a commutative ring with a topology is a glueing square when the
translations `x ↦ x + a` and `x ↦ a + x` are continuous, for example for a topological ring. -/
theorem glueingSquare_self [SeparatelyContinuousAdd R] : GlueingSquare R R R R where
  toExactSquare := exactSquare_self R
  continuous_algebraMap_left := continuous_id
  continuous_algebraMap_right := continuous_id
  continuous_algebraMap_left_overlap := continuous_id
  continuous_algebraMap_right_overlap := continuous_id
  isInducing := .of_comp (continuous_id.prodMk continuous_id) continuous_fst .id
  isOpenMap_sub := .of_sections fun x ↦
    ⟨fun y ↦ (y + x.2, x.2), by fun_prop, by simp, fun y ↦ by simp⟩
  denseRange := Function.Surjective.denseRange fun x ↦ ⟨x, rfl⟩
  coversMaximal := ExactSquare.coversMaximal_iff.mpr fun m hm ↦
    .inl ⟨m, hm.isPrime, Ideal.comap_id m⟩

end TauCeti.Huber

end
