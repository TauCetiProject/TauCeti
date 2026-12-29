/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Topology.MetricSpace.Coarse.Embedding
public import TauCeti.Topology.MetricSpace.Coarse.LocallyFinite
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Coarse geometry of finite ℓᵖ products

The bounds from `Metric.IsUniformlyLocallyFinite.pi` transfer to finite ℓᵖ products
since the identity into the supremum metric is nonexpanding.
In particular this covers the integer lattice with its ℓ¹ metric.

In a finite power of a seminormed additive commutative group, each coordinate axis
embeds isometrically by `PiLp.edist_single_same`. If the norm is unbounded and there
are at least two coordinates, a second axis contains points arbitrarily far from the first.
-/

public section

namespace Metric

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Uniform local finiteness passes to finite ℓᵖ products for every exponent from one
through infinity. -/
theorem IsUniformlyLocallyFinite.piLp (p : ENNReal) [Fact (1 ≤ p)]
    (h : ∀ i, IsUniformlyLocallyFinite (X i)) : IsUniformlyLocallyFinite (PiLp p X) :=
  (IsUniformlyLocallyFinite.pi h).of_injective_lipschitzWith
    (WithLp.ofLp_injective p) (PiLp.lipschitzWith_ofLp p X)

/-- The integer lattice with the taxicab metric is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_piLp_one_int (ι : Type*) [Fintype ι] :
    IsUniformlyLocallyFinite (PiLp 1 fun _ : ι => ℤ) :=
  IsUniformlyLocallyFinite.piLp 1 fun _ => isUniformlyLocallyFinite_int

/-- In a finite power of an unbounded seminormed additive group, a coordinate inclusion
is a coarse equivalence exactly when the index type is a singleton. -/
@[simp]
theorem isCoarseEquivalence_piLp_single_iff [DecidableEq ι] {E : Type*}
    [SeminormedAddCommGroup E] (hu : ∀ D : ℝ, ∃ x : E, D < ‖x‖) (p : ENNReal)
    [Fact (1 ≤ p)] (i : ι) :
    IsCoarseEquivalence (PiLp.single (β := fun _ : ι => E) p i) ↔ Subsingleton ι := by
  constructor
  · intro h
    obtain ⟨D, hD⟩ := h.exists_dist_le
    have heq (j : ι) : j = i := by
      by_contra hji
      obtain ⟨n, hn⟩ := hu D
      obtain ⟨m, hm⟩ := hD (PiLp.single (β := fun _ : ι => E) p j n)
      have hle := (PiLp.dist_apply_le _ _ j).trans hm
      exact hn.not_ge (by simpa [hji, dist_eq_norm] using hle)
    exact subsingleton_of_forall_eq i heq
  · intro h
    have hi : Isometry (PiLp.single (β := fun _ : ι => E) p i) :=
      fun _ _ => PiLp.edist_single_same _ _ _ _ _
    refine isCoarseEquivalence_iff.mpr ⟨hi.isCoarseEmbedding, 0, fun y => ⟨y i, ?_⟩⟩
    let : Unique ι := uniqueOfSubsingleton i
    have hy : PiLp.single (β := fun _ : ι => E) p i (y i) = y := (PiLp.unique_single y).symm
    simp [hy]

/-- The inclusion of a coordinate axis in an integer lattice is a coarse equivalence
exactly when there is only one coordinate. -/
@[simp]
theorem isCoarseEquivalence_piLp_single_int_iff [DecidableEq ι] (p : ENNReal)
    [Fact (1 ≤ p)] (i : ι) :
    IsCoarseEquivalence (PiLp.single (β := fun _ : ι => ℤ) p i) ↔ Subsingleton ι := by
  refine isCoarseEquivalence_piLp_single_iff (E := ℤ) ?_ p i
  intro D
  obtain ⟨n, hn⟩ := exists_nat_gt D
  exact ⟨n, by simpa using hn⟩

end Metric
