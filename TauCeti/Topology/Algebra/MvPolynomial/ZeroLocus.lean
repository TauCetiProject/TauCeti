/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.ZeroLocus
public import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# Zero loci of polynomials are closed

The level-set zero locus `TauCeti.affineZeroLocus p` of a family of polynomials
`p : ι → R[X_σ]`, defined in `TauCeti.RingTheory.MvPolynomial.ZeroLocus`, is closed in the
product space `σ → R` whenever `R` is a commutative topological semiring in which `{0}` is closed,
since evaluating a polynomial is continuous.

Let `K` be a field with a topology in which the ring operations are continuous and points are
closed, such as `ℝ`, `ℂ` or a `p`-adic field, and let `k` be a field with `K` a `k`-algebra. The
common zeros in `K^σ` of an ideal of `k[X_σ]` are a level-set zero locus
(`TauCeti.affineZeroLocus_map_eq_zeroLocus`), so they form a closed set. Consequently the
topological closure of a set of points lies in its Zariski closure, the zero locus of its
vanishing ideal: a polynomial identity holding on a set also holds on its closure.

The projective zero locus `TauCeti.projectiveZeroLocus I` of an ideal of `K[X_σ]` is closed in the
quotient topology of projective space, because a line belongs to it exactly when all multiples of a
spanning vector belong to the closed set of common zeros of `I` in `K^σ`.

## Main results

* `TauCeti.isClosed_affineZeroLocus`: the level-set zero locus is closed in `σ → R` when `{0}` is
  closed in `R`.
* `MvPolynomial.isClosed_zeroLocus`: zero loci are closed.
* `MvPolynomial.closure_subset_zeroLocus_vanishingIdeal`: the closure of a set lies in the zero
  locus of its vanishing ideal.
* `TauCeti.isClosed_projectiveZeroLocus`: projective zero loci are closed.
-/

public section

open MvPolynomial

namespace TauCeti

/-- Over a commutative topological semiring `R` in which `{0}` is closed, the common zero set of
a family of polynomials is closed in the product space `σ → R`. -/
theorem isClosed_affineZeroLocus {R σ ι : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (p : ι → MvPolynomial σ R) (h0 : IsClosed ({0} : Set R)) :
    IsClosed (affineZeroLocus p) := by
  rw [affineZeroLocus_def, ← Set.univ_pi_singleton]
  exact (isClosed_set_pi fun _ _ ↦ h0).preimage (continuous_pi fun i ↦ continuous_eval (p i))

end TauCeti

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [TopologicalSpace K]
  [IsTopologicalSemiring K] [T1Space K]

/-- In a field with continuous ring operations and closed points, the common zero locus of an
ideal of polynomials is closed. -/
theorem isClosed_zeroLocus (I : Ideal (MvPolynomial σ k)) : IsClosed (zeroLocus K I) := by
  have hI : zeroLocus K I = TauCeti.affineZeroLocus fun p : I ↦ map (algebraMap k K) p := by
    rw [TauCeti.affineZeroLocus_map_eq_zeroLocus, Subtype.range_coe, Ideal.span_eq]
  exact hI ▸ TauCeti.isClosed_affineZeroLocus _ isClosed_singleton

/-- In a field with continuous ring operations and closed points, the closure of a set of points
lies in its Zariski closure, the zero locus of its vanishing ideal. -/
theorem closure_subset_zeroLocus_vanishingIdeal (V : Set (σ → K)) :
    closure V ⊆ zeroLocus K (vanishingIdeal k V) :=
  closure_minimal (zeroLocus_vanishingIdeal_le V) (isClosed_zeroLocus _)

end MvPolynomial

namespace TauCeti

/-- In a field with continuous ring operations and closed points, the projective zero locus of an
ideal of polynomials is closed in projective space. The ideal need not be homogeneous. -/
theorem isClosed_projectiveZeroLocus {K σ : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalSemiring K] [T1Space K] (I : Ideal (MvPolynomial σ K)) :
    IsClosed (projectiveZeroLocus I) := by
  have h : Projectivization.mk' K ⁻¹' projectiveZeroLocus I =
      ⋂ a : K, {v : {v : σ → K // v ≠ 0} | a • v.val ∈ zeroLocus K I} := by
    ext v
    simp only [Set.mem_preimage, mem_projectiveZeroLocus_iff, Projectivization.mk'_eq_mk,
      Projectivization.submodule_mk, Submodule.mem_span_singleton, forall_exists_index,
      forall_apply_eq_imp_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_zeroLocus_iff,
      aeval_eq_eval]
    exact ⟨fun h a f hf ↦ h f hf a, fun h f hf a ↦ h a f hf⟩
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage, h]
  exact isClosed_iInter fun a ↦ (isClosed_zeroLocus I).preimage (continuous_subtypeVal.const_smul a)

end TauCeti
