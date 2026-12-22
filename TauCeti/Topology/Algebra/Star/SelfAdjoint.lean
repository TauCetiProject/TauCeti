/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.Star
public import TauCeti.Algebra.Star.SelfAdjoint.HermitianPart

/-!
# Topology of self-adjoint elements

The self-adjoint part of a star additive group inherits second countability from the ambient
space. With a continuous star on a Hausdorff locally compact space, it is also locally compact.
These instances allow Haar measure constructions on self-adjoint subgroups.

When star is continuous, taking adjoints along an eventually self-adjoint family `e` exchanges
the limits of `z * e i` and `e i * star z`: `TauCeti.tendsto_mul_star_iff_tendsto_mul`. For an
approximate unit this turns a right approximate unit for `z` into a left approximate unit for
`star z`, and conversely.

The hermitian part `x ↦ (x + star x) / 2` is continuous (`TauCeti.continuous_hermitianPart`).
It retracts the space onto its self-adjoint part, so with scalars containing `1 / 2` the
self-adjoint part of a locally compact space is locally compact without a separation hypothesis
(`TauCeti.locallyCompactSpace_selfAdjoint`).
-/

public section

open Filter Topology

namespace selfAdjoint

variable {A : Type*} [AddGroup A] [StarAddMonoid A] [TopologicalSpace A]

/-- The self-adjoint part of a Hausdorff locally compact space with continuous star is locally
compact. -/
instance instLocallyCompactSpace [T2Space A] [LocallyCompactSpace A] [ContinuousStar A] :
    LocallyCompactSpace (selfAdjoint A) :=
  (isClosed_eq continuous_star continuous_id : IsClosed {a : A | star a = a})
    |>.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The self-adjoint part of a second countable space is second countable. -/
instance instSecondCountableTopology [SecondCountableTopology A] :
    SecondCountableTopology (selfAdjoint A) :=
  TopologicalSpace.Subtype.secondCountableTopology _

end selfAdjoint

namespace TauCeti

/-- The hermitian part `(x + star x) / 2` depends continuously on `x`. -/
@[continuity, fun_prop]
theorem continuous_hermitianPart (R : Type*) {A : Type*} [Semiring R] [Invertible (2 : R)]
    [AddCommGroup A] [StarAddMonoid A] [Module R A] [TopologicalSpace A] [ContinuousAdd A]
    [ContinuousStar A] [ContinuousConstSMul R A] :
    Continuous (hermitianPart R : A → selfAdjoint A) :=
  continuous_induced_rng.2 <| by
    simp only [Function.comp_def, hermitianPart_apply_coe]
    fun_prop

/-- If the scalars contain `1 / 2`, the self-adjoint part of a locally compact module with
continuous star is locally compact. No separation hypothesis is needed. -/
theorem locallyCompactSpace_selfAdjoint (R : Type*) {A : Type*} [Semiring R] [Invertible (2 : R)]
    [AddCommGroup A] [StarAddMonoid A] [Module R A] [TopologicalSpace A] [ContinuousAdd A]
    [ContinuousStar A] [ContinuousConstSMul R A] [LocallyCompactSpace A] :
    LocallyCompactSpace (selfAdjoint A) := by
  -- The hermitian part is a continuous retraction: images of compact neighbourhoods are again
  -- compact neighbourhoods.
  have h_cont : Continuous (hermitianPart R : A → selfAdjoint A) := continuous_hermitianPart R
  refine ⟨fun x U hU ↦ ?_⟩
  obtain ⟨K, hK, hKU, hK_compact⟩ := local_compact_nhds (x := (x : A))
    (h_cont.continuousAt.preimage_mem_nhds (by rwa [hermitianPart_coe]))
  refine ⟨hermitianPart R '' K, ?_, Set.image_subset_iff.2 hKU, hK_compact.image h_cont⟩
  exact Filter.mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hK)
    fun y hy ↦ ⟨y, hy, hermitianPart_coe R y⟩

/-- For a family `e` that is eventually self-adjoint along a filter, in a space with continuous
star, `e i * star z` tends to `star w` if and only if `z * e i` tends to `w`. -/
theorem tendsto_mul_star_iff_tendsto_mul {ι R : Type*} [Mul R] [StarMul R] [TopologicalSpace R]
    [ContinuousStar R] {l : Filter ι} {e : ι → R} {z w : R}
    (he : ∀ᶠ i in l, IsSelfAdjoint (e i)) :
    Tendsto (fun i ↦ e i * star z) l (𝓝 (star w)) ↔ Tendsto (fun i ↦ z * e i) l (𝓝 w) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.star.congr' (he.mono fun _ he ↦ by rw [star_mul, he.star_eq])⟩
  simpa only [star_star] using
    h.star.congr' (he.mono fun _ he ↦ by rw [star_mul, star_star, he.star_eq])

end TauCeti
