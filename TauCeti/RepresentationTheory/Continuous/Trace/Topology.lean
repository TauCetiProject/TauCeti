/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.LinearAlgebra.Finsupp.Span
import TauCeti.Topology.Algebra.Module.OpenIdeal

/-!
# Open-ideal membership from trace bounds on finite group-ring quotients

Let `O` be a commutative ring with a compact topology and continuous subtraction, `G` a monoid,
`K` a normed commutative `O`-algebra with continuous `O`-action, and `R : G →* Matrix m m K` a
matrix representation whose trace form is non-degenerate. For any finite quotient
`q : MonoidAlgebra O G →ₐ[O] T` factoring `R` through an injective `O`-algebra homomorphism
`u : T →ₐ[O] Matrix m m K` (equivalently, `q` and `MonoidAlgebra.lift O (Matrix m m K) G R` have
the same kernel), applying `LinearMap.exists_pos_mem_smul_top_of_forall_norm_le` to
`t ↦ (g ↦ (u t * R g).trace)` shows that uniformly small traces force `t ∈ I • ⊤` for every open
ideal `I` of `O` (and `∃ s : T, a • s = t` for every open principal ideal `Ideal.span {a}`).

## Main results

* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le`: uniform trace
  bound forcing `t ∈ I • ⊤` for faithful finite quotients of `MonoidAlgebra O G` (trace
  non-degeneracy on `Submodule.span O (Set.range R)`).
* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span`: the same
  with trace non-degeneracy assumed on `Submodule.span K (Set.range R)`.
* `TauCeti.RepresentationTheory.exists_pos_exists_smul_eq_of_forall_norm_trace_le`: principal-ideal
  specialization giving `∃ s : T, a • s = t` whenever `Ideal.span {a}` is open in `O`.

## Attribution

Adapted and generalized from `New.Period.exists_pos_mem_pow_of_norm_trace_le` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean> at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.RepresentationTheory

section Trace

variable {O G K m T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
  [Monoid G]
  [NormedCommRing K] [Algebra O K] [ContinuousSMul O K]
  [Fintype m] [DecidableEq m]
  [Ring T] [Algebra O T] [Module.Finite O T]
  {R : G →* Matrix m m K} {q : MonoidAlgebra O G →ₐ[O] T} {u : T →ₐ[O] Matrix m m K}

/-- For a finite quotient `q : MonoidAlgebra O G →ₐ[O] T` and a matrix representation
`R : G →* Matrix m m K` whose trace form is non-degenerate on `Submodule.span O (Set.range R)`,
assuming `q` factors `MonoidAlgebra.lift O (Matrix m m K) G R` through an injective `u` (i.e., `q`
and the lifted representation have the same kernel), every open ideal `I : Ideal O` admits `ε > 0`
such that `‖(u t * R g).trace‖ ≤ ε` for all `g : G` implies `t ∈ I • ⊤`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hq : Function.Surjective q)
    (hu : ∀ y : MonoidAlgebra O G, u (q y) = MonoidAlgebra.lift O (Matrix m m K) G R y)
    (hq_ker : ∀ y : MonoidAlgebra O G, MonoidAlgebra.lift O (Matrix m m K) G R y = 0 → q y = 0)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) := by
  let Φ : T →ₗ[O] G → K :=
    { toFun := fun t g ↦ (u t * R g).trace
      map_add' := fun t₁ t₂ ↦ by ext g; simp [add_mul]
      map_smul' := fun r t ↦ by ext g; simp }
  have hker : ∀ t : T, (∀ g : G, Φ t g = 0) → t = 0 := fun t ht ↦ by
    obtain ⟨y, rfl⟩ := hq t
    refine hq_ker y (hR_nondeg _ ?_ fun g ↦ by simpa [Φ, hu] using ht g)
    rw [MonoidAlgebra.lift_apply]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  exact Φ.exists_pos_mem_smul_top_of_forall_norm_le hker hI

/-- Variant of `exists_pos_mem_smul_top_of_forall_norm_trace_le` with trace non-degeneracy assumed
on `Submodule.span K (Set.range R)`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span
    (hR_nondeg : ∀ x ∈ Submodule.span K (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hq : Function.Surjective q)
    (hu : ∀ y : MonoidAlgebra O G, u (q y) = MonoidAlgebra.lift O (Matrix m m K) G R y)
    (hq_ker : ∀ y : MonoidAlgebra O G, MonoidAlgebra.lift O (Matrix m m K) G R y = 0 → q y = 0)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  exists_pos_mem_smul_top_of_forall_norm_trace_le
    (fun x hx ↦ hR_nondeg x (Submodule.span_subset_span O K _ hx)) hq hu hq_ker hI

/-- Principal-ideal specialization of `exists_pos_mem_smul_top_of_forall_norm_trace_le`: under the
same faithful quotient setup (`q` surjective, factoring `MonoidAlgebra.lift O (Matrix m m K) G R`
through an injective `u` with equal kernels), when `Ideal.span {a}` is open in `O`, uniformly small
traces force divisibility by `a` in `T`. -/
theorem exists_pos_exists_smul_eq_of_forall_norm_trace_le
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hq : Function.Surjective q)
    (hu : ∀ y : MonoidAlgebra O G, u (q y) = MonoidAlgebra.lift O (Matrix m m K) G R y)
    (hq_ker : ∀ y : MonoidAlgebra O G, MonoidAlgebra.lift O (Matrix m m K) G R y = 0 → q y = 0)
    {a : O} (ha : IsOpen (Ideal.span {a} : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) → ∃ s : T, a • s = t := by
  obtain ⟨ε, hε, hmem⟩ :=
    exists_pos_mem_smul_top_of_forall_norm_trace_le hR_nondeg hq hu hq_ker ha
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have h := hmem t ht
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨s, -, hs⟩ := h
  exact ⟨s, hs⟩

end Trace

end TauCeti.RepresentationTheory
