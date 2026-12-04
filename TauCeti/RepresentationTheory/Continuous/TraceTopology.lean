/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Trace-defined topologies on finite free quotients of group rings

Let `O` be a compact commutative topological ring, `T` a finite free `O`-module, and `G` a compact
topological space. Any `O`-linear map `Φ : T →ₗ[O] (G → E)` into continuous functions valued in a
normed additive group `E` (with continuous `O`-action) whose zero fiber is trivial controls every
open ideal `I : Ideal O`: there exists `ε > 0` such that `∀ g, ‖Φ t g‖ ≤ ε` forces `t ∈ I • ⊤`.

Applying this to `t ↦ (g ↦ (u t * R g).trace)` for a continuous matrix representation
`R : G →* Matrix m m K` with non-degenerate trace form and a finite free quotient
`q : MonoidAlgebra O G →ₐ[O] T` shows that traces define the ideal-adic topology on `T`.

## Main results

* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_le`: uniform norm bound
  forcing elements of a finite free `O`-module into `I • ⊤` for any open ideal `I`.
* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le`: trace-topology
  theorem for finite free quotients of `MonoidAlgebra O G` (trace non-degeneracy on the `O`-span).
* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span`: the same
  with trace non-degeneracy on `Submodule.span K (Set.range R)`.
* `TauCeti.RepresentationTheory.exists_pos_exists_pow_smul_eq_of_forall_norm_trace_le`: principal
  ideal power specialization giving `∃ s : T, ϖ ^ k • s = t`.

## Attribution

Adapted and generalized from `New.Period.exists_pos_mem_pow_of_norm_trace_le` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean> at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.RepresentationTheory

open scoped Topology

/-- For a finite free module `T` over a compact commutative ring `O`, a compact space `G`, a normed
additive group `E` with continuous `O`-action, and an `O`-linear map `Φ : T →ₗ[O] (G → E)` whose
values are continuous with trivial kernel, every open ideal `I : Ideal O` admits `ε > 0` such that
`∀ g, ‖Φ t g‖ ≤ ε` forces `t ∈ I • ⊤`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_le
    {O G E T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O]
    [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup E] [Module O E] [ContinuousSMul O E]
    [AddCommGroup T] [Module O T] [Module.Free O T] [Module.Finite O T]
    (Φ : T →ₗ[O] G → E) (hcont : ∀ t : T, Continuous (Φ t))
    (hker : ∀ t : T, (∀ g : G, Φ t g = 0) → t = 0)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖Φ t g‖ ≤ ε) → t ∈ I • (⊤ : Submodule O T) := by
  let b := Module.Free.chooseBasis O T
  let : Fintype (Module.Free.ChooseBasisIndex O T) := Fintype.ofFinite _
  let F := b.equivFun
  have h_joint : Continuous fun p : (Module.Free.ChooseBasisIndex O T → O) × G ↦
      Φ (F.symm p.fst) p.snd := by
    have h_eq : (fun p : (Module.Free.ChooseBasisIndex O T → O) × G ↦ Φ (F.symm p.fst) p.snd) =
        fun p ↦ ∑ i, p.fst i • Φ (b i) p.snd := by
      ext ⟨x, g⟩
      simp [F, Module.Basis.equivFun_symm_apply, map_sum, map_smul]
    rw [h_eq]
    fun_prop
  let Ψ : C(Module.Free.ChooseBasisIndex O T → O, C(G, E)) :=
    ContinuousMap.curry ⟨_, h_joint⟩
  have hΨ (t : T) (g : G) : Ψ (F t) g = Φ t g :=
    congrArg (fun s ↦ Φ s g) (F.symm_apply_apply t)
  have hfibre (x : Module.Free.ChooseBasisIndex O T → O) (hx : Ψ x = 0) : x = 0 := by
    have h0 : F.symm x = 0 := hker (F.symm x) fun g ↦ by
      have hg := congrArg (fun f : C(G, E) ↦ f g) hx
      simpa [Ψ] using hg
    exact F.symm.injective (h0.trans (map_zero F.symm).symm)
  have hnear : ∀ᶠ φ : C(G, E) in 𝓝 0,
      ∀ x ∈ Ψ ⁻¹' {φ}, ∀ i ∈ Set.univ, x i ∈ (I : Set O) := by
    refine Ψ.continuous.isClosedMap.eventually_nhds_fiber 0 fun x hx ↦ ?_
    refine (isOpen_set_pi Set.finite_univ fun _ _ ↦ hI).mem_nhds ?_
    simp [hfibre x hx, I.zero_mem]
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hmem : Ψ (F t) ∈ Metric.closedBall (0 : C(G, E)) ε := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_le _ hε.le).mpr fun g ↦ by simpa [hΨ] using ht g
  have hcoord : ∀ i, F t i ∈ I := fun i ↦ hball hmem (F t) rfl i (Set.mem_univ i)
  rw [← b.sum_equivFun t]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hcoord i) Submodule.mem_top

section Trace

variable {O G K m T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O]
  [Monoid G] [TopologicalSpace G] [CompactSpace G]
  [NormedCommRing K] [Algebra O K] [ContinuousSMul O K]
  [Fintype m] [DecidableEq m]
  [Ring T] [Algebra O T] [Module.Free O T] [Module.Finite O T]
  {R : G →* Matrix m m K} {q : MonoidAlgebra O G →ₐ[O] T} {u : T →ₐ[O] Matrix m m K}

/-- Traces define the ideal-adic topology on a finite free quotient `q : MonoidAlgebra O G →ₐ[O] T`
for a continuous matrix representation `R : G →* Matrix m m K` whose trace form is non-degenerate
on `Submodule.span O (Set.range R)`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le
    (hR : Continuous R)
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
  have hcont : ∀ t : T, Continuous (Φ t) := fun t ↦ by
    have h_eq : Φ t = fun g ↦ ∑ i, ∑ j, u t i j * R g j i := by
      ext g
      simp [Φ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [h_eq]
    fun_prop
  have hker : ∀ t : T, (∀ g : G, Φ t g = 0) → t = 0 := fun t ht ↦ by
    obtain ⟨y, rfl⟩ := hq t
    refine hq_ker y (hR_nondeg _ ?_ fun g ↦ by simpa [Φ, hu] using ht g)
    rw [MonoidAlgebra.lift_apply]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  exact exists_pos_mem_smul_top_of_forall_norm_le Φ hcont hker hI

/-- Variant of `exists_pos_mem_smul_top_of_forall_norm_trace_le` with trace non-degeneracy assumed
on `Submodule.span K (Set.range R)`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span
    (hR : Continuous R)
    (hR_nondeg : ∀ x ∈ Submodule.span K (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hq : Function.Surjective q)
    (hu : ∀ y : MonoidAlgebra O G, u (q y) = MonoidAlgebra.lift O (Matrix m m K) G R y)
    (hq_ker : ∀ y : MonoidAlgebra O G, MonoidAlgebra.lift O (Matrix m m K) G R y = 0 → q y = 0)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  exists_pos_mem_smul_top_of_forall_norm_trace_le hR
    (fun x hx ↦ hR_nondeg x (Submodule.span_subset_span O K _ hx)) hq hu hq_ker hI

/-- Principal-ideal specialization: when `Ideal.span {ϖ} ^ k` is open in `O`, uniformly small
traces force divisibility by `ϖ ^ k` in `T`. -/
theorem exists_pos_exists_pow_smul_eq_of_forall_norm_trace_le
    (hR : Continuous R)
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hq : Function.Surjective q)
    (hu : ∀ y : MonoidAlgebra O G, u (q y) = MonoidAlgebra.lift O (Matrix m m K) G R y)
    (hq_ker : ∀ y : MonoidAlgebra O G, MonoidAlgebra.lift O (Matrix m m K) G R y = 0 → q y = 0)
    {ϖ : O} {k : ℕ} (hϖ : IsOpen ((Ideal.span {ϖ} ^ k : Ideal O) : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) → ∃ s : T, ϖ ^ k • s = t := by
  obtain ⟨ε, hε, hmem⟩ :=
    exists_pos_mem_smul_top_of_forall_norm_trace_le hR hR_nondeg hq hu hq_ker hϖ
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have h := hmem t ht
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨s, -, hs⟩ := h
  exact ⟨s, hs⟩

end Trace

end TauCeti.RepresentationTheory
