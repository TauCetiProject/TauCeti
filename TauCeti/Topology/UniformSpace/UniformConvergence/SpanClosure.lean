/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.UniformConvergence
public import TauCeti.Topology.Algebra.ApproximatingMonoid
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Uniform closure of the linear span of a set of functions

Given `S : Set (ι → E)` with `E` a module carrying a uniform structure, `UniformFun.spanClosure R S`
is the `R`-submodule of functions `ι → E` in the closure of `Submodule.span R S` for the topology
of uniform convergence.

## Main definitions and results

* `UniformFun.spanClosure`: closure of `Submodule.span R S` in `UniformFun ι E`.
* `UniformFun.mem_spanClosure_iff_mem_closure`, `UniformFun.isClosed_spanClosure`,
  `UniformFun.span_le_spanClosure`, `UniformFun.subset_spanClosure`,
  `UniformFun.spanClosure_mono`, `UniformFun.spanClosure_le`,
  `UniformFun.spanClosure_spanClosure`: closure-operator API.
* `UniformFun.mem_spanClosure_of_tendstoUniformly`, `UniformFun.comp_mem_spanClosure`: stability
  under uniform limits and precomposition.
* `UniformFun.mem_spanClosure_iff`: `ε`-approximation characterization for seminormed targets.
* `UniformFun.map_mem_spanClosure_of_bound`: uniformly bounded linear operators (`C ≥ 0`) preserve
  uniform span closures.
* `UniformFun.exists_isApproximating_of_mem_spanClosure`: bridge to
  `TauCeti.exists_isApproximating_of_mem_closure_span`.

## Attribution

Adapted and generalized from `New.uniformClosure`, `New.mem_uniformClosure`
(`src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean`) and
`New.map_mem_uniformClosure_of_bound` (`src/Lib/GaloisRep/WeightCongruence.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Set Topology
namespace UniformFun
section Uniform

variable {ι κ R E : Type*} [Semiring R] [AddCommMonoid E] [UniformSpace E] [Module R E]
  [ContinuousAdd (UniformFun ι E)] [ContinuousConstSMul R (UniformFun ι E)]

variable (R) in
/-- The closure of `Submodule.span R S` in the topology of uniform convergence on `ι → E`. -/
def spanClosure (S : Set (ι → E)) : Submodule R (ι → E) :=
  (Submodule.topologicalClosure (M := UniformFun ι E) (Submodule.span R S) :)

/-- Membership in `spanClosure R S` is membership in the closure of `Submodule.span R S`. -/
theorem mem_spanClosure_iff_mem_closure {S : Set (ι → E)} {f : ι → E} :
    f ∈ spanClosure R S ↔ ofFun f ∈ closure (ofFun '' (Submodule.span R S : Set (ι → E))) := by
  have h : ofFun '' (Submodule.span R S : Set (ι → E)) =
      ((Submodule.span R S : Submodule R (UniformFun ι E)) : Set (UniformFun ι E)) :=
    Set.ext fun _ ↦ ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun hg ↦ ⟨_, hg, rfl⟩⟩
  rw [h]; rfl

/-- `UniformFun.spanClosure R S` is closed in the topology of uniform convergence. -/
theorem isClosed_spanClosure (S : Set (ι → E)) :
    IsClosed (ofFun '' (spanClosure R S : Set (ι → E))) := by
  have h : ofFun '' (spanClosure R S : Set (ι → E)) =
      ((Submodule.span R S : Submodule R (UniformFun ι E)).topologicalClosure :
        Set (UniformFun ι E)) :=
    Set.ext fun _ ↦ ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun hg ↦ ⟨_, hg, rfl⟩⟩
  rw [h]; exact (Submodule.span R S : Submodule R (UniformFun ι E)).isClosed_topologicalClosure

/-- `Submodule.span R S` is contained in `UniformFun.spanClosure R S`. -/
theorem span_le_spanClosure (S : Set (ι → E)) : Submodule.span R S ≤ spanClosure R S :=
  (Submodule.span R S : Submodule R (UniformFun ι E)).le_topologicalClosure

/-- Every element of `S` belongs to `UniformFun.spanClosure R S`. -/
theorem subset_spanClosure (S : Set (ι → E)) : S ⊆ spanClosure R S :=
  Submodule.subset_span.trans (span_le_spanClosure S)

/-- `UniformFun.spanClosure R` is monotone in the generating set. -/
theorem spanClosure_mono {S T : Set (ι → E)} (h : S ⊆ T) : spanClosure R S ≤ spanClosure R T :=
  Submodule.topologicalClosure_mono (M := UniformFun ι E) (Submodule.span_mono h)

/-- If `M` is closed for uniform convergence and contains `S`, then `spanClosure R S ≤ M`. -/
theorem spanClosure_le {S : Set (ι → E)} {M : Submodule R (ι → E)}
    (hM : IsClosed (ofFun '' (M : Set (ι → E)))) (hS : S ⊆ M) : spanClosure R S ≤ M := by
  let M' : Submodule R (UniformFun ι E) := M
  have h : ofFun '' (M : Set (ι → E)) = (M' : Set (UniformFun ι E)) :=
    Set.ext fun _ ↦ ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun hg ↦ ⟨_, hg, rfl⟩⟩
  rw [h] at hM
  exact Submodule.topologicalClosure_minimal (M := UniformFun ι E) (Submodule.span R S)
    (Submodule.span_le.mpr hS) hM

/-- Taking the uniform span closure twice yields the same submodule. -/
@[simp] theorem spanClosure_spanClosure (S : Set (ι → E)) :
    spanClosure R (spanClosure R S : Set (ι → E)) = spanClosure R S :=
  le_antisymm (spanClosure_le (isClosed_spanClosure S) subset_rfl)
    (spanClosure_mono (subset_spanClosure S))

/-- `UniformFun.spanClosure R S` is closed under uniform limits along any nontrivial filter. -/
theorem mem_spanClosure_of_tendstoUniformly {α : Type*} {l : Filter α} [l.NeBot]
    {S : Set (ι → E)} {u : α → ι → E} {f : ι → E}
    (hu : TendstoUniformly u f l) (hmem : ∀ᶠ a in l, u a ∈ spanClosure R S) :
    f ∈ spanClosure R S := by
  obtain ⟨g, hg, hgf⟩ := (isClosed_spanClosure S).mem_of_tendsto
    (UniformFun.tendsto_iff_tendstoUniformly.mpr hu) (hmem.mono fun a ha ↦ ⟨u a, ha, rfl⟩)
  exact ofFun.injective hgf ▸ hg

/-- Precomposition by `φ : κ → ι` maps `spanClosure R S` into `spanClosure R ((· ∘ φ) '' S)`. -/
theorem comp_mem_spanClosure [ContinuousAdd (UniformFun κ E)]
    [ContinuousConstSMul R (UniformFun κ E)] {S : Set (ι → E)} {f : ι → E}
    (hf : f ∈ spanClosure R S) (φ : κ → ι) : f ∘ φ ∈ spanClosure R ((· ∘ φ) '' S) := by
  let M := (spanClosure R ((· ∘ φ) '' S)).comap (LinearMap.funLeft R E φ)
  have hpre : ofFun '' (M : Set (ι → E)) = (fun g : UniformFun ι E ↦ ofFun (toFun g ∘ φ)) ⁻¹'
      (ofFun '' (spanClosure R ((· ∘ φ) '' S) : Set (κ → E))) := by
    refine Set.ext fun g ↦ ⟨fun ⟨x, hx, e⟩ ↦ ⟨x ∘ φ, hx, congrArg (fun h ↦ ofFun (toFun h ∘ φ)) e⟩,
      fun ⟨_, hy, e⟩ ↦ ?_⟩
    have hmem : toFun g ∘ φ ∈ spanClosure R ((· ∘ φ) '' S) := ofFun.injective e ▸ hy
    exact ⟨toFun g, hmem, rfl⟩
  have hclosed : IsClosed (ofFun '' (M : Set (ι → E))) := by
    rw [hpre]; exact (isClosed_spanClosure ((· ∘ φ) '' S)).preimage
      (UniformFun.precomp_uniformContinuous (f := φ)).continuous
  exact spanClosure_le hclosed (fun g hg ↦ subset_spanClosure _ ⟨g, hg, rfl⟩) hf

end Uniform
section Normed
variable {ι κ R E F : Type*} [Semiring R]

/-- Over a seminormed target module `E`, `f ∈ spanClosure R S` iff every `ε > 0` admits
`g ∈ Submodule.span R S` with `‖f x - g x‖ ≤ ε` for all `x`. -/
theorem mem_spanClosure_iff [SeminormedAddCommGroup E] [Module R E]
    [ContinuousConstSMul R (UniformFun ι E)] {S : Set (ι → E)} {f : ι → E} :
    f ∈ spanClosure R S ↔ ∀ ε > (0 : ℝ), ∃ g ∈ Submodule.span R S, ∀ x : ι, ‖f x - g x‖ ≤ ε := by
  have h : ofFun '' (Submodule.span R S : Set (ι → E)) =
      ((Submodule.span R S : Submodule R (UniformFun ι E)) : Set (UniformFun ι E)) :=
    Set.ext fun _ ↦ ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun hg ↦ ⟨_, hg, rfl⟩⟩
  rw [mem_spanClosure_iff_mem_closure, h, mem_closure_iff_nhds_basis
    (UniformFun.hasBasis_nhds_of_basis ι E (ofFun f) Metric.uniformity_basis_dist_le)]
  exact forall₂_congr fun _ _ ↦
    ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨toFun g, hg, by simpa [dist_eq_norm] using hfg⟩,
      fun ⟨g, hg, hfg⟩ ↦ ⟨ofFun g, hg, by simpa [dist_eq_norm] using hfg⟩⟩

/-- A linear operator `L : (ι → E) →ₗ[R] (κ → F)` that is uniformly bounded with constant `C ≥ 0`
and maps `S` into `spanClosure R D` maps `spanClosure R S` into `spanClosure R D`. -/
theorem map_mem_spanClosure_of_bound [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [Module R E] [Module R F] [ContinuousConstSMul R (UniformFun ι E)]
    [ContinuousConstSMul R (UniformFun κ F)] {S : Set (ι → E)} {D : Set (κ → F)}
    (L : (ι → E) →ₗ[R] (κ → F)) {C : ℝ} (hC : 0 ≤ C)
    (h_bound : ∀ (φ : ι → E) (δ : ℝ), 0 < δ → (∀ x : ι, ‖φ x‖ ≤ δ) → ∀ y : κ, ‖L φ y‖ ≤ C * δ)
    (hS : ∀ φ ∈ S, L φ ∈ spanClosure R D) {φ : ι → E} (hφ : φ ∈ spanClosure R S) :
    L φ ∈ spanClosure R D := by
  rw [← spanClosure_spanClosure (R := R) D, mem_spanClosure_iff]
  intro ε hε
  have hpos : 0 < C + 1 := by linarith
  obtain ⟨ψ, hψ, hnear⟩ := (mem_spanClosure_iff.mp hφ) (ε / (C + 1)) (div_pos hε hpos)
  have hLψ : L ψ ∈ spanClosure R D := (Submodule.map_le_iff_le_comap (f := L)
    (q := spanClosure R D)).mpr (Submodule.span_le.mpr hS) ⟨ψ, hψ, rfl⟩
  refine ⟨L ψ, Submodule.subset_span hLψ, fun y ↦ ?_⟩
  calc ‖L φ y - L ψ y‖ = ‖L (φ - ψ) y‖ := by simp [map_sub]
    _ ≤ C * (ε / (C + 1)) := h_bound (φ - ψ) (ε / (C + 1)) (div_pos hε hpos) hnear y
    _ ≤ (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- Every nonzero function in `UniformFun.spanClosure K S` over a normed field `K` admits an
approximating monoid (`TauCeti.exists_isApproximating_of_mem_closure_span`). -/
theorem exists_isApproximating_of_mem_spanClosure {K : Type*} [NormedField K]
    {S : Set (ι → K)} {f : ι → K} (hf₀ : f ≠ 0) (hf : f ∈ spanClosure K S) :
    ∃ (s : ℕ → ℕ) (c : ∀ n, Fin (s n) → K) (y : (Σ n, Fin (s n)) → ι → K)
      (N : Submonoid (K × ((Σ n, Fin (s n)) → K))), (∀ i, y i ∈ S) ∧ N.IsApproximating atTop c ∧
      ∀ (T : (ι → K) →ₗ[K] ι → K) (t : K) (φ : (Σ n, Fin (s n)) → K),
        (∀ (h : ι → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T h x‖ ≤ C) →
        T f = t • f → (∀ i, T (y i) = φ i • y i) → (t, φ) ∈ N :=
  TauCeti.exists_isApproximating_of_mem_closure_span hf₀ (mem_spanClosure_iff_mem_closure.mp hf)

end Normed
end UniformFun
