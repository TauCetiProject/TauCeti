/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Convergence of linear tests

For vectors in a fixed finite-dimensional space, the linear tests that converge
form an annihilator. For example, take polynomials of bounded degree as vectors
and evaluation at a point as the test. The convergence locus is then the common
zero set of a subspace of polynomials of the same degree bound.
Margulis and Tomanov (1994), §10.5, Step 2, motivate this polynomial application.
-/

public section

open Module Filter Topology

/-- Functions that converge along a fixed filter form a submodule. -/
def Filter.convergentSubmodule {ι : Type*} (l : Filter ι) (R M : Type*) [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul R M] : Submodule R (ι → M) where
  carrier := {g | ∃ a, Tendsto g l (𝓝 a)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨_, ha.add hb⟩
  smul_mem' := by
    rintro c _ ⟨a, ha⟩
    exact ⟨_, ha.const_smul c⟩

@[simp] theorem Filter.mem_convergentSubmodule {ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul R M] {l : Filter ι} {g : ι → M} :
    g ∈ l.convergentSubmodule R M ↔ ∃ a, Tendsto g l (𝓝 a) := Iff.rfl

/-- A subspace of the original vector space detects convergence of all linear tests
on a family of vectors. A test converges exactly when it vanishes on this subspace. -/
theorem Filter.exists_submodule_tendsto_iff_forall_eq_zero
    {K V ι : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K] [ContinuousConstSMul K K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (l : Filter ι) (f : ι → V) :
    ∃ W : Submodule K V, ∀ φ : Dual K V,
      (∃ a, Tendsto (fun i ↦ φ (f i)) l (𝓝 a)) ↔ ∀ v ∈ W, φ v = 0 := by
  let U := (l.convergentSubmodule K K).comap (LinearMap.pi fun i ↦ Dual.eval K V (f i))
  refine ⟨U.dualCoannihilator, fun φ ↦ ?_⟩
  rw [← Submodule.mem_dualAnnihilator, Subspace.dualCoannihilator_dualAnnihilator_eq]
  have he : (LinearMap.pi fun i ↦ Dual.eval K V (f i)) φ = fun i ↦ φ (f i) := by
    funext i
    simp only [LinearMap.pi_apply, Dual.eval_apply]
  rw [Submodule.mem_comap, Filter.mem_convergentSubmodule, he]

/-- In a finite dimensional function space, convergence at a point is equivalent
to vanishing there for each function that vanishes on the convergence set. -/
theorem Submodule.tendsto_iff_forall_eq_zero_of_finiteDimensional
    {X K ι : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    [ContinuousConstSMul K K] (V : Submodule K (X → K)) [FiniteDimensional K V]
    {f : ι → X → K} (l : Filter ι) (h : ∀ i, f i ∈ V) (x : X) :
    (∃ a, Tendsto (fun i ↦ f i x) l (𝓝 a)) ↔
      ∀ g ∈ V, (∀ y, (∃ b, Tendsto (fun i ↦ f i y) l (𝓝 b)) → g y = 0) → g x = 0 := by
  refine ⟨fun hx _ _ hp ↦ hp x hx, fun hx ↦ ?_⟩
  let F (i : ι) : V := ⟨f i, h i⟩
  let ev (y : X) : Dual K V := (LinearMap.proj y).comp V.subtype
  obtain ⟨W, hW⟩ := l.exists_submodule_tendsto_iff_forall_eq_zero (K := K) F
  have hw (y : X) := hW (ev y)
  simp only [ev, F, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply] at hw
  apply (hw x).mpr
  intro p hp
  exact hx p p.property fun y hy ↦ (hw y).mp hy p hp
