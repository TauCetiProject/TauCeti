/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Kernel
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Continuity of the Pfaffian

The Pfaffian of a matrix over a topological commutative ring is a polynomial in the entries, so it
is continuous for the entrywise topology. The Pfaffians `pf [K (xᵢ, xⱼ)]` of a `2 × 2` matrix kernel
at a finite family of points are therefore continuous in the kernel: they converge at fixed points
when the kernels do, and they converge uniformly when the entries of the kernels converge uniformly
to functions with values in a compact set.

## Main results

* `Continuous.matrix_pfaffian`: the Pfaffian of a continuous family of matrices is continuous.
* `TauCeti.tendsto_kernelPfaffian`: Pfaffians at fixed points are continuous in the kernel.
* `IsCompact.tendstoUniformlyOn_kernelPfaffian`: if the entries of kernels converge uniformly on
  `s × s` to functions with values in a compact set, their Pfaffians converge uniformly on the
  families of points of `s`.
-/

public section

open Filter Matrix TauCeti Topology

/-- The Pfaffian of a continuous family of matrices is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_pfaffian {X n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [CommRing R] [IsTopologicalRing R] [Fintype n] [LinearOrder n] {A : X → Matrix n n R}
    (hA : Continuous A) : Continuous fun x ↦ (A x).pfaffian := by
  simp only [pfaffian_def, PerfectMatching.weight_def]
  refine continuous_finsetSum _ fun D _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun a _ ↦ ?_)
  split_ifs
  exacts [hA.matrix_elem _ _, continuous_const]

namespace TauCeti

variable {E R ι κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] {l : Filter ι}
  {Kᵢ : ι → E → E → Matrix (Fin 2) (Fin 2) R} {K : E → E → Matrix (Fin 2) (Fin 2) R}

/-- **Pfaffians at fixed points are continuous in the kernel**: if the values of the kernels `Kᵢ`
at the pairs of the points `x` converge to those of `K`, then so do their Pfaffians at `x`. -/
theorem tendsto_kernelPfaffian [TopologicalSpace R] [IsTopologicalRing R] {x : κ → E}
    (h : ∀ i j σ τ, Tendsto (fun n ↦ Kᵢ n (x i) (x j) σ τ) l (𝓝 (K (x i) (x j) σ τ))) :
    Tendsto (fun n ↦ kernelPfaffian (Kᵢ n) x) l (𝓝 (kernelPfaffian K x)) := by
  simp only [kernelPfaffian_def]
  refine (continuous_id.matrix_pfaffian.tendsto _).comp ?_
  refine tendsto_pi_nhds.2 fun p ↦ tendsto_pi_nhds.2 fun q ↦ ?_
  simp only [kernelPairMatrix_apply]
  exact h _ _ _ _

/-- **Uniform convergence of the Pfaffians of kernels.** If the entries of `K` on `s × s` lie in a
compact set and those of `Kᵢ` converge to them uniformly on `s × s`, then the Pfaffians of `Kᵢ` at
families of points of `s` converge uniformly to those of `K`. No continuity of the kernels in the
points is needed. In a proper normed ring, such as `ℝ` or `ℂ`, the compact set can be a closed
ball, so it is enough that the entries of `K` are bounded on `s × s`. -/
theorem _root_.IsCompact.tendstoUniformlyOn_kernelPfaffian [UniformSpace R] [IsTopologicalRing R]
    {s : Set E} {C : Set R} (hC : IsCompact C) (hK : ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, K x y σ τ ∈ C)
    (h : ∀ σ τ, TendstoUniformlyOn (fun i (p : E × E) ↦ Kᵢ i p.1 p.2 σ τ)
      (fun p ↦ K p.1 p.2 σ τ) l (s ×ˢ s)) :
    TendstoUniformlyOn (fun i (x : κ → E) ↦ kernelPfaffian (Kᵢ i) x)
      (fun x ↦ kernelPfaffian K x) l (Set.univ.pi fun _ ↦ s) := by
  simp only [kernelPfaffian_def]
  -- the matrices of `K` at the families of points of `s` lie in a compact set
  have hB : IsCompact (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ C :
      Set (Matrix (κ ×ₗ Fin 2) (κ ×ₗ Fin 2) R)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hC
  refine hB.comp_tendstoUniformlyOn_of_mapsTo
    (fun _ _ ↦ continuous_id.matrix_pfaffian.continuousAt) (fun x hx p _ q _ ↦ ?_) ?_
  · rw [kernelPairMatrix_apply]
    exact hK _ (hx _ (Set.mem_univ _)) _ (hx _ (Set.mem_univ _)) _ _
  · refine tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.2 <|
      tendstoUniformlyOnFilter_pi_iff.2 fun p ↦ tendstoUniformlyOnFilter_pi_iff.2 fun q ↦ ?_
    refine tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 ?_
    simp only [kernelPairMatrix_apply]
    exact ((h (ofLex p).2 (ofLex q).2).comp fun x : κ → E ↦ (x (ofLex p).1, x (ofLex q).1)).mono
      fun x hx ↦ ⟨hx _ (Set.mem_univ _), hx _ (Set.mem_univ _)⟩

end TauCeti
