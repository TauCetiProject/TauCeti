/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.InnerInverse

/-!
# Solutions over a field near a solution over a dense extension

Let `K` be a field and `A` a nontrivial topological `K`-algebra in which `K` is dense, such as the
finite adeles of a number field. A linear system `M w = T` with coefficients in `K` that has a
solution `s` over `A` has solutions over `K` arbitrarily near `s`: every neighbourhood of `s`
contains the image of a solution over `K`.

The proof uses an inner inverse `b` of `M` over `K`, with `M b M = M`
(`Matrix.exists_mul_mul_eq_self`). The solutions over `A` are then the matrices
`(1 - b M) t + b T`, and `t = s` gives `s`; approximating `s` by a matrix `t` over `K` gives a
solution over `K` near `s`.

## Main results

* `Matrix.exists_map_mem_and_mul_eq_of_map_mul_eq`: a system over `K` with a solution `s` over a
  dense extension `A` has solutions over `K` whose images lie in any given neighbourhood of `s`.

## References

Adapted from `New.Filling.exists_mul_eq_of_finAdeleMatrix_mul_eq` and the private
`exists_ker_decomp_of_finAdeleMatrix_mul_eq` in `src/New/Spanning/RemainingTerms/FrameParts.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There `A` is the ring of
finite adeles of a CM field and the solutions are split along a basis of the kernel of `M`; here
`A` is any nontrivial topological algebra in which `K` is dense, and an inner inverse replaces the
kernel basis.
-/

public section

open Topology

namespace Matrix

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A]
  [Nontrivial A] {m n ι : Type*}

/-- **Solutions over `K` near a solution over a dense extension.** Let `K` be dense in the
nontrivial topological `K`-algebra `A`, and let `M` and `T` be matrices over `K`. If `M s = T` for a
matrix `s` over `A`, then every neighbourhood `U` of `s` contains the image of a matrix `w` over
`K` with `M w = T`. -/
theorem exists_map_mem_and_mul_eq_of_map_mul_eq [Finite m] [Fintype n]
    (hK : DenseRange (algebraMap K A)) {M : Matrix m n K} {T : Matrix m ι K}
    {s : Matrix n ι A} {U : Set (Matrix n ι A)} (hU : U ∈ 𝓝 s)
    (h_solve : M.map (algebraMap K A) * s = T.map (algebraMap K A)) :
    ∃ w : Matrix n ι K, w.map (algebraMap K A) ∈ U ∧ M * w = T := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨b, hb⟩ := M.exists_mul_mul_eq_self
  set φ := algebraMap K A
  -- `M b T = T`, read off over `A` from `M b M = M` and `M s = T`.
  have h_bT : M * b * T = T := Matrix.map_injective φ.injective <| by
    calc (M * b * T).map φ = (M * b * M).map φ * s := by
          rw [Matrix.map_mul, ← h_solve, ← Matrix.mul_assoc, ← Matrix.map_mul]
      _ = T.map φ := by rw [hb, h_solve]
  -- The matrices `g t = (1 - b M) t + b T` over `A` solve the system, and `g s = s`.
  let g : Matrix n ι A → Matrix n ι A := fun t ↦ (1 - (b * M).map φ) * t + (b * T).map φ
  have hg_s : g s = s := by
    simp only [g, Matrix.sub_mul, Matrix.one_mul, Matrix.map_mul, Matrix.mul_assoc, h_solve]
    abel
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨t, ht⟩ : ∃ t : Matrix n ι K, g (t.map φ) ∈ U := by
    have h_dense : DenseRange (fun t : Matrix n ι K ↦ t.map φ) :=
      DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ hK
    have h_nhds : g ⁻¹' U ∈ 𝓝 s := hg_cont.continuousAt.preimage_mem_nhds (by rwa [hg_s])
    exact h_dense.mem_nhds h_nhds
  refine ⟨(1 - b * M) * t + b * T, ?_, ?_⟩
  · simpa [g, Matrix.map_add, Matrix.map_mul, Matrix.map_sub, Matrix.map_one] using ht
  · simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self,
      Matrix.zero_mul, zero_add, h_bT]

end Matrix
