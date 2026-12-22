/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Rational solutions near a solution over a dense extension

Let `K` be a field and `A` a nontrivial topological `K`-algebra in which `K` is dense, such as the
finite adeles of a number field. A linear system `M w = T` with coefficients in `K` that has a
solution `s` over `A` has solutions over `K` arbitrarily near `s`: every open set of matrices over
`A` that contains `s` contains the image of a solution over `K`.

The proof uses a generalized inverse `b` of `M` over `K`, with `M b M = M`. The solutions over `A`
are then the matrices `(1 - b M) t + b T`, and `t = s` gives `s`; approximating `s` by a matrix
`t` over `K` gives a solution over `K` near `s`.

## Main results

* `Matrix.exists_mul_mul_eq_self`: a matrix over a field has a generalized inverse.
* `Matrix.exists_map_mem_and_mul_eq_of_map_mul_eq`: a system over `K` with a solution `s` over a
  dense extension `A` has solutions over `K` whose images lie in any given neighbourhood of `s`.

## References

Adapted from `New.Filling.exists_mul_eq_of_finAdeleMatrix_mul_eq` and the private
`exists_ker_decomp_of_finAdeleMatrix_mul_eq` in `src/New/Spanning/RemainingTerms/FrameParts.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There `A` is the ring of
finite adeles of a CM field and the solutions are split along a basis of the kernel of `M`; here
`A` is any nontrivial topological algebra in which `K` is dense, and a generalized inverse
replaces the kernel basis.
-/

public section

namespace Matrix

variable {K : Type*} [Field K] {m n ι : Type*}

/-- **A generalized inverse.** Every matrix `M` over a field has a matrix `b` with `M b M = M`. -/
theorem exists_mul_mul_eq_self [Fintype m] [Fintype n] (M : Matrix m n K) :
    ∃ b : Matrix n m K, M * b * M = M := by
  classical
  -- Take `b = s r` for a right inverse `s` of `M` onto its range and a left inverse `r` of the
  -- inclusion of the range.
  set f := M.mulVecLin
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ r), mulVecLin_injective ?_⟩
  rw [mulVecLin_mul, mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  refine LinearMap.ext fun v ↦ ?_
  have h_left : r (f v) = f.rangeRestrict v := LinearMap.congr_fun hr (f.rangeRestrict v)
  have h_right (y : LinearMap.range f) : f (s y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  change f (s (r (f v))) = f v
  rw [h_left, h_right]
  rfl

variable {A : Type*} [CommRing A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A]
  [Nontrivial A]

/-- **Solutions over `K` near a solution over a dense extension.** Let `K` be dense in the
nontrivial topological `K`-algebra `A`, and let `M` and `T` be matrices over `K`. If `M s = T` for a
matrix `s` over `A`, then every open set `U` of matrices over `A` that contains `s` contains the
image of a matrix `w` over `K` with `M w = T`. -/
theorem exists_map_mem_and_mul_eq_of_map_mul_eq [Finite m] [Fintype n] [Finite ι]
    (hK : DenseRange (algebraMap K A))
    {M : Matrix m n K} {T : Matrix m ι K} {U : Set (Matrix n ι A)} (hU : IsOpen U)
    {s : Matrix n ι A} (hs : s ∈ U)
    (h_solve : M.map (algebraMap K A) * s = T.map (algebraMap K A)) :
    ∃ w : Matrix n ι K, w.map (algebraMap K A) ∈ U ∧ M * w = T := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨b, hb⟩ := exists_mul_mul_eq_self M
  set φ := algebraMap K A
  -- The matrices `(1 - b M) t + b T` over `A` are the solutions; `t = s` gives `s`.
  let g : Matrix n ι A → Matrix n ι A := fun t ↦
    (1 - (b * M).map φ) * t + (b * T).map φ
  have hg_cont : Continuous g := by fun_prop
  have h_bT : (M * (b * T)).map φ = T.map φ := by
    rw [Matrix.map_mul, Matrix.map_mul, ← h_solve, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.map_mul, ← Matrix.map_mul, hb]
  have h_bT' : M * (b * T) = T :=
    Matrix.map_injective (algebraMap K A).injective h_bT
  have hg_s : g s = s := by
    simp only [g, Matrix.sub_mul, Matrix.one_mul, Matrix.map_mul, Matrix.mul_assoc, h_solve]
    abel
  obtain ⟨t, ht⟩ : ∃ t : Matrix n ι K, g (t.map φ) ∈ U := by
    have h_dense : DenseRange (fun t : Matrix n ι K ↦ t.map φ) :=
      DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ hK
    exact h_dense.exists_mem_open (hU.preimage hg_cont) ⟨s, by simpa [hg_s] using hs⟩
  refine ⟨(1 - b * M) * t + b * T, ?_, ?_⟩
  · simpa [g, Matrix.map_add, Matrix.map_mul, Matrix.map_sub, Matrix.map_one] using ht
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hb, sub_self, Matrix.zero_mul, zero_add, h_bT']

end Matrix
