/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

import TauCeti.LinearAlgebra.Matrix.InnerInverse

/-!
# Dense families of vectors under invertible matrices

If `g : E → A` has dense range in a topological semiring `A`, then the coordinate vectors `g ∘ γ`,
`γ : ι → E`, are dense in `ι → A`, and so are their images `P *ᵥ (g ∘ γ)` under any invertible
matrix `P`, since `v ↦ P *ᵥ v` is a continuous surjection.

Let `K` be a field with dense image in a nontrivial topological `K`-algebra `A` (for a number
field, its finite adeles). If a linear system `M w = T` over `K` has a solution `s` over `A`,
then it has solutions over `K` in every neighbourhood of `s`. With an inner inverse `G` of `M`
(`M G M = M`), the matrix `(1 - G M) w' + G T` solves the system for every `w'` over `K`, and it
tends to `(1 - G M) s + G M s = s` as `w'` tends to `s`.

## Main results

* `DenseRange.mulVec_comp`: `γ ↦ P *ᵥ (g ∘ γ)` has dense range for `P : GL ι A`.
* `Matrix.exists_map_mem_nhds_and_mul_eq`: a linear system over `K` with a solution `s` over `A`
  has solutions over `K` in every neighbourhood of `s`.

## References

`Matrix.exists_map_mem_nhds_and_mul_eq` is adapted from
`New.Filling.exists_mul_eq_of_finAdeleMatrix_mul_eq` in
`src/New/Spanning/RemainingTerms/FrameParts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
`A` is the finite adeles, and the proof goes through a basis of the kernel of `M`.
-/

public section

open Matrix Topology

/-- Applying an invertible matrix to a dense family of coordinate vectors keeps it dense. -/
theorem DenseRange.mulVec_comp {E A ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] {g : E → A} (hg : DenseRange g) (P : GL ι A) :
    DenseRange fun γ : ι → E ↦ (P : Matrix ι ι A) *ᵥ (g ∘ γ) := by
  have hsurj : Function.Surjective fun v : ι → A ↦ (P : Matrix ι ι A) *ᵥ v :=
    fun v ↦ ⟨(↑P⁻¹ : Matrix ι ι A) *ᵥ v, by simp [mulVec_mulVec]⟩
  exact hsurj.denseRange.comp (DenseRange.piMap fun _ ↦ hg) (by fun_prop)

namespace Matrix

/-- **Rational solutions near a solution over a completion.** Let the field `K` have dense image
in the nontrivial topological `K`-algebra `A`. If the linear system `M w = T` over `K` has a
solution `s` over `A`, then it has a solution `w` over `K` whose image in `A` lies in any given
neighbourhood `U` of `s`. -/
theorem exists_map_mem_nhds_and_mul_eq {K A m n ι : Type*} [Finite m] [Fintype n] [Field K]
    [Ring A] [Nontrivial A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A]
    (hK : DenseRange (algebraMap K A)) {M : Matrix m n K} {T : Matrix m ι K}
    {s : Matrix n ι A} (hs : M.map (algebraMap K A) * s = T.map (algebraMap K A))
    {U : Set (Matrix n ι A)} (hU : U ∈ 𝓝 s) :
    ∃ w : Matrix n ι K, w.map (algebraMap K A) ∈ U ∧ M * w = T := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨G, hG⟩ := exists_mul_mul_eq_self M
  set f := algebraMap K A
  -- `F w' = (1 - G M) w' + G T` solves the system for every `w'`, and `F s = s`.
  let F : Matrix n ι A → Matrix n ι A := fun w' ↦
    (1 - G * M).map f * w' + (G * T).map f
  have hF : Continuous F := by fun_prop
  have h_one_sub : (1 - G * M).map f = 1 - G.map f * M.map f := by
    rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, Matrix.map_mul]
  have hFs : F s = s := by
    simp only [F, h_one_sub, Matrix.map_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hs,
      sub_add_cancel]
  have hF_map (w' : Matrix n ι K) : F (w'.map f) = ((1 - G * M) * w' + G * T).map f := by
    simp [F, Matrix.map_add, Matrix.map_mul]
  -- The rational matrices are dense, so some `w'` has `F w'` in `U`.
  have h_dense : DenseRange fun w' : Matrix n ι K ↦ w'.map f :=
    DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ hK
  obtain ⟨w', hw'⟩ := h_dense.exists_mem_open (hF.isOpen_preimage _ isOpen_interior)
    ⟨s, by simpa [hFs] using mem_interior_iff_mem_nhds.2 hU⟩
  refine ⟨(1 - G * M) * w' + G * T, ?_, ?_⟩
  · rw [← hF_map]
    exact interior_subset hw'
  · -- `M (1 - G M) = 0`, and `M G T = M G M s = M s = T` over `A`, hence over `K`.
    have hMGT : M * G * T = T := Matrix.map_injective (algebraMap K A).injective <| by
      dsimp only -- beta-reduce the `Function.Injective` goal
      rw [Matrix.map_mul, Matrix.map_mul, ← hs, ← Matrix.mul_assoc, ← Matrix.map_mul,
        ← Matrix.map_mul, hG]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hG, sub_self, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, hMGT]

end Matrix
