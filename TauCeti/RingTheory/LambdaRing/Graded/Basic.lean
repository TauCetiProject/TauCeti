/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Degree.Filtration
public import TauCeti.RingTheory.LambdaRing.Basic

/-!
# The λ-operations of a graded ring

Let `A` be a commutative ring with a pre-λ structure, graded by submodules `𝒜 i`. This file is about
λ-operations that scale degrees, `λⁿ` sending `𝒜 i` into `𝒜 (n • i)`. This is the behaviour of the
λ-operations of polynomial rings and of the ring of symmetric functions, graded by degree.

By the sum law, the elements `x` with `λⁿ x` in `𝒜 (n • i)` for every `n` are closed under sums
(`TauCeti.PreLambdaStructure.lambda_sum_mem`), so the scaling of degrees may be checked on the terms
of a sum.

Suppose the positive λ-operations scale degrees, and let `δ : ι →+ ℤ` be a nonnegative degree on
the grading monoid. If `x` has no components of degree less than `d`, that is, `x` lies in the
degree ideal `TauCeti.GradedAlgebra.degreeIdeal` of `d`, then `λⁿ x` has no components of degree
less than `n * d`. In particular the degree ideals are λ-ideals. Consequently, for a grading by
`ℕ`, the λ-operations are *local in the degree* (`TauCeti.PreLambdaStructure.IsDegreeLocal`): the
component of degree `d` of `λⁿ x` only depends on the components of `x` of degree at most `d`. This
is what allows the λ-operations to be applied to formal sums `x₀ + x₁ + ⋯` with `xₘ` of degree `m`,
the elements of the completion of `A` along its grading. Conversely, if the λ-operations are local
in the degree, then the degree ideals are λ-ideals.

## Main definitions

* `TauCeti.PreLambdaStructure.IsDegreeLocal`: the component of degree `d` of `λⁿ x` only depends on
  the components of `x` of degree at most `d`.

## Main results

* `TauCeti.PreLambdaStructure.lambda_sum_mem`: the elements whose λ-operations lie in the degrees
  `n • i` are closed under finite sums.
* `TauCeti.PreLambdaStructure.lambda_mem_degreeIdeal`: if the positive λ-operations scale degrees,
  `λⁿ` sends the degree ideal of `d` into the degree ideal of `n * d`.
* `TauCeti.PreLambdaStructure.isLambdaIdeal_degreeIdeal`: if the positive λ-operations scale
  degrees, the degree ideals of a nonnegative degree are λ-ideals.
* `TauCeti.PreLambdaStructure.isDegreeLocal_iff_isLambdaIdeal_degreeIdeal`: the λ-operations are
  local in the degree exactly when the degree ideals are λ-ideals.
* `TauCeti.PreLambdaStructure.isDegreeLocal_of_lambda_mem`: if the positive λ-operations scale
  degrees, they are local in the degree.

## References

* S. Garoufalidis, E. Getzler, *Graph complexes and the symplectic character of the Torelli group*,
  Appendix A.3: λ-rings with a filtration that the λ-operations scale, and their completions.
* That the degree ideals are λ-ideals, and the locality in the degree, were first formalized in
  [Tau Ceti PR #59279](https://github.com/TauCetiProject/TauCeti/pull/59279), from which these
  proofs are adapted.
-/

public section

namespace TauCeti

namespace PreLambdaStructure

section Sum

variable {A S ι : Type*} [CommRing A] {Λ : PreLambdaStructure A} [AddMonoid ι] [SetLike S A]
  [AddSubmonoidClass S A] {𝒜 : ι → S} [SetLike.GradedMonoid 𝒜] {i : ι}

/-- If `λⁿ x` and `λⁿ y` lie in degree `n • i` for every `n`, then so does `λⁿ (x + y)`. -/
theorem lambda_add_mem {x y : A} (hx : ∀ n, Λ.lambda n x ∈ 𝒜 (n • i))
    (hy : ∀ n, Λ.lambda n y ∈ 𝒜 (n • i)) (n : ℕ) : Λ.lambda n (x + y) ∈ 𝒜 (n • i) := by
  rw [lambda_add]
  refine sum_mem fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp, add_nsmul]
  exact SetLike.mul_mem_graded (hx p.1) (hy p.2)

/-- **The elements whose λ-operations scale a degree are closed under finite sums**: if
`λⁿ (f j)` lies in degree `n • i` for every `n` and every index `j` in `s`, then so does
`λⁿ (∑ j ∈ s, f j)`. -/
theorem lambda_sum_mem {κ : Type*} {s : Finset κ} {f : κ → A}
    (h : ∀ j ∈ s, ∀ n, Λ.lambda n (f j) ∈ 𝒜 (n • i)) (n : ℕ) :
    Λ.lambda n (∑ j ∈ s, f j) ∈ 𝒜 (n • i) := by
  refine Finset.sum_induction f (fun x => ∀ n, Λ.lambda n x ∈ 𝒜 (n • i))
    (fun _ _ => lambda_add_mem) (fun n => ?_) h n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [lambda_zero, zero_nsmul]
    exact SetLike.one_mem_graded 𝒜
  · rw [lambda_apply_zero_of_ne_zero _ hn]
    exact zero_mem _

end Sum

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {Λ : PreLambdaStructure A}

/-- **The λ-operations multiply lower degree bounds** when the positive λ-operations scale degrees,
`λⁿ` sending `𝒜 i` into `𝒜 (n • i)` for `n ≠ 0`, for a nonnegative degree `δ`: if `x` has no
components of degree less than `d`, then `λⁿ x` has no components of degree less than `n * d`. -/
theorem lambda_mem_degreeIdeal {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (δ : ι →+ ℤ) (hneg : ∀ i, δ i < 0 → 𝒜 i = ⊥)
    (hΛ : ∀ n ≠ 0, ∀ i, ∀ x ∈ 𝒜 i, Λ.lambda n x ∈ 𝒜 (n • i)) {d : ℕ} {x : A}
    (hx : x ∈ GradedAlgebra.degreeIdeal 𝒜 δ hneg d) (n : ℕ) :
    Λ.lambda n x ∈ GradedAlgebra.degreeIdeal 𝒜 δ hneg (n * d) := by
  rw [GradedAlgebra.mem_degreeIdeal_iff, TauCeti.DirectSum.degreeTail_def, iSup_subtype'] at hx
  -- The degree ideals, as `R`-submodules, are the terms of a filtration, a grading by `ℕ`.
  suffices h : ∀ k,
      Λ.lambda k x ∈ (GradedAlgebra.degreeFiltration 𝒜 δ hneg).toSubmodule R (k • d) by
    simpa only [AlgFiltration.toSubmodule_apply, Submodule.restrictScalars_mem,
      GradedAlgebra.degreeFiltration_ideal, smul_eq_mul] using h n
  -- The elements `y` with `λᵏ y` in the degree ideal of `k • d` for every `k` are closed under
  -- addition, by the sum law, and contain the homogeneous elements of the degrees `i` with
  -- `δ i ≥ d`.
  refine Submodule.iSup_induction _ (motive := fun y => ∀ k,
    Λ.lambda k y ∈ (GradedAlgebra.degreeFiltration 𝒜 δ hneg).toSubmodule R (k • d))
    hx (fun i y hy k => ?_) (fun k => ?_) (fun _ _ hy hz => lambda_add_mem hy hz)
  · rw [AlgFiltration.toSubmodule_apply, Submodule.restrictScalars_mem,
      GradedAlgebra.degreeFiltration_ideal, smul_eq_mul]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    refine GradedAlgebra.le_degreeIdeal 𝒜 δ hneg ?_ _ (hΛ k hk i y hy)
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left i.property (Nat.cast_nonneg k)
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [lambda_zero, zero_nsmul]
      exact SetLike.one_mem_graded _
    rw [Λ.lambda_apply_zero_of_ne_zero hk]
    exact zero_mem _

/-- **The degree ideals are λ-ideals** when the positive λ-operations scale degrees, `λⁿ` sending
`𝒜 i` into `𝒜 (n • i)` for `n ≠ 0`, for a nonnegative degree `δ`: the ideal of the elements
without components of degree less than `d` is stable under the positive λ-operations. -/
theorem isLambdaIdeal_degreeIdeal {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (δ : ι →+ ℤ) (hneg : ∀ i, δ i < 0 → 𝒜 i = ⊥)
    (hΛ : ∀ n ≠ 0, ∀ i, ∀ x ∈ 𝒜 i, Λ.lambda n x ∈ 𝒜 (n • i)) (d : ℕ) :
    Λ.IsLambdaIdeal (GradedAlgebra.degreeIdeal 𝒜 δ hneg d) :=
  (isLambdaIdeal_iff _).2 fun n hn _ hx =>
    GradedAlgebra.degreeIdeal_antitone 𝒜 δ hneg (Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hn))
      (lambda_mem_degreeIdeal 𝒜 δ hneg hΛ hx n)

section Nat

open _root_.DirectSum

variable (𝒜 : ℕ → Submodule R A)

section Decomposition

variable [Decomposition 𝒜]

variable (Λ) in
/-- The λ-operations of `Λ` are *local in the degree* for the grading `𝒜`: the component of degree
`d` of `λⁿ x` only depends on the components of `x` of degree at most `d`. -/
def IsDegreeLocal : Prop :=
  ∀ n d (x y : A), (∀ m ≤ d, decompose 𝒜 x m = decompose 𝒜 y m) →
    decompose 𝒜 (Λ.lambda n x) d = decompose 𝒜 (Λ.lambda n y) d

/-- The λ-operations of `Λ` are local in the degree exactly when the component of degree `d` of
`λⁿ x` only depends on the components of `x` of degree at most `d`. The body of
`TauCeti.PreLambdaStructure.IsDegreeLocal` is not exposed to other modules, which unfold it with
this lemma. -/
theorem isDegreeLocal_iff :
    Λ.IsDegreeLocal 𝒜 ↔ ∀ n d (x y : A), (∀ m ≤ d, decompose 𝒜 x m = decompose 𝒜 y m) →
      decompose 𝒜 (Λ.lambda n x) d = decompose 𝒜 (Λ.lambda n y) d :=
  Iff.rfl

end Decomposition

variable [GradedAlgebra 𝒜]

/-- **The λ-operations are local in the degree exactly when the degree ideals are λ-ideals**, the
ideals of the elements without components of degree less than `d`. -/
theorem isDegreeLocal_iff_isLambdaIdeal_degreeIdeal :
    Λ.IsDegreeLocal 𝒜 ↔ ∀ d, Λ.IsLambdaIdeal (GradedAlgebra.degreeIdeal 𝒜
      (Nat.castAddMonoidHom ℤ) (fun i hi => absurd hi (Int.natCast_nonneg i).not_gt) d) := by
  have hsub (a b : A) (m : ℕ) :
      (decompose 𝒜 (a - b) m : A) = decompose 𝒜 a m - decompose 𝒜 b m := by
    simp only [← GradedAlgebra.proj_apply, map_sub]
  refine ⟨fun h d => (isLambdaIdeal_iff _).2 fun n hn x hx => ?_, fun h n d x y hxy => ?_⟩
  · -- `x` has the same components as `0` in the degrees less than `d`, and `λⁿ 0 = 0`.
    simp only [GradedAlgebra.mem_degreeIdeal_iff, TauCeti.DirectSum.mem_degreeTail_iff,
      Nat.coe_castAddMonoidHom, Nat.cast_lt] at hx ⊢
    intro m hm
    rw [(isDegreeLocal_iff 𝒜).1 h n m x 0 fun k hk => Subtype.ext <| by
      simp [hx k (hk.trans_lt hm)], lambda_apply_zero_of_ne_zero _ hn]
    simp
  · -- `x - y` lies in the ideal of the elements without components of degree at most `d`.
    have hI := (h (d + 1)).lambda_sub_mem n (x := x) (y := y)
    simp only [GradedAlgebra.mem_degreeIdeal_iff, TauCeti.DirectSum.mem_degreeTail_iff, hsub,
      sub_eq_zero, SetLike.coe_eq_coe, Nat.coe_castAddMonoidHom, Nat.cast_lt,
      Nat.lt_succ_iff] at hI
    exact hI hxy d le_rfl

/-- **The λ-operations are local in the degree** when the positive λ-operations scale degrees,
`λⁿ` sending `𝒜 m` into `𝒜 (n * m)` for `n ≠ 0`. -/
theorem isDegreeLocal_of_lambda_mem (hΛ : ∀ n ≠ 0, ∀ m, ∀ x ∈ 𝒜 m, Λ.lambda n x ∈ 𝒜 (n * m)) :
    Λ.IsDegreeLocal 𝒜 :=
  (isDegreeLocal_iff_isLambdaIdeal_degreeIdeal 𝒜).2
    (isLambdaIdeal_degreeIdeal 𝒜 _ _ (by simpa only [smul_eq_mul] using hΛ))

end Nat

end PreLambdaStructure

end TauCeti
