/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange

/-!
# Smooth linear forms after a change of coefficients

Let `ρ` be a representation of a topological group `G` on an `A`-module `V` and let `B` be an
`A`-algebra. The base change `b ⊗ v ↦ l v • b` of a smooth linear form `l` on `V` is a smooth linear
form on `B ⊗_A V`. Conversely, suppose that the compact open subgroups `K` of `G` of pro-order
invertible in `A` form a neighbourhood basis of `1`, and that for such `K` the invariants `V^K` are
finitely generated and projective, as they are for an admissible representation over a field. Then
the smooth linear forms on `B ⊗_A V` are the `B`-linear combinations of base changes of smooth
linear forms on `V`: a linear form fixed by `K` is determined by its restriction to
`(B ⊗_A V)^K = B ⊗_A V^K`, and the dual of `B ⊗_A V^K` is spanned by the dual of `V^K`.

## Main results

* `Representation.baseChange_mem_smoothVectors_dual`: base changes of smooth linear forms are
  smooth.
* `Representation.smoothVectors_dual_baseChange_eq_span`: they span the smooth linear forms on
  `B ⊗_A V`.
* `Representation.eq_zero_of_forall_dual_baseChange_apply_eq_zero`: if the translates of `l`
  separate the points of `V`, those of its base change separate the points of `B ⊗_A V`.
* `Representation.matrixCoefficient_baseChange_tmul`: the matrix coefficients of `B ⊗_A V` at base
  changes of linear forms and pure tensors.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.2, for the smooth dual and its vectors fixed by `K`.
-/

public section

open Module TensorProduct

namespace Representation

section Semiring

variable {A : Type*} (B : Type*) {G V : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid V] [Module A V]

/-- The matrix coefficient of a base change at the base change of a linear form `l` and a pure
tensor `b ⊗ v` is `b` times the matrix coefficient at `l` and `v`. -/
@[simp]
theorem matrixCoefficient_baseChange_tmul [Monoid G] (ρ : Representation A G V) (l : Dual A V)
    (b : B) (v : V) (g : G) :
    (ρ.baseChange B).matrixCoefficient (l.baseChange B) (b ⊗ₜ v) g =
      b * algebraMap A B (ρ.matrixCoefficient l v g) := by
  simp [matrixCoefficient_apply, Algebra.smul_def, mul_comm]

/-- Let `B` be a free `A`-module. If no nonzero vector of `V` has all its translates in the kernel
of a linear form `l`, then the same holds for `B ⊗_A V` and the base change of `l`. -/
theorem eq_zero_of_forall_dual_baseChange_apply_eq_zero {A : Type*} (B : Type*) {G V : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B] [Monoid G] [AddCommGroup V]
    [Module A V] {ρ : Representation A G V} {l : Dual A V}
    (hl : ∀ v, (∀ g, l (ρ g v) = 0) → v = 0) {x : B ⊗[A] V}
    (hx : ∀ g, l.baseChange B (ρ.baseChange B g x) = 0) : x = 0 := by
  let b := Module.Free.chooseBasis A B
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  have hc (i) : c i = 0 := by
    by_cases hi : i ∈ c.support
    · refine hl _ fun g ↦ linearIndependent_iff'.1 b.linearIndependent c.support
        (fun j ↦ l (ρ g (c j))) ?_ i hi
      simpa [Finsupp.sum] using hx g
    · exact Finsupp.notMem_support_iff.1 hi
  simp [Finsupp.sum, hc]

variable [Group G] {ρ : Representation A G V}

/-- An element of the group fixing a linear form fixes its base change. -/
theorem stabilizer_dual_le_stabilizer_dual_baseChange (l : Dual A V) :
    ρ.dual.stabilizer l ≤ (ρ.baseChange B).dual.stabilizer (l.baseChange B) := fun g hg ↦ by
  rw [mem_stabilizer_dual_iff] at hg ⊢
  intro x
  induction x with
  | tmul b v => simp [hg]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change of a smooth linear form is smooth. -/
theorem baseChange_mem_smoothVectors_dual [TopologicalSpace G] [SeparatelyContinuousMul G]
    {l : Dual A V} (hl : l ∈ ρ.dual.smoothVectors) :
    l.baseChange B ∈ (ρ.baseChange B).dual.smoothVectors :=
  mem_smoothVectors_iff.2 (Subgroup.isOpen_mono (stabilizer_dual_le_stabilizer_dual_baseChange B l)
    (mem_smoothVectors_iff.1 hl))

end Semiring

variable {A : Type*} (B : Type*) {G V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- **Smooth linear forms after a change of coefficients.** Suppose that the compact open subgroups
`K` of `G` of pro-order invertible in `A` form a neighbourhood basis of `1`, and that the
invariants `V^K` are finitely generated and projective for these `K`. Then every smooth linear form
on `B ⊗_A V` is a `B`-linear combination of base changes of smooth linear forms on `V`. -/
theorem smoothVectors_dual_baseChange_eq_span [IsSmooth ρ] [ρ.HasFiniteProjectiveInvariants]
    (hG : TauCeti.HasCofinalUnitProOrder A G) :
    (ρ.baseChange B).dual.smoothVectors.toSubmodule =
      Submodule.span B (Dual.baseChange B '' (ρ.dual.smoothVectors : Set (Dual A V))) := by
  refine le_antisymm (fun l hl ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨K, hKc, hK, hKl⟩ := hG.exists_openSubgroup_subset
      ((mem_smoothVectors_iff.1 hl).mem_nhds (Subgroup.one_mem _))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    let σ : Representation A K V := ρ.comp (K : Subgroup G).subtype
    have : IsSmooth σ := IsSmooth.comp continuous_subtypeVal
    have : Module.Finite A σ.invariants := HasFiniteProjectiveInvariants.finite_invariants K hKc hK
    have : Module.Projective A σ.invariants :=
      HasFiniteProjectiveInvariants.projective_invariants K hKc hK
    let p : V →ₗ[A] σ.invariants := (σ.isProj_smoothAverage hK).codRestrict
    -- `l` factors through the projection of `B ⊗ V` onto `B ⊗ V^K`.
    have hlp : l = (l ∘ₗ σ.invariants.subtype.baseChange B) ∘ₗ p.baseChange B := by
      rw [LinearMap.comp_assoc, ← LinearMap.baseChange_comp,
        LinearMap.IsProj.subtype_comp_codRestrict, σ.smoothAverage_baseChange hK]
      refine LinearMap.ext fun x ↦ ((σ.baseChange B).map_smoothAverage_of_forall_apply_eq _ l
        fun k ↦ ?_).symm
      have hk := mem_stabilizer_dual_iff.1 (hKl k.property) x
      rw [baseChange_apply] at hk ⊢
      exact hk
    obtain ⟨t, ht⟩ := (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := A) (A := B)
      (M := σ.invariants)).surjective (l ∘ₗ σ.invariants.subtype.baseChange B)
    rw [hlp, ← ht, TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply]
    clear ht hlp
    induction t with
    | add s t hs ht => rw [map_add, LinearMap.add_comp]; exact add_mem hs ht
    | tmul b m =>
      rw [Module.Dual.baseChangeEvaluation_tmul_eq_smul, LinearMap.smul_comp]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨m ∘ₗ p, ?_, ?_⟩)
      · refine mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, fun k hk ↦
          mem_stabilizer_dual_iff.2 fun v ↦ congrArg m (Subtype.ext ?_)⟩
        rw [LinearMap.IsProj.codRestrict_apply, LinearMap.IsProj.codRestrict_apply]
        exact σ.smoothAverage_apply_apply hK ⟨k, hk⟩ v
      · ext v
        simp
  · rintro _ ⟨l, hl, rfl⟩
    exact baseChange_mem_smoothVectors_dual B hl

end Representation
