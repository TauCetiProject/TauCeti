/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Smooth linear forms after a change of coefficients

Let `ρ` be a representation of a topological group `G` on an `A`-module `V` and let `B` be an
`A`-algebra. The base change `b ⊗ v ↦ l v • b` of a smooth linear form `l` on `V` is a smooth linear
form on `B ⊗_A V`. Conversely, suppose that `ρ` is smooth, that the compact open subgroups `K` of
`G` of pro-order invertible in `A` form a neighbourhood basis of `1`, and that for such `K` the
invariants `V^K` are finitely generated and projective, as they are for an admissible representation
over a field. Then the smooth linear forms on `B ⊗_A V` are the `B`-linear combinations of base
changes of smooth linear forms on `V`: a linear form fixed by `K` is determined by its restriction
to `(B ⊗_A V)^K = B ⊗_A V^K`, and the dual of `B ⊗_A V^K` is spanned by the dual of `V^K`.

## Main results

* `Representation.baseChange_mem_smoothVectors_dual`: base changes of smooth linear forms are
  smooth.
* `Representation.smoothVectors_dual_baseChange_eq_span`: under these conditions they span the
  smooth linear forms on `B ⊗_A V`.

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

/-- **Smooth linear forms after a change of coefficients.** Let `ρ` be a smooth representation of
`G` on `V`. Suppose that the compact open subgroups `K` of `G` of pro-order invertible in `A` form a
neighbourhood basis of `1`, and that the invariants `V^K` are finitely generated and projective for
these `K`. Then every smooth linear form on `B ⊗_A V` is a `B`-linear combination of base changes of
smooth linear forms on `V`. -/
theorem smoothVectors_dual_baseChange_eq_span [IsSmooth ρ] [ρ.HasFiniteProjectiveInvariants]
    (hG : TauCeti.HasCofinalUnitProOrder A G) :
    (ρ.baseChange B).dual.smoothVectors.toSubmodule =
      Submodule.span B (Dual.baseChange B '' (ρ.dual.smoothVectors : Set (Dual A V))) := by
  refine le_antisymm (fun l hl ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨K, hKc, hK, hKl⟩ := hG.exists_openSubgroup_subset
      ((mem_smoothVectors_iff.1 hl).mem_nhds (Subgroup.one_mem _))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    let σ : Representation A K V := ρ.comp (K : Subgroup G).subtype
    -- This holds by definition of the restriction `σ` of `ρ` to `K`.
    have hσ (k : K) : σ k = ρ k := rfl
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
      simpa [hσ] using mem_stabilizer_dual_iff.1 (hKl k.property) x
    obtain ⟨t, ht⟩ := (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := A) (A := B)
      (M := σ.invariants)).surjective (l ∘ₗ σ.invariants.subtype.baseChange B)
    rw [hlp, ← ht, TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply]
    clear ht hlp
    induction t with
    | add s t hs ht => rw [map_add, LinearMap.add_comp]; exact add_mem hs ht
    | tmul b m =>
      rw [Module.Dual.baseChangeEvaluation_tmul_eq_smul, LinearMap.smul_comp]
      -- `m ∘ₗ p` is the smooth linear form fixed by `K` that restricts to `m` on `V^K`.
      let f := (ρ.smoothDualInvariantsEquiv K hK).symm m
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨f.val.val, f.val.property, ?_⟩)
      ext v
      simp [f, p, σ]
  · rintro _ ⟨l, hl, rfl⟩
    exact baseChange_mem_smoothVectors_dual B hl

end Representation
