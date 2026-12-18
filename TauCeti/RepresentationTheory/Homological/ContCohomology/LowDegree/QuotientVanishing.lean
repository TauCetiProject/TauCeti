/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Procyclic
import TauCeti.Algebra.Group.Action.ScalarAction

/-!
# Procyclic cohomology with a nontrivial scalar quotient

For a surjective equivariant quotient of two coefficient groups, invertibility of a
generator-minus-identity on the kernel and quotient implies invertibility on the full
coefficient group. A scalar on the quotient whose difference with one is a unit gives the quotient
invertibility. In a topologically cyclic group the resulting invertibility on
the full coefficients gives simultaneous vanishing of degree-zero and first continuous
cohomology.

This is the nontrivial-twist half of the split normalized-trace reduction in Tate's cyclotomic
Banach calculation. The statements also apply to equivariant quotient maps without a chosen
equivariant section.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.3.
-/

public section

namespace TauCeti.ContCohomology

section Algebraic

variable {G M : Type*} [Monoid G] [AddCommGroup M] [DistribMulAction G M]

/-- Injectivity of a generator difference already forces the degree-zero invariants
to be zero. -/
theorem H0_eq_bot_of_injective_smul_sub (g : G)
    (hg : Function.Injective fun m : M ↦ g • m - m) : H0 G M = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro m hm
  have h := (FixedPoints.mem_addSubgroup G M m).mp hm g
  apply hg
  simp [h]

end Algebraic

section Continuous

variable {G M N : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction G M] [ContinuousSMul G M]
  [AddCommGroup N] [DistribMulAction G N]

/-- A topological generator acting invertibly by its difference with the identity
on the kernel and quotient forces both first continuous cohomology and invariants
to vanish. -/
theorem H0_eq_bot_and_subsingleton_H1_of_bijective_smul_sub_of_quotient {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G)) (f : M →+[G] N)
    (hf : Function.Surjective f)
    (hker : ∀ x : M, f x = 0 → ∃! y : M, f y = 0 ∧ g • y - y = x)
    (hN : Function.Bijective fun n : N ↦ g • n - n) :
    H0 G M = ⊥ ∧ Subsingleton (H1 G M) := by
  have h := bijective_smul_sub_of_quotient g f hf hker hN
  exact ⟨H0_eq_bot_of_injective_smul_sub g h.1,
    subsingleton_H1_of_dense_zpowers_of_surjective hg h.2⟩

variable {R : Type*} [Ring R] [Module R N]

/-- If the retained quotient is acted on by a scalar whose difference with one is a unit and the
generator difference is invertible on the kernel, both low-degree continuous
cohomology groups vanish. -/
theorem H0_eq_bot_and_subsingleton_H1_of_isUnit_sub_one_of_quotient {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G)) (f : M →+[G] N)
    (hf : Function.Surjective f)
    (hker : ∀ x : M, f x = 0 → ∃! y : M, f y = 0 ∧ g • y - y = x)
    (a : R) (ha : IsUnit (a - 1)) (hscalar : ∀ n : N, g • n = a • n) :
    H0 G M = ⊥ ∧ Subsingleton (H1 G M) :=
  H0_eq_bot_and_subsingleton_H1_of_bijective_smul_sub_of_quotient hg f hf hker
    (TauCeti.bijective_smul_sub_of_smul_eq hscalar ha)

end Continuous

end TauCeti.ContCohomology
