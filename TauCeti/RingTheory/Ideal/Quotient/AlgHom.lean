/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Maximal ideals as kernels of maps into an algebraically closed field

Every maximal ideal of a commutative algebra over a field `k` with residue field integral over `k`
is the kernel of a `k`-algebra homomorphism into any algebraically closed extension of `k`
(`Ideal.IsMaximal.exists_algHom_ker_eq`). Applied to a maximal ideal containing a nonunit
`x - y`, it gives a homomorphism taking equal values at `x` and `y`
(`TauCeti.exists_algHom_apply_eq_of_sub_mem_nonunits`).

## References

* The Stacks Project, [Tag 09GU](https://stacks.math.columbia.edu/tag/09GU), for embeddings of
  algebraic field extensions into an algebraic closure.
-/

public section

/-- A maximal ideal `m` of a commutative algebra over a field `k`, with `A ⧸ m` integral over `k`,
is the kernel of a `k`-algebra homomorphism into any algebraically closed extension `K` of `k`. -/
theorem Ideal.IsMaximal.exists_algHom_ker_eq (k K : Type*) {A : Type*} [Field k] [Field K]
    [IsAlgClosed K] [Algebra k K] [CommRing A] [Algebra k A] {m : Ideal A}
    [Algebra.IsIntegral k (A ⧸ m)] (hm : m.IsMaximal) : ∃ χ : A →ₐ[k] K, RingHom.ker χ = m := by
  let := Ideal.Quotient.field m
  refine ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[k] K).comp (Ideal.Quotient.mkₐ k m), ?_⟩
  rw [← RingHom.ker_coe_toRingHom, AlgHom.comp_toRingHom,
    RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.Quotient.mkₐ_ker]

namespace TauCeti

/-- In a commutative algebra `A` over a field `k` whose residue fields at maximal ideals are
integral over `k`, if `x - y` is a nonunit then some `k`-algebra homomorphism into an
algebraically closed extension `K` of `k` takes the same value at `x` and at `y`. -/
theorem exists_algHom_apply_eq_of_sub_mem_nonunits {k : Type*} (K : Type*) {A : Type*} [Field k]
    [Field K] [IsAlgClosed K] [Algebra k K] [CommRing A] [Algebra k A]
    (hA : ∀ m : Ideal A, m.IsMaximal → Algebra.IsIntegral k (A ⧸ m)) {x y : A}
    (h : x - y ∈ nonunits A) : ∃ χ : A →ₐ[k] K, χ x = χ y := by
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits h
  have := hA m hm
  obtain ⟨χ, hχ⟩ := hm.exists_algHom_ker_eq k K
  exact ⟨χ, (RingHom.sub_mem_ker_iff χ).mp (hχ ▸ hmem)⟩

end TauCeti
