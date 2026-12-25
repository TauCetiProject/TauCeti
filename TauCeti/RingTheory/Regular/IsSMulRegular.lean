/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Artinian.Module

/-!
# Regularity on quotients by divisible and Artinian submodules

Let `R` be a commutative ring and `r : R`. If multiplication by `r` is injective on an `R`-module
`M` and a submodule `P` is `r`-divisible, that is `P ≤ r • P`, then multiplication by `r` stays
injective on `M ⧸ P`. The divisibility of `P` cannot be dropped: `ℤ ⊆ ℚ` is not `p`-divisible,
and `ℚ ⧸ ℤ` has nonzero `p`-torsion. A divisible submodule of this kind is `⋂ₙ rⁿ M`: if `r`
is regular on `M`, then `r (⋂ₙ rⁿ M) = ⋂ₙ rⁿ M`. For the divisibility of `⋂ₙ rⁿ M`, it is enough
that the `r`-power torsion of `M` is bounded.

Over an arbitrary ring `R`, a central element `a` that is regular on `M` also stays regular on
`M ⧸ N` whenever `N` is Artinian: the restriction of `a • ·` to `N` is an injective endomorphism
of an Artinian module, hence surjective (`a • N = N`).

For `R = ℤ` the divisible-submodule criterion passes the unique divisibility of a tensor power of
the multiplicative group of an algebraically closed field to its quotient by a divisible group of
relations, as in the unique divisibility of its Milnor K-groups in degrees at least two.

## Main results

* `IsSMulRegular.quotient_of_le_smul`: multiplication by `r` stays injective on the quotient by
  an `r`-divisible submodule.
* `Submodule.iInf_pow_smul_top_le_smul_of_bounded_torsion`: `⋂ₙ rⁿ M` is divisible by `r` if the
  `r`-power torsion of `M` is bounded.
* `IsSMulRegular.smul_iInf_pow_smul_top`: for regular `r`, `⋂ₙ rⁿ M` is divisible by `r`.
* `IsSMulRegular.quotient_of_isArtinian`: a central scalar regular on `M` stays regular on the
  quotient by an Artinian submodule.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Proposition 6.4.1 and Exercise 7.3.
-/

public section

section CommRing

open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : R}

/-- If multiplication by `r` is injective on `M` and the submodule `P` is `r`-divisible, that is
`P ≤ r • P`, then multiplication by `r` is injective on `M ⧸ P`. -/
theorem IsSMulRegular.quotient_of_le_smul (h : IsSMulRegular M r) {P : Submodule R M}
    (hP : P ≤ r • P) : IsSMulRegular (M ⧸ P) r :=
  (h.isSMulRegular_on_quot_iff_smul_top_inf_eq_smul P).2 (inf_le_right.trans hP)

/-- If the `r`-power torsion of `M` stabilizes at exponent `k`, then `⋂ₙ rⁿ M` is divisible by `r`:
every element of `⋂ₙ rⁿ M` is `r` times an element of `⋂ₙ rⁿ M`. -/
theorem Submodule.iInf_pow_smul_top_le_smul_of_bounded_torsion {k : ℕ}
    (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0) :
    ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R M) ≤ r • ⨅ n : ℕ, r ^ n • ⊤ := by
  intro x hx
  have hdiv (n : ℕ) : ∃ y : M, r ^ n • y = x := by
    simpa [mem_smul_pointwise_iff_exists] using (mem_iInf _).1 hx n
  -- If `x = r ^ (k + 1) y`, then `r ^ k y` is again divisible by all powers of `r`.
  obtain ⟨y, hy⟩ := hdiv (k + 1)
  refine (mem_smul_pointwise_iff_exists _ _ _).2
    ⟨r ^ k • y, (mem_iInf _).2 fun n ↦ ?_, by rw [← hy, ← mul_smul, pow_succ']⟩
  obtain ⟨z, hz⟩ := hdiv (k + 1 + n)
  have h := ht (y - r ^ n • z) (by rw [smul_sub, hy, ← mul_smul, ← pow_add, hz, sub_self])
  rw [smul_sub, sub_eq_zero, smul_comm] at h
  exact (mem_smul_pointwise_iff_exists _ _ _).2 ⟨_, mem_top, h.symm⟩

open Submodule in
/-- **`⋂ₙ rⁿ M` is divisible by `r`.** If `r` is regular on `M`, every element of `⋂ₙ rⁿ M` is
`r` times an element of `⋂ₙ rⁿ M`. -/
theorem IsSMulRegular.smul_iInf_pow_smul_top (hM : IsSMulRegular M r) :
    r • ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R M) = ⨅ n : ℕ, r ^ n • ⊤ := by
  refine le_antisymm (fun x hx ↦ ?_) <|
    iInf_pow_smul_top_le_smul_of_bounded_torsion (k := 0) fun x hx ↦ by
      simpa using hM.right_eq_zero_of_smul (by simpa using hx)
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
  refine (mem_iInf _).mpr fun n ↦ ?_
  obtain ⟨z, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp ((mem_iInf _).mp hy n)
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨r • z, trivial, smul_comm _ _ _⟩

end CommRing

section Artinian

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A central scalar that is regular on `M` stays regular on the quotient by an Artinian
submodule. -/
theorem IsSMulRegular.quotient_of_isArtinian {a : R} (h : IsSMulRegular M a)
    (hcentral : a ∈ Set.center R) (N : Submodule R M) [IsArtinian R N] :
    IsSMulRegular (M ⧸ N) a := by
  have hf : N ≤ N.comap (Module.End.smulLeft a hcentral) := fun x hx ↦ N.smul_mem a hx
  -- `IsSMulRegular M a` unfolds to injectivity of `a • ·`, which is `⇑(smulLeft a hcentral)`.
  have hinj := N.injective_mapQ_of_injective _ hf h
  refine fun x y hxy ↦ hinj ?_
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  simpa [Submodule.mapQ_apply, Module.End.smulLeft_apply, ← Submodule.Quotient.mk_smul] using hxy

end Artinian
