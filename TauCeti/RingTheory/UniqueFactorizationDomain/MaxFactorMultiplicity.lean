/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Maximum irreducible-factor multiplicity

`UniqueFactorizationMonoid.maxFactorMultiplicity a` is the largest count of an irreducible
factor in `normalizedFactors a`, with value zero for zero and units. For a nonzero nonunit,
it is the greatest exponent `m` such that an irreducible `p` satisfies `p ^ m ∣ a`.

For a polynomial over a field, this counts repeated irreducible factors, rather than repeated
factor degrees. In ramified reduction, it bounds the number of distinct integral roots that can
reduce to the same residue root, and hence the size of equal-part blocks in the comparison
between factor degrees and Frobenius cycle lengths.

The motivating application is Bary-Soroker, Koukoulopoulos and Kozma,
*Irreducibility of random polynomials: general measures*, §11.2, Lemma 11.3.
The construction uses Mathlib's normalized factors and multiplicity API and works in any
normalized unique factorization monoid.
-/

public section

namespace UniqueFactorizationMonoid

variable {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
  [UniqueFactorizationMonoid R]

/-- The largest multiplicity of a normalized irreducible factor of `a`.
The empty supremum is zero, so zero and units have value zero. -/
noncomputable def maxFactorMultiplicity (a : R) : ℕ := by
  classical
  exact (normalizedFactors a).toFinset.sup fun p => (normalizedFactors a).count p

/-- The defining finite supremum for the maximum factor multiplicity. -/
theorem maxFactorMultiplicity_def [DecidableEq R] (a : R) :
    maxFactorMultiplicity a =
      (normalizedFactors a).toFinset.sup (fun p => (normalizedFactors a).count p) := by
  cases Subsingleton.elim (inferInstance : DecidableEq R) (Classical.typeDecidableEq R)
  rfl

/-- Zero has no normalized factors, hence maximum factor multiplicity zero. -/
@[simp]
theorem maxFactorMultiplicity_zero : maxFactorMultiplicity (0 : R) = 0 := by
  classical
  simp [maxFactorMultiplicity_def]

/-- Units have no normalized factors, hence maximum factor multiplicity zero. -/
theorem maxFactorMultiplicity_of_isUnit {a : R} (ha : IsUnit a) :
    maxFactorMultiplicity a = 0 := by
  classical
  simp [maxFactorMultiplicity_def, normalizedFactors_of_isUnit ha]

/-- One has maximum factor multiplicity zero. -/
@[simp]
theorem maxFactorMultiplicity_one : maxFactorMultiplicity (1 : R) = 0 :=
  maxFactorMultiplicity_of_isUnit isUnit_one

/-- Every factor count is bounded by the maximum, including counts of absent factors. -/
theorem count_normalizedFactors_le_maxFactorMultiplicity [DecidableEq R] (a p : R) :
    (normalizedFactors a).count p ≤ maxFactorMultiplicity a := by
  by_cases hp : p ∈ normalizedFactors a
  · rw [maxFactorMultiplicity_def]
    exact Finset.le_sup (f := fun p => (normalizedFactors a).count p)
      (Multiset.mem_toFinset.mpr hp)
  · simp [Multiset.count_eq_zero_of_notMem hp]

/-- Bounding the maximum is equivalent to bounding every occurring factor count. -/
theorem maxFactorMultiplicity_le_iff [DecidableEq R] {a : R} {m : ℕ} :
    maxFactorMultiplicity a ≤ m ↔
      ∀ p ∈ normalizedFactors a, (normalizedFactors a).count p ≤ m := by
  simp [maxFactorMultiplicity_def, Finset.sup_le_iff]

/-- For a nonzero nonunit, some occurring irreducible factor attains the maximum count. -/
theorem exists_count_eq_maxFactorMultiplicity [DecidableEq R] {a : R}
    (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ p ∈ normalizedFactors a, (normalizedFactors a).count p = maxFactorMultiplicity a := by
  obtain ⟨p, hp⟩ := exists_mem_normalizedFactors ha hu
  obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_sup (normalizedFactors a).toFinset
    ⟨p, Multiset.mem_toFinset.mpr hp⟩ (fun q => (normalizedFactors a).count q)
  exact ⟨q, Multiset.mem_toFinset.mp hq, by rw [maxFactorMultiplicity_def]; exact heq.symm⟩

/-- A nonzero nonunit has positive maximum factor multiplicity. -/
theorem maxFactorMultiplicity_pos {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    0 < maxFactorMultiplicity a := by
  classical
  obtain ⟨p, hp⟩ := exists_mem_normalizedFactors ha hu
  exact (Multiset.count_pos.mpr hp).trans_le
    (count_normalizedFactors_le_maxFactorMultiplicity a p)

/-- Maximum factor multiplicity vanishes exactly at zero and units. -/
@[simp]
theorem maxFactorMultiplicity_eq_zero_iff {a : R} :
    maxFactorMultiplicity a = 0 ↔ a = 0 ∨ IsUnit a := by
  constructor
  · intro h
    by_contra hn
    simp only [not_or] at hn
    exact (maxFactorMultiplicity_pos hn.1 hn.2).ne' h
  · rintro (rfl | hu)
    · exact maxFactorMultiplicity_zero
    · exact maxFactorMultiplicity_of_isUnit hu

/-- For a nonzero element, maximum factor multiplicity at most one means squarefreeness.
This form also includes units. -/
theorem maxFactorMultiplicity_le_one_iff {a : R} (ha : a ≠ 0) :
    maxFactorMultiplicity a ≤ 1 ↔ Squarefree a := by
  classical
  rw [squarefree_iff_nodup_normalizedFactors ha, Multiset.nodup_iff_count_le_one]
  exact ⟨fun h p => (count_normalizedFactors_le_maxFactorMultiplicity a p).trans h,
    fun h => maxFactorMultiplicity_le_iff.mpr fun p _ => h p⟩

/-- For a nonunit, maximum factor multiplicity one means squarefreeness. Both sides fail at zero. -/
theorem maxFactorMultiplicity_eq_one_iff {a : R} (hu : ¬ IsUnit a) :
    maxFactorMultiplicity a = 1 ↔ Squarefree a := by
  obtain rfl | ha := eq_or_ne a 0
  · have : Nontrivial R := ⟨0, 1, fun h ↦ hu (isUnit_zero_iff.mpr h)⟩
    simp
  rw [← maxFactorMultiplicity_le_one_iff ha]
  have := maxFactorMultiplicity_pos ha hu
  omega

/-- Every irreducible prime-power divisor of a nonzero element has exponent at most the
maximum factor multiplicity. -/
theorem le_maxFactorMultiplicity_of_pow_dvd {a p : R} (ha : a ≠ 0)
    (hp : Irreducible p) {m : ℕ} (hm : p ^ m ∣ a) : m ≤ maxFactorMultiplicity a := by
  classical
  have hfin := FiniteMultiplicity.of_not_isUnit hp.not_isUnit ha
  have hle := hfin.pow_dvd_iff_le_multiplicity.mp hm
  rw [multiplicity_eq_count_normalizedFactors hp] at hle
  exact hle.trans (count_normalizedFactors_le_maxFactorMultiplicity a (normalize p))

/-- For a nonzero nonunit, an irreducible factor raised to the maximum exponent divides it. -/
theorem exists_irreducible_pow_maxFactorMultiplicity_dvd {a : R}
    (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ p : R, Irreducible p ∧ p ^ maxFactorMultiplicity a ∣ a := by
  classical
  obtain ⟨p, hp, hcount⟩ := exists_count_eq_maxFactorMultiplicity ha hu
  have hirr := irreducible_of_normalized_factor p hp
  refine ⟨p, hirr, ?_⟩
  have hmult : multiplicity p a = maxFactorMultiplicity a := by
    rw [multiplicity_eq_count_normalizedFactors hirr, normalize_normalized_factor p hp, hcount]
  rw [← hmult]
  exact pow_multiplicity_dvd p a

/-- For a nonzero nonunit, the maximum factor multiplicity is the greatest exponent of an
irreducible prime power dividing the element. -/
theorem isGreatest_pow_dvd_maxFactorMultiplicity {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    IsGreatest {m : ℕ | ∃ p : R, Irreducible p ∧ p ^ m ∣ a} (maxFactorMultiplicity a) := by
  refine ⟨exists_irreducible_pow_maxFactorMultiplicity_dvd ha hu, ?_⟩
  rintro m ⟨p, hp, hm⟩
  exact le_maxFactorMultiplicity_of_pow_dvd ha hp hm

/-- A power of an irreducible element has maximum factor multiplicity equal to its exponent,
including exponent zero. -/
theorem maxFactorMultiplicity_pow_of_irreducible {p : R} (hp : Irreducible p) (m : ℕ) :
    maxFactorMultiplicity (p ^ m) = m := by
  classical
  apply le_antisymm
  · rw [maxFactorMultiplicity_le_iff]
    intro q hq
    rw [hp.normalizedFactors_pow] at hq ⊢
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hq
    simp
  · exact le_maxFactorMultiplicity_of_pow_dvd (pow_ne_zero _ hp.ne_zero) hp dvd_rfl

end UniqueFactorizationMonoid
