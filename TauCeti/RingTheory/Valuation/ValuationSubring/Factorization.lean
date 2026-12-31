/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Residue factorization for valuation subrings

Let `A` be a valuation subring of a field `K` with Archimedean value group.
`ValuationSubring.exists_dvd_pow_of_mem_maximalIdeal` shows that every nonzero element
of `A` divides a power of each element of its maximal ideal.

If the natural number `p` is nonzero in `K`, a map from `A` to a reduced semiring of
characteristic `p` kills the maximal ideal (`ValuationSubring.maximalIdeal_le_ker_of_charP`).
It therefore factors uniquely through the residue field
(`ValuationSubring.existsUnique_residueFieldLift_of_charP`).

## References

* Scholze and Weinstein, *Berkeley Lectures on p-adic Geometry*, Lemma 18.1.2 (geometric context).
* `Valuation.Integers.dvd_of_le` and `TauCeti.residueFieldLift`.
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K) [MulArchimedean A.ValueGroup]

/-- In a valuation subring with Archimedean value group, every nonzero element divides
a power of each element of the maximal ideal. -/
theorem exists_dvd_pow_of_mem_maximalIdeal {d x : A} (hd : d ≠ 0)
    (hx : x ∈ maximalIdeal A) : ∃ n : ℕ, d ∣ x ^ n := by
  have hd' : (d : K) ≠ 0 := fun h ↦ hd (A.subtype_injective (h.trans (map_zero A.subtype).symm))
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ((A.valuation_lt_one_iff x).mp hx)
    (Units.mk0 _ (A.valuation.ne_zero_iff.mpr hd'))
  refine ⟨n, (ValuationRing.integers A K).dvd_of_le ?_⟩
  rw [map_pow, Valuation.map_pow]
  exact hn.le

variable {p : ℕ}
variable {B : Type*} [Semiring B] [IsReduced B] [CharP B p]

/-- If `A` has Archimedean value group and `p` is nonzero in `K`, every map to a reduced
semiring of characteristic `p` kills the maximal ideal. -/
theorem maximalIdeal_le_ker_of_charP (hp : (p : K) ≠ 0) (f : A →+* B) :
    maximalIdeal A ≤ RingHom.ker f := by
  intro x hx
  have hp' : (p : A) ≠ 0 := fun h ↦ hp (by rw [← map_natCast A.subtype, h, map_zero])
  obtain ⟨n, y, hy⟩ := A.exists_dvd_pow_of_mem_maximalIdeal hp' hx
  apply RingHom.mem_ker.mpr
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow, hy]
  simp only [map_mul, map_natCast, CharP.cast_eq_zero B p, zero_mul]

/-- If `A` has Archimedean value group and `p` is nonzero in `K`, every map to a reduced
semiring of characteristic `p` factors uniquely through the residue field. -/
theorem existsUnique_residueFieldLift_of_charP (hp : (p : K) ≠ 0) (f : A →+* B) :
    ∃! g : ResidueField A →+* B, g.comp (residue A) = f := by
  have hk := A.maximalIdeal_le_ker_of_charP hp f
  have hcomp : (TauCeti.residueFieldLift f hk).comp (residue A) = f :=
    RingHom.ext (TauCeti.residueFieldLift_residue f hk)
  refine ⟨TauCeti.residueFieldLift f hk, hcomp, ?_⟩
  intro g hg
  exact (RingHom.cancel_right residue_surjective).mp (hg.trans hcomp.symm)

end ValuationSubring
