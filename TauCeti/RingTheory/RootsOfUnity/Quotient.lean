/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The power comparison for roots of unity

Over a separably closed field, for positive n and m dividing n, the power map from
μ_n to μ_m has kernel the subgroup of m-th powers (ker_rootsOfUnityPowOfDvd).
The comparison and its inverse compute on representatives.
When m² divides n, the inclusion of μ_m has trivial image under the comparison
(rootsOfUnityPowOfDvd_inclusion).

## References

* P. Scholze, *Étale cohomology of diamonds*, Theorem 24.1 and its proof, p. 152,
  for the Tate twist in the normalization of the trace.
* Tau Ceti, rootsOfUnityPowOfDvd_surjective and rootsOfUnityPowOfDvd_comp.
-/

public section

namespace TauCeti

variable {k : Type*} [Field k] [IsSepClosed k] {m n : ℕ} [NeZero n]

/-- For m dividing positive n over a separably closed field, the power map identifies
the quotient of μ_n by its m-th powers with μ_m. -/
noncomputable def rootsOfUnityQuotientPowEquiv (h : m ∣ n) :
    (rootsOfUnity n k ⧸ (powMonoidHom m).range) ≃* rootsOfUnity m k :=
  QuotientGroup.liftEquiv _ (rootsOfUnityPowOfDvd_surjective k h)
    (ker_rootsOfUnityPowOfDvd h).symm

/-- The comparison sends the class of a root to its (n / m)-th power. -/
@[simp]
theorem rootsOfUnityQuotientPowEquiv_mk (h : m ∣ n) (ζ : rootsOfUnity n k) :
    rootsOfUnityQuotientPowEquiv h (QuotientGroup.mk ζ) = rootsOfUnityPowOfDvd h ζ := by
  exact QuotientGroup.liftEquiv_mk _ (rootsOfUnityPowOfDvd_surjective k h)
    (ker_rootsOfUnityPowOfDvd h).symm ζ

/-- The inverse sends the power of a root back to its class. -/
@[simp]
theorem rootsOfUnityQuotientPowEquiv_symm_apply (h : m ∣ n) (ζ : rootsOfUnity n k) :
    (rootsOfUnityQuotientPowEquiv h).symm (rootsOfUnityPowOfDvd h ζ) = QuotientGroup.mk ζ :=
  (MulEquiv.symm_apply_eq _).mpr (rootsOfUnityQuotientPowEquiv_mk h ζ).symm

/-- In characteristic different from two, inclusion followed by comparison is not
the identity on the second roots of unity. -/
theorem exists_rootsOfUnityQuotientPowEquiv_mk_inclusion_ne_self (hc : ringChar k ≠ 2) :
    ∃ ζ : rootsOfUnity 2 k,
      rootsOfUnityQuotientPowEquiv (by decide : 2 ∣ 4)
        (QuotientGroup.mk (Subgroup.inclusion (rootsOfUnity_le_of_dvd (by decide)) ζ)) ≠ ζ := by
  refine ⟨negOneRootsOfUnity, ?_⟩
  rw [rootsOfUnityQuotientPowEquiv_mk, rootsOfUnityPowOfDvd_inclusion _ (by decide)]
  exact Ne.symm (negOneRootsOfUnity_eq_one_iff.not.2 (Ring.two_ne_zero hc))

end TauCeti
