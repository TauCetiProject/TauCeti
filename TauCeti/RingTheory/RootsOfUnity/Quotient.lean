/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# The power comparison for roots of unity

Over a separably closed field, for positive n and m dividing n, the power map from
μ_n to μ_m has kernel the subgroup of m-th powers (ker_rootsOfUnityPowOfDvd).
The resulting rootsOfUnityQuotientPowEquiv is compatible with successive divisibilities.
When m² divides n, the inclusion of μ_m has trivial image in this quotient
(rootsOfUnityPowOfDvd_inclusion).

## References

* P. Scholze, *Étale cohomology of diamonds*, Theorem 24.1 and its proof, p. 152,
  for the Tate twist in the normalization of the trace.
* Tau Ceti, rootsOfUnityPowOfDvd_surjective and rootsOfUnityPowOfDvd_comp.
-/

public section

namespace TauCeti

/-- If m divides n / m, the power map after inclusion of μ_m into μ_n is trivial.
This applies in particular to m = 2 and n = 4. -/
@[simp]
theorem rootsOfUnityPowOfDvd_inclusion {k : Type*} [CommMonoid k] {m n : ℕ}
    (h : m ∣ n) (hd : m ∣ n / m)
    (ζ : rootsOfUnity m k) :
    rootsOfUnityPowOfDvd h (Subgroup.inclusion (rootsOfUnity_le_of_dvd h) ζ) = 1 := by
  rw [← MonoidHom.mem_ker, mem_ker_rootsOfUnityPowOfDvd_iff]
  obtain ⟨a, ha⟩ := hd
  rw [ha, pow_mul, Subgroup.coe_inclusion, (mem_rootsOfUnity _ _).mp ζ.property, one_pow]

variable {k : Type*} [Field k] [IsSepClosed k] {m n : ℕ} [NeZero n]

/-- Over a separably closed field, for m dividing positive n, the kernel of the power
transition consists of the m-th powers of n-th roots of unity. -/
theorem ker_rootsOfUnityPowOfDvd (h : m ∣ n) :
    (rootsOfUnityPowOfDvd (M := k) h).ker =
      (powMonoidHom m : rootsOfUnity n k →* rootsOfUnity n k).range := by
  ext ζ
  rw [mem_ker_rootsOfUnityPowOfDvd_iff, MonoidHom.mem_range]
  constructor
  · intro hz
    have hd : n / m ∣ n := ⟨m, (Nat.div_mul_cancel h).symm⟩
    obtain ⟨η, he⟩ := rootsOfUnityPowOfDvd_surjective k hd
      ⟨ζ, (mem_rootsOfUnity _ _).mpr hz⟩
    refine ⟨η, Subtype.ext ?_⟩
    have he' := congrArg Subtype.val he
    simpa only [coe_rootsOfUnityPowOfDvd_apply, Nat.div_div_self h (NeZero.ne n),
      powMonoidHom_apply, SubmonoidClass.coe_pow] using he'
  · rintro ⟨η, rfl⟩
    rw [powMonoidHom_apply, SubmonoidClass.coe_pow, ← pow_mul, Nat.mul_div_cancel' h]
    exact (mem_rootsOfUnity _ _).mp η.property

/-- For m dividing positive n over a separably closed field, the power map identifies
the quotient of μ_n by its m-th powers with μ_m. -/
noncomputable def rootsOfUnityQuotientPowEquiv (h : m ∣ n) :
    (rootsOfUnity n k ⧸ (powMonoidHom m).range) ≃* rootsOfUnity m k :=
  (QuotientGroup.quotientMulEquivOfEq (ker_rootsOfUnityPowOfDvd h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (rootsOfUnityPowOfDvd_surjective k h))

/-- The comparison sends the class of a root to its (n / m)-th power. -/
@[simp]
theorem rootsOfUnityQuotientPowEquiv_mk (h : m ∣ n) (ζ : rootsOfUnity n k) :
    rootsOfUnityQuotientPowEquiv h (QuotientGroup.mk ζ) = rootsOfUnityPowOfDvd h ζ := by
  simp [rootsOfUnityQuotientPowEquiv]

/-- For successive divisibilities of positive orders, the comparison through the intermediate
order agrees with the direct comparison on every representative. -/
theorem rootsOfUnityQuotientPowEquiv_comp {l : ℕ} [NeZero m] (h₁ : l ∣ m) (h₂ : m ∣ n)
    (ζ : rootsOfUnity n k) :
    rootsOfUnityQuotientPowEquiv h₁
      (QuotientGroup.mk (rootsOfUnityQuotientPowEquiv h₂ (QuotientGroup.mk ζ))) =
    rootsOfUnityQuotientPowEquiv (h₁.trans h₂) (QuotientGroup.mk ζ) := by
  simp only [rootsOfUnityQuotientPowEquiv_mk, ← MonoidHom.comp_apply, rootsOfUnityPowOfDvd_comp]

/-- In characteristic different from two, inclusion followed by comparison fails to
fix the root minus one of order two. -/
theorem rootsOfUnityQuotientPowEquiv_mk_inclusion_ne (hc : ringChar k ≠ 2) :
    ∃ ζ : rootsOfUnity 2 k,
      rootsOfUnityQuotientPowEquiv (by decide : 2 ∣ 4)
        (QuotientGroup.mk (Subgroup.inclusion (rootsOfUnity_le_of_dvd (by decide)) ζ)) ≠ ζ := by
  let ζ : rootsOfUnity 2 k := ⟨-1, (mem_rootsOfUnity' _ _).mpr (by simp)⟩
  refine ⟨ζ, ?_⟩
  rw [rootsOfUnityQuotientPowEquiv_mk, rootsOfUnityPowOfDvd_inclusion _ (by decide)]
  intro he
  exact Ring.neg_one_ne_one_of_char_ne_two hc
    (congrArg (fun x : rootsOfUnity 2 k => ((x : kˣ) : k)) he.symm)

end TauCeti
