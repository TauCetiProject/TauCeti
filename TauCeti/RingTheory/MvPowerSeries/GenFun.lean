/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# The generating function of a set of vectors

A set `G` of vectors `γ : σ → ℕ` has the generating function `∑_{γ ∈ G} x^γ`, the power series
whose coefficient at an exponent is `1` if the exponent lies in `G` and `0` otherwise. This is the
form in which the lattice points of cones and the solutions of linear Diophantine systems are
enumerated.

Disjoint unions of sets become sums of generating functions. If every vector of `A + B` is a sum
`a + b` in only one way, then the generating function of `A + B` is the product of those of `A` and
`B`. In particular, if the natural combinations of finitely many vectors `α k` in finitely many
variables are pairwise different, then the generating function of the set of these combinations is
the inverse of `∏ₖ (1 - x^(α k))` over a commutative ring. Translating a set `G` by all natural
combinations of the `α k`, with all the resulting vectors different, divides its generating
function by `∏ₖ (1 - x^(α k))`.

## Main definitions

* `MvPowerSeries.genFun R G`: the generating function `∑_{γ ∈ G} x^γ` over the semiring `R`.

## Main results

* `MvPowerSeries.coeff_genFun`: its coefficients.
* `MvPowerSeries.mem_of_coeff_genFun_ne_zero`: the exponents of its nonzero coefficients lie in the
  set.
* `MvPowerSeries.genFun_injective`: for finitely many variables and over a nontrivial semiring, it
  determines the set.
* `MvPowerSeries.genFun_coe_finset`: for a finite set of vectors in finitely many variables, it is a
  sum of monomials.
* `MvPowerSeries.genFun_union`: the generating function of a disjoint union.
* `MvPowerSeries.genFun_add`: the generating function of a set of sums `a + b`.
* `MvPowerSeries.genFun_range_sum_nsmul_mul_prod_one_sub_monomial`: the generating function of the
  natural combinations of finitely many vectors, if these combinations are pairwise different.
* `MvPowerSeries.genFun_mul_prod_one_sub_monomial`: the generating function of a disjoint union of
  translates by the natural combinations of finitely many vectors.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
-/

public section

open Finset Function
open scoped Pointwise

namespace MvPowerSeries

variable {σ : Type*} (R : Type*)

section Semiring

variable [Semiring R]

open Classical in
/-- The generating function `∑_{γ ∈ G} x^γ` of a set `G` of vectors of natural numbers: the
coefficient at `d` is `1` if `d ∈ G` and `0` otherwise. -/
noncomputable def genFun (G : Set (σ → ℕ)) : MvPowerSeries σ R :=
  fun d => if ⇑d ∈ G then 1 else 0

variable {R}

@[simp]
theorem coeff_genFun (G : Set (σ → ℕ)) [DecidablePred (· ∈ G)] (d : σ →₀ ℕ) :
    coeff d (genFun R G) = if ⇑d ∈ G then 1 else 0 := by
  rw [coeff_apply, genFun]
  congr

/-- The exponents of the nonzero coefficients of the generating function of `G` lie in `G`. -/
theorem mem_of_coeff_genFun_ne_zero {G : Set (σ → ℕ)} {d : σ →₀ ℕ}
    (h : coeff d (genFun R G) ≠ 0) : ⇑d ∈ G := by
  classical
  exact by_contra fun hd => h (by rw [coeff_genFun, ite_eq_right hd])

variable (R) in
/-- **The generating function determines the set**, over a nontrivial semiring. The number of
variables must be finite, because the coefficients only see the finitely supported vectors. -/
theorem genFun_injective [Finite σ] [Nontrivial R] :
    Injective (genFun R : Set (σ → ℕ) → MvPowerSeries σ R) := by
  classical
  intro A B h
  ext γ
  have hγ := congrArg (coeff (Finsupp.equivFunOnFinite.symm γ)) h
  simp only [coeff_genFun, Finsupp.coe_equivFunOnFinite_symm] at hγ
  by_cases hA : γ ∈ A <;> by_cases hB : γ ∈ B <;> simp_all

/-- For finitely many variables and over a nontrivial semiring, two sets have the same generating
function exactly when they are equal. -/
@[simp]
theorem genFun_inj [Finite σ] [Nontrivial R] {A B : Set (σ → ℕ)} :
    genFun R A = genFun R B ↔ A = B :=
  (genFun_injective R).eq_iff

@[simp]
theorem genFun_empty : genFun R (∅ : Set (σ → ℕ)) = 0 := by
  classical
  ext d
  simp

/-- The generating function of the set containing only `γ` is the monomial `x^γ`. -/
@[simp]
theorem genFun_singleton_coe (γ : σ →₀ ℕ) :
    genFun R {(γ : σ → ℕ)} = monomial γ 1 := by
  classical
  ext d
  simp [coeff_monomial]

/-- The generating function of a disjoint union is the sum of the generating functions. -/
theorem genFun_union {A B : Set (σ → ℕ)} (h : Disjoint A B) :
    genFun R (A ∪ B) = genFun R A + genFun R B := by
  classical
  ext d
  by_cases hA : ⇑d ∈ A
  · simp [hA, h.notMem_of_mem_left hA]
  · simp [hA]

/-- **The generating function of a finite set**, for finitely many variables, is the sum of the
monomials of its elements. -/
theorem genFun_coe_finset [Finite σ] (s : Finset (σ → ℕ)) :
    genFun R (s : Set (σ → ℕ)) = ∑ γ ∈ s, monomial (Finsupp.equivFunOnFinite.symm γ) 1 := by
  classical
  ext d
  have hd : Finsupp.equivFunOnFinite d = ⇑d := funext (Finsupp.equivFunOnFinite_apply d)
  simp only [coeff_genFun, mem_coe, map_sum, coeff_monomial, Equiv.eq_symm_apply, hd, sum_ite_eq]

/-- **The generating function of a set of sums**: if every element of `A + B` is a sum `a + b` in
only one way, then its generating function is the product of those of `A` and `B`. -/
theorem genFun_add {A B : Set (σ → ℕ)}
    (h : Set.InjOn (fun p : (σ → ℕ) × (σ → ℕ) => p.1 + p.2) (A ×ˢ B)) :
    genFun R (A + B) = genFun R A * genFun R B := by
  classical
  ext d
  have hterm (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
      coeff p.1 (genFun R A) * coeff p.2 (genFun R B) =
        if ⇑p.1 ∈ A ∧ ⇑p.2 ∈ B then 1 else 0 := by
    by_cases h₁ : ⇑p.1 ∈ A <;> simp [h₁]
  rw [coeff_mul, coeff_genFun]
  simp only [hterm]
  split_ifs with hd
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 hd
    -- The summands of a finitely supported vector are finitely supported.
    have hle : a ≤ ⇑d ∧ b ≤ ⇑d := by simp [← hab]
    have hfin {c : σ → ℕ} (hc : c ≤ ⇑d) : (support c).Finite :=
      d.hasFiniteSupport.subset fun i hi hi' => hi (Nat.eq_zero_of_le_zero (hi' ▸ hc i))
    lift a to σ →₀ ℕ using hfin hle.1
    lift b to σ →₀ ℕ using hfin hle.2
    rw [sum_eq_single_of_mem (a, b) (by simpa using DFunLike.coe_injective hab),
      ite_eq_left ⟨ha, hb⟩]
    rintro ⟨u, v⟩ huv hne
    rw [mem_antidiagonal] at huv
    refine ite_eq_right fun ⟨hu, hv⟩ => hne ?_
    have := h (Set.mk_mem_prod hu hv) (Set.mk_mem_prod ha hb)
      (by simpa [← huv] using hab.symm)
    simpa using this
  · refine (sum_eq_zero fun p hp => ite_eq_right fun hAB => hd ?_).symm
    rw [mem_antidiagonal] at hp
    exact ⟨_, hAB.1, _, hAB.2, by simp [← hp]⟩

end Semiring

/-- **The generating function of the natural combinations** of finitely many vectors `αₖ` in
finitely many variables: if the combinations `∑ₖ aₖ αₖ`, for `a : κ → ℕ`, are pairwise different,
then the generating function of the set of all of them is the inverse of `∏ₖ (1 - x^(αₖ))`. -/
theorem genFun_range_sum_nsmul_mul_prod_one_sub_monomial [CommRing R] [Finite σ] {κ : Type*}
    [Fintype κ] {α : κ → σ → ℕ} (h : Injective fun a : κ → ℕ => ∑ k, a k • α k) :
    genFun R (Set.range fun a : κ → ℕ => ∑ k, a k • α k) *
      ∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) 1) = 1 := by
  classical
  have hα : LinearIndependent ℕ α :=
    Fintype.linearIndependent_iffₛ.2 fun _ _ hab => congrFun (h hab)
  have hα₀ (k : κ) : Finsupp.equivFunOnFinite.symm (α k) ≠ 0 := fun hk =>
    hα.ne_zero k (by simpa using congrArg (⇑· : (σ →₀ ℕ) → σ → ℕ) hk)
  refine (mul_prod_one_sub_monomial_eq_one_iff hα₀).2 fun t => ?_
  have hiff (m : κ → ℕ) : ∑ k, m k • Finsupp.equivFunOnFinite.symm (α k) = t ↔
      ∑ k, m k • α k = ⇑t := by
    rw [← DFunLike.coe_fn_eq]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finsupp.coe_equivFunOnFinite_symm]
  simp only [hiff, coeff_genFun]
  split_ifs with ht
  · obtain ⟨m, hm⟩ := ht
    have : Unique {m : κ → ℕ // ∑ k, m k • α k = ⇑t} :=
      ⟨⟨⟨m, hm⟩⟩, fun m' => Subtype.ext (h (m'.property.trans hm.symm))⟩
    simp
  · have : IsEmpty {m : κ → ℕ // ∑ k, m k • α k = ⇑t} := ⟨fun m => ht ⟨m, m.property⟩⟩
    simp

/-- **Translates by natural combinations**, for finitely many variables and finitely many vectors
`αₖ`: if the vectors `β + ∑ₖ aₖ αₖ`, for `β ∈ G` and `a : κ → ℕ`, are pairwise different, then the
generating function of the set of all of them is that of `G` divided by `∏ₖ (1 - x^(αₖ))`. -/
theorem genFun_mul_prod_one_sub_monomial [CommRing R] [Finite σ] {κ : Type*} [Fintype κ]
    {G : Set (σ → ℕ)} {α : κ → σ → ℕ}
    (h : Set.InjOn (fun p : (σ → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k) (G ×ˢ Set.univ)) :
    genFun R ((fun p : (σ → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k) '' (G ×ˢ Set.univ)) *
        ∏ k, (1 - monomial (Finsupp.equivFunOnFinite.symm (α k)) 1) = genFun R G := by
  obtain rfl | ⟨β, hβ⟩ := G.eq_empty_or_nonempty
  · simp
  have hinj : Injective fun a : κ → ℕ => ∑ k, a k • α k := fun a a' ha =>
    congrArg Prod.snd (h (Set.mk_mem_prod hβ (Set.mem_univ a))
      (Set.mk_mem_prod hβ (Set.mem_univ a')) (congrArg (β + ·) ha))
  have himage : (fun p : (σ → ℕ) × (κ → ℕ) => p.1 + ∑ k, p.2 k • α k) '' (G ×ˢ Set.univ) =
      G + Set.range fun a : κ → ℕ => ∑ k, a k • α k := by
    ext γ
    simp [Set.mem_add]
  rw [himage, genFun_add, mul_assoc, genFun_range_sum_nsmul_mul_prod_one_sub_monomial R hinj,
    mul_one]
  rintro ⟨β, _⟩ ⟨hβ, a, rfl⟩ ⟨β', _⟩ ⟨hβ', a', rfl⟩ hp
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
    (h (Set.mk_mem_prod hβ (Set.mem_univ a)) (Set.mk_mem_prod hβ' (Set.mem_univ a')) hp)
  rfl

end MvPowerSeries
