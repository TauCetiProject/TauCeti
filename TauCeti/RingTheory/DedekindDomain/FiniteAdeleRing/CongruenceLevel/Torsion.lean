/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel

/-!
# Principal congruence levels fix torsion

For a Dedekind domain `R` with fraction field `K` and `a ≠ 0` in `R`, the principal congruence
level `K(a) = IsDedekindDomain.FiniteAdeleRing.principalLevel K ι (Ideal.span {a})` of
`GL_n(𝔸_f)` consists of the integral matrices `g` (in `GL_n(Ô)`) that move every vector `y` with
`a y` integral by an integral vector: `g` acts trivially on the `a`-torsion of `(𝔸_f / Ô)ⁿ`.
Testing on the vectors `a⁻¹ e_j` shows that `g - 1` has entries in `a Ô`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_span_singleton_iff`: `g ∈ K(a)` exactly
  when `g ∈ GL_n(Ô)` and `g y - y` is integral whenever `a y` is.

## Provenance

Adapted from `New.Variety.mem_levelGU_of_torsionClass_mulVec_eq` and
`New.Variety.torsionClass_mulVec_eq_of_mem_levelGU` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The principal level of `a` fixes the `a`-torsion.** For `a ≠ 0` in `R`, a matrix
`g ∈ GL_n(𝔸_f)` lies in `K(a)` exactly when it lies in `GL_n(Ô)` and `g y - y` is integral for
every `y` with `a y` integral. -/
theorem mem_principalLevel_span_singleton_iff {a : R} (ha : a ≠ 0) {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι (Ideal.span {a}) ↔ g ∈ (integralGL K ι).range ∧
      ∀ y : ι → 𝔸ᶠ[R, K], (∀ j, algebraMap R 𝔸ᶠ[R, K] a * y j ∈ integralAdeles R K) →
        ∀ i, ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i ∈ integralAdeles R K := by
  rw [mem_principalLevel_iff, mem_range_integralGL_iff, completedIdeal_span_singleton]
  have hdiff (y : ι → 𝔸ᶠ[R, K]) (i : ι) : ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i =
      ∑ j, ((g : Matrix ι ι 𝔸ᶠ[R, K]) i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) * y j := by
    change _ = ((g - 1 : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i
    rw [sub_mulVec, one_mulVec]
    rfl
  constructor
  · rintro ⟨hg, hginv, hcong⟩
    refine ⟨⟨hg, hginv⟩, fun y hy i ↦ ?_⟩
    rw [hdiff]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hcong i j)
    have hc' : (g : Matrix ι ι 𝔸ᶠ[R, K]) i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j =
        (c : 𝔸ᶠ[R, K]) * algebraMap R 𝔸ᶠ[R, K] a := by
      have := congrArg Subtype.val hc
      simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap] at this
      rw [this]
      rcases eq_or_ne i j with rfl | hij <;> simp [one_apply_eq, one_apply_ne, *]
    rw [hc', mul_assoc]
    exact Subalgebra.mul_mem _ c.prop (hy j)
  · rintro ⟨⟨hg, hginv⟩, hfix⟩
    refine ⟨hg, hginv, fun i j ↦ ?_⟩
    have hunit : IsUnit (algebraMap R 𝔸ᶠ[R, K] a) := by
      rw [IsScalarTower.algebraMap_apply R K]
      exact (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha)).map _
    let u := hunit.unit
    have h1 := hfix (Pi.single j (↑u⁻¹ : 𝔸ᶠ[R, K])) (fun k ↦ by
      by_cases hk : k = j
      · subst hk
        simp only [Pi.single_eq_same]
        rw [show algebraMap R 𝔸ᶠ[R, K] a = u from rfl, Units.mul_inv]
        exact Subalgebra.one_mem _
      · simp [hk]) i
    rw [hdiff] at h1
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, h1⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap]
    rw [mul_assoc, show algebraMap R 𝔸ᶠ[R, K] a = u from rfl, Units.inv_mul, mul_one]
    rcases eq_or_ne i j with rfl | hij <;> simp [one_apply_eq, one_apply_ne, *]

end IsDedekindDomain.FiniteAdeleRing
