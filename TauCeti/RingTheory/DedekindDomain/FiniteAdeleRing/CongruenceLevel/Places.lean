/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal

/-!
# Testing an adelic principal level at selected places

For an integral ideal `N` represented by a finite idele `t`, membership in the principal level
`K(N)` can be tested in the valuation ring of each completion. At places where `t⁻¹` is integral,
the congruence condition is automatic once the matrix is integral. Thus if a set of places
contains the support of the level, reduction to those completions loses no congruence conditions.

This is the principal-level comparison in `New.Filling.mem_unitaryLevel_iff` from
`grh/src/New/Spanning/MainTerm/FillingLevel.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open Matrix
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At every finite place, a matrix of the principal level and its inverse are integral, and
its difference from the identity is divisible by the component of a generating finite idele.
Conversely, these local conditions imply membership in the principal level. -/
theorem mem_principalLevel_iff_forall_places {N : Ideal R} {t : 𝔸ᶠ[R, K]ˣ}
    (ht : (toFractionalIdeal t : FractionalIdeal R⁰ K) = N) {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔ ∀ (v : HeightOneSpectrum R) (i j : ι),
      (g.val i j) v ∈ v.adicCompletionIntegers K ∧
      (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K ∧
      ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
        v.adicCompletionIntegers K := by
  have hN : N ≠ ⊥ := by
    intro h
    exact (toFractionalIdeal t).ne_zero (by simp [ht, h])
  have ht' : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩ :=
    Units.ext (by simpa only [FractionalIdeal.coe_mk0] using ht)
  have hentry (i j : ι) (h : g.val i j ∈ integralAdeles R K) :
      (⟨_, h⟩ - (1 : Matrix ι ι (integralAdeles R K)) i j : integralAdeles R K) ∈
        completedIdeal K N ↔ ∀ v : HeightOneSpectrum R,
        ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
          v.adicCompletionIntegers K := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN, mem_finiteAdelicIdeal_iff t ht',
      mem_integralAdeles]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, mul_apply]
  rw [mem_principalLevel_iff]
  constructor
  · rintro ⟨h, hinv, hcong⟩ v i j
    exact ⟨(mem_integralAdeles.mp (h i j)) v, (mem_integralAdeles.mp (hinv i j)) v,
      (hentry i j (h i j)).mp (hcong i j) v⟩
  · intro h
    refine ⟨fun i j ↦ mem_integralAdeles.mpr fun v ↦ (h v i j).1,
      fun i j ↦ mem_integralAdeles.mpr fun v ↦ (h v i j).2.1, fun i j ↦ ?_⟩
    exact (hentry i j _).mpr fun v ↦ (h v i j).2.2

/-- If the inverse of `t` is integral outside `S`, testing the principal level of the ideal
represented by `t` needs only integrality outside `S` and integral congruence at the places of
`S`. In particular, when restricting a unitary matrix to a finite conjugation-stable set, one
need only check its congruence on the retained factors. -/
theorem mem_principalLevel_iff_at_places {N : Ideal R} {t : 𝔸ᶠ[R, K]ˣ}
    (ht : (toFractionalIdeal t : FractionalIdeal R⁰ K) = N) {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) ∈ v.adicCompletionIntegers K)
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔
      (∀ v ∉ S, ∀ i j : ι, (g.val i j) v ∈ v.adicCompletionIntegers K ∧
        (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K) ∧
      (∀ v ∈ S, ∀ i j : ι, (g.val i j) v ∈ v.adicCompletionIntegers K ∧
        (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K ∧
        ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
          v.adicCompletionIntegers K) := by
  rw [mem_principalLevel_iff_forall_places ht]
  constructor
  · exact fun h ↦ ⟨fun v _ i j ↦ ⟨(h v i j).1, (h v i j).2.1⟩, fun v _ ↦ h v⟩
  · rintro ⟨hoff, hon⟩ v i j
    by_cases hv : v ∈ S
    · exact hon v hv i j
    obtain ⟨hg, hginv⟩ := hoff v hv i j
    refine ⟨hg, hginv, mul_mem (hS v hv) ?_⟩
    rw [sub_apply]
    refine sub_mem hg ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end IsDedekindDomain.FiniteAdeleRing
