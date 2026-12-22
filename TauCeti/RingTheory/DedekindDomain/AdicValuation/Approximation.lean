/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Simultaneous approximation in finitely many adic completions

Let `R` be a Dedekind domain with fraction field `K`. Given finitely many height one primes `v` of
`R` and an element of the ring of integers `𝒪_v` of `K_v` at each of them, a single element of `R`
approximates all of them at once, to any prescribed precision at each place. This combines the
single-place density of `R` in `𝒪_v` (`HeightOneSpectrum.exists_valued_sub_le`) with the Chinese
remainder theorem for pairwise distinct primes (`IsDedekindDomain.exists_forall_sub_mem_ideal`).

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_valued_sub_algebraMap_le`: an element of `K_v` is
  approximated by an element of `K` to any integer precision.
* `IsDedekindDomain.HeightOneSpectrum.exists_forall_valued_sub_le`: finitely many local integers
  are simultaneously approximated by one element of `R`.
* `IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap_pi`: the diagonal image of `R` is
  dense in the product of the completed integer rings at a finite set of places.
* `IsDedekindDomain.HeightOneSpectrum.exists_forall_sub_mem_span_singleton`: one element of `R`
  is congruent to a prescribed element of every `𝒪_v` modulo a fixed nonzero `c ∈ R`; only the
  finitely many places containing `c` impose a condition.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §3 (the Chinese remainder theorem).
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **`K` is dense in `K_v`, with precision.** Every element of the completion of `K` at `v` is
approximated by an element of `K` to any prescribed integer precision `N`, which may be negative. -/
theorem exists_valued_sub_algebraMap_le (v : HeightOneSpectrum R) (x : v.adicCompletion K) (N : ℤ) :
    ∃ c : K, Valued.v (x - algebraMap K (v.adicCompletion K) c) ≤ exp (-N) := by
  -- Multiply `x` by an element `a` of `K` of valuation `exp (-k)` to make it integral.
  let k : ℤ := log (Valued.v x)
  obtain ⟨a, ha⟩ := v.valuation_surjective K (exp (-k))
  have hva : Valued.v (algebraMap K (v.adicCompletion K) a) = exp (-k) := by
    rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation']
    exact ha
  have ha0 : algebraMap K (v.adicCompletion K) a ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (hva ▸ exp_ne_zero)
  have hxa : Valued.v (x * algebraMap K (v.adicCompletion K) a) ≤ 1 := by
    rw [map_mul, hva]
    by_cases hx : Valued.v x = 0
    · simp [hx]
    · rw [← exp_log hx, ← exp_add, add_neg_cancel, exp_zero]
  -- An element `r` of `R` approximates the product, and `r / a` approximates `x`.
  obtain ⟨r, hr⟩ := v.exists_valued_sub_le (K := K)
    ⟨x * algebraMap K (v.adicCompletion K) a, (mem_adicCompletionIntegers R K v).mpr hxa⟩
    (N + k).toNat
  refine ⟨algebraMap R K r / a, ?_⟩
  have h : x - algebraMap K (v.adicCompletion K) (algebraMap R K r / a) =
      (x * algebraMap K (v.adicCompletion K) a - algebraMap R (v.adicCompletion K) r) /
        algebraMap K (v.adicCompletion K) a := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply R K (v.adicCompletion K), sub_div,
      mul_div_cancel_right₀ _ ha0]
  rw [h, map_div₀, hva, div_eq_mul_inv, ← exp_neg]
  refine (mul_le_mul_left hr _).trans ?_
  rw [← exp_add, exp_le_exp]
  have := Int.self_le_toNat (N + k)
  omega

/-- **Simultaneous approximation by elements of `R`.** Finitely many elements of the rings of
integers `𝒪_v` of the completions of `K` are approximated by a single element of `R`, to any
prescribed precision at each of the finitely many places. -/
theorem exists_forall_valued_sub_le (s : Finset (HeightOneSpectrum R))
    (x : ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) (n : HeightOneSpectrum R → ℕ) :
    ∃ r : R, ∀ v ∈ s,
      Valued.v ((x v : v.adicCompletion K) - algebraMap R (v.adicCompletion K) r) ≤
        exp (-(n v : ℤ)) := by
  choose a ha using fun v : HeightOneSpectrum R ↦ v.exists_valued_sub_le (x v) (n v)
  obtain ⟨r, hr⟩ := exists_forall_sub_mem_ideal (s := s) (fun v ↦ v.asIdeal) n
    (fun v _ ↦ v.prime) (fun _ _ _ _ hvw h ↦ hvw (HeightOneSpectrum.ext h)) (fun v ↦ a v)
  refine ⟨r, fun v hv ↦ ?_⟩
  rw [← sub_add_sub_cancel _ (algebraMap R (v.adicCompletion K) (a v))]
  refine Valuation.map_add_le _ (ha v) ?_
  rw [← map_sub, valuedAdicCompletion_eq_valuation, valuation_of_algebraMap,
    Valuation.map_sub_swap, intValuation_le_pow_iff_mem]
  exact hr v hv

/-- The diagonal image of a Dedekind domain is dense in the product of the completed integer rings
over any subtype of its height one primes. Product neighborhoods involve only finitely many
coordinates, so no finiteness assumption on the subtype is needed. -/
theorem denseRange_algebraMap_pi_subtype (p : HeightOneSpectrum R → Prop) :
    DenseRange fun (x : R) (v : {v : HeightOneSpectrum R // p v}) ↦
      algebraMap R (v.val.adicCompletionIntegers K) x := by
  classical
  intro y
  refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hIt⟩ := hU
  have hzero (v : {v : HeightOneSpectrum R // p v}) :
      (fun z : v.val.adicCompletionIntegers K ↦ y v - z) ⁻¹' t v ∈ nhds 0 :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using ht v)
  let n : {v : HeightOneSpectrum R // p v} → ℕ := fun v ↦
    (v.val.exists_maximalIdeal_pow_subset_of_mem_nhds (K := K) (hzero v)).choose
  have hn (v : {v : HeightOneSpectrum R // p v}) :=
    (v.val.exists_maximalIdeal_pow_subset_of_mem_nhds (K := K) (hzero v)).choose_spec
  let x : ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K := fun v ↦
    if hv : p v then y ⟨v, hv⟩ else 0
  let m : HeightOneSpectrum R → ℕ := fun v ↦
    if hv : p v then n ⟨v, hv⟩ else 0
  obtain ⟨r, hr⟩ := exists_forall_valued_sub_le
    (K := K) (hI.toFinset.image fun v ↦ v.val) x m
  refine ⟨(fun v ↦ algebraMap R (v.val.adicCompletionIntegers K) r), ?_, r, rfl⟩
  apply hIt
  intro v hv
  have happ := hr v.val (Finset.mem_image.mpr ⟨v, hI.mem_toFinset.mpr hv, rfl⟩)
  have hmem : y v - algebraMap R (v.val.adicCompletionIntegers K) r ∈
      IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers K) ^ n v := by
    rw [v.val.mem_maximalIdeal_pow_iff (K := K)]
    -- The maximal-ideal criterion coerces local integers into the completion; expose that
    -- stable subtype coercion to match the valuation estimate returned by approximation.
    change Valued.v ((y v : v.val.adicCompletion K) -
      algebraMap R (v.val.adicCompletion K) r) ≤ exp (-(n v : ℤ))
    have hxv : x v.val = y v := by simp only [x, dite_eq_left v.property]
    have hmv : m v.val = n v := by simp only [m, dite_eq_left v.property]
    rw [hxv, hmv] at happ
    exact happ
  have := hn v hmem
  simpa only [Set.mem_preimage, sub_sub_cancel] using this

/-- The diagonal image of a Dedekind domain is dense in the product of the completed integer rings
at any finite set of height one primes. -/
theorem denseRange_algebraMap_pi (s : Finset (HeightOneSpectrum R)) :
    DenseRange fun (x : R) (v : {v : HeightOneSpectrum R // v ∈ s}) ↦
      algebraMap R (v.val.adicCompletionIntegers K) x :=
  denseRange_algebraMap_pi_subtype (K := K) (fun v ↦ v ∈ s)

/-- **Approximation modulo a nonzero element at every place.** Given an element `x v` of the
ring of integers `𝒪_v` of every completion, a single `r ∈ R` is congruent to each `x v` modulo a
fixed nonzero `c ∈ R`. Only the finitely many places containing `c` constrain `r`, since `c` is a
unit of `𝒪_v` at every other place. -/
theorem exists_forall_sub_mem_span_singleton {c : R} (hc : c ≠ 0)
    (x : ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) :
    ∃ r : R, ∀ v : HeightOneSpectrum R,
      algebraMap R (v.adicCompletionIntegers K) r - x v ∈
        Ideal.span {algebraMap R (v.adicCompletionIntegers K) c} := by
  have hfin := TauCeti.finite_setOf_mem_asIdeal hc
  choose e he using fun v : HeightOneSpectrum R ↦
    v.exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow (K := K) hc
  obtain ⟨r, hr⟩ := exists_forall_valued_sub_le (K := K) hfin.toFinset x e
  refine ⟨r, fun v ↦ ?_⟩
  by_cases hv : c ∈ v.asIdeal
  · rw [he v, mem_maximalIdeal_pow_iff, AddSubgroupClass.coe_sub]
    have := hr v (hfin.mem_toFinset.mpr hv)
    rwa [Valuation.map_sub_swap, IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K),
      ValuationSubring.algebraMap_apply] at this
  · rw [Ideal.span_singleton_eq_top.mpr ((v.isUnit_algebraMap_adicCompletionIntegers_iff c).mpr hv)]
    exact Submodule.mem_top

end IsDedekindDomain.HeightOneSpectrum
