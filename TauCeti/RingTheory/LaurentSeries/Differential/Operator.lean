/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CompleteFiltration
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Scalar differential operators on Laurent series of large order

Let `k` be a field of characteristic zero and `P = ∑ᵢ ∂ⁱ ∘ bᵢ` a linear differential operator with
coefficients `bᵢ ∈ k⸨X⸩`, not all zero, where `∂ = d/dX`. Let `ρ` be the maximum of `i - ord bᵢ`.
Then `P` lowers the order of a series by at most `ρ`, and on a monomial

`P (X^a) = p(a) X^(a - ρ) + (higher order)`

for the *indicial polynomial* `p`, which is not zero. In characteristic zero `p` has no integer
roots beyond some bound `m₀`, so for `m ≥ m₀` the operator maps `U_m = Xᵐ k⟦X⟧` onto `U_(m - ρ)`:
the equation `P g = h` can be solved coefficient by coefficient
(`TauCeti.LaurentSeries.exists_forall_surjOn_sum_iterate_derivative`). Here `ρ ≥ i - ord bᵢ` for
every `i`; in particular `ρ ≥ n` when `P` is monic of order `n`.

In characteristic `p` the statement fails for `P = ∂`, whose image has no `Xᵖ⁻¹` terms.
-/

public section

open HahnSeries LaurentSeries

namespace TauCeti.LaurentSeries

variable {k : Type*} [Field k]

/-- A family of Laurent series which are not all zero has a finite slope: some `ρ` with
`ord bᵢ ≥ i - ρ` for all `i`, with equality for at least one `i`. -/
private theorem exists_forall_mem_lattice_sub {N : ℕ} (b : ℕ → k⸨X⸩) (hb : ∃ i < N, b i ≠ 0) :
    ∃ ρ : ℤ, (∀ i < N, b i ∈ lattice k k (i - ρ)) ∧ ∃ i < N, (b i).coeff (i - ρ) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, h₀⟩ := hb
  obtain ⟨j, hj, hmax⟩ := ((Finset.range N).filter fun i ↦ b i ≠ 0).exists_max_image
    (fun i ↦ (i : ℤ) - (b i).order) ⟨i₀, by simp [hi₀, h₀]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hj hmax
  refine ⟨j - (b j).order, fun i hi ↦ ?_, j, hj.1, ?_⟩
  · by_cases h : b i = 0
    · rw [h]
      exact Submodule.zero_mem _
    · refine mem_lattice_iff.2 fun n hn ↦ coeff_eq_zero_of_lt_order ?_
      have := hmax i ⟨hi, h⟩
      lia
  · rw [sub_sub_cancel]
    exact coeff_order_eq_zero.not.2 hj.2

/-- **Solving a scalar differential equation at large order.** Let `P = ∑_{i < N} ∂ⁱ ∘ bᵢ` be a
nonzero linear differential operator over `k⸨X⸩`, with `k` a field of characteristic zero. There
is an integer `ρ`, with `ord bᵢ ≥ i - ρ` for all `i`, such that `P` maps `X^m k⟦X⟧` onto
`X^(m - ρ) k⟦X⟧` for all large `m`. -/
theorem exists_forall_surjOn_sum_iterate_derivative [CharZero k] {N : ℕ} (b : ℕ → k⸨X⸩)
    (hb : ∃ i < N, b i ≠ 0) :
    ∃ ρ : ℤ, (∀ i < N, b i ∈ lattice k k (i - ρ)) ∧ ∃ m₀ : ℤ, ∀ m ≥ m₀,
      Set.SurjOn (fun g : k⸨X⸩ ↦ ∑ i ∈ Finset.range N, (derivative k)^[i] (b i * g))
        (lattice k k m) (lattice k k (m - ρ)) := by
  obtain ⟨ρ, hρ, hcoeff⟩ := exists_forall_mem_lattice_sub b hb
  -- The indicial polynomial has no zero at large integers.
  have hinj : Function.Injective fun a : ℤ ↦ ((a - ρ + 1 : ℤ) : k) := fun a a' h ↦ by
    simpa using h
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 <|
    (hinj.tendsto_cofinite.eventually <| eventually_sum_mul_ascPochhammer_eval_ne_zero
      (s := Finset.range N) (β := fun i ↦ (b i).coeff (i - ρ)) (by simpa using hcoeff)).filter_mono
        Filter.atTop_le_cofinite
  refine ⟨ρ, hρ, m₀, fun m hm ↦ ?_⟩
  let T : k⸨X⸩ →ₗ[k] k⸨X⸩ :=
    { toFun g := ∑ i ∈ Finset.range N, (derivative k)^[i] (b i * g)
      map_add' f g := by
        simp only [mul_add, iterate_map_add, Finset.sum_add_distrib]
      map_smul' c g := by
        simp only [mul_smul_comm, ← FunLike.coe_pow_eq_iterate, map_smul, Finset.smul_sum,
          RingHom.id_apply] }
  refine surjOn_lattice (R := k) T (fun n f hf ↦ ?_) fun n w ↦ ?_
  · refine Submodule.sum_mem (lattice k k (m - ρ + n)) (t := Finset.range N) fun i hi ↦ ?_
    have := iterate_derivative_mem_lattice (mul_mem_lattice (hρ i (Finset.mem_range.1 hi)) hf) i
    rwa [show (i : ℤ) - ρ + (m + n) - i = m - ρ + n by ring] at this
  · have h := hm₀ (m + n) (by lia)
    refine ⟨(∑ i ∈ Finset.range N, (b i).coeff (i - ρ) *
      (ascPochhammer k i).eval ((m + n - ρ + 1 : ℤ) : k))⁻¹ * w, ?_⟩
    have hexp (i : ℕ) : m + n - ρ + i - (m + n) = i - ρ := by ring
    rw [show m - ρ + (n : ℤ) = m + n - ρ by ring]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_sum,
      _root_.LaurentSeries.coeff_iterate_derivative_mul_single, hexp]
    rw [← Finset.sum_mul, mul_inv_cancel_left₀ h]

end TauCeti.LaurentSeries
