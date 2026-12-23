/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CompleteFiltration
import Mathlib.Algebra.Polynomial.Sequence

/-!
# Scalar differential operators on Laurent series of large order

Let `k` be a field of characteristic zero and `P = ∑ᵢ ∂ⁱ ∘ bᵢ` a linear differential operator with
coefficients `bᵢ ∈ k⸨X⸩`, not all zero, where `∂ = d/dX`. Let `ρ` be the maximum of `i - ord bᵢ`.
Then `P` lowers the order of a series by at most `ρ`, and on a monomial

`P (Xᵃ) = p(a) Xᵃ⁻ᵖ + (higher order)`

for the *indicial polynomial* `p`, which is not zero. In characteristic zero `p` has no integer
roots beyond some bound `m₀`, so for `m ≥ m₀` the operator maps `U_m = Xᵐ k⟦X⟧` onto `U_(m - ρ)`:
the equation `P g = h` can be solved coefficient by coefficient
(`TauCeti.LaurentSeries.exists_forall_surjOn_sum_iterate_derivative`). Here `ρ ≥ i - ord bᵢ` for
every `i`; in particular `ρ ≥ n` when `P` is monic of order `n`.

In characteristic `p` the statement fails for `P = ∂`, whose image has no `Xᵖ⁻¹` terms.
-/

public section

open HahnSeries LaurentSeries
open scoped Polynomial

namespace TauCeti.LaurentSeries

section Lattice

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- The `i`-th derivative lowers the order of a Laurent series by at most `i`. -/
theorem iterate_derivative_mem_lattice {a : ℤ} {f : HahnSeries ℤ V} (hf : f ∈ lattice R V a)
    (i : ℕ) : (derivative R)^[i] f ∈ lattice R V (a - i) := by
  refine mem_lattice_iff.2 fun n hn ↦ ?_
  rw [derivative_iterate_coeff, coeff_eq_zero_of_mem_lattice hf (by lia), smul_zero]

end Lattice

variable {k : Type*} [Field k]

/-- The coefficient of `Xᵃ⁻ᵖ` in `∂ⁱ (b v Xᵃ)` is `(a - ρ + 1) ⋯ (a - ρ + i)` times the coefficient
of `Xⁱ⁻ᵖ` in `b`, times `v`. -/
private theorem coeff_iterate_derivative_mul_single (b : k⸨X⸩) (i : ℕ) (a ρ : ℤ) (v : k) :
    ((derivative k)^[i] (b * single a v)).coeff (a - ρ) =
      b.coeff (i - ρ) * (ascPochhammer k i).eval ((a - ρ + 1 : ℤ) : k) * v := by
  rw [derivative_iterate_coeff, show a - ρ + (i : ℤ) = (i - ρ) + a by ring, coeff_mul_single_add,
    ← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_ascPochhammer, zsmul_eq_mul,
    show (i - ρ : ℤ) + a - i + 1 = a - ρ + 1 by ring, ← ascPochhammer_map (Int.castRingHom k),
    Polynomial.eval_intCast_map, eq_intCast, Int.cast_id, mul_left_comm, mul_assoc]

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

/-- A combination `∑ᵢ βᵢ (x + 1) ⋯ (x + i)` in which not all `βᵢ` vanish has no zero at large
integers, in characteristic zero. -/
private theorem exists_forall_sum_ascPochhammer_ne_zero [CharZero k] {N : ℕ} (β : ℕ → k)
    (hβ : ∃ i < N, β i ≠ 0) (ρ : ℤ) :
    ∃ m₀ : ℤ, ∀ a ≥ m₀,
      ∑ i ∈ Finset.range N, β i * (ascPochhammer k i).eval ((a - ρ + 1 : ℤ) : k) ≠ 0 := by
  let S : Polynomial.Sequence k := ⟨ascPochhammer k, fun i ↦ by
    rw [Polynomial.degree_eq_natDegree (monic_ascPochhammer k i).ne_zero, ascPochhammer_natDegree]⟩
  let p : k[X] := ∑ i ∈ Finset.range N, β i • ascPochhammer k i
  have hp : p ≠ 0 := by
    obtain ⟨i, hi, h⟩ := hβ
    exact fun h0 ↦ h (linearIndependent_iff'.1 S.linearIndependent _ β h0 i
      (Finset.mem_range.2 hi))
  have hinj : Function.Injective fun a : ℤ ↦ ((a - ρ + 1 : ℤ) : k) := fun a a' h ↦ by
    simpa using h
  obtain ⟨B, hB⟩ := ((Polynomial.finite_setOfPred_isRoot hp).preimage hinj.injOn).bddAbove
  refine ⟨B + 1, fun a ha h ↦ ?_⟩
  have : a ≤ B := hB (by simpa [p, Polynomial.IsRoot, Polynomial.eval_finsetSum] using h)
  lia

/-- **Solving a scalar differential equation at large order.** Let `P = ∑_{i < N} ∂ⁱ ∘ bᵢ` be a
nonzero linear differential operator over `k⸨X⸩`, with `k` a field of characteristic zero. There
is an integer `ρ`, with `ord bᵢ ≥ i - ρ` for all `i`, such that `P` maps `Xᵐ k⟦X⟧` onto
`Xᵐ⁻ᵖ k⟦X⟧` for all large `m`. -/
theorem exists_forall_surjOn_sum_iterate_derivative [CharZero k] {N : ℕ} (b : ℕ → k⸨X⸩)
    (hb : ∃ i < N, b i ≠ 0) :
    ∃ ρ : ℤ, (∀ i < N, b i ∈ lattice k k (i - ρ)) ∧ ∃ m₀ : ℤ, ∀ m ≥ m₀,
      Set.SurjOn (fun g : k⸨X⸩ ↦ ∑ i ∈ Finset.range N, (derivative k)^[i] (b i * g))
        (lattice k k m) (lattice k k (m - ρ)) := by
  obtain ⟨ρ, hρ, hcoeff⟩ := exists_forall_mem_lattice_sub b hb
  obtain ⟨m₀, hm₀⟩ := exists_forall_sum_ascPochhammer_ne_zero
    (fun i ↦ (b i).coeff (i - ρ)) hcoeff ρ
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
    rw [show m - ρ + (n : ℤ) = m + n - ρ by ring]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_sum,
      coeff_iterate_derivative_mul_single]
    rw [← Finset.sum_mul, mul_inv_cancel_left₀ h]

end TauCeti.LaurentSeries
