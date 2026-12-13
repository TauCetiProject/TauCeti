/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.Fin.LastNeZero
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The subalgebra of D-finite series, positive characteristic, and orders of equations

Let `k` be a field and `K` a commutative `k`-algebra. This file shows that every series over `K`
is D-finite over `k` when `k` has positive characteristic, collects the D-finite series into the
`k`-subalgebra `PowerSeries.dfiniteSubalgebra k K`, and bounds the orders of the equations
satisfied by sums and products: if `f` and `g` satisfy equations of orders `r` and `s`, then
`f + g` satisfies one of order at most `r + s` and `f g` one of order at most `r s`.

## Main definitions

* `PowerSeries.dfiniteSubalgebra k K`: the D-finite series over `k`, as a `k`-subalgebra.

## Main results

* `PowerSeries.isDFinite_of_charP`: in characteristic `p`, every series is D-finite, since
  `(d⁄dX)^[p] = 0`.
* `PowerSeries.exists_smul_iterate_derivative_mem_span`: if `f` satisfies an equation of order
  `r`, every derivative of `f` has a nonzero `k[X]`-multiple in the span of `f, …, f⁽ʳ⁻¹⁾`.
* `PowerSeries.exists_equation_add_le`, `PowerSeries.exists_equation_mul_le`: the order bounds
  `r + s` and `r s` for sums and products.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd ed., Cambridge University Press,
  2024, Note after Theorem 6.4.6 and Theorem 6.4.9.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021, Proposition 2.15.
-/

public section

open Polynomial
open scoped Pointwise

namespace TauCeti

/-- Over an integral domain, if a nonzero scalar carries the first `#s + 1` vectors of a sequence
into the span of a finite set `s`, then the sequence satisfies a relation
`∑ i ≤ n, pᵢ • vᵢ = 0` with `n ≤ #s` and nonzero last coefficient. -/
theorem exists_sum_smul_eq_zero_of_smul_mem_span {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (s : Finset M) {v : ℕ → M} {c : R} (hc : c ≠ 0)
    (h : ∀ i ≤ s.card, c • v i ∈ Submodule.span R (s : Set M)) :
    ∃ n ≤ s.card, ∃ p : Fin (n + 1) → R, p (Fin.last n) ≠ 0 ∧ ∑ i, p i • v i = 0 := by
  classical
  -- The `#s + 1` vectors `c • vᵢ` in the span of `s` are linearly dependent.
  have hdep : ¬LinearIndependent R fun i : Fin (s.card + 1) ↦ c • v i := fun hli ↦ by
    have := linearIndependent_le_span' _ hli (s : Set M) (by
      rintro _ ⟨i, rfl⟩
      exact h i (Nat.lt_succ_iff.1 i.isLt))
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hne : (fun i ↦ g i * c) ≠ 0 := fun h0 ↦ hi (by simpa [hc] using congrFun h0 i)
  have hrel : ∑ i : Fin (s.card + 1), (g i * c) • v i = 0 := by simpa [mul_smul] using hg
  obtain ⟨n, p, hp, hn, hsum⟩ := exists_last_ne_zero_of_ne_zero
    (P := fun N (q : Fin (N + 1) → R) ↦ N ≤ s.card ∧ ∑ i, q i • v i = 0)
    (fun N q hlast ⟨_hN, hq⟩ ↦ ⟨by omega, by simpa [Fin.sum_univ_castSucc, hlast] using hq⟩)
    hne ⟨le_rfl, hrel⟩
  exact ⟨n, hn, p, hp, hsum⟩

end TauCeti

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- **Positive characteristic** (Stanley EC2, Note after Theorem 6.4.6): if `k` has
characteristic `p`, every series over `K` is D-finite over `k`, since `(d⁄dX)^[p] f = 0`. -/
theorem isDFinite_of_charP (p : ℕ) [Fact p.Prime] [CharP k p] (f : K⟦X⟧) : IsDFinite k f := by
  have hp : (d⁄dX)^[p] f = 0 := by
    ext n
    have : (p : K) = 0 := by
      rw [← map_natCast (algebraMap k K), CharP.cast_eq_zero, map_zero]
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_ascFactorial (n + 1) p
    obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.Prime.pos Fact.out) (le_refl p)
    simp [coeff_iterate_derivative, hc, hd, this]
  refine isDFinite_def.2 ⟨p, fun i ↦ if i = Fin.last p then 1 else 0, by simp, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp [hp, Fin.castSucc_ne_last]

variable (k K) in
/-- The D-finite series over `k` form a `k`-subalgebra of `K⟦X⟧` (Stanley EC2, Theorem 6.4.9). -/
def dfiniteSubalgebra : Subalgebra k K⟦X⟧ where
  carrier := {f | IsDFinite k f}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' c := by
    have h := isDFinite_algebraMap (k := k) (K := K) (Polynomial.C c)
    rwa [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h

/-- Membership in the D-finite subalgebra is D-finiteness. -/
@[simp]
theorem mem_dfiniteSubalgebra {f : K⟦X⟧} : f ∈ dfiniteSubalgebra k K ↔ IsDFinite k f :=
  Iff.rfl

/-- If `f` satisfies an equation `∑ i ≤ r, pᵢ • f⁽ⁱ⁾ = 0` with `p_r ≠ 0`, then every derivative of
`f` has a nonzero `k[X]`-multiple in the `k[X]`-span of `f, f′, …, f⁽ʳ⁻¹⁾`. -/
theorem exists_smul_iterate_derivative_mem_span {f : K⟦X⟧} {r : ℕ} {p : Fin (r + 1) → k[X]}
    (hp : p (Fin.last r) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0) (m : ℕ) :
    ∃ a : k[X], a ≠ 0 ∧ a • (d⁄dX)^[m] f ∈
      Submodule.span k[X] (Set.range fun i : Fin r ↦ (d⁄dX)^[i] f) := by
  set v : ℕ → K⟦X⟧ := fun i ↦ (d⁄dX)^[i] f
  set S := Submodule.span k[X] (Set.range fun i : Fin r ↦ v i)
  have hmem : ∀ i < r, v i ∈ S := fun i hi ↦ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  -- The leading coefficient brings the `r`-th derivative into `S`.
  have hlast : p (Fin.last r) • v r ∈ S := by
    have h' : p (Fin.last r) • v r = -∑ i : Fin r, p i.castSucc • v i := by
      rw [Fin.sum_univ_castSucc] at hpf
      exact eq_neg_of_add_eq_zero_right (by simpa [v] using hpf)
    rw [h']
    exact S.neg_mem (S.sum_mem fun i _ ↦ S.smul_mem _ (hmem i i.isLt))
  have hle : ∀ i ≤ r, p (Fin.last r) • v i ∈ S := fun i hi ↦ by
    rcases hi.lt_or_eq with hi | rfl
    · exact S.smul_mem _ (hmem i hi)
    · exact hlast
  -- `S` is stable under `p_r • d⁄dX`.
  have hS : ∀ y ∈ S, p (Fin.last r) • d⁄dX y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [show d⁄dX (v i) = v (i + 1) from (Function.iterate_succ_apply' _ _ _).symm]
      exact hle _ i.isLt
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, smul_add]; exact S.add_mem hy hz
    | smul q y hy' hy =>
      rw [derivative_polynomial_smul, smul_add, smul_smul, smul_comm]
      exact S.add_mem (S.smul_mem _ hy') (S.smul_mem _ hy)
  induction m with
  | zero => exact ⟨_, hp, hle 0 (Nat.zero_le r)⟩
  | succ m ih =>
    obtain ⟨a, ha0, ha⟩ := ih
    refine ⟨p (Fin.last r) * a ^ 2, mul_ne_zero hp (pow_ne_zero 2 ha0), ?_⟩
    rw [Function.iterate_succ_apply']
    exact smul_derivative_mem hS ha

/-- **Order of a sum** (Melczer, Proposition 2.15(2)): if `f` and `g` satisfy equations of orders
`r` and `s`, then `f + g` satisfies an equation of order at most `r + s`. -/
theorem exists_equation_add_le {f g : K⟦X⟧} {r s : ℕ} {p : Fin (r + 1) → k[X]}
    {q : Fin (s + 1) → k[X]} (hp : p (Fin.last r) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0)
    (hq : q (Fin.last s) ≠ 0) (hqg : ∑ j, q j • (d⁄dX)^[j] g = 0) :
    ∃ n ≤ r + s, ∃ c : Fin (n + 1) → k[X], c (Fin.last n) ≠ 0 ∧
      ∑ i, c i • (d⁄dX)^[i] (f + g) = 0 := by
  classical
  set A := Finset.univ.image fun i : Fin r ↦ (d⁄dX)^[i] f
  set B := Finset.univ.image fun j : Fin s ↦ (d⁄dX)^[j] g
  have hA' : (A : Set K⟦X⟧) = Set.range fun i : Fin r ↦ (d⁄dX)^[i] f := by simp [A]
  have hB' : (B : Set K⟦X⟧) = Set.range fun j : Fin s ↦ (d⁄dX)^[j] g := by simp [B]
  have hAc : A.card ≤ r := Finset.card_image_le.trans (by simp)
  have hBc : B.card ≤ s := Finset.card_image_le.trans (by simp)
  -- One nonzero multiplier carries the first `#(A ∪ B) + 1` derivatives of `f` and `g` into
  -- the spans of `A` and `B`.
  obtain ⟨a, ha0, ha⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem _
    (Finset.range ((A ∪ B).card + 1)) fun i _ ↦
      hA' ▸ exists_smul_iterate_derivative_mem_span hp hpf i
  obtain ⟨b, hb0, hb⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem _
    (Finset.range ((A ∪ B).card + 1)) fun j _ ↦
      hB' ▸ exists_smul_iterate_derivative_mem_span hq hqg j
  have hA := Submodule.span_mono (R := k[X]) (Finset.coe_subset.mpr (Finset.subset_union_left
    (s₁ := A) (s₂ := B)))
  have hB := Submodule.span_mono (R := k[X]) (Finset.coe_subset.mpr (Finset.subset_union_right
    (s₁ := A) (s₂ := B)))
  obtain ⟨n, hn, c, hc, hsum⟩ := TauCeti.exists_sum_smul_eq_zero_of_smul_mem_span (A ∪ B)
    (v := fun i ↦ (d⁄dX)^[i] (f + g)) (mul_ne_zero ha0 hb0) fun i hi ↦ by
      have hi' := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      rw [iterate_map_add, smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hA (ha i hi')))
        (Submodule.smul_mem _ _ (hB (hb i hi')))
  have hcard : (A ∪ B).card ≤ r + s := (Finset.card_union_le A B).trans (add_le_add hAc hBc)
  exact ⟨n, hn.trans hcard, c, hc, hsum⟩

/-- **Order of a product** (Melczer, Proposition 2.15(1)): if `f` and `g` satisfy equations of
orders `r` and `s`, then `f g` satisfies an equation of order at most `r s`. -/
theorem exists_equation_mul_le {f g : K⟦X⟧} {r s : ℕ} {p : Fin (r + 1) → k[X]}
    {q : Fin (s + 1) → k[X]} (hp : p (Fin.last r) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0)
    (hq : q (Fin.last s) ≠ 0) (hqg : ∑ j, q j • (d⁄dX)^[j] g = 0) :
    ∃ n ≤ r * s, ∃ c : Fin (n + 1) → k[X], c (Fin.last n) ≠ 0 ∧
      ∑ i, c i • (d⁄dX)^[i] (f * g) = 0 := by
  classical
  set A := Finset.univ.image fun i : Fin r ↦ (d⁄dX)^[i] f
  set B := Finset.univ.image fun j : Fin s ↦ (d⁄dX)^[j] g
  have hA' : (A : Set K⟦X⟧) = Set.range fun i : Fin r ↦ (d⁄dX)^[i] f := by simp [A]
  have hB' : (B : Set K⟦X⟧) = Set.range fun j : Fin s ↦ (d⁄dX)^[j] g := by simp [B]
  have hAc : A.card ≤ r := Finset.card_image_le.trans (by simp)
  have hBc : B.card ≤ s := Finset.card_image_le.trans (by simp)
  obtain ⟨a, ha0, ha⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem _
    (Finset.range ((A * B).card + 1)) fun i _ ↦
      hA' ▸ exists_smul_iterate_derivative_mem_span hp hpf i
  obtain ⟨b, hb0, hb⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem _
    (Finset.range ((A * B).card + 1)) fun j _ ↦
      hB' ▸ exists_smul_iterate_derivative_mem_span hq hqg j
  have hspan : Submodule.span k[X] (A : Set K⟦X⟧) * Submodule.span k[X] (B : Set K⟦X⟧) ≤
      Submodule.span k[X] (A * B : Finset K⟦X⟧) := by
    rw [Finset.coe_mul, Submodule.span_mul_span]
  -- The general Leibniz rule writes `(f g)⁽ᵐ⁾` through products `f⁽ⁱ⁾ g⁽ʲ⁾`, `i + j = m`.
  obtain ⟨n, hn, c, hc, hsum⟩ := TauCeti.exists_sum_smul_eq_zero_of_smul_mem_span (A * B)
    (v := fun i ↦ (d⁄dX)^[i] (f * g)) (mul_ne_zero ha0 hb0) fun m hm ↦ by
      rw [Derivation.iterate_apply_mul, Finset.smul_sum]
      refine Submodule.sum_mem _ fun ij hij ↦ ?_
      have hij' := Finset.mem_antidiagonal.mp hij
      have hi : ij.1 ∈ Finset.range ((A * B).card + 1) := Finset.mem_range.mpr (by omega)
      have hj : ij.2 ∈ Finset.range ((A * B).card + 1) := Finset.mem_range.mpr (by omega)
      rw [smul_comm, ← smul_mul_smul_comm]
      exact Submodule.smul_of_tower_mem _ _ (hspan (Submodule.mul_mem_mul (ha _ hi) (hb _ hj)))
  have hcard : (A * B).card ≤ r * s := Finset.card_mul_le.trans (Nat.mul_le_mul hAc hBc)
  exact ⟨n, hn.trans hcard, c, hc, hsum⟩

end PowerSeries
