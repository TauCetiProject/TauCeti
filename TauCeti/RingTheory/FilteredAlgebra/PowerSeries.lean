/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.FilteredAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The filtration of a power series ring combining a filtration with the `X`-adic one

Let `F` be a decreasing multiplicative filtration of a semiring `A` by two-sided ideals, with
`F⁰ = A`. The *combined filtration* `F.powerSeries` of `A⟦X⟧` puts `X` in degree one: its `n`-th
term consists of the power series whose coefficient of `X ^ k` lies in `F ^ (n - k)` for every
`k < n`, with no condition on the coefficients of `X ^ k` for `k ≥ n`. Multiplication by `X`
identifies its `n`-th term with the multiples of `X` in the next one.

Over a commutative semiring the `n`-th term is the sum of the ideals `F ^ (n - k) X ^ k A⟦X⟧` for
`k ≤ n`. For the `I`-adic filtration this is the `(I, X)`-adic filtration.

## Main definitions

* `TauCeti.AlgFiltration.powerSeries`: the combined filtration.

## Main results

* `TauCeti.AlgFiltration.mem_powerSeries_ideal_iff_of_lt`: membership only concerns the coefficients
  of `X ^ k` for `k < n`.
* `TauCeti.AlgFiltration.X_mul_mem_powerSeries_ideal_succ_iff`: `X f` lies in the term of order
  `n + 1` exactly when `f` lies in the one of order `n`.
* `TauCeti.AlgFiltration.powerSeries_comap`: the construction commutes with preimages.
* `TauCeti.AlgFiltration.powerSeries_ideal_eq_iSup`: the terms as sums of ideals.
* `TauCeti.AlgFiltration.powerSeries_algFiltration`: the case of an adic filtration.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §3 and Construction 4.21,
  where the filtration of `dR ⊗ ℚ⟦q - 1⟧` combining the Hodge and the `(q - 1)`-adic filtration is
  used.
-/

public section

open PowerSeries

namespace TauCeti.AlgFiltration

section Semiring

variable {A B : Type*} [Semiring A] [Semiring B] (F : AlgFiltration A)

/-- The filtration of `A⟦X⟧` combining a filtration `F` of `A` with the `X`-adic one: the `n`-th
term consists of the power series whose coefficient of `X ^ k` lies in `F ^ (n - k)` for all `k`.
This is no condition for `k ≥ n`, as `F ^ 0` is the whole ring. -/
def powerSeries : AlgFiltration A⟦X⟧ where
  ideal n :=
    { carrier := {f | ∀ k, coeff k f ∈ F.ideal (n - k)}
      zero_mem' k := by simp
      add_mem' hf hg k := by simpa using add_mem (hf k) (hg k)
      smul_mem' g f hf k := by
        rw [smul_eq_mul, coeff_mul]
        exact sum_mem fun ij hij ↦ Ideal.mul_mem_left _ _ <|
          F.antitone (by have := Finset.mem_antidiagonal.1 hij; lia) (hf ij.2) }
  isTwoSided n := ⟨fun {f} g hf k ↦ by
    rw [coeff_mul]
    exact sum_mem fun ij hij ↦ Ideal.mul_mem_right _ _ <|
      F.antitone (by have := Finset.mem_antidiagonal.1 hij; lia) (hf ij.1)⟩
  antitone _ _ h _ hf k := F.antitone (Nat.sub_le_sub_right h k) (hf k)
  ideal_zero := by ext; simp
  mul_mem hf hg k := by
    rw [coeff_mul]
    exact sum_mem fun ij hij ↦
      F.antitone (by have := Finset.mem_antidiagonal.1 hij; lia) (F.mul_mem (hf ij.1) (hg ij.2))

variable {F}

theorem mem_powerSeries_ideal {n : ℕ} {f : A⟦X⟧} :
    f ∈ F.powerSeries.ideal n ↔ ∀ k, coeff k f ∈ F.ideal (n - k) := Iff.rfl

/-- Membership in the `n`-th term of the combined filtration only concerns the coefficients of
`X ^ k` for `k < n`. -/
theorem mem_powerSeries_ideal_iff_of_lt {n : ℕ} {f : A⟦X⟧} :
    f ∈ F.powerSeries.ideal n ↔ ∀ k < n, coeff k f ∈ F.ideal (n - k) := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  obtain hk | hk := lt_or_ge k n
  · exact h k hk
  · simp [Nat.sub_eq_zero_of_le hk]

@[simp]
theorem monomial_mem_powerSeries_ideal_iff {n k : ℕ} {a : A} :
    monomial k a ∈ F.powerSeries.ideal n ↔ a ∈ F.ideal (n - k) := by
  classical
  refine ⟨fun h ↦ by simpa using h k, fun h j ↦ ?_⟩
  rw [coeff_monomial]
  split_ifs with hj
  · exact hj ▸ h
  · exact zero_mem _

@[simp]
theorem C_mem_powerSeries_ideal_iff {n : ℕ} {a : A} :
    C a ∈ F.powerSeries.ideal n ↔ a ∈ F.ideal n := by
  simpa using monomial_mem_powerSeries_ideal_iff (F := F) (n := n) (k := 0) (a := a)

variable (F) in
theorem X_mem_powerSeries_ideal_one : (X : A⟦X⟧) ∈ F.powerSeries.ideal 1 := by
  simp [X_eq]

variable (F) in
theorem X_pow_mem_powerSeries_ideal (n : ℕ) : (X : A⟦X⟧) ^ n ∈ F.powerSeries.ideal n := by
  simp [X_pow_eq]

/-- `X f` lies in the term of order `n + 1` of the combined filtration exactly when `f` lies in the
term of order `n`. -/
@[simp]
theorem X_mul_mem_powerSeries_ideal_succ_iff {n : ℕ} {f : A⟦X⟧} :
    X * f ∈ F.powerSeries.ideal (n + 1) ↔ f ∈ F.powerSeries.ideal n := by
  refine ⟨fun h k ↦ by simpa [coeff_succ_X_mul] using h (k + 1), fun h k ↦ ?_⟩
  cases k with
  | zero => simp
  | succ k => simpa [coeff_succ_X_mul] using h k

/-- The combined filtration commutes with preimages under ring homomorphisms. -/
theorem powerSeries_comap (F : AlgFiltration B) (f : A →+* B) :
    (F.comap f).powerSeries = F.powerSeries.comap (PowerSeries.map f) := by
  ext n g
  simp [mem_powerSeries_ideal]

/-- A ring homomorphism compatible with two filtrations is compatible with the combined
filtrations of the power series rings. -/
theorem powerSeries_ideal_le_comap {F : AlgFiltration A} {G : AlgFiltration B} {f : A →+* B}
    (h : ∀ n, F.ideal n ≤ (G.ideal n).comap f) (n : ℕ) :
    F.powerSeries.ideal n ≤ (G.powerSeries.ideal n).comap (PowerSeries.map f) := by
  intro g hg k
  rw [coeff_map]
  exact h _ (hg k)

end Semiring

section CommSemiring

variable {A : Type*} [CommSemiring A] (F : AlgFiltration A)

/-- The `n`-th term of the combined filtration is the sum of the ideals generated by
`F ^ (n - k) X ^ k` for `k ≤ n`. -/
theorem powerSeries_ideal_eq_iSup (n : ℕ) :
    F.powerSeries.ideal n =
      ⨆ (k) (_ : k ≤ n), (F.ideal (n - k)).map C * Ideal.span {(X : A⟦X⟧) ^ k} := by
  apply le_antisymm
  · intro f hf
    have hmem (k : ℕ) (hk : k ≤ n) {a : A⟦X⟧} (ha : a ∈ (F.ideal (n - k)).map C) :
        a * X ^ k ∈ ⨆ (k) (_ : k ≤ n), (F.ideal (n - k)).map C * Ideal.span {(X : A⟦X⟧) ^ k} :=
      le_iSup₂ (f := fun k (_ : k ≤ n) ↦
          (F.ideal (n - k)).map C * Ideal.span {(X : A⟦X⟧) ^ k}) k hk
        (Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self _))
    rw [f.eq_shift_mul_X_pow_add_trunc n]
    refine add_mem (hmem n le_rfl (by simp [Ideal.map_top])) ?_
    rw [trunc_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine sum_mem fun k hk ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      monomial_eq_C_mul_X_pow]
    exact hmem k (Finset.mem_Ico.1 hk).2.le (Ideal.mem_map_of_mem C (hf k))
  · refine iSup₂_le fun k hk ↦ ?_
    have h := F.powerSeries.ideal_mul_le (n - k) k
    rw [Nat.sub_add_cancel hk] at h
    refine le_trans (Ideal.mul_mono ?_ ?_) h
    · exact Ideal.map_le_iff_le_comap.2 fun a ha ↦ by simpa using ha
    · simpa [Ideal.span_le] using F.X_pow_mem_powerSeries_ideal k

/-- The constant coefficients of the combined filtration recover the original one. -/
@[simp]
theorem powerSeries_map_constantCoeff : F.powerSeries.map constantCoeff = F := by
  ext n a
  rw [map_ideal, Ideal.mem_map_iff_of_surjective _ constantCoeff_surj]
  refine ⟨?_, fun ha ↦ ⟨C a, by simpa using ha, by simp⟩⟩
  rintro ⟨f, hf, rfl⟩
  simpa using hf 0

/-- The filtration combining the `I`-adic and the `X`-adic filtration is the `(I, X)`-adic
filtration. -/
theorem powerSeries_algFiltration (I : Ideal A) :
    I.algFiltration.powerSeries = (I.map C ⊔ Ideal.span {(X : A⟦X⟧)}).algFiltration := by
  ext1
  funext n
  apply le_antisymm
  · rw [powerSeries_ideal_eq_iSup, Ideal.algFiltration_ideal]
    refine iSup₂_le fun k hk ↦ ?_
    rw [Ideal.algFiltration_ideal, Ideal.map_pow, ← Ideal.span_singleton_pow]
    calc I.map C ^ (n - k) * Ideal.span {X} ^ k
        ≤ (I.map C ⊔ Ideal.span {(X : A⟦X⟧)}) ^ (n - k) *
          (I.map C ⊔ Ideal.span {(X : A⟦X⟧)}) ^ k :=
          Ideal.mul_mono (Ideal.pow_right_mono le_sup_left _) (Ideal.pow_right_mono le_sup_right _)
      _ = (I.map C ⊔ Ideal.span {(X : A⟦X⟧)}) ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
  · have h : I.map C ⊔ Ideal.span {(X : A⟦X⟧)} ≤ I.algFiltration.powerSeries.ideal 1 := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha ↦ by simpa using ha) ?_
      simpa [Ideal.span_le] using I.algFiltration.X_mem_powerSeries_ideal_one
    rw [Ideal.algFiltration_ideal]
    exact (Ideal.pow_right_mono h n).trans (ideal_one_pow_le _ n)

end CommSemiring

end TauCeti.AlgFiltration
