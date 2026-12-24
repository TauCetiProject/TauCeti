/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Semiconj

/-!
# The cyclotomic polynomial in affine dot coordinates

For each colour `c`, take a scalar `a c` and a unit `b c`. The affine dot acts on a sequence
with colour `c` at that position as `a c + b c • y`. If the differences between distinct
scalars are units, the single Hecke polynomial `∏ c, (X - C (a c)) ^ Λ c` at the first affine
dot is equivalent, on representations with nilpotent first KLR dot, to the sequencewise
cyclotomic relations. This handles both additive and multiplicative choices of dot coordinates
in the Brundan–Kleshchev comparison.

The polynomial relation holds in the cyclotomic quotient. Conversely, together with a power
relation making the first dot nilpotent, it presents that quotient.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda
  algebras*, §§3.5 and 4.5, for the cyclotomic relation in the two dot normalizations.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The dot with affine coordinate `a c + b c • y` on the sequences of colour `c` at `r`.
The same expression also makes sense for nonunit slopes. -/
def affineDot (P : Parameters A k) (r : Fin n) (a b : I → k) : QuiverHeckeAlgebra P n :=
  ∑ i : Fin n → I, (algebraMap k _ (a (i r)) + b (i r) • y r) * e i

/-- The affine dot is the sum of its affine expressions on the sequence idempotents. -/
theorem affineDot_def (r : Fin n) (a b : I → k) :
    affineDot P r a b =
      ∑ i : Fin n → I, (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := (rfl)

/-- The affine dot restricted to a sequence idempotent is the affine function of the ordinary dot
for that sequence's colour. -/
@[simp]
theorem affineDot_mul_e (r : Fin n) (a b : I → k) (i : Fin n → I) :
    affineDot P r a b * e i = (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := by
  rw [affineDot, Finset.sum_mul, Finset.sum_eq_single i]
  · simp [mul_assoc, e_mul_e]
  · intro j _ hj
    simp [mul_assoc, e_mul_e, hj]
  · simp

private theorem aeval_affineDot_mul_e {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (r : Fin n) (a b : I → k) (i : Fin n → I)
    (p : k[X]) :
    aeval (f (affineDot P r a b)) p * f (e i) =
      aeval (algebraMap k B (a (i r)) + b (i r) • f (y r)) p * f (e i) := by
  have h : Commute (algebraMap k B (a (i r)) + b (i r) • f (y r)) (f (e i)) :=
    Commute.add_left (Algebra.commutes _ _) (((commute_y_e r i).map f).smul_left _)
  have hs : SemiconjBy (f (e i)) (algebraMap k B (a (i r)) + b (i r) • f (y r))
      (f (affineDot P r a b)) := by
    rw [SemiconjBy, ← h.eq, ← map_mul, affineDot_mul_e, map_mul, map_add, map_smul,
      AlgHom.commutes]
  have hp := (Polynomial.smeval_commute_left k p h).eq.symm
  rw [← aeval_eq_smeval] at hp
  simpa only [← aeval_eq_smeval, hp] using (hs.smeval_right p).eq.symm

private theorem aeval_prod_X_sub_C_pow_mul_e {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (r : Fin n) (a b : I → k) (Λ : I → ℕ)
    (i : Fin n → I) :
    aeval (f (affineDot P r a b)) (∏ c, (X - C (a c)) ^ Λ c) * f (e i) =
      aeval (algebraMap k B (a (i r)) + b (i r) • f (y r))
        (∏ c ∈ Finset.univ.erase (i r), (X - C (a c)) ^ Λ c) *
      ((b (i r)) ^ Λ (i r) • (f (y r) ^ Λ (i r) * f (e i))) := by
  rw [aeval_affineDot_mul_e f r a b i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (i r)),
    map_mul, mul_assoc]
  simp only [map_pow, map_sub, aeval_X, aeval_C, add_sub_cancel_left,
    _root_.smul_pow, smul_mul_assoc]

/-- A representation satisfying the cyclotomic relations annihilates the Hecke polynomial
evaluated at the first affine dot. No separation of the scalars is needed in this direction. -/
theorem aeval_affineDot_eq_zero_of_cyclotomicIdeal_le_ker {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P (n + 1) →ₐ[k] B) (a b : I → k) {Λ : I → ℕ}
    (h : cyclotomicIdeal P (n + 1) Λ ≤ TwoSidedIdeal.ker f.toRingHom) :
    aeval (f (affineDot P 0 a b)) (∏ c, (X - C (a c)) ^ Λ c) = 0 := by
  rw [← mul_one (aeval _ _), ← map_one f, ← sum_e, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [aeval_prod_X_sub_C_pow_mul_e,
    (CyclotomicQuiverHeckeAlgebra.cyclotomicIdeal_le_ker_iff f).mp h 0 rfl i,
    smul_zero, mul_zero]

/-- On a representation with nilpotent first dot, the Hecke polynomial in the first affine dot
cuts out the cyclotomic relations when the slopes and the differences of distinct scalars
are units. -/
theorem cyclotomicIdeal_le_ker_of_aeval_affineDot_eq_zero {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P (n + 1) →ₐ[k] B) (a b : I → k) {Λ : I → ℕ}
    (ha : Pairwise fun c d ↦ IsUnit (a c - a d)) (hb : ∀ c, IsUnit (b c))
    (hnil : IsNilpotent (f (y 0)))
    (h : aeval (f (affineDot P 0 a b)) (∏ c, (X - C (a c)) ^ Λ c) = 0) :
    cyclotomicIdeal P (n + 1) Λ ≤ TwoSidedIdeal.ker f.toRingHom := by
  rw [CyclotomicQuiverHeckeAlgebra.cyclotomicIdeal_le_ker_iff]
  intro r hr i
  have hr₀ : r = 0 := Fin.ext hr
  subst r
  let other : k[X] := ∏ c ∈ Finset.univ.erase (i 0), (X - C (a c)) ^ Λ c
  let x : B := algebraMap k B (a (i 0)) + b (i 0) • f (y 0)
  obtain ⟨N, hN⟩ := hnil
  have hx : aeval x ((X - C (a (i 0))) ^ N) = 0 := by
    simp [x, _root_.smul_pow, hN]
  have hu : IsUnit (aeval x other) := by
    refine isUnit_aeval_of_isCoprime hx (IsCoprime.prod_right fun c hc ↦ ?_)
    exact (isCoprime_X_sub_C_of_isUnit_sub (ha (Finset.ne_of_mem_erase hc).symm)).pow
  have he : aeval x other * ((b (i 0)) ^ Λ (i 0) • (f (y 0) ^ Λ (i 0) * f (e i))) = 0 := by
    rw [← aeval_prod_X_sub_C_pow_mul_e f 0 a b Λ i, h, zero_mul]
  have hscaled := hu.mul_left_cancel (he.trans (mul_zero _).symm)
  rw [Algebra.smul_def] at hscaled
  exact (((hb (i 0)).pow _).map (algebraMap k B)).mul_left_cancel
    (hscaled.trans (mul_zero _).symm)

/-- The first affine dot in the cyclotomic quotient satisfies the Hecke polynomial. -/
theorem _root_.TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.aeval_mkAlgHom_affineDot
    (Λ : I → ℕ) (a b : I → k) :
    aeval (CyclotomicQuiverHeckeAlgebra.mkAlgHom (Λ := Λ)
      (affineDot P (0 : Fin (n + 1)) a b)) (∏ c, (X - C (a c)) ^ Λ c) = 0 := by
  apply aeval_affineDot_eq_zero_of_cyclotomicIdeal_le_ker
  intro x hx
  exact (TwoSidedIdeal.mem_ker _).mpr ((CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff x).mpr hx)

/-- On the first strand, the cyclotomic ideal is generated by the Hecke polynomial in the
affine dot and any power of the ordinary dot with exponent at least the total weight. -/
theorem cyclotomicIdeal_eq_span_aeval_affineDot
    (Λ : I → ℕ) (a b : I → k)
    (ha : Pairwise fun c d ↦ IsUnit (a c - a d)) (hb : ∀ c, IsUnit (b c))
    {N : ℕ} (hN : (∑ c, Λ c) ≤ N) :
    cyclotomicIdeal P (n + 1) Λ =
      TwoSidedIdeal.span {aeval (affineDot P (0 : Fin (n + 1)) a b) (∏ c, (X - C (a c)) ^ Λ c),
        y 0 ^ N} := by
  let z := aeval (affineDot P (0 : Fin (n + 1)) a b) (∏ c, (X - C (a c)) ^ Λ c)
  let J : TwoSidedIdeal (QuiverHeckeAlgebra P (n + 1)) := TwoSidedIdeal.span {z, y 0 ^ N}
  let f := J.ringCon.mkₐ k
  have hker : TwoSidedIdeal.ker f.toRingHom = J := TwoSidedIdeal.ker_ringCon_mk' _
  have hz : z ∈ J := TwoSidedIdeal.subset_span (Set.mem_insert _ _)
  have hy : y 0 ^ N ∈ J := TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm ?_ ?_
  · have hnil : IsNilpotent (f (y 0)) := ⟨N, by
      rw [← map_pow]
      exact (TwoSidedIdeal.mem_ker (f := f.toRingHom)).mp (hker.symm ▸ hy)⟩
    have hf : aeval (f (affineDot P 0 a b)) (∏ c, (X - C (a c)) ^ Λ c) = 0 := by
      rw [aeval_algHom_apply]
      exact (TwoSidedIdeal.mem_ker (f := f.toRingHom)).mp (hker.symm ▸ hz)
    simpa only [hker] using cyclotomicIdeal_le_ker_of_aeval_affineDot_eq_zero f a b ha hb hnil hf
  · rw [TwoSidedIdeal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · apply (CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff z).mp
      dsimp only [z]
      rw [← aeval_algHom_apply]
      exact CyclotomicQuiverHeckeAlgebra.aeval_mkAlgHom_affineDot Λ a b
    · apply (CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff (y 0 ^ N)).mp
      rw [map_pow]
      exact pow_eq_zero_of_le hN (CyclotomicQuiverHeckeAlgebra.mkAlgHom_y_pow_sum_eq_zero 0 rfl)

end TauCeti.KLR.QuiverHeckeAlgebra
