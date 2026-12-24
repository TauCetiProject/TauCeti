/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.RepresentationTheory.KLR.Scalars

/-!
# The cyclotomic polynomial in affine dot coordinates

For each colour `c`, take a scalar `a c` and a unit `b c`. The affine dot acts on a sequence
with colour `c` at that position as `a c + b c • y`. If `a c - a d` is a unit for all
distinct colours `c ≠ d`, the single Hecke polynomial `∏ c, (X - C (a c)) ^ Λ c` at the first affine
dot is equivalent, on representations with nilpotent first KLR dot, to the sequencewise
cyclotomic relations. This handles both additive and multiplicative choices of dot coordinates
in the Brundan–Kleshchev comparison.

The polynomial relation holds in the cyclotomic quotient. Under the unit hypotheses above,
it presents that quotient together with `y₁ ^ N = 0` for any `N ≥ ∑ c, Λ c`.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda
  algebras*, §§3.5 and 4.5, for the cyclotomic relation in the two dot normalizations.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace TauCeti.KLR.QuiverHeckeAlgebra
open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

private def affineDotFamily (r : Fin n) (a b : I → k) (i : Fin n → I) :
    MvPolynomial (Fin n) k :=
  MvPolynomial.C (a (i r)) + MvPolynomial.C (b (i r)) * MvPolynomial.X r

/-- The dot with affine coordinate `a c + b c • y` on the sequences of colour `c` at `r`.
The same expression also makes sense for nonunit slopes. -/
def affineDot (P : Parameters A k) (r : Fin n) (a b : I → k) : QuiverHeckeAlgebra P n :=
  polynomialFamilyMap P n (affineDotFamily r a b)

private theorem orderedProdEval_affineDotFamily (r : Fin n) (a b : I → k) (i : Fin n → I) :
    orderedProdEval (y (P := P)) (affineDotFamily r a b i) =
      algebraMap k _ (a (i r)) + b (i r) • y r := by
  simp only [affineDotFamily, map_add, orderedProdEval_y_mul, orderedProdEval_C,
    orderedProdEval_X, Algebra.smul_def]

/-- The affine dot is the sum of its affine expressions on the sequence idempotents. -/
theorem affineDot_def (r : Fin n) (a b : I → k) :
    affineDot P r a b =
      ∑ i : Fin n → I, (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := by
  simp only [affineDot, polynomialFamilyMap_apply, orderedProdEval_affineDotFamily]

/-- The affine dot restricted to a sequence idempotent is the affine function of the ordinary dot
for that sequence's colour. -/
@[simp]
theorem affineDot_mul_e (r : Fin n) (a b : I → k) (i : Fin n → I) :
    affineDot P r a b * e i = (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := by
  rw [affineDot, polynomialFamilyMap_mul_e, orderedProdEval_affineDotFamily]

/-- Affine dots commute with sequence idempotents. -/
theorem commute_affineDot_e (r : Fin n) (a b : I → k) (i : Fin n → I) :
    Commute (affineDot P r a b) (e i) :=
  commute_polynomialFamilyMap_e _ i

/-- Left multiplication by a sequence idempotent restricts the affine dot to that sequence. -/
@[simp]
theorem e_mul_affineDot (r : Fin n) (a b : I → k) (i : Fin n → I) :
    e i * affineDot P r a b = (algebraMap k _ (a (i r)) + b (i r) • y r) * e i := by
  rw [← (commute_affineDot_e r a b i).eq, affineDot_mul_e]

/-- Affine dots commute with ordinary dots on every strand. -/
theorem commute_affineDot_y (r s : Fin n) (a b : I → k) :
    Commute (affineDot P r a b) (y s) :=
  commute_polynomialFamilyMap_y _ s

/-- Affine dots for arbitrary strands and coefficient families commute. -/
theorem commute_affineDot_affineDot (r s : Fin n) (a b a' b' : I → k) :
    Commute (affineDot P r a b) (affineDot P s a' b') :=
  (Commute.all (affineDotFamily r a b) (affineDotFamily s a' b')).map (polynomialFamilyMap P n)

/-- A crossing commutes with the affine dot on a strand disjoint from the crossing. -/
theorem commute_psi_affineDot (s : Fin (n - 1)) (r : Fin n) (a b : I → k)
    (h₀ : r ≠ strand s) (h₁ : r ≠ strandSucc s) :
    Commute (psi s) (affineDot P r a b) := by
  have hs := Equiv.swap_apply_of_ne_of_ne h₀ h₁
  have hdem (i : Fin n → I) :
      demazure k (strand_ne_strandSucc s) (affineDotFamily r a b i) = 0 := by
    apply (demazure_eq_zero_iff _).mpr
    simp [affineDotFamily, hs]
  rw [commute_iff_eq, affineDot, psi_mul_polynomialFamilyMap]
  simp only [hdem, ite_self, ← Pi.zero_def, map_zero, sub_zero]
  congr 2
  funext i
  simp [affineDotFamily, hs]

/-- On each sequence idempotent, a polynomial in the affine dot evaluates at the affine
coordinate of that sequence's colour. This also holds after applying an algebra homomorphism. -/
theorem aeval_affineDot_mul_e {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (r : Fin n) (a b : I → k) (i : Fin n → I)
    (p : k[X]) :
    aeval (f (affineDot P r a b)) p * f (e i) =
      aeval (algebraMap k B (a (i r)) + b (i r) • f (y r)) p * f (e i) := by
  let g := MvPolynomial.aevalOfCommute (R := k) (y (P := P) (n := n)) commute_y
  rw [affineDot, aeval_algHom_apply, ← map_mul, aeval_algHom_apply,
    polynomialFamilyMap_mul_e, ← aevalOfCommute_y]
  have hcoord : aeval (affineDotFamily r a b) p i = aeval (affineDotFamily r a b i) p :=
    (aeval_algHom_apply (Pi.evalAlgHom k _ i) (affineDotFamily r a b) p).symm
  rw [hcoord, ← aeval_algHom_apply g, map_mul, ← aeval_algHom_apply f]
  simp only [g, aevalOfCommute_y, orderedProdEval_affineDotFamily, map_add, AlgHom.commutes,
    map_smul]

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
cuts out the cyclotomic relations if every slope `b c` is a unit and `a c - a d` is a unit
for all distinct colours `c ≠ d`. -/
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

/-- If every slope `b c` is a unit and `a c - a d` is a unit for all distinct colours
`c ≠ d`, the cyclotomic ideal is generated by the Hecke polynomial in the first affine dot
and any power of the first ordinary dot with exponent at least the total weight. -/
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
