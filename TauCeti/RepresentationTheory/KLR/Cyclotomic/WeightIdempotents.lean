/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Algebra.Spectrum.GeneralizedIdempotents

/-!
# Recovering quiver Hecke weight idempotents from affine dots

In a representation with nilpotent dots, suppose each affine coordinate acts on a sequence
idempotent by its residue scalar plus a colour-dependent multiple of the dot. If distinct
residue scalars differ by units, evaluating suitable polynomials in these coordinates
recovers the sequence idempotents. On the first strand of a cyclotomic quotient the defining
relation gives the exponents directly, including the colours of weight zero.

This recovers the weight idempotents in the affine dot coordinates of Brundan and
Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda algebras*,
§§3.1, 3.5, 4.1 and 4.5.
-/

public section

open Polynomial

namespace TauCeti.KLR

open QuiverHeckeAlgebra

variable {I k B : Type*} [Fintype I] [DecidableEq I] [CommRing k] [Ring B] [Algebra k B]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

private theorem affine_pow_mul_map_e (f : QuiverHeckeAlgebra P n →ₐ[k] B)
    (r : Fin n) (i : Fin n → I) {x : B} {a b : k}
    (hx : x * f (e i) = a • f (e i) + b • (f (y r) * f (e i))) (m : ℕ) :
    (x - algebraMap k B a) ^ m * f (e i) = b ^ m • (f (y r) ^ m * f (e i)) := by
  have h : SemiconjBy (f (e i)) (b • f (y r)) (x - algebraMap k B a) := by
    rw [SemiconjBy, sub_mul, mul_smul_comm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, hx, add_sub_cancel_left, ((commute_y_e r i).map f).eq]
  rw [← (h.pow_right m).eq, smul_pow, mul_smul_comm, (((commute_y_e r i).map f).pow_left m).eq]

namespace QuiverHeckeAlgebra

/-- With nilpotent dots on the sequence idempotents, each sequence idempotent is a product of
polynomials in affine dot coordinates. The exponent at each position may depend on its
colour. The affine slopes can be arbitrary, while the residue scalars at each position must
have unit pairwise differences. -/
theorem exists_prod_aeval_affine_eq_map_e (f : QuiverHeckeAlgebra P n →ₐ[k] B)
    (x : Fin n → B) (a b : Fin n → I → k) (N : Fin n → I → ℕ)
    (hx : ∀ r i, x r * f (e i) = a r (i r) • f (e i) + b r (i r) • (f (y r) * f (e i)))
    (ha : ∀ r, Pairwise fun c d ↦ IsUnit (a r c - a r d))
    (hN : ∀ r i, f (y r) ^ N r (i r) * f (e i) = 0) (j : Fin n → I) :
    ∃ p : Fin n → k[X], (List.ofFn fun r ↦ aeval (x r) (p r)).prod = f (e j) := by
  have he : ∑ i : Fin n → I, f (e i) = 1 := by rw [← map_sum, sum_e, map_one]
  simpa only [List.ofFn_eq_map] using
    exists_list_prod_aeval_eq_of_pow_sub_mul_eq_zero x (fun i ↦ f (e i)) id
      Function.injective_id he a N ha
      (fun r i ↦ by simp only [id_eq, affine_pow_mul_map_e f r i (hx r i), hN, smul_zero])
      j (List.finRange n) List.mem_finRange

/-- If all affine slopes are units, the affine dots generate the same subalgebra as the
dots and sequence idempotents together. -/
theorem adjoin_range_affine_eq (f : QuiverHeckeAlgebra P n →ₐ[k] B)
    (x : Fin n → B) (a : Fin n → I → k) (b : Fin n → I → kˣ) (N : Fin n → I → ℕ)
    (hx : ∀ r i, x r * f (e i) =
      a r (i r) • f (e i) + (b r (i r) : k) • (f (y r) * f (e i)))
    (ha : ∀ r, Pairwise fun c d ↦ IsUnit (a r c - a r d))
    (hN : ∀ r i, f (y r) ^ N r (i r) * f (e i) = 0) :
    Algebra.adjoin k (Set.range x) = Algebra.adjoin k (Set.range (f ∘ e) ∪ Set.range (f ∘ y)) := by
  have he : ∑ i : Fin n → I, f (e i) = 1 := by rw [← map_sum, sum_e, map_one]
  apply le_antisymm
  · let S := Algebra.adjoin k (Set.range (f ∘ e) ∪ Set.range (f ∘ y))
    refine Algebra.adjoin_le ?_
    rintro z ⟨r, rfl⟩
    rw [← mul_one (x r), ← he, Finset.mul_sum]
    refine S.sum_mem fun i _ ↦ ?_
    have hei : f (e i) ∈ S := Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    have hyr : f (y r) ∈ S := Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)
    rw [hx]
    exact S.add_mem (S.smul_mem hei _) (S.smul_mem (S.mul_mem hyr hei) _)
  · let S := Algebra.adjoin k (Set.range x)
    have hei (i : Fin n → I) : f (e i) ∈ S := by
      obtain ⟨p, hp⟩ := exists_prod_aeval_affine_eq_map_e f x a (fun r c ↦ (b r c : k)) N hx ha hN i
      rw [← hp, List.ofFn_eq_map]
      refine S.list_prod_mem fun _ hz ↦ ?_
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hz
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self r))
        (aeval_mem_adjoin_singleton k (x r))
    refine Algebra.adjoin_le fun z hz ↦ ?_
    rcases hz with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · exact hei i
    · simp only [Function.comp_apply]
      rw [← mul_one (f (y r)), ← he, Finset.mul_sum]
      refine S.sum_mem fun i _ ↦ ?_
      have h := S.mul_mem (S.sub_mem (Algebra.subset_adjoin (Set.mem_range_self r))
        (S.algebraMap_mem (a r (i r)))) (hei i)
      have h' := S.smul_mem h (↑((b r (i r))⁻¹) : k)
      have hpow := affine_pow_mul_map_e f r i (hx r i) 1
      simp only [pow_one] at hpow
      simpa only [hpow, smul_smul, Units.inv_mul, one_smul] using h'

end QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

variable {Λ : I → ℕ}

/-- A polynomial in the first affine dot recovers the sum of all sequence idempotents of a
given first colour. The polynomial can use the defining cyclotomic exponents. -/
theorem exists_aeval_affine_eq_sum_mkAlgHom_e
    (r : Fin n) (hr : (r : ℕ) = 0) (x : CyclotomicQuiverHeckeAlgebra P n Λ)
    (a b : I → k)
    (hx : ∀ i, x * mkAlgHom (e i) =
      a (i r) • mkAlgHom (e i) + b (i r) • (mkAlgHom (y r) * mkAlgHom (e i)))
    (ha : Pairwise fun c d ↦ IsUnit (a c - a d)) (c : I) :
    ∃ p : k[X], aeval x p = ∑ i : Fin n → I with i r = c, mkAlgHom (e i) := by
  obtain ⟨p, hp⟩ := exists_aeval_mul_eq_ite_of_pow_sub_mul_eq_zero x
    (fun i ↦ mkAlgHom (e (P := P) i)) (fun i ↦ i r) a Λ ha
    (fun i ↦ by
      rw [affine_pow_mul_map_e mkAlgHom r i (hx i), mkAlgHom_y_pow_mul_mkAlgHom_e r hr i,
        smul_zero]) c
  refine ⟨p, ?_⟩
  rw [← mul_one (aeval x p), ← map_one (mkAlgHom (P := P) (Λ := Λ)), ← sum_e, map_sum,
    Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ hp i

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
