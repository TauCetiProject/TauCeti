/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.RingTheory.Localization.Away.Gluing
public import TauCeti.RingTheory.MvPolynomial.Localization.Basic
import TauCeti.Algebra.MvPolynomial.Map

/-!
# Polynomials over a cover of the coefficient ring by basic opens

Let `(fᵢ)` be a family generating the unit ideal of a commutative ring `R`, so that the basic
open subsets `D(fᵢ)` cover `Spec R`, and let `Sᵢ` be the localization `R[1/fᵢ]`. Polynomials over
`R` in any set `σ` of variables behave like functions on this cover:

* a polynomial over `R` lies in an ideal `I` of `R[σ]` as soon as its image over each `Sᵢ` lies
  in the extension of `I` to `Sᵢ[σ]` (`MvPolynomial.mem_of_forall_map_mem_map_away`);
* polynomials over the `Sᵢ` whose images over every `R[1/(fᵢfⱼ)]` agree are the images of a
  unique polynomial over `R` (`MvPolynomial.existsUnique_map_eq_of_span_eq_top`);
* for a monomial order, a polynomial over a nontrivial `R` that is monic with leading exponent `e`
  over every nonzero `Sᵢ` is monic with leading exponent `e`
  (`MonomialOrder.monic_and_degree_eq_of_span_eq_top`).

The first rests on the description of the contraction of an extended polynomial ideal from a
localization of the coefficients (`MvPolynomial.map_mem_map_iff_exists_C_mul_mem`): a polynomial
over `R` lies in the extension of `I` exactly when some constant from the inverted submonoid
multiplies it into `I`. The second is the corresponding statement for the ring `R[σ]` and the
family of constants `C fᵢ`, because `Sᵢ[σ]` is the localization of `R[σ]` away from `C fᵢ`
(`MvPolynomial.isLocalization_away_C`). The third reads off the coefficients at `e` and above over
the `Sᵢ`, and holds for commutative semirings.

These are the local tests used to check that polynomial data given on a cover of the parameter
space, such as reduced Gröbner bases on charts, comes from data over `R`.
-/

public section

namespace MvPolynomial

attribute [local instance] algebraMvPolynomial

variable {σ R : Type*} [CommRing R] {ι : Type*} {f : ι → R} {S : ι → Type*}
  [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, IsLocalization.Away (f i) (S i)]

/-- **Ideal membership is local on the coefficients.** Let `(fᵢ)` generate the unit ideal of `R`
and let `Sᵢ` be the localization `R[1/fᵢ]`. A polynomial over `R` whose image over each `Sᵢ` lies
in the extension of an ideal `I` of `R[σ]` lies in `I`. -/
theorem mem_of_forall_map_mem_map_away (hf : Ideal.span (Set.range f) = ⊤)
    {I : Ideal (MvPolynomial σ R)} {p : MvPolynomial σ R}
    (h : ∀ i, map (algebraMap R (S i)) p ∈ I.map (map (algebraMap R (S i)))) : p ∈ I := by
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (I.restrictScalars R) _ hf p ?_
  rintro ⟨_, i, rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (map_mem_map_iff_exists_C_mul_mem (Submonoid.powers (f i)) I p).1 (h i)
  exact ⟨n, by rwa [Submodule.restrictScalars_mem, smul_eq_C_mul]⟩

/-- **Gluing polynomials along a cover of the coefficient ring.** Let `(fᵢ)` generate the unit
ideal of `R`, let `Sᵢ = R[1/fᵢ]` and `Sᵢⱼ = R[1/(fᵢfⱼ)]`, with ring homomorphisms `Sᵢ → Sᵢⱼ` and
`Sⱼ → Sᵢⱼ` compatible with the maps from `R`. If polynomials `pᵢ` over `Sᵢ` have the same images
over every `Sᵢⱼ`, they are the images of a unique polynomial over `R`. -/
theorem existsUnique_map_eq_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {Sij : ι → ι → Type*} [∀ i j, CommRing (Sij i j)] [∀ i j, Algebra R (Sij i j)]
    [∀ i j, IsLocalization.Away (f i * f j) (Sij i j)]
    {ρl : ∀ i j, S i →+* Sij i j} {ρr : ∀ i j, S j →+* Sij i j}
    (hρl : ∀ i j r, ρl i j (algebraMap R (S i) r) = algebraMap R (Sij i j) r)
    (hρr : ∀ i j r, ρr i j (algebraMap R (S j) r) = algebraMap R (Sij i j) r)
    (p : ∀ i, MvPolynomial σ (S i)) (hp : ∀ i j, map (ρl i j) (p i) = map (ρr i j) (p j)) :
    ∃! q : MvPolynomial σ R, ∀ i, map (algebraMap R (S i)) q = p i := by
  have _ (i : ι) := isLocalization_away_C (σ := σ) (f i) (S i)
  have _ (i j : ι) : IsLocalization.Away (C (f i) * C (f j) : MvPolynomial σ R)
      (MvPolynomial σ (Sij i j)) := by
    rw [← map_mul]
    exact isLocalization_away_C _ _
  have hC : Ideal.span (Set.range fun i ↦ (C (f i) : MvPolynomial σ R)) = ⊤ := by
    rw [Set.range_comp', ← Ideal.map_span, hf, Ideal.map_top]
  simpa only [algebraMap_def] using
    IsLocalization.Away.existsUnique_algebraMap_eq_of_span_eq_top
      (Bi := fun i ↦ MvPolynomial σ (S i)) (Bij := fun i j ↦ MvPolynomial σ (Sij i j))
      (ρl := fun i j ↦ map (ρl i j)) (ρr := fun i j ↦ map (ρr i j))
      (fun i j ↦ map_map_of_comp_eq (RingHom.ext (hρl i j)))
      (fun i j ↦ map_map_of_comp_eq (RingHom.ext (hρr i j))) hC p hp

end MvPolynomial

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ} {ι : Type*} {f : ι → R}
  {S : ι → Type*} [∀ i, CommSemiring (S i)] [∀ i, Algebra R (S i)]
  [∀ i, IsLocalization.Away (f i) (S i)]

/-- **Leading exponents and monicity are local on the coefficients.** Let `(fᵢ)` generate the
unit ideal of a nontrivial commutative semiring `R` and let `Sᵢ = R[1/fᵢ]`. A polynomial over `R`
that is monic with leading exponent `e` over every nonzero `Sᵢ` is monic with leading exponent `e`:
its coefficients at `e` and above can be read off over the `Sᵢ`. -/
theorem monic_and_degree_eq_of_span_eq_top [Nontrivial R]
    (hf : Ideal.span (Set.range f) = ⊤) {p : MvPolynomial σ R} {e : σ →₀ ℕ}
    (h : ∀ i, Nontrivial (S i) →
      m.Monic (map (algebraMap R (S i)) p) ∧ m.degree (map (algebraMap R (S i)) p) = e) :
    m.Monic p ∧ m.degree p = e := by
  have hcoeff : p.coeff e = 1 := by
    refine IsLocalization.Away.eq_of_span_eq_top (S := S) hf fun i ↦ ?_
    rcases subsingleton_or_nontrivial (S i) with hS | hS
    · exact Subsingleton.elim _ _
    have h1 := (h i hS).1.coeff_degree
    rwa [(h i hS).2, coeff_map, ← map_one (algebraMap R (S i))] at h1
  have hdeg : m.degree p = e := by
    refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun d hd ↦ ?_)
      (m.le_degree (by simp [mem_support_iff, hcoeff])))
    obtain ⟨i, hi⟩ : ∃ i, algebraMap R (S i) (p.coeff d) ≠ 0 := by
      by_contra! h'
      exact mem_support_iff.1 hd (IsLocalization.Away.eq_zero_of_span_eq_top hf h')
    have hS : Nontrivial (S i) := nontrivial_of_ne _ _ hi
    rw [← (h i hS).2]
    exact m.le_degree (by rwa [mem_support_iff, coeff_map])
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff], hdeg⟩

end MonomialOrder
