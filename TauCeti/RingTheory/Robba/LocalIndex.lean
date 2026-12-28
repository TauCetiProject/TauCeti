/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Robba.LogarithmicPrimitive
import TauCeti.LinearAlgebra.BilinearForm.Prod
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The double index on an analytic annulus

A pair `(f, a)` represents a primitive `f + a L` with analytic differential,
where `f` converges at the positive radii in `I` and `dL = dt / t`. The linear map
`TauCeti.LaurentOn.logToPolynomial` identifies these pairs with a submodule of the
polynomial ring in the logarithm. Over additively torsion-free coefficients they
exhaust the polynomials with analytic differential.

The double index pairs two such primitives even when both have logarithmic terms.
It is characterized by alternation and the formula `B(f, G) = Res(f dG)` for analytic
`f`. The sign corresponds to the orientation with `Res(dt / t) = 1`. The construction
parallels `TauCeti.logLaurentIndex` for formal germs, but the product coefficients
are now infinite convolution sums. Alternation holds even over coefficient rings
with additive torsion.

The index is unchanged by restriction and isometric coefficient extension.
On open annuli over characteristic-zero fields, a substitution satisfying the chain
rule scales the index by the residue of the pullback of `dt / t`, provided the chosen
logarithm has this pullback as its differential. Rescaling and inversion also work
on closed annuli.

## References

* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957,
  Definitions 3.1–3.2 and Lemma 3.3.
* A. Besser and R. de Jeu, *The syntomic regulator for K₄ of curves*,
  Pacific J. Math. 260 (2012), Definition 7.1 and §8.
-/

public section

noncomputable section

namespace TauCeti.LaurentOn

open IsConvolutionRing (monomial)

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty]

/-! ### Alternation and the residue formula -/

variable (R I) in
/-- The double index `B(f + a L, g + b L) = Res(f d(g + b L)) - a Res(g dt / t)`. -/
def doubleIndex : LinearMap.BilinForm R (LaurentOn R I × R) :=
  let fst := LinearMap.fst R (LaurentOn R I) R
  let constCoeff := (LinearMap.proj (0 : ℤ)).comp (laurentOnCoeff R I).subtype
  let pair := (Algebra.lmul R (LaurentOn R I)).toLinearMap.compr₂ (residue R I)
  pair.compl₁₂ fst (logDerivative R I) -
    LinearMap.BilinForm.linMulLin (LinearMap.snd R _ _) (constCoeff.comp fst)

theorem doubleIndex_apply (F G : LaurentOn R I × R) :
    doubleIndex R I F G =
      residue R I (F.1 * logDerivative R I G) - F.2 * (G.1 : ℤ → R) 0 := (rfl)

/-- The analytic-first residue rule. -/
@[simp]
theorem doubleIndex_mk_zero_left (f : LaurentOn R I) (G : LaurentOn R I × R) :
    doubleIndex R I (f, 0) G = residue R I (f * logDerivative R I G) := by
  simp [doubleIndex_apply]

@[simp]
theorem doubleIndex_zero_mk_left (a : R) (G : LaurentOn R I × R) :
    doubleIndex R I (0, a) G = -(a * (G.1 : ℤ → R) 0) := by
  simp [doubleIndex_apply]

@[simp]
theorem doubleIndex_self (F : LaurentOn R I × R) : doubleIndex R I F F = 0 := by
  simp [doubleIndex_apply, logDerivative_apply, mul_add]

/-- The double index is alternating over every complete ultrametric normed commutative ring. -/
theorem doubleIndex_isAlt : (doubleIndex R I).IsAlt := doubleIndex_self

/-- The analytic-second residue rule, with the opposite sign. -/
@[simp]
theorem doubleIndex_mk_zero_right (F : LaurentOn R I × R) (g : LaurentOn R I) :
    doubleIndex R I F (g, 0) = -residue R I (g * logDerivative R I F) := by
  rw [← doubleIndex_isAlt.neg_eq, doubleIndex_mk_zero_left]

@[simp]
theorem doubleIndex_zero_mk_right (F : LaurentOn R I × R) (b : R) :
    doubleIndex R I F (0, b) = b * (F.1 : ℤ → R) 0 := by
  rw [← doubleIndex_isAlt.neg_eq, doubleIndex_zero_mk_left, neg_neg]

/-- A constant in the first slot pairs with the residue of the second differential. -/
@[simp high]
theorem doubleIndex_algebraMap_left (a : R) (G : LaurentOn R I × R) :
    doubleIndex R I (algebraMap R _ a, 0) G = a * G.2 := by
  rw [doubleIndex_mk_zero_left, ← Algebra.smul_def, map_smul, residue_logDerivative, smul_eq_mul]

@[simp high]
theorem doubleIndex_algebraMap_right (F : LaurentOn R I × R) (b : R) :
    doubleIndex R I F (algebraMap R _ b, 0) = -(b * F.2) := by
  rw [← doubleIndex_isAlt.neg_eq, doubleIndex_algebraMap_left]

/-- Adding constants to the primitives changes the index by the signed residue terms. -/
theorem doubleIndex_add_algebraMap (F G : LaurentOn R I × R) (a b : R) :
    doubleIndex R I (F + (algebraMap R _ a, 0)) (G + (algebraMap R _ b, 0)) =
      doubleIndex R I F G + a * G.2 - b * F.2 := by
  simp only [map_add, LinearMap.add_apply, doubleIndex_algebraMap_left,
    doubleIndex_algebraMap_right]
  ring

/-- An alternating bilinear form satisfying the analytic-first rule up to a factor
is the corresponding multiple of the double index. -/
theorem eq_smul_doubleIndex_of_isAlt {B : LinearMap.BilinForm R (LaurentOn R I × R)}
    (hB : B.IsAlt) (c : R) (h : ∀ f G, B (f, 0) G = c * residue R I (f * logDerivative R I G)) :
    B = c • doubleIndex R I := by
  refine hB.prod_ext (doubleIndex_isAlt.smul c) fun f G ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, doubleIndex_mk_zero_left, h]

/-- **Uniqueness of the double index** from alternation and the analytic-first rule. -/
theorem eq_doubleIndex_of_isAlt {B : LinearMap.BilinForm R (LaurentOn R I × R)}
    (hB : B.IsAlt) (h : ∀ f G, B (f, 0) G = residue R I (f * logDerivative R I G)) :
    B = doubleIndex R I := by
  simpa using eq_smul_doubleIndex_of_isAlt hB 1 (by simpa using h)

/-! ### Restriction and change of coefficients -/

/-- Computing on a smaller annulus gives the same index. -/
@[simp]
theorem doubleIndex_restrict (h : J ⊆ I) (f g : LaurentOn R I) (a b : R) :
    doubleIndex R J (restrict h f, a) (restrict h g, b) = doubleIndex R I (f, a) (g, b) := by
  simp only [doubleIndex_apply, logDerivative_restrict, ← map_mul, residue_restrict, coe_restrict]

variable {σ : R →+* S} (hσ : Isometry σ)

/-- The double index commutes with isometric coefficient extension. -/
@[simp]
theorem doubleIndex_map (f g : LaurentOn R I) (a b : R) :
    doubleIndex S I (map σ hσ f, σ a) (map σ hσ g, σ b) =
      σ (doubleIndex R I (f, a) (g, b)) := by
  simp only [doubleIndex_apply, logDerivative_map, ← map_mul, residue_map, coe_map_apply, map_sub]

/-! ### Transport with a chosen logarithm -/

variable {φ : LaurentOn R I →ₐ[R] LaurentOn R J} {Λ : LaurentOn R J × R} {D : LaurentOn R J}

/-- When the differential of the chosen logarithm is the pullback of `dt / t`, the
double index transforms by the same factor as residues, including the sign of the
orientation. This version also applies to closed annuli. -/
theorem doubleIndex_logPullback_of_residue
    (hφ : ∀ f, derivative R J (φ f) = φ (derivative R I f) * D)
    (hΛ : logDerivative R J Λ = φ (monomial (-1) 1) * D)
    {c : R} (hres : ∀ w, residue R J (φ w * D) = c * residue R I w)
    (F G : LaurentOn R I × R) :
    doubleIndex R J (logPullback φ Λ F) (logPullback φ Λ G) = c * doubleIndex R I F G := by
  let B := (doubleIndex R J).compl₁₂ (logPullback φ Λ) (logPullback φ Λ)
  have hB : B.IsAlt := by
    intro H
    simpa only [B, LinearMap.compl₁₂_apply] using doubleIndex_self (logPullback φ Λ H)
  have heq : B = c • doubleIndex R I := by
    apply eq_smul_doubleIndex_of_isAlt hB
    intro f H
    simp only [B, LinearMap.compl₁₂_apply, logPullback_mk_zero, doubleIndex_mk_zero_left,
      logDerivative_logPullback hφ hΛ, ← mul_assoc, ← map_mul, hres]
  simpa only [B, LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul] using
    LinearMap.congr_fun₂ heq F G

/-! ### Rescaling and transport on open annuli -/

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {ψ : LaurentOn K I →ₐ[K] LaurentOn K J} {L : LaurentOn K J × K} {d : LaurentOn K J}

/-- Rescaling the parameter by a unit and adding a constant to the logarithm
preserves the double index, with the corresponding change of radii. -/
@[simp]
theorem doubleIndex_rescale (c : Kˣ) (δ : K) (h : ∀ ρ ∈ J, ‖(c : K)‖ * ρ ∈ I)
    (F G : LaurentOn K I × K) :
    doubleIndex K J (logPullback (rescale c h) (algebraMap K _ δ, 1) F)
      (logPullback (rescale c h) (algebraMap K _ δ, 1) G) = doubleIndex K I F G := by
  rw [doubleIndex_logPullback_of_residue (D := algebraMap K _ (c : K)) _ _ (c := 1) _, one_mul]
  · intro f
    rw [derivative_rescale, mul_comm]
    exact Algebra.smul_def (c : K) (rescale c h (derivative K I f))
  · simp [logDerivative_apply]
  · intro w
    rw [mul_comm, ← Algebra.smul_def, map_smul, residue_rescale, smul_eq_mul,
      mul_inv_cancel_left₀ c.ne_zero, one_mul]

variable [CharZero K]

/-- **Transport of the double index** over a characteristic-zero field with open
source radii `I`. The chosen logarithm must have differential equal to the pullback
of `dt / t`. Its logarithmic coefficient is the multiplier of the index. -/
theorem doubleIndex_logPullback (hI : IsOpen I)
    (hψ : ∀ f, derivative K J (ψ f) = ψ (derivative K I f) * d)
    (hL : logDerivative K J L = ψ (monomial (-1) 1) * d) (F G : LaurentOn K I × K) :
    doubleIndex K J (logPullback ψ L F) (logPullback ψ L G) = L.2 * doubleIndex K I F G := by
  simpa only [← hL, residue_logDerivative] using
    doubleIndex_logPullback_of_residue hψ hL (residue_pullback hI hψ) F G

end Field

/-! ### Reversing the orientation -/

variable (h : ∀ ρ ∈ J, 0 < ρ → ρ⁻¹ ∈ I)

/-- **Reversal negates the double index.** In the inverse coordinate the logarithm is
`δ - L`, allowing an arbitrary constant in the choice of logarithm. -/
@[simp]
theorem doubleIndex_invert (δ : R) (F G : LaurentOn R I × R) :
    doubleIndex R J (logPullback (invert h) (algebraMap R _ δ, -1) F)
      (logPullback (invert h) (algebraMap R _ δ, -1) G) = -doubleIndex R I F G := by
  rw [doubleIndex_logPullback_of_residue (derivative_invert h) _ (c := -1) _, neg_one_mul]
  · rw [← IsConvolutionRing.monomial_neg, invert_monomial, IsConvolutionRing.monomial_mul_monomial]
    simp [logDerivative_apply]
  · intro w
    rw [mul_neg (invert h w) (monomial (-2) 1), map_neg, residue_invert_mul, neg_one_mul]

end TauCeti.LaurentOn
