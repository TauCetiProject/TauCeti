/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Robba.LogarithmicPrimitive
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The double index on an analytic annulus

Write a primitive with analytic differential as a pair `(f, a)` representing `f + a L`,
where `f` converges at the positive radii in `I` and `dL = dt / t`. The linear map
`TauCeti.LaurentOn.logToPolynomial` identifies these pairs with a submodule of the
polynomial ring in the logarithm. Only the module structure on pairs is used.

The double index pairs two such primitives even when both have logarithmic terms.
It is characterized by alternation and the formula `B(f, G) = Res(f dG)` for analytic
`f`. The sign corresponds to the orientation with `Res(dt / t) = 1`. The construction
parallels `TauCeti.logLaurentIndex` for formal germs, but the product coefficients
are now infinite convolution sums. Pairing opposite exponents proves alternation
even over coefficient rings with additive torsion.

The index is unchanged by restriction and isometric coefficient extension.
On open annuli over characteristic-zero fields, a substitution satisfying the chain
rule scales the index by the residue of the pullback of `dt / t`. In particular we
compute the effect of rescaling and inversion, which also works on closed annuli.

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
open Polynomial (C X)

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty]

/-! ### Primitives with one logarithmic term -/

variable (R I) in
/-- The inclusion `(f, a) ↦ f + a L` into the polynomial ring in the logarithm. -/
def logToPolynomial : LaurentOn R I × R →ₗ[R] Polynomial (LaurentOn R I) :=
  Polynomial.CAlgHom.toLinearMap.coprod (LinearMap.toSpanSingleton R _ X)

theorem logToPolynomial_apply (F : LaurentOn R I × R) :
    logToPolynomial R I F = C F.1 + F.2 • X := (rfl)

@[simp]
theorem coeff_zero_logToPolynomial (F : LaurentOn R I × R) :
    (logToPolynomial R I F).coeff 0 = F.1 := by
  simp [logToPolynomial_apply]

@[simp]
theorem coeff_one_logToPolynomial (F : LaurentOn R I × R) :
    (logToPolynomial R I F).coeff 1 = algebraMap R _ F.2 := by
  simp [logToPolynomial_apply, Algebra.smul_def]

@[simp]
theorem logToPolynomial_mk_zero (f : LaurentOn R I) :
    logToPolynomial R I (f, 0) = C f := by simp [logToPolynomial_apply]

@[simp]
theorem logToPolynomial_zero_one : logToPolynomial R I (0, 1) = X := by
  simp [logToPolynomial_apply]

/-- The two coefficients of a primitive are uniquely determined. -/
theorem logToPolynomial_injective : Function.Injective (logToPolynomial R I) := by
  intro F G h
  refine Prod.ext ?_ ?_
  · simpa using congrArg (fun p : Polynomial (LaurentOn R I) ↦ p.coeff 0) h
  · simpa using congrArg (fun p : Polynomial (LaurentOn R I) ↦ (p.coeff 1 : ℤ → R) 0) h

variable (R I) in
/-- The analytic coefficient of `d(f + a L) = (f' + a t⁻¹) dt`. -/
def logDerivative : LaurentOn R I × R →ₗ[R] LaurentOn R I :=
  (derivative R I).toLinearMap.coprod (LinearMap.toSpanSingleton R _ (monomial (-1) 1))

theorem logDerivative_apply (F : LaurentOn R I × R) :
    logDerivative R I F = derivative R I F.1 + F.2 • monomial (-1) 1 := (rfl)

@[simp]
theorem logDerivative_mk_zero (f : LaurentOn R I) :
    logDerivative R I (f, 0) = derivative R I f := by simp [logDerivative_apply]

@[simp]
theorem logDerivative_zero_mk (a : R) :
    logDerivative R I (0, a) = monomial (-1) a := by simp [logDerivative_apply]

/-- The logarithmic coefficient is the residue of the differential. -/
@[simp]
theorem residue_logDerivative (F : LaurentOn R I × R) :
    residue R I (logDerivative R I F) = F.2 := by simp [logDerivative_apply]

/-- Differentiating the polynomial representing a pair gives its analytic differential. -/
@[simp]
theorem derivativeAdjoinLog_logToPolynomial (F : LaurentOn R I × R) :
    derivativeAdjoinLog R I (logToPolynomial R I F) = C (logDerivative R I F) := by
  rw [logToPolynomial_apply, map_add, Derivation.map_smul, derivativeAdjoinLog_X,
    derivativeAdjoinLog_C, Polynomial.smul_C, ← Polynomial.C_add, logDerivative_apply]

/-- Without additive torsion the image consists precisely of the polynomials
whose differential contains no logarithm. -/
theorem mem_range_logToPolynomial_iff [IsAddTorsionFree R] {p : Polynomial (LaurentOn R I)} :
    p ∈ LinearMap.range (logToPolynomial R I) ↔ derivativeAdjoinLog R I p ∈ Set.range C := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨_, (derivativeAdjoinLog_logToPolynomial F).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨f, -, hf⟩ := derivativeAdjoinLog_eq_C_iff.mp hw.symm
    exact ⟨(f, residue R I w), by rw [logToPolynomial_apply, hf]⟩

/-- Over coefficients without additive torsion the kernel consists of scalar constants. -/
theorem logDerivative_eq_zero_iff [IsAddTorsionFree R] {F : LaurentOn R I × R} :
    logDerivative R I F = 0 ↔ ∃ c : R, F = (algebraMap R _ c, 0) := by
  constructor
  · intro h
    have hp : derivativeAdjoinLog R I (logToPolynomial R I F) = 0 := by simp [h]
    obtain ⟨c, hc⟩ := derivativeAdjoinLog_eq_zero_iff.mp hp
    exact ⟨c, logToPolynomial_injective (by rw [hc, logToPolynomial_mk_zero,
      Polynomial.algebraMap_apply])⟩
  · rintro ⟨c, rfl⟩
    simp

/-! ### Alternation and the residue formula -/

/-- The residue of `f df` vanishes. Opposite indices in the convolution cancel
without dividing by two. -/
@[simp]
theorem residue_mul_derivative_self (f : LaurentOn R I) :
    residue R I (f * derivative R I f) = 0 := by
  rw [mul_comm, residue_apply]
  have hs := IsConvolutionRing.hasSum_coeff_mul (derivative R I f) f (-1)
  rw [← hs.tsum_eq, tsum_int_eq_zero_add_tsum_pnat hs.summable]
  have hneg (n : ℤ) : (derivative R I f : ℤ → R) (-1 - -n) * (f : ℤ → R) (-n) =
      -((derivative R I f : ℤ → R) (-1 - n) * (f : ℤ → R) n) := by
    simp only [IsConvolutionRing.coe_derivative, laurentDerivative_apply, zsmul_eq_mul,
      show -1 - -n + 1 = n by omega, show -1 - n + 1 = -n by omega, Int.cast_neg]
    ring
  simp only [hneg, tsum_neg]
  simp

/-- Multiplication by `t⁻¹` moves the constant coefficient into the residue. -/
@[simp]
theorem residue_mul_monomial_neg_one (f : LaurentOn R I) (a : R) :
    residue R I (f * monomial (-1) a) = a * (f : ℤ → R) 0 := by
  rw [mul_comm, residue_apply, IsConvolutionRing.coe_monomial_mul_apply, sub_self]

variable (R I) in
/-- The double index `B(f + a L, g + b L) = Res(f d(g + b L)) - a Res(g dt / t)`. -/
def doubleIndex : LinearMap.BilinForm R (LaurentOn R I × R) :=
  let fst := LinearMap.fst R (LaurentOn R I) R
  let constCoeff := (LinearMap.proj (0 : ℤ)).comp (laurentOnCoeff R I).subtype
  let pair := (Algebra.lmul R (LaurentOn R I)).toLinearMap.compr₂ (residue R I)
  pair.compl₁₂ fst (logDerivative R I) -
    (LinearMap.mul R R).compl₁₂ (LinearMap.snd R _ _) (constCoeff.comp fst)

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

theorem doubleIndex_eq_neg_swap (F G : LaurentOn R I × R) :
    doubleIndex R I F G = -doubleIndex R I G F :=
  (doubleIndex_isAlt.neg_eq G F).symm

/-- The analytic-second residue rule, with the opposite sign. -/
@[simp]
theorem doubleIndex_mk_zero_right (F : LaurentOn R I × R) (g : LaurentOn R I) :
    doubleIndex R I F (g, 0) = -residue R I (g * logDerivative R I F) := by
  rw [doubleIndex_eq_neg_swap, doubleIndex_mk_zero_left]

@[simp]
theorem doubleIndex_zero_mk_right (F : LaurentOn R I × R) (b : R) :
    doubleIndex R I F (0, b) = b * (F.1 : ℤ → R) 0 := by
  rw [doubleIndex_eq_neg_swap, doubleIndex_zero_mk_left, neg_neg]

/-- A constant in the first slot pairs with the residue of the second differential. -/
theorem doubleIndex_algebraMap_left (a : R) (G : LaurentOn R I × R) :
    doubleIndex R I (algebraMap R _ a, 0) G = a * G.2 := by
  rw [doubleIndex_mk_zero_left, ← Algebra.smul_def, map_smul, residue_logDerivative, smul_eq_mul]

theorem doubleIndex_algebraMap_right (F : LaurentOn R I × R) (b : R) :
    doubleIndex R I F (algebraMap R _ b, 0) = -(b * F.2) := by
  rw [doubleIndex_eq_neg_swap, doubleIndex_algebraMap_left]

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
  have split (F : LaurentOn R I × R) :
      F = (F.1, 0) + F.2 • ((0 : LaurentOn R I), (1 : R)) := by simp
  have hL (G : LaurentOn R I × R) : B (0, 1) G = -(c * (G.1 : ℤ → R) 0) := by
    rw [← hB.neg_eq]
    conv_lhs => rw [split G]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB.self_eq_zero, h]
    simp
  refine LinearMap.ext₂ fun F G ↦ ?_
  conv_lhs => rw [split F]
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h, hL]
  simp only [LinearMap.smul_apply, doubleIndex_apply, smul_eq_mul]
  ring

/-- **Uniqueness of the double index** from alternation and the analytic-first rule. -/
theorem eq_doubleIndex_of_isAlt {B : LinearMap.BilinForm R (LaurentOn R I × R)}
    (hB : B.IsAlt) (h : ∀ f G, B (f, 0) G = residue R I (f * logDerivative R I G)) :
    B = doubleIndex R I := by
  simpa using eq_smul_doubleIndex_of_isAlt hB 1 (by simpa using h)

/-! ### Restriction and change of coefficients -/

@[simp]
theorem logToPolynomial_restrict (h : J ⊆ I) (f : LaurentOn R I) (a : R) :
    logToPolynomial R J (restrict h f, a) =
      (logToPolynomial R I (f, a)).map (restrict h).toRingHom := by
  simp [logToPolynomial_apply, Algebra.smul_def, Polynomial.algebraMap_apply]

@[simp]
theorem logDerivative_restrict (h : J ⊆ I) (f : LaurentOn R I) (a : R) :
    logDerivative R J (restrict h f, a) = restrict h (logDerivative R I (f, a)) := by
  simp [logDerivative_apply, restrict_derivative]

/-- Computing on a smaller annulus gives the same index. -/
@[simp]
theorem doubleIndex_restrict (h : J ⊆ I) (f g : LaurentOn R I) (a b : R) :
    doubleIndex R J (restrict h f, a) (restrict h g, b) = doubleIndex R I (f, a) (g, b) := by
  simp only [doubleIndex_apply, logDerivative_restrict, ← map_mul, residue_restrict, coe_restrict]

variable {σ : R →+* S} (hσ : Isometry σ)

@[simp]
theorem logToPolynomial_map (f : LaurentOn R I) (a : R) :
    logToPolynomial S I (map σ hσ f, σ a) = (logToPolynomial R I (f, a)).map (map σ hσ) := by
  simp [logToPolynomial_apply, Algebra.smul_def, Polynomial.algebraMap_apply]

@[simp]
theorem logDerivative_map (f : LaurentOn R I) (a : R) :
    logDerivative S I (map σ hσ f, σ a) = map σ hσ (logDerivative R I (f, a)) := by
  simp [logDerivative_apply, map_derivative]

/-- The double index commutes with isometric coefficient extension. -/
@[simp]
theorem doubleIndex_map (f g : LaurentOn R I) (a b : R) :
    doubleIndex S I (map σ hσ f, σ a) (map σ hσ g, σ b) =
      σ (doubleIndex R I (f, a) (g, b)) := by
  simp only [doubleIndex_apply, logDerivative_map, ← map_mul, residue_map, coe_map_apply, map_sub]

/-! ### Transport with a chosen logarithm -/

/-- Substitution on primitives, sending the analytic part through `φ` and the
logarithm to `Λ`. The two coordinates are the analytic and logarithmic parts. -/
def logPullback (φ : LaurentOn R I →ₐ[R] LaurentOn R J) (Λ : LaurentOn R J × R) :
    LaurentOn R I × R →ₗ[R] LaurentOn R J × R :=
  ((LinearMap.inl R _ _).comp φ.toLinearMap).coprod (LinearMap.toSpanSingleton R _ Λ)

variable (φ : LaurentOn R I →ₐ[R] LaurentOn R J) (Λ : LaurentOn R J × R)

theorem logPullback_apply (F : LaurentOn R I × R) :
    logPullback φ Λ F = (φ F.1, 0) + F.2 • Λ := (rfl)

@[simp]
theorem logPullback_mk_zero (f : LaurentOn R I) : logPullback φ Λ (f, 0) = (φ f, 0) := by
  simp [logPullback_apply]

@[simp]
theorem logPullback_zero_one : logPullback φ Λ (0, 1) = Λ := by
  simp [logPullback_apply]

/-- Pullback of pairs agrees with polynomial substitution on the logarithmic ring. -/
theorem logToPolynomial_logPullback (F : LaurentOn R I × R) :
    logToPolynomial R J (logPullback φ Λ F) =
      (logToPolynomial R I F).eval₂ (C.comp φ.toRingHom) (logToPolynomial R J Λ) := by
  rw [logPullback_apply, map_add, map_smul, logToPolynomial_mk_zero,
    logToPolynomial_apply F, Algebra.smul_def, Polynomial.algebraMap_apply]
  simp [Polynomial.eval₂_mul, Algebra.smul_def, Polynomial.algebraMap_apply]

variable {φ Λ} {D : LaurentOn R J}

/-- The chain rule for primitives when `φ` satisfies the chain rule with Jacobian
`D` and the chosen logarithm has differential `φ(t⁻¹) D dt`. -/
theorem logDerivative_logPullback
    (hφ : ∀ f, derivative R J (φ f) = φ (derivative R I f) * D)
    (hΛ : logDerivative R J Λ = φ (monomial (-1) 1) * D) (F : LaurentOn R I × R) :
    logDerivative R J (logPullback φ Λ F) = φ (logDerivative R I F) * D := by
  rw [logPullback_apply, map_add, map_smul, logDerivative_mk_zero, hφ, hΛ,
    logDerivative_apply, map_add, map_smul, add_mul]
  exact congrArg (_ + ·) (Algebra.smul_mul_assoc F.2 (φ (monomial (-1) 1)) D).symm

/-- The double index transforms by the same factor as residues, including the
sign of the orientation. This version also applies to closed annuli. -/
theorem doubleIndex_logPullback_of_residue
    (hφ : ∀ f, derivative R J (φ f) = φ (derivative R I f) * D)
    (hΛ : logDerivative R J Λ = φ (monomial (-1) 1) * D)
    {c : R} (hres : ∀ w, residue R J (φ w * D) = c * residue R I w)
    (F G : LaurentOn R I × R) :
    doubleIndex R J (logPullback φ Λ F) (logPullback φ Λ G) = c * doubleIndex R I F G := by
  let B := (doubleIndex R J).compl₁₂ (logPullback φ Λ) (logPullback φ Λ)
  have hB : B.IsAlt := fun _ ↦ doubleIndex_self _
  have heq : B = c • doubleIndex R I := by
    apply eq_smul_doubleIndex_of_isAlt hB
    intro f H
    simp only [B, LinearMap.compl₁₂_apply, logPullback_mk_zero, doubleIndex_mk_zero_left,
      logDerivative_logPullback hφ hΛ, ← mul_assoc, ← map_mul, hres]
  simpa only [B, LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul] using
    LinearMap.congr_fun (LinearMap.congr_fun heq F) G

/-! ### Rescaling and transport on open annuli -/

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {ψ : LaurentOn K I →ₐ[K] LaurentOn K J} {L : LaurentOn K J × K} {d : LaurentOn K J}

/-- Rescaling the parameter by a unit and adding a constant to the logarithm
preserves the double index, with the corresponding change of radii. -/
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

/-- On an open annulus every analytic differential admits a primitive with one
logarithmic term. In particular one can choose a lift of a pulled-back `dt / t`. -/
theorem logDerivative_surjective (hI : IsOpen I) : Function.Surjective (logDerivative K I) := by
  intro w
  obtain ⟨f, hf⟩ := exists_eq_residue_smul_add_derivative hI w
  exact ⟨(f, residue K I w), by rw [logDerivative_apply, add_comm]; exact hf.symm⟩

/-- For a substitution satisfying the chain rule on series converging on an open set of radii,
the residue factor is determined by the pullback of `dt / t`. -/
theorem residue_pullback (hI : IsOpen I)
    (hψ : ∀ f, derivative K J (ψ f) = ψ (derivative K I f) * d) (w : LaurentOn K I) :
    residue K J (ψ w * d) = residue K J (ψ (monomial (-1) 1) * d) * residue K I w := by
  obtain ⟨g, hg⟩ := exists_eq_residue_smul_add_derivative hI w
  conv_lhs => rw [hg]
  rw [map_add, map_smul, add_mul, ← hψ, map_add, residue_derivative, add_zero,
    Algebra.smul_mul_assoc (residue K I w) _ d, map_smul, smul_eq_mul, mul_comm]

/-- **Transport of the double index on an open annulus**. The multiplier is the
logarithmic coefficient of the chosen lift of the logarithm, equivalently the
residue of the pulled-back `dt / t`. -/
theorem doubleIndex_logPullback (hI : IsOpen I)
    (hψ : ∀ f, derivative K J (ψ f) = ψ (derivative K I f) * d)
    (hL : logDerivative K J L = ψ (monomial (-1) 1) * d) (F G : LaurentOn K I × K) :
    doubleIndex K J (logPullback ψ L F) (logPullback ψ L G) = L.2 * doubleIndex K I F G := by
  simpa only [← hL, residue_logDerivative] using
    doubleIndex_logPullback_of_residue hψ hL (residue_pullback hI hψ) F G

end Field

/-! ### Reversing the orientation -/

/-- Coordinate inversion `t ↦ t⁻¹` sends the coefficient of index `n` to index `-n`
and reverses the two ends of an annulus. -/
def invert (h : ∀ ρ ∈ J, 0 < ρ → ρ⁻¹ ∈ I) : LaurentOn R I →ₐ[R] LaurentOn R J where
  toFun f := ⟨fun n ↦ (f : ℤ → R) (-n), mem_laurentOnCoeff.mpr fun ρ hρ h₀ ↦ by
    have hf := mem_laurentOnCoeff.mp f.property _ (h ρ hρ h₀) (inv_pos.mpr h₀)
    simpa [laurentConvergesAt_iff, Function.comp_def, inv_zpow, zpow_neg] using
      (laurentConvergesAt_iff.mp hf).comp (Equiv.neg ℤ).injective.tendsto_cofinite⟩
  map_one' := IsConvolutionRing.ext fun n ↦ by simp [Pi.single_apply]
  map_mul' f g := IsConvolutionRing.ext fun n ↦ by
    have hs := IsConvolutionRing.hasSum_coeff_mul f g (-n)
    refine ((Equiv.neg ℤ).hasSum_iff.mpr hs).unique ?_
    refine (IsConvolutionRing.hasSum_coeff_mul (S := laurentOnCoeff R J) _ _ n).congr_fun ?_
    intro m
    simp [neg_sub, neg_add_eq_sub]
  map_zero' := IsConvolutionRing.ext fun n ↦ by simp
  map_add' _ _ := IsConvolutionRing.ext fun n ↦ by simp
  commutes' c := IsConvolutionRing.ext fun n ↦ by simp [Pi.single_apply]

variable (h : ∀ ρ ∈ J, 0 < ρ → ρ⁻¹ ∈ I)

@[simp]
theorem coe_invert_apply (f : LaurentOn R I) (n : ℤ) :
    (invert h f : ℤ → R) n = (f : ℤ → R) (-n) := (rfl)

@[simp]
theorem invert_monomial (n : ℤ) (a : R) :
    invert h (monomial n a : LaurentOn R I) = monomial (-n) a := by
  apply IsConvolutionRing.ext
  intro m
  simp [Pi.single_apply, neg_eq_iff_eq_neg]

@[simp]
theorem invert_invert (h' : ∀ ρ ∈ I, 0 < ρ → ρ⁻¹ ∈ J) (f : LaurentOn R I) :
    invert h' (invert h f) = f :=
  IsConvolutionRing.ext fun _ ↦ by simp

/-- The chain rule for coordinate inversion, with Jacobian `-t⁻²`. -/
theorem derivative_invert (f : LaurentOn R I) :
    derivative R J (invert h f) = invert h (derivative R I f) * -monomial (-2) 1 := by
  apply IsConvolutionRing.ext
  intro n
  rw [← IsConvolutionRing.monomial_neg, mul_comm,
    IsConvolutionRing.coe_monomial_mul_apply]
  simp only [IsConvolutionRing.coe_derivative, laurentDerivative_apply, coe_invert_apply,
    neg_one_mul, show -(n - -2) + 1 = -(n + 1) by omega, neg_smul, neg_neg]

/-- The factor `t⁻²` restores the original residue after inversion. The Jacobian of
inversion contributes a further minus sign. -/
@[simp]
theorem residue_invert_mul (f : LaurentOn R I) :
    residue R J (invert h f * monomial (-2) 1) = residue R I f := by
  rw [mul_comm, residue_apply, IsConvolutionRing.coe_monomial_mul_apply, coe_invert_apply,
    one_mul, residue_apply]
  norm_num

/-- **Reversal negates the double index.** In the inverse coordinate the logarithm is
`δ - L`, allowing an arbitrary constant in the choice of logarithm. -/
theorem doubleIndex_invert (δ : R) (F G : LaurentOn R I × R) :
    doubleIndex R J (logPullback (invert h) (algebraMap R _ δ, -1) F)
      (logPullback (invert h) (algebraMap R _ δ, -1) G) = -doubleIndex R I F G := by
  rw [doubleIndex_logPullback_of_residue (derivative_invert h) _ (c := -1) _, neg_one_mul]
  · rw [← IsConvolutionRing.monomial_neg, invert_monomial, IsConvolutionRing.monomial_mul_monomial]
    simp [logDerivative_apply]
  · intro w
    rw [mul_neg (invert h w) (monomial (-2) 1), map_neg, residue_invert_mul, neg_one_mul]

end TauCeti.LaurentOn
