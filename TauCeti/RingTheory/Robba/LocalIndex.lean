/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Robba.LogarithmicPrimitive
import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# The alternating local index on an annulus

Let `O(A) = LaurentOn R I` be the ring of analytic functions on an annulus, the Laurent series in
the coordinate `t` converging on the radii in `I`, with coefficients in a complete ultrametric
normed commutative ring `R`. Adjoin a formal logarithm `L` of `t`, so that `dL = dt / t`. An
analytic function with at most one logarithmic term is `F = f + a L` with `f ∈ O(A)` and `a ∈ R`.
We represent it by the pair `(f, a) : LaurentOn R I × R`, as for formal germs in
`TauCeti.RingTheory.LaurentSeries.LocalIndex`; inside the ring `O(A)[L]` of
`TauCeti.RingTheory.Robba.LogarithmicPrimitive` it is `C f + a • X`, and the two differentials
agree (`TauCeti.LaurentOn.derivativeAdjoinLog_logToPolynomial`). The differential of `f + a L` is
`(f' + a t⁻¹) dt`, and its residue is the logarithmic coefficient `a`.

The **alternating local index** of two such functions is
`B(f + a L, g + b L) = Res(f dg) + b Res(f dt / t) - a Res(g dt / t)`, where `Res(f dt / t)` is the
constant coefficient `f₀`. When the first function has no logarithmic term it is the residue
`Res(f dG)` of `f` against the differential of the second. The index is alternating: `B(F, F) = 0`
because the residue of `f df` vanishes, so `B(F, G) = -B(G, F)`. These two properties determine
it: the residue rule fixes every term except `B(L, L)`, which alternation forces to vanish. In
particular `B(1, L) = 1`, `B(L, 1) = -1` and `B(t, t⁻¹) = -1`. Adding constants `c` and `d` to the
two functions changes the index by `c Res(dG) - d Res(dF)`.

The index commutes with isometric extension of coefficients and with restriction to a smaller
annulus. It is invariant under the change of coordinate `t ↦ c t`, which sends `L` to `L + δ` for
any chosen constant `δ`, to be thought of as a logarithm of `c`. It changes sign under the inversion
`t ↦ t⁻¹`, which reverses the orientation of the annulus and sends `L` to `-L`: under it the
residue of a pulled-back differential is the negative of the original residue.

The local index is the double index of Besser at an end of a wide open: summed over the ends, it
computes the cup product of the de Rham classes of two forms from their local primitives.

## Main definitions

* `TauCeti.LaurentOn.logLaurentDerivative`: the differential `(f, a) ↦ f' + a t⁻¹`.
* `TauCeti.LaurentOn.logIndex`: the alternating local index, as a bilinear form.

## Main results

* `TauCeti.LaurentOn.residue_logLaurentDerivative`: `Res(dF)` is the logarithmic coefficient.
* `TauCeti.LaurentOn.logLaurentDerivative_eq_zero_iff`: without additive torsion the kernel of the
  differential is the constants.
* `TauCeti.LaurentOn.logIndex_mk_zero_left`, `TauCeti.LaurentOn.logIndex_mk_zero_right`: the
  index of an analytic function `f` against `G` is `Res(f dG)`, and that of `F` against `g` is
  `-Res(g dF)`.
* `TauCeti.LaurentOn.logIndex_self`, `TauCeti.LaurentOn.logIndex_eq_neg_swap`: alternation and
  skew-symmetry.
* `TauCeti.LaurentOn.eq_logIndex_of_isAlt`: uniqueness of an alternating bilinear form with the
  residue rule.
* `TauCeti.LaurentOn.logIndex_add_algebraMap`: the change of the index under adding constants.
* `TauCeti.LaurentOn.map_logIndex`, `TauCeti.LaurentOn.logIndex_restrict`: compatibility with
  extension of coefficients and restriction.
* `TauCeti.LaurentOn.logIndex_monomial_monomial`: the index of two monomials.
* `TauCeti.LaurentOn.logLaurentDerivative_rescale`, `TauCeti.LaurentOn.logIndex_rescale`: the
  chain rule for `t ↦ c t` and invariance of the index under it.
* `TauCeti.LaurentOn.logLaurentDerivative_invert`, `TauCeti.LaurentOn.logIndex_invert`: the chain
  rule for `t ↦ t⁻¹`, and the sign change of the index with the orientation.
* `TauCeti.LaurentOn.logIndex_logPullback`: on open annuli in characteristic zero a substitution
  satisfying the chain rule scales the index by the logarithmic coefficient of the chosen
  pullback of `L`, whose differential must be the pullback of `dt / t`.

## References

* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957, Definition 3.1,
  Definition 3.2 and Lemma 3.3.
* A. Besser and R. de Jeu, *The syntomic regulator for K₄ of curves*, Pacific J. Math. 260
  (2012), §7, Definition 7.1 and §8.
-/

public section

namespace TauCeti

namespace LaurentOn

open IsConvolutionRing (monomial)

section Ring

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty]

/-! ### The local index -/

variable (R I) in
/-- **The alternating local index** of two analytic functions with one logarithmic term on an
annulus: `B(f + a L, g + b L) = Res(f dg) + b Res(f dt / t) - a Res(g dt / t)`, where
`Res(f dt / t)` is the constant coefficient of `f`. -/
noncomputable def logIndex : LinearMap.BilinForm R (LaurentOn R I × R) :=
  LinearMap.mk₂ R
    (fun F G ↦ residue R I (F.1 * derivative R I G.1) + G.2 * (F.1 : ℤ → R) 0 -
      F.2 * (G.1 : ℤ → R) 0)
    (fun F F' G ↦ by
      simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add, Submodule.coe_add, Pi.add_apply]
      ring)
    (fun c F G ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, map_smul, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      ring)
    (fun F G G' ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, Submodule.coe_add, Pi.add_apply]
      ring)
    (fun c F G ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Derivation.map_smul, mul_smul_comm, map_smul,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring)

theorem logIndex_apply (F G : LaurentOn R I × R) :
    logIndex R I F G =
      residue R I (F.1 * derivative R I G.1) + G.2 * (F.1 : ℤ → R) 0 - F.2 * (G.1 : ℤ → R) 0 :=
  (rfl)

/-- **The residue rule**: if the first function has no logarithmic term, the local index is the
residue `Res(f dG)` of `f` against the differential of the second. -/
@[simp]
theorem logIndex_mk_zero_left (f : LaurentOn R I) (G : LaurentOn R I × R) :
    logIndex R I (f, 0) G = residue R I (f * logLaurentDerivative R I G) := by
  rw [logIndex_apply, logLaurentDerivative_apply, mul_add, map_add, residue_mul_monomial_neg_one]
  ring

/-- The index of the logarithmic function `a L` against `G` is `-a Res(g dt / t)`. -/
@[simp]
theorem logIndex_zero_mk_left (a : R) (G : LaurentOn R I × R) :
    logIndex R I (0, a) G = -((G.1 : ℤ → R) 0 * a) := by
  simp [logIndex_apply, mul_comm]

/-- **The local index is alternating**: `B(F, F) = 0` for every `F`, over every complete
ultrametric commutative coefficient ring (no 2-torsion hypothesis). -/
@[simp]
theorem logIndex_self (F : LaurentOn R I × R) : logIndex R I F F = 0 := by
  rw [logIndex_apply, residue_mul_derivative_self]
  ring

/-- The local index is an alternating bilinear form. -/
theorem logIndex_isAlt : (logIndex R I).IsAlt :=
  logIndex_self

/-- The local index is skew-symmetric: `B(F, G) = -B(G, F)`. -/
theorem logIndex_eq_neg_swap (F G : LaurentOn R I × R) :
    logIndex R I F G = -logIndex R I G F :=
  (logIndex_isAlt.neg_eq G F).symm

/-- **The residue rule in the second variable**: if the second function has no logarithmic term,
the local index is `-Res(g dF)`. -/
@[simp]
theorem logIndex_mk_zero_right (F : LaurentOn R I × R) (g : LaurentOn R I) :
    logIndex R I F (g, 0) = -residue R I (g * logLaurentDerivative R I F) := by
  rw [logIndex_eq_neg_swap, logIndex_mk_zero_left]

/-- The index of `F` against the logarithmic function `b L` is `b Res(f dt / t)`. -/
@[simp]
theorem logIndex_zero_mk_right (F : LaurentOn R I × R) (b : R) :
    logIndex R I F (0, b) = (F.1 : ℤ → R) 0 * b := by
  simp [logIndex_apply, mul_comm]

/-- The index of a constant `c` against `G` is `c Res(dG)`. -/
@[simp high]
theorem logIndex_algebraMap_left (c : R) (G : LaurentOn R I × R) :
    logIndex R I (algebraMap R _ c, 0) G = c * G.2 := by
  rw [logIndex_mk_zero_left, ← Algebra.smul_def, map_smul, residue_logLaurentDerivative,
    smul_eq_mul]

/-- The index of `F` against a constant `c` is `-c Res(dF)`. -/
@[simp high]
theorem logIndex_algebraMap_right (F : LaurentOn R I × R) (c : R) :
    logIndex R I F (algebraMap R _ c, 0) = -(c * F.2) := by
  rw [logIndex_eq_neg_swap, logIndex_algebraMap_left]

/-- **Changing primitives by constants**: adding constants `c` and `d` to the two functions changes
the local index by `c Res(dG) - d Res(dF)`. -/
theorem logIndex_add_algebraMap (F G : LaurentOn R I × R) (c d : R) :
    logIndex R I (F + (algebraMap R _ c, 0)) (G + (algebraMap R _ d, 0)) =
      logIndex R I F G + c * G.2 - d * F.2 := by
  simp only [map_add, LinearMap.add_apply, logIndex_algebraMap_left, logIndex_algebraMap_right]
  ring

/-- The index of two monomials: `B(a tᵐ, b tⁿ) = Res(a tᵐ n b tⁿ⁻¹ dt)`, which is `n a b` when
`m + n = 0` and vanishes otherwise. In particular `B(t, t⁻¹) = -1`. -/
theorem logIndex_monomial_monomial (m n : ℤ) (a b : R) :
    logIndex R I (monomial m a, 0) (monomial n b, 0) = if m + n = 0 then n • (a * b) else 0 := by
  rw [logIndex_mk_zero_left, logLaurentDerivative_mk_zero, IsConvolutionRing.derivative_monomial,
    IsConvolutionRing.monomial_mul_monomial, residue_apply, IsConvolutionRing.coe_monomial,
    Pi.single_apply, mul_smul_comm]
  exact if_congr (by omega) rfl rfl

/-- **Uniqueness of the local index, up to a scalar.** An alternating bilinear form `β` on
analytic functions with one logarithmic term satisfying the scaled residue rule
`β(f, G) = c Res(f dG)` is `c` times the local index. -/
theorem eq_smul_logIndex_of_isAlt {β : LinearMap.BilinForm R (LaurentOn R I × R)} (hβ : β.IsAlt)
    (c : R)
    (h : ∀ (f : LaurentOn R I) (G : LaurentOn R I × R),
      β (f, 0) G = c * residue R I (f * logLaurentDerivative R I G)) :
    β = c • logIndex R I := by
  refine hβ.prod_ext (logIndex_isAlt.smul c) fun f G ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, logIndex_mk_zero_left, h]

/-- **Uniqueness of the local index.** An alternating bilinear form on analytic functions with one
logarithmic term satisfying the residue rule `β(f, G) = Res(f dG)` is the local index. -/
theorem eq_logIndex_of_isAlt {β : LinearMap.BilinForm R (LaurentOn R I × R)} (hβ : β.IsAlt)
    (h : ∀ (f : LaurentOn R I) (G : LaurentOn R I × R),
      β (f, 0) G = residue R I (f * logLaurentDerivative R I G)) :
    β = logIndex R I := by
  simpa using eq_smul_logIndex_of_isAlt hβ 1 (by simpa using h)

/-! ### Extension of coefficients and restriction -/

/-- **Coefficient extension.** An isometric ring homomorphism `σ : R →+* S` sends the local index
of two functions to the local index of the functions obtained by applying `σ` to their
coefficients. -/
theorem map_logIndex {σ : R →+* S} (hσ : Isometry σ) (F G : LaurentOn R I × R) :
    σ (logIndex R I F G) =
      logIndex S I (Prod.map (map σ hσ) σ F) (Prod.map (map σ hσ) σ G) := by
  simp only [logIndex_apply, map_sub, map_add, map_mul, ← residue_map hσ, map_derivative,
    Prod.map_fst, Prod.map_snd, coe_map_apply]

/-- **Restriction preserves the local index**: restricting both functions to a smaller set of
radii does not change their index. -/
@[simp]
theorem logIndex_restrict (h : J ⊆ I) (f g : LaurentOn R I) (a b : R) :
    logIndex R J (restrict h f, a) (restrict h g, b) = logIndex R I (f, a) (g, b) := by
  simp only [logIndex_apply, ← restrict_derivative, ← map_mul, residue_restrict, coe_restrict]

/-! ### Transport with a chosen logarithm -/

variable {φ : LaurentOn R I →ₐ[R] LaurentOn R J} {Λ : LaurentOn R J × R} {D : LaurentOn R J}

/-- When the differential of the chosen logarithm is the pullback of `dt / t`, the
double index transforms by the same factor as residues, including the sign of the
orientation. This version also applies to closed annuli. -/
theorem logIndex_logPullback_of_residue
    (hφ : ∀ f, derivative R J (φ f) = φ (derivative R I f) * D)
    (hΛ : logLaurentDerivative R J Λ = φ (monomial (-1) 1) * D)
    {c : R} (hres : ∀ w, residue R J (φ w * D) = c * residue R I w)
    (F G : LaurentOn R I × R) :
    logIndex R J (logPullback φ Λ F) (logPullback φ Λ G) = c * logIndex R I F G := by
  let B := (logIndex R J).compl₁₂ (logPullback φ Λ) (logPullback φ Λ)
  have hB : B.IsAlt := by
    intro H
    simpa only [B, LinearMap.compl₁₂_apply] using logIndex_self (logPullback φ Λ H)
  have heq : B = c • logIndex R I := by
    apply eq_smul_logIndex_of_isAlt hB
    intro f H
    simp only [B, LinearMap.compl₁₂_apply, logPullback_mk_zero, logIndex_mk_zero_left,
      logLaurentDerivative_logPullback hφ hΛ, ← mul_assoc, ← map_mul, hres]
  simpa only [B, LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul] using
    LinearMap.congr_fun₂ heq F G

/-! ### Orientation reversal -/

variable (h : ∀ ρ ∈ J, 0 < ρ → ρ⁻¹ ∈ I)

/-- In the inverse coordinate the logarithm can be any `δ - L`. The constant contributes
opposite terms to the two slots of the index. -/
@[simp]
theorem logIndex_invert_add_const (δ : R) (f g : LaurentOn R I) (a b : R) :
    logIndex R J (invert h f + algebraMap R _ a * algebraMap R _ δ, -a)
        (invert h g + algebraMap R _ b * algebraMap R _ δ, -b) =
      -logIndex R I (f, a) (g, b) := by
  have hφ (w : LaurentOn R I) :
      derivative R J (invert h w) = invert h (derivative R I w) * monomial (-2) (-1) := by
    rw [derivative_invert, mul_comm]
  have hΛ : logLaurentDerivative R J (algebraMap R _ δ, -1) =
      invert h (monomial (-1) 1) * monomial (-2) (-1) := by
    rw [invert_monomial, IsConvolutionRing.monomial_mul_monomial]
    simp [logLaurentDerivative_apply]
  have hres (w : LaurentOn R I) :
      residue R J (invert h w * monomial (-2) (-1)) = -1 * residue R I w := by
    rw [mul_comm, residue_monomial_neg_two_mul_invert]
  simpa using logIndex_logPullback_of_residue hφ hΛ hres (f, a) (g, b)

/-- **The local index changes sign with the orientation**: under the inversion `t ↦ t⁻¹`, which
reverses the orientation of the annulus and sends `f + a L` to `f(t⁻¹) - a L`, the local index is
negated. -/
@[simp]
theorem logIndex_invert (f g : LaurentOn R I) (a b : R) :
    logIndex R J (invert h f, -a) (invert h g, -b) = -logIndex R I (f, a) (g, b) := by
  simpa using logIndex_invert_add_const h 0 f g a b

end Ring

/-! ### Change of coordinate by a scalar -/

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty]
  (c : Kˣ) (δ : K) (h : ∀ ρ ∈ J, ‖(c : K)‖ * ρ ∈ I)

/-- **Invariance under `t ↦ c t`**: for every constant `δ`, to be thought of as a logarithm of `c`,
the substitution `f + a L ↦ f(c t) + a (L + δ)` preserves the local index. -/
@[simp]
theorem logIndex_rescale (f g : LaurentOn K I) (a b : K) :
    logIndex K J (rescale c h f + algebraMap K _ a * algebraMap K _ δ, a)
        (rescale c h g + algebraMap K _ b * algebraMap K _ δ, b) =
      logIndex K I (f, a) (g, b) := by
  have hφ (w : LaurentOn K I) :
      derivative K J (rescale c h w) = rescale c h (derivative K I w) * algebraMap K _ (c : K) := by
    rw [derivative_rescale, mul_comm, ← Algebra.smul_def]
  have hΛ : logLaurentDerivative K J (algebraMap K _ δ, 1) =
      rescale c h (monomial (-1) 1) * algebraMap K _ (c : K) := by
    rw [mul_comm, ← Algebra.smul_def]
    simp [logLaurentDerivative_apply]
  have hres (w : LaurentOn K I) :
      residue K J (rescale c h w * algebraMap K _ (c : K)) = 1 * residue K I w := by
    rw [mul_comm, ← Algebra.smul_def, map_smul]
    simp
  simpa using logIndex_logPullback_of_residue hφ hΛ hres (f, a) (g, b)

/-! ### Transport on open annuli -/

variable {ψ : LaurentOn K I →ₐ[K] LaurentOn K J} {L : LaurentOn K J × K} {d : LaurentOn K J}
variable [CharZero K]

/-- **Transport of the double index** over a characteristic-zero field with open
source radii `I`. The chosen logarithm must have differential equal to the pullback
of `dt / t`. Its logarithmic coefficient is the multiplier of the index. -/
theorem logIndex_logPullback (hI : IsOpen I)
    (hψ : ∀ f, derivative K J (ψ f) = ψ (derivative K I f) * d)
    (hL : logLaurentDerivative K J L = ψ (monomial (-1) 1) * d) (F G : LaurentOn K I × K) :
    logIndex K J (logPullback ψ L F) (logPullback ψ L G) = L.2 * logIndex K I F G := by
  simpa only [← hL, residue_logLaurentDerivative] using
    logIndex_logPullback_of_residue hψ hL (residue_pullback hI hψ) F G

end Field

end LaurentOn

end TauCeti
