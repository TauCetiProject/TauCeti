/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Levi
public import TauCeti.RepresentationTheory.DegeneratePrincipalSeries.Siegel
import Mathlib.RingTheory.Norm.Basic

/-!
# The Weyl transform of the unitary Siegel inducing character

For the Siegel parabolic of a doubled hermitian space over a quadratic algebra, exchanging the
isotropic summands sends the diagonal block `d` to `c (d*)⁻¹` and fixes the multiplier `c`.
Its effect on the inducing data on the unitary group is
`(χ, s) ↦ ((χ ∘ σ)⁻¹, -s)`, where `σ` is the involution on the coefficient algebra.
For similitudes there is an additional character of the multiplier. In the function convention
of `TauCeti.SignedHermitianSpace.siegelInducingCharacter` it is
`χ(c)⁻ⁿ |c|^(sn)`. Evaluating at the inverse gives `χ(c)ⁿ |c|^(-sn)` in row coordinates.

These are identities for the inducing character, before multiplication by the half-modulus.
The unitary restriction uses invariance of the norm under the involution. Only the general
similitude formulas need the rank-two scalar norm identity, valid for both split quadratic
algebras and quadratic fields.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.2–4.1.4.
-/

public section

open Module
open scoped NNReal

namespace TauCeti.SignedHermitianSpace

variable {F E V : Type*} [CommRing F] [CommRing E] [StarRing E] [Algebra F E]
  [AddCommGroup V] [Module E V] {ε : ℤˣ} (H : SignedHermitianSpace E V (starRingEnd E) ε)
  (hH : Function.Bijective H.form) [Invertible (2 : E)]
  (hF : ∀ c : Fˣ, star (algebraMap F E c) = algebraMap F E c)

/-- Evaluation on the Levi section in terms of the two unit-valued coordinates. -/
theorem siegelInducingCharacter_siegelLeviSection (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : (V ≃ₗ[E] V) × Fˣ) :
    H.siegelInducingCharacter F v χ s (H.siegelLeviSection hH F hF p) =
      (χ (LinearEquiv.det p.1))⁻¹ *
        (MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id s
          (Units.map (v : F →* ℝ≥0) (Units.map (Algebra.norm F : E →* F) (LinearEquiv.det p.1))) *
        (MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id (-(s * finrank E V / 2))
          (Units.map (v : F →* ℝ≥0) p.2) := by
  apply Units.ext
  simp [Complex.cpow_neg]

variable [Module.Free E V] [Module.Finite E V]
  (hdeg : finrank F E = 2) (hfix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)

private theorem siegelInducingCharacter_siegelLeviWeyl_of_norm_eq
    (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : (V ≃ₗ[E] V) × Fˣ)
    (hbase : Units.map (Algebra.norm F : E →* F)
      (Units.map (algebraMap F E : F →* E) p.2) = p.2 ^ 2) :
    H.siegelInducingCharacter F v χ s
        (H.siegelLeviSection hH F (fun c ↦ hfix c)
          (H.siegelLeviWeyl hH F (fun c ↦ hfix c) p)) =
      H.siegelInducingCharacter F v (χ.comp (Units.map (starRingEnd E : E →* E)))⁻¹ (-s)
        (H.siegelLeviSection hH F (fun c ↦ hfix c) p) *
      (χ (Units.map (algebraMap F E : F →* E) p.2) ^ finrank E V)⁻¹ *
      (MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id (s * finrank E V)
        (Units.map (v : F →* ℝ≥0) p.2) := by
  have hstar (z : Eˣ) : Units.map (Algebra.norm F : E →* F)
      (Units.map (starRingEnd E : E →* E) z) = Units.map (Algebra.norm F : E →* F) z := by
    let e : E ≃ₐ[F] E := AlgEquiv.ofCommutes starRingAut hfix
    exact Units.ext (Algebra.norm_eq_of_algEquiv e (z : E))
  let b := Units.map (v : F →* ℝ≥0) p.2
  have hb : ((b : ℝ≥0) : ℂ) ≠ 0 := by simp
  rw [siegelInducingCharacter_siegelLeviSection, siegelInducingCharacter_siegelLeviSection,
    siegelLeviWeyl_apply]
  simp only [det_siegelLeviAntidiag, inv_apply, MonoidHom.comp_apply, inv_inv,
    map_mul, map_inv, map_pow, hbase, hstar, mul_inv]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    MonoidHom.coe_cpowCharacter_apply, MonoidHom.id_apply, ← Complex.cpow_mul_nat,
    ← Complex.cpow_neg]
  have he : ((b : ℝ≥0) : ℂ) ^ (-(s * finrank E V / 2)) *
      ((b : ℝ≥0) : ℂ) ^ (s * 2 * finrank E V) =
      ((b : ℝ≥0) : ℂ) ^ (-(-s * finrank E V / 2)) * ((b : ℝ≥0) : ℂ) ^ (s * finrank E V) := by
    rw [← Complex.cpow_add _ _ hb, ← Complex.cpow_add _ _ hb]
    congr 1
    ring
  push_cast
  unfold b at he
  grind

variable [Module.Free F E]

include hdeg in
/-- **The Weyl transform on the similitude group.** At Levi coordinates `(d, c)`, the Weyl
transform of the inducing character for `(χ, s)` is the character for `((χ ∘ σ)⁻¹, -s)`
times `χ(c)⁻ⁿ |c|^(sn)`, where `σ` is the involution of `E` and `n` is the rank of `V` over `E`. -/
theorem siegelInducingCharacter_siegelLeviWeyl (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : (V ≃ₗ[E] V) × Fˣ) :
    H.siegelInducingCharacter F v χ s
        (H.siegelLeviSection hH F (fun c ↦ hfix c)
          (H.siegelLeviWeyl hH F (fun c ↦ hfix c) p)) =
      H.siegelInducingCharacter F v (χ.comp (Units.map (starRingEnd E : E →* E)))⁻¹ (-s)
        (H.siegelLeviSection hH F (fun c ↦ hfix c) p) *
      (χ (Units.map (algebraMap F E : F →* E) p.2) ^ finrank E V)⁻¹ *
      (MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id (s * finrank E V)
        (Units.map (v : F →* ℝ≥0) p.2) := by
  apply H.siegelInducingCharacter_siegelLeviWeyl_of_norm_eq hH hfix
  apply Units.ext
  simp [hdeg]

include hdeg in
/-- **Row-vector convention.** At the inverse of the Levi element with coordinates `(d, c)`,
the Weyl transform for `(χ, s)` is the character for `((χ ∘ σ)⁻¹, -s)` at that inverse
times `χ(c)ⁿ |c|^(-sn)`, where `σ` is the involution of `E` and `n` is the rank of `V` over `E`. -/
theorem siegelInducingCharacter_siegelLeviWeyl_inv (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ)
    (p : (V ≃ₗ[E] V) × Fˣ) :
    H.siegelInducingCharacter F v χ s
        (H.siegelLeviSection hH F (fun c ↦ hfix c)
          (H.siegelLeviWeyl hH F (fun c ↦ hfix c) p))⁻¹ =
      H.siegelInducingCharacter F v (χ.comp (Units.map (starRingEnd E : E →* E)))⁻¹ (-s)
        (H.siegelLeviSection hH F (fun c ↦ hfix c) p)⁻¹ *
      χ (Units.map (algebraMap F E : F →* E) p.2) ^ finrank E V *
      (MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id (-(s * finrank E V))
        (Units.map (v : F →* ℝ≥0) p.2) := by
  rw [map_inv, siegelInducingCharacter_siegelLeviWeyl H hH hdeg hfix, map_inv]
  simp only [mul_inv, inv_inv, MonoidHom.cpowCharacter_neg, inv_apply]

omit [Module.Free F E] in
/-- **Unitary restriction.** On the Levi of multiplier one only the inverse conjugate
character and reflection of the parameter remain. -/
theorem siegelInducingCharacter_siegelLeviWeyl_of_snd_eq_one
    (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ) (p : (V ≃ₗ[E] V) × Fˣ) (hp : p.2 = 1) :
    H.siegelInducingCharacter F v χ s
        (H.siegelLeviSection hH F (fun c ↦ hfix c)
          (H.siegelLeviWeyl hH F (fun c ↦ hfix c) p)) =
      H.siegelInducingCharacter F v (χ.comp (Units.map (starRingEnd E : E →* E)))⁻¹ (-s)
        (H.siegelLeviSection hH F (fun c ↦ hfix c) p) := by
  simpa [hp] using H.siegelInducingCharacter_siegelLeviWeyl_of_norm_eq hH hfix v χ s p
    (by simp [hp])

end TauCeti.SignedHermitianSpace
