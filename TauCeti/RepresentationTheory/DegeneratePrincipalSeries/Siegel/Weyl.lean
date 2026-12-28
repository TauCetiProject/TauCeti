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
The norm calculation uses invariance under the involution and the rank-two scalar norm,
so it applies to split quadratic algebras as well as quadratic fields.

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
  have hp := H.siegelLeviProjection_siegelLeviSection hH F hF p
  rw [LinearMap.siegelLeviProjection_apply, Prod.ext_iff] at hp
  dsimp only at hp
  apply Units.ext
  simp [hp.1, hp.2, Complex.cpow_neg]

variable [Module.Free F E] [Module.Free E V] [Module.Finite E V]
  (hdeg : finrank F E = 2) (hfix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)

include hdeg in
/-- **The Weyl transform on the similitude group.** The extra multiplier character comes
from the scalar in the antidiagonal block, whose determinant has norm `c^(2n)` times the
inverse norm of the original determinant. -/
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
  have hbase : Units.map (Algebra.norm F : E →* F)
      (Units.map (algebraMap F E : F →* E) p.2) = p.2 ^ 2 := by
    apply Units.ext
    simp [hdeg]
  have hstar (z : Eˣ) : Units.map (Algebra.norm F : E →* F)
      (Units.map (starRingEnd E : E →* E) z) = Units.map (Algebra.norm F : E →* F) z := by
    let e : E ≃ₐ[F] E := { starRingAut with
      map_smul' := fun r x ↦ by simp [Algebra.smul_def, star_mul', hfix] }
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

include hdeg in
/-- **Row-vector convention.** Evaluation at the inverse reverses the extra character
of the multiplier. -/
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

include hdeg in
/-- **Unitary restriction.** On the Levi of multiplier one only the inverse conjugate
character and reflection of the parameter remain. -/
theorem siegelInducingCharacter_siegelLeviWeyl_of_snd_eq_one
    (v : F →*₀ ℝ≥0) (χ : Eˣ →* ℂˣ) (s : ℂ) (p : (V ≃ₗ[E] V) × Fˣ) (hp : p.2 = 1) :
    H.siegelInducingCharacter F v χ s
        (H.siegelLeviSection hH F (fun c ↦ hfix c)
          (H.siegelLeviWeyl hH F (fun c ↦ hfix c) p)) =
      H.siegelInducingCharacter F v (χ.comp (Units.map (starRingEnd E : E →* E)))⁻¹ (-s)
        (H.siegelLeviSection hH F (fun c ↦ hfix c) p) := by
  rw [siegelInducingCharacter_siegelLeviWeyl H hH hdeg hfix]
  simp [hp]

end TauCeti.SignedHermitianSpace
