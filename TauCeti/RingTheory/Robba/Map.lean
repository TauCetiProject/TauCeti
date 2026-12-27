/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.OpenDisc.Map
public import TauCeti.RingTheory.Robba.OpenDisc

/-!
# Extension of coefficients on the Robba ring

An isometric homomorphism `σ : R →+* S` of complete ultrametric normed rings acts on Laurent series
through their coefficients, `∑ aₙ tⁿ ↦ ∑ σ(aₙ) tⁿ`. This defines a homomorphism of Robba rings
`TauCeti.RobbaRing.map`. It preserves every Gauss norm, hence the annuli of convergence, the bounded
series and the integral series.

For `R = S` a complete extension of `ℚ_p` and `σ` a Frobenius of `R`, this is the action on
coefficients in a Frobenius lift of the Robba ring.
-/

public section

namespace TauCeti

namespace RobbaRing

open IsConvolutionRing

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]

/-- Extension of coefficients along an isometric ring homomorphism `σ`, applied to every
coefficient. -/
noncomputable def map (σ : R →+* S) (hσ : Isometry σ) : RobbaRing R →+* RobbaRing S where
  toFun f := ⟨fun n ↦ σ ((f : ℤ → R) n), by
    obtain ⟨r, hr, hf⟩ := mem_robbaCoeff.1 f.property
    exact mem_robbaCoeff.2 ⟨r, hr, mem_annularCoeff_of_norm_le hf fun n ↦
      (hσ.norm_map_of_map_zero (map_zero σ) _).le⟩⟩
  map_one' := Subtype.ext <| funext fun n ↦ by
    simpa using Pi.apply_single (fun _ : ℤ ↦ σ) (fun _ ↦ map_zero σ) 0 1 n
  map_mul' f g := Subtype.ext <| funext fun n ↦ by
    refine ((hasSum_coeff_mul f g n).map σ hσ.continuous).unique ?_
    simpa only [Function.comp_def, map_mul] using hasSum_coeff_mul (S := robbaCoeff S) _ _ n
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero σ
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add σ _ _

variable {σ : R →+* S} (hσ : Isometry σ)

@[simp]
theorem coe_map_apply (f : RobbaRing R) (n : ℤ) : (map σ hσ f : ℤ → S) n = σ ((f : ℤ → R) n) :=
  (rfl)

@[simp]
theorem map_monomial (n : ℤ) (c : R) :
    map σ hσ (monomial n c : RobbaRing R) = monomial n (σ c) :=
  Subtype.ext <| funext fun m ↦ by
    simpa using Pi.apply_single (fun _ : ℤ ↦ σ) (fun _ ↦ map_zero σ) n c m

/-- Extension of coefficients along `σ` acts on the constants as `σ`. -/
@[simp]
theorem map_algebraMap (c : R) :
    map σ hσ (algebraMap R (RobbaRing R) c) = algebraMap S (RobbaRing S) (σ c) := by
  simp only [← monomial_zero_left, map_monomial]

theorem map_injective : Function.Injective (map σ hσ) := fun _ _ h ↦
  IsConvolutionRing.ext fun n ↦ hσ.injective <| by
    simpa using congrArg (fun f : RobbaRing S ↦ (f : ℤ → S) n) h

/-- Extension of coefficients along `σ` is `σ`-semilinear. -/
@[simp]
protected theorem map_smul (c : R) (f : RobbaRing R) : map σ hσ (c • f) = σ c • map σ hσ f :=
  IsConvolutionRing.ext fun _ ↦ by simp

@[simp]
theorem map_id : map (RingHom.id R) isometry_id = RingHom.id (RobbaRing R) :=
  (rfl)

@[simp]
theorem map_map {T : Type*} [NormedCommRing T] [IsUltrametricDist T] [CompleteSpace T]
    {τ : S →+* T} (hτ : Isometry τ) (f : RobbaRing R) :
    map τ hτ (map σ hσ f) = map (τ.comp σ) (hτ.comp hσ) f :=
  (rfl)

/-- Extension of coefficients preserves the Gauss norms. -/
@[simp]
theorem laurentGaussNorm_map (ρ : ℝ) (f : RobbaRing R) :
    laurentGaussNorm ρ (map σ hσ f : ℤ → S) = laurentGaussNorm ρ (f : ℤ → R) := by
  simp only [laurentGaussNorm_def, coe_map_apply, hσ.norm_map_of_map_zero (map_zero σ)]

/-- Extension of coefficients preserves convergence on every circle. -/
@[simp]
theorem laurentConvergesAt_map_iff {ρ : ℝ} {f : RobbaRing R} :
    LaurentConvergesAt ρ (map σ hσ f : ℤ → S) ↔ LaurentConvergesAt ρ (f : ℤ → R) := by
  simp only [laurentConvergesAt_iff, coe_map_apply, hσ.norm_map_of_map_zero (map_zero σ)]

/-- Extension of coefficients preserves the annuli of convergence. -/
theorem map_mem_annulus_iff {r : ℝ} {f : RobbaRing R} :
    map σ hσ f ∈ annulus S r ↔ f ∈ annulus R r := by
  simp only [mem_annulus, mem_annularCoeff, laurentConvergesAt_map_iff]

/-- Extension of coefficients preserves boundedness of the coefficients. -/
theorem map_mem_bounded_iff {f : RobbaRing R} : map σ hσ f ∈ bounded S ↔ f ∈ bounded R := by
  simp only [mem_bounded, coe_map_apply, hσ.norm_map_of_map_zero (map_zero σ)]

/-- Extension of coefficients preserves integrality of the coefficients. -/
theorem map_mem_integral_iff [NormOneClass R] [NormOneClass S] {f : RobbaRing R} :
    map σ hσ f ∈ integral (robbaCoeff S) ↔ f ∈ integral (robbaCoeff R) := by
  simp only [mem_integral, coe_map_apply, hσ.norm_map_of_map_zero (map_zero σ)]

/-- On power series on the open unit disc, extension of coefficients is
`TauCeti.PowerSeries.OnOpenDisc.mapHom`. -/
theorem map_ofOnOpenDisc (f : PowerSeries.OnOpenDisc.subring R 1) :
    map σ hσ (ofOnOpenDisc R f) = ofOnOpenDisc S (PowerSeries.OnOpenDisc.mapHom σ (C := 1)
      (fun x ↦ by rw [one_mul, hσ.norm_map_of_map_zero (map_zero σ)]) f) :=
  IsConvolutionRing.ext fun n ↦ by
    obtain hn | hn := lt_or_ge n 0
    · simp [coe_ofOnOpenDisc_of_neg _ _ hn]
    · lift n to ℕ using hn
      simp

end RobbaRing

end TauCeti
