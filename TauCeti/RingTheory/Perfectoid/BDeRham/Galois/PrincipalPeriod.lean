/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.CyclotomicCorrection
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants

/-!
# The untwisted period `t′ = t / π_t` of `B_dR⁺`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p` and let `G_K = Gal(PadicAlgCl p / K)`. Let
`ε` be a compatible system of `p`-power roots of unity in the tilt, so that `ε.untilt = 1`. The
period `t = log [ε]` of `B_dR⁺` satisfies `σ(t) = χ(σ) t`, where `χ = ω χ⁽¹⁾` is the cyclotomic
character with Teichmüller part `ω` and principal part `χ⁽¹⁾`. A cyclotomic correction
`π = π_t ∈ PadicAlgCl p` (`TauCeti.IsCyclotomicCorrection`), with `σ(π) = ω(σ) π`, removes the
Teichmüller part: the period `t′ = t / π_t` satisfies

`σ(t′) = χ⁽¹⁾(σ) t′`.

This transformation law needs only `ε.untilt = 1`. When `ε` is moreover a primitive system
(`PreTilt.IsPrimitiveRootSystem`), so that `t ≠ 0`, the subgroup of `G_K` fixing `t′` is the
kernel of `χ⁽¹⁾` (`TauCeti.ker_padicAlgClCyclotomicPrincipalCharacter` describes it as the
subgroup fixing `TauCeti.cyclotomicZpExtension p K (PadicAlgCl p)`), and since `π_t` is a unit of
`B_dR⁺`, the period `t′` is again a uniformizer of `B_dR⁺` generating the kernel of `θ`.

## Main results

* `TauCeti.PadicComplexInt.smul_bDeRhamLogarithm_mul_toBDeRhamPlus_inv`:
  `σ(t / π_t) = χ⁽¹⁾(σ) (t / π_t)`.
* `TauCeti.PadicComplexInt.smul_bDeRhamLogarithm_mul_toBDeRhamPlus_inv_eq_iff`: for primitive
  `ε`, `σ` fixes `t / π_t` if and only if `χ⁽¹⁾(σ) = 1`.
* `TauCeti.PadicComplexInt.irreducible_bDeRhamLogarithm_mul_toBDeRhamPlus_inv` and
  `PadicComplexInt.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm_mul_toBDeRhamPlus_inv`:
  for primitive `ε`, `t / π` is a uniformizer of `B_dR⁺` generating `ker θ`, for every nonzero
  `π ∈ PadicAlgCl p`.

## References

* J.-M. Fontaine, *Presque `C_p`-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §2.1, p. 296 and §2.3, p. 306.
-/

public section

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

local notation "O" => 𝓞_ℂ_[p]

/-- **The transformation law of `t′ = t / π_t`.** If `π` is a cyclotomic correction over `K`,
then `σ ∈ Gal(PadicAlgCl p / K)` multiplies `t / π` by the principal part `χ⁽¹⁾(σ)` of the
cyclotomic character. -/
theorem smul_bDeRhamLogarithm_mul_toBDeRhamPlus_inv {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {π : PadicAlgCl p}
    (hπ : IsCyclotomicCorrection K π) {ε : PreTilt O p} (hε : ε.untilt = 1)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    σ • (PreTilt.bDeRhamLogarithm ε hε * PadicAlgCl.toBDeRhamPlus p π⁻¹) =
      PadicAlgCl.toBDeRhamPlus p (algebraMap ℚ_[p] (PadicAlgCl p)
        ((padicAlgClCyclotomicPrincipalCharacter p K σ : ℤ_[p]) : ℚ_[p])) *
        (PreTilt.bDeRhamLogarithm ε hε * PadicAlgCl.toBDeRhamPlus p π⁻¹) := by
  let T := PadicAlgCl.toBDeRhamPlus p
  let c (u : ℤ_[p]ˣ) : PadicAlgCl p := algebraMap ℚ_[p] (PadicAlgCl p) ((u : ℤ_[p]) : ℚ_[p])
  have ha : T (c (padicAlgClCyclotomicTeichmullerCharacter p K σ)) *
      T (c (padicAlgClCyclotomicTeichmullerCharacter p K σ))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ((map_ne_zero _).2 <| PadicInt.coe_ne_zero.2 (Units.ne_zero _)),
      map_one]
  have hχ := congrArg (fun u : ℤ_[p]ˣ ↦ ((u : ℤ_[p]) : ℚ_[p]))
    σ.padicAlgClCyclotomicTeichmullerCharacter_mul_padicAlgClCyclotomicPrincipalCharacter
  simp only [Units.val_mul, PadicInt.coe_mul, padicAlgClContinuousCyclotomicCharacter_apply] at hχ
  rw [smul_mul', smul_bDeRhamLogarithm, PadicAlgCl.smul_toBDeRhamPlus, map_inv₀, hπ.apply_eq σ,
    ← hχ, mul_inv, map_mul, map_mul, map_mul]
  linear_combination (T (c (padicAlgClCyclotomicPrincipalCharacter p K σ)) *
    PreTilt.bDeRhamLogarithm ε hε * T π⁻¹) * ha

/-- **The stabilizer of `t′ = t / π_t`.** Let `ε` be a primitive compatible system of `p`-power
roots of unity and let `π` be a cyclotomic correction over `K`. Then `σ ∈ Gal(PadicAlgCl p / K)`
fixes `t / π` if and only if `χ⁽¹⁾(σ) = 1`. -/
theorem smul_bDeRhamLogarithm_mul_toBDeRhamPlus_inv_eq_iff {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {π : PadicAlgCl p}
    (hπ : IsCyclotomicCorrection K π) {ε : PreTilt O p} (hε : ε.IsPrimitiveRootSystem)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    σ • (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one * PadicAlgCl.toBDeRhamPlus p π⁻¹) =
        PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one * PadicAlgCl.toBDeRhamPlus p π⁻¹ ↔
      padicAlgClCyclotomicPrincipalCharacter p K σ = 1 := by
  have h0 : PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one * PadicAlgCl.toBDeRhamPlus p π⁻¹ ≠ 0 :=
    mul_ne_zero (irreducible_bDeRhamLogarithm hε).ne_zero
      ((map_ne_zero _).2 (inv_ne_zero hπ.ne_zero))
  rw [smul_bDeRhamLogarithm_mul_toBDeRhamPlus_inv hπ, mul_eq_right₀ h0,
    map_eq_one_iff _ (RingHom.injective _),
    map_eq_one_iff _ (algebraMap ℚ_[p] (PadicAlgCl p)).injective]
  rw [← PadicInt.coe_one, PadicInt.coe_inj, Units.val_eq_one]

/-- For a primitive compatible system `ε` of `p`-power roots of unity and every nonzero
`π ∈ PadicAlgCl p`, the period `t / π` is irreducible in `B_dR⁺`. -/
theorem irreducible_bDeRhamLogarithm_mul_toBDeRhamPlus_inv {ε : PreTilt O p}
    (hε : ε.IsPrimitiveRootSystem) {π : PadicAlgCl p} (hπ : π ≠ 0) :
    Irreducible (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one * PadicAlgCl.toBDeRhamPlus p π⁻¹) :=
  (irreducible_mul_isUnit ((isUnit_iff_ne_zero.2 (inv_ne_zero hπ)).map _)).2
    (irreducible_bDeRhamLogarithm hε)

/-- For a primitive compatible system `ε` of `p`-power roots of unity and every nonzero
`π ∈ PadicAlgCl p`, the period `t / π` generates the kernel of `θ : B_dR⁺ → ℂ_p`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm_mul_toBDeRhamPlus_inv
    {ε : PreTilt O p} (hε : ε.IsPrimitiveRootSystem) {π : PadicAlgCl p} (hπ : π ≠ 0) :
    RingHom.ker (fontaineThetaBDeRhamPlus O p) =
      Ideal.span {PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one *
        PadicAlgCl.toBDeRhamPlus p π⁻¹} := by
  rw [Ideal.span_singleton_mul_right_unit ((isUnit_iff_ne_zero.2 (inv_ne_zero hπ)).map _),
    ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε]

end TauCeti.PadicComplexInt
