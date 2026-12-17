/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Multiplier.Rep

/-!
# Quasi-regular representations as multiplier representations

Let a group `G` act on a σ-finite measure space `(X, μ)` whose translates have densities `ρ(g, ·)`
with respect to `μ`, and let `ρ` be a pointwise multiplier cocycle,
`ρ(gh, x) = ρ(g, x) ρ(h, g⁻¹ • x)` and `ρ(1, x) = 1`. The **quasi-regular representation** of `G` on
`L²(X, μ)` is

`(π(g) f)(x) = ρ(g, x)^{1/2} f(g⁻¹ • x)`

(Wawrzyńczyk, §2.2 (2.2.12)–(2.2.13); Vilenkin–Klimyk, §2.1.6, Examples 1–2). It is the multiplier
representation `TauCeti.multiplierRep` of the multiplier `√ρ`, and the square root makes it unitary.
For an invariant measure one may take `ρ = 1`. The resulting representation is the pullback
`(π(g) f)(x) = f(g⁻¹ • x)`; for `G` acting on itself with a left-invariant measure it is the left
regular representation `MeasureTheory.Measure.leftRegular`. These two statements need no
σ-finiteness.

## Main definitions

* `TauCeti.quasiRegularCocycle 𝕜 ρ`: the multiplier `√ρ`, with values in `𝕜 = ℝ` or `ℂ`.

## Main results

* `TauCeti.isMultiplierCocycle_quasiRegularCocycle_iff`: `√ρ` is a multiplier cocycle exactly when
  `ρ` is.
* `TauCeti.multiplierRep_quasiRegular_spec`: the multiplier representation of `√ρ` realizes the
  quasi-regular formula and is unitary.
* `TauCeti.multiplierRep_one_eq_lpKoopman` and
  `MeasureTheory.Measure.multiplierRep_one_eq_leftRegular` identify the representation of the
  constant multiplier `1` with the pullback representation of a measure-preserving action and
  the left regular representation, respectively.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §2.2,
  (2.2.12)–(2.2.13) and Proposition 2.2.4, pp. 108–109.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §2.1.6, Examples 1–2, pp. 77–78.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {G X 𝕜 : Type*}

section Cocycle

variable [RCLike 𝕜] {ρ : G → X → ℝ≥0}

variable (𝕜) in
/-- The multiplier `ρ(g, x)^{1/2}` of the quasi-regular representation. -/
def quasiRegularCocycle (ρ : G → X → ℝ≥0) (g : G) (x : X) : 𝕜 :=
  ((NNReal.sqrt (ρ g x) : ℝ) : 𝕜)

/-- The value of the multiplier of the quasi-regular representation. -/
theorem quasiRegularCocycle_apply (ρ : G → X → ℝ≥0) (g : G) (x : X) :
    quasiRegularCocycle 𝕜 ρ g x = ((NNReal.sqrt (ρ g x) : ℝ) : 𝕜) :=
  (rfl)

/-- For the constant density `1` the multiplier of the quasi-regular representation is `1`. -/
@[simp]
theorem quasiRegularCocycle_one : quasiRegularCocycle 𝕜 (1 : G → X → ℝ≥0) = 1 := by
  funext g x
  simp [quasiRegularCocycle_apply]

/-- The squared modulus of the multiplier of the quasi-regular representation is the density. -/
@[simp]
theorem enorm_quasiRegularCocycle_sq (ρ : G → X → ℝ≥0) (g : G) (x : X) :
    ‖quasiRegularCocycle 𝕜 ρ g x‖ₑ ^ 2 = ρ g x := by
  have h : ‖quasiRegularCocycle 𝕜 ρ g x‖₊ = NNReal.sqrt (ρ g x) := by
    ext
    simp [quasiRegularCocycle_apply]
  rw [eNorm_eq_nnNorm, h, ← ENNReal.coe_pow, NNReal.sq_sqrt]

/-- The multiplier `√ρ` is a multiplier cocycle exactly when `ρ` is. -/
@[simp]
theorem isMultiplierCocycle_quasiRegularCocycle_iff [Group G] [MulAction G X] :
    IsMultiplierCocycle (quasiRegularCocycle 𝕜 ρ) ↔ IsMultiplierCocycle ρ := by
  have h1 (r : ℝ) : (r : 𝕜) = 1 ↔ r = 1 := by rw [← RCLike.ofReal_one, RCLike.ofReal_inj]
  simp only [isMultiplierCocycle_def, quasiRegularCocycle_apply, ← RCLike.ofReal_mul,
    ← NNReal.coe_mul, ← NNReal.sqrt_mul, RCLike.ofReal_inj, NNReal.coe_inj,
    NNReal.sqrt.injective.eq_iff, h1, NNReal.coe_eq_one, NNReal.sqrt_eq_one]

end Cocycle

/-- **The quasi-regular representation.** Let the translations be measurable, let `μ` be a σ-finite
measure quasi-invariant with a.e.-measurable finite densities `ρ`, and let `ρ` be a multiplier
cocycle. Then `multiplierRep μ (quasiRegularCocycle 𝕜 ρ)` realizes
`(π(g) f)(x) = ρ(g, x)^{1/2} f(g⁻¹ • x)` on `L²(μ)` and is unitary. -/
theorem multiplierRep_quasiRegular_spec [RCLike 𝕜] [Group G] [MulAction G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] {μ : Measure X} [SigmaFinite μ] {ρ : G → X → ℝ≥0}
    (hρ₁ : IsMultiplierCocycle ρ) (hρm : ∀ g, AEMeasurable (ρ g) μ)
    (hρ : μ.IsQuasiInvariantWith fun g x ↦ (ρ g x : ℝ≥0∞)) :
    (∀ g f, (multiplierRep μ (quasiRegularCocycle 𝕜 ρ) g f : X → 𝕜) =ᵐ[μ]
        multiplierAction (quasiRegularCocycle 𝕜 ρ) g f) ∧
      (multiplierRep μ (quasiRegularCocycle 𝕜 ρ)).IsUnitary :=
  multiplierRep_spec (isMultiplierCocycle_quasiRegularCocycle_iff.2 hρ₁)
    (fun g ↦ RCLike.continuous_ofReal.measurable.comp_aemeasurable
      (measurable_coe_nnreal_real.comp_aemeasurable
        (NNReal.continuous_sqrt.measurable.comp_aemeasurable (hρm g)))) hρ
    fun g ↦ ae_of_all _ fun x ↦ enorm_quasiRegularCocycle_sq ρ g x

/-- For a measure-preserving action the multiplier representation of the constant multiplier `1` is
the pullback representation `(π(g) f)(x) = f(g⁻¹ • x)` on `L²(μ)`. -/
theorem multiplierRep_one_eq_lpKoopman [NormedField 𝕜] [Group G] [MulAction G X]
    [MeasurableSpace X] {μ : Measure X} (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) :
    multiplierRep μ (1 : G → X → 𝕜) = lpKoopman 𝕜 𝕜 2 μ hμ :=
  multiplierRep_eq fun g f ↦ (coeFn_lpKoopman g f).trans (.of_eq (by funext x; simp))

/-- **The left regular representation.** For a left-invariant measure on `G` acting on itself, the
multiplier representation of the constant multiplier `1` is the left regular representation. -/
theorem _root_.MeasureTheory.Measure.multiplierRep_one_eq_leftRegular [NormedField 𝕜] [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    multiplierRep μ (1 : G → G → 𝕜) = μ.leftRegular 𝕜 𝕜 2 := by
  rw [μ.leftRegular_eq_lpKoopman]
  exact multiplierRep_one_eq_lpKoopman _

end TauCeti
