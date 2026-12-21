/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.OpenDisc.Derivative
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Radius
public import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.MvPowerSeries.Primitive.GaussNorm
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Primitives of series on an open disc

Over a normed field `K` of characteristic zero, the normalised formal primitive
`∫ f dX = ∑ aₙ Xⁿ⁺¹ / (n + 1)` divides the coefficients by natural numbers, whose inverses have at
most polynomial size (`NormedField.tendsto_norm_inv_natCast_mul_pow`). Like the derivative, the
primitive therefore only loses an arbitrarily small amount of radius: for `0 ≤ r < s`,

`‖aₙ / (n + 1)‖ rⁿ⁺¹ ≤ B ‖aₙ‖ sⁿ`

for a constant `B`; this is the one-variable case of
`MvPowerSeries.exists_norm_coeff_primitive_mul_prod_le`, the primitive being the univariate case
of `MvPowerSeries.primitive` (`PowerSeries.primitive_def`). So the primitive of a series on the
open disc of radius `R₀` lies on the same open disc (`PowerSeries.OnOpenDisc.primitive`), and a
series lies on an open disc exactly when its derivative does
(`PowerSeries.onOpenDisc_derivative_iff`). When `‖(p : K)‖ < 1` for some natural number
`p > 1`, for instance `p`-adically, the radius cannot be kept on a closed disc
(`TauCeti.exists_isRestricted_not_isRestricted_primitive`); the open condition absorbs the loss.

Bundled, the primitive is a `K`-linear endomorphism `TauCeti.PowerSeries.OnOpenDisc.primitive` of
`PowerSeries.OnOpenDisc.subring K R₀`, a right inverse of the derivative, so that the derivative
is surjective on open-disc series. Over an ultrametric field, the estimate above bounds each Gauss
norm of `∫ f dX` at a radius `r < R₀` by a Gauss norm of `f` at a larger radius below `R₀`, so the
primitive is continuous for the Gauss topology.

## Main definitions

* `TauCeti.PowerSeries.OnOpenDisc.primitive`: the primitive as a `K`-linear endomorphism of the
  series on an open disc.

## Main results

* `PowerSeries.OnOpenDisc.primitive`: the primitive of a series on an open disc lies on the same
  open disc.
* `PowerSeries.onOpenDisc_derivative_iff`: a series lies on an open disc exactly when its
  derivative does.
* `PowerSeries.radius_derivative` and `PowerSeries.radius_primitive`: differentiation and the
  primitive preserve the radius of convergence.
* `TauCeti.PowerSeries.OnOpenDisc.derivative_primitive`,
  `TauCeti.PowerSeries.OnOpenDisc.primitive_derivative`: the primitive is a right inverse of the
  derivative, and a left inverse up to the constant coefficient.
* `TauCeti.PowerSeries.OnOpenDisc.derivative_surjective`: every series on an open disc is a
  derivative of one.
* `TauCeti.PowerSeries.OnOpenDisc.uniformContinuous_primitive`,
  `TauCeti.PowerSeries.OnOpenDisc.continuous_primitive`: over an ultrametric field, the primitive
  is uniformly continuous for the Gauss uniformity.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4 and §II.4.2.
-/

public section

open Filter PowerSeries
open scoped Topology

namespace PowerSeries

variable {K : Type*} [NormedField K] [CharZero K] {R₀ : ℝ} {f : K⟦X⟧}

/-- **The primitive of a series on an open disc** lies on the same open disc. -/
theorem OnOpenDisc.primitive (hf : f.OnOpenDisc R₀) : (primitive f).OnOpenDisc R₀ := by
  refine onOpenDisc_iff.mpr fun r hr hrR ↦ ?_
  have hrs : r < (r + R₀) / 2 := left_lt_add_div_two.mpr hrR
  rw [primitive_def]
  exact MvPowerSeries.IsRestricted.primitive (i := ()) (fun _ ↦ hr.le) (fun _ ↦ hrs.le) hrs
    (onOpenDisc_iff.mp hf _ (hr.trans hrs) (add_div_two_lt_right.mpr hrR))

/-- A series lies on an open disc exactly when its derivative does. -/
theorem onOpenDisc_derivative_iff : (d⁄dX f).OnOpenDisc R₀ ↔ f.OnOpenDisc R₀ := by
  refine ⟨fun hf ↦ ?_, OnOpenDisc.derivative⟩
  rw [← sub_add_cancel f (C (constantCoeff f)), ← primitive_derivative]
  exact hf.primitive.add (onOpenDisc_C _)

/-- Formal differentiation preserves the radius of convergence. -/
@[simp]
theorem radius_derivative (f : K⟦X⟧) : (d⁄dX f).radius = f.radius :=
  le_antisymm (radius_le_radius_of_forall_onOpenDisc fun _ ↦ onOpenDisc_derivative_iff.mp)
    (radius_le_radius_derivative f)

/-- **Termwise integration preserves the radius of convergence.** -/
@[simp]
theorem radius_primitive (f : K⟦X⟧) : (primitive f).radius = f.radius := by
  simpa using (radius_derivative (primitive f)).symm

end PowerSeries

namespace TauCeti.PowerSeries.OnOpenDisc

variable {K : Type*} [NormedField K] [CharZero K] {R₀ : ℝ}

/-- The normalised primitive `∑ aₙ Xⁿ ↦ ∑ aₙ Xⁿ⁺¹ / (n + 1)` as a `K`-linear endomorphism of the
series on the open disc of radius `R₀`. -/
noncomputable def primitive : OnOpenDisc.subring K R₀ →ₗ[K] OnOpenDisc.subring K R₀ where
  toFun f := ⟨PowerSeries.primitive (f : K⟦X⟧),
    OnOpenDisc.mem_subring.mpr (OnOpenDisc.mem_subring.mp f.property).primitive⟩
  map_add' f g := Subtype.ext (map_add PowerSeries.primitive (f : K⟦X⟧) g)
  map_smul' a f := Subtype.ext (map_smul PowerSeries.primitive a (f : K⟦X⟧))

/-- `primitive` acts as `PowerSeries.primitive` on the underlying formal power series. -/
@[simp]
theorem coe_primitive (f : OnOpenDisc.subring K R₀) :
    (primitive f : K⟦X⟧) = PowerSeries.primitive (f : K⟦X⟧) := (rfl)

/-- The primitive is a right inverse of the derivative. -/
@[simp]
theorem derivative_primitive (f : OnOpenDisc.subring K R₀) : derivative (primitive f) = f :=
  Subtype.ext (by simp [PowerSeries.derivative_primitive])

/-- The primitive of a derivative recovers the series up to its constant coefficient. -/
theorem primitive_derivative (f : OnOpenDisc.subring K R₀) :
    primitive (derivative f) = f - algebraMap K _ (constantCoeff (f : K⟦X⟧)) :=
  Subtype.ext (by simp [PowerSeries.primitive_derivative, coe_algebraMap])

/-- Every series on an open disc is the derivative of a series on the same open disc. -/
theorem derivative_surjective :
    Function.Surjective (derivative (R := K) (R₀ := R₀)) :=
  fun f ↦ ⟨primitive f, derivative_primitive f⟩

variable [IsUltrametricDist K]

attribute [local instance] radius_pos

/-- **The primitive is uniformly continuous** for the open-disc Gauss uniformity: its Gauss norm at
`r < R₀` is bounded by a multiple of the Gauss norm of the series at a radius in `(r, R₀)`. -/
theorem uniformContinuous_primitive :
    UniformContinuous (primitive (K := K) (R₀ := R₀)) := by
  refine uniformContinuous_of_norm_restrict_le _ fun r ↦ ?_
  obtain ⟨s, hrs⟩ : ∃ s : Set.Ioo (0 : ℝ) R₀, (r : ℝ) < s :=
    ⟨⟨(r + R₀) / 2, r.property.1.trans (left_lt_add_div_two.mpr r.property.2),
      add_div_two_lt_right.mpr r.property.2⟩, left_lt_add_div_two.mpr r.property.2⟩
  obtain ⟨B, -, hB⟩ := MvPowerSeries.exists_gaussNorm_primitive_le (K := K) (fun _ ↦ (s : ℝ))
    (fun _ ↦ (r : ℝ)) () (fun _ ↦ r.property.1.le) (fun _ ↦ hrs.le) hrs
  refine ⟨s, B, fun f ↦ ?_⟩
  rw [norm_eq_gaussNorm, norm_eq_gaussNorm, coe_restrict, coe_restrict, coe_primitive,
    primitive_def]
  exact (hB f (hasGaussNorm_of_isRestricted
    ((mem_subring_iff_forall_isRestricted.mp f.property) s)).hasMvGaussNorm).2

/-- The primitive is continuous for the open-disc Gauss topology. -/
@[continuity]
theorem continuous_primitive : Continuous (primitive (K := K) (R₀ := R₀)) :=
  uniformContinuous_primitive.continuous

end TauCeti.PowerSeries.OnOpenDisc
