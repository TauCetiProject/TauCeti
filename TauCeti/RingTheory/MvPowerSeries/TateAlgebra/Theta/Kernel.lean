/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.PDeriv.Kernel
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Theta

/-!
# The kernel of partial theta on a union of discs

For a family of restricted series in the charts of a residue-disc cover, the partial theta
operator in coordinate `i` divides the chart derivative of order `l` by the `l`-th power
of the radius in that coordinate. The coefficient ring must contain the inverse of that
radius. In the case of classical degree `n` in coordinate `i`, the order is `l = n + 1`.

* `discTheta_eq_zero_iff_exists_sum` characterizes the kernel on arbitrary disc families:
  each component is polynomial of degree less than `l` in `X i`.
* `discThetaTruncation` is the contractive projection onto the kernel for coefficients
  without additive torsion.
* `AnalyticWeight.discTheta_refineDiscs_eq_zero` shows that refinement preserves the kernel.

The one-disc results are `iterate_restrictedPDeriv_eq_zero_iff_exists_sum` and
`restrictedVarTrunc_eq_self_iff`. The affine chain rule relates the chart derivatives.

## References

* K. Buzzard, *On p-adic families of automorphic forms*, §7.
-/

public section

open _root_.MvPowerSeries TauCeti.Matrix

namespace TauCeti.MvPowerSeries

variable {O R : Type*} [CommRing O] [NormedCommRing R] [IsUltrametricDist R]
  {π : O} {k : ℕ}

local notation "Tate₁" => IsRestricted.subring (R := R) (fun _ : Fin k ↦ (1 : ℝ))
local notation "Discs[" p "]" => (O ⧸ Ideal.span {p} → Tate₁)

/-- Partial theta of order `l` in coordinate `i`, on a union of residue discs. The unit
`u` is the image of the chart radius in the selected coordinate. -/
noncomputable def discTheta (i : Fin k) (l : ℕ) (u : Rˣ) : Discs[π] →L[R] Discs[π] :=
  let D : Tate₁ →L[R] Tate₁ :=
    ⟨(restrictedPDeriv i).toLinearMap, continuous_restrictedPDeriv i⟩
  ContinuousLinearMap.pi fun a ↦
    (((↑u⁻¹ : R) ^ l) • D ^ l).comp (ContinuousLinearMap.proj a)

/-- Partial theta in one chart is the iterated chart derivative times the inverse-radius
factor. -/
@[simp]
theorem discTheta_apply (i : Fin k) (l : ℕ) (u : Rˣ) (f : Discs[π])
    (a : O ⧸ Ideal.span {π}) :
    discTheta i l u f a = (↑u⁻¹ : R) ^ l • (restrictedPDeriv i)^[l] (f a) := by
  simp only [discTheta, ContinuousLinearMap.smul_comp, ContinuousLinearMap.coe_pi', smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    FunLike.coe_pow_eq_iterate, ContinuousLinearMap.coe_mk']
  -- The linear-map coercion and the derivation use the same underlying function.
  rfl

/-- Partial theta vanishes exactly when the iterated chart derivative vanishes on every disc. -/
theorem discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero
    {i : Fin k} {l : ℕ} (u : Rˣ) {f : Discs[π]} :
    discTheta i l u f = 0 ↔ ∀ a, (restrictedPDeriv i)^[l] (f a) = 0 := by
  have hscale : IsUnit ((↑u⁻¹ : R) ^ l) := (u⁻¹).isUnit.pow l
  simp only [funext_iff, Pi.zero_apply, discTheta_apply, hscale.smul_eq_zero]

/-- Over a ring without additive torsion, the kernel of partial theta consists of families
that are polynomial of degree less than `l` in the selected variable on each disc. The
coefficients of these polynomials are restricted series independent of that variable. -/
theorem discTheta_eq_zero_iff_exists_sum [IsAddTorsionFree R]
    {i : Fin k} {l : ℕ} (u : Rˣ) {f : Discs[π]} :
    discTheta i l u f = 0 ↔ ∀ a, ∃ g : ℕ → Tate₁,
      (∀ m, restrictedPDeriv i (g m) = 0) ∧
        f a = ∑ m ∈ Finset.range l,
          g m * ⟨X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ ^ m := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero]
  exact forall_congr' fun _ ↦ iterate_restrictedPDeriv_eq_zero_iff_exists_sum

/-- Truncate below degree `l` in the selected variable on each residue disc. -/
noncomputable def discThetaTruncation (i : Fin k) (l : ℕ) : Discs[π] →L[R] Discs[π] :=
  ContinuousLinearMap.pi fun a ↦ (restrictedVarTrunc i l).comp (ContinuousLinearMap.proj a)

/-- The projection on one chart is the one-variable truncation of the chart series. -/
@[simp]
theorem discThetaTruncation_apply (i : Fin k) (l : ℕ) (f : Discs[π])
    (a : O ⧸ Ideal.span {π}) :
    discThetaTruncation i l f a = restrictedVarTrunc i l (f a) := by
  simp only [discThetaTruncation, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- The projection does not increase the supremum of the chart Gauss norms. -/
theorem norm_discThetaTruncation_le [Fintype (O ⧸ Ideal.span {π})]
    (i : Fin k) (l : ℕ) (f : Discs[π]) :
    ‖discThetaTruncation i l f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun a ↦ by
    rw [discThetaTruncation_apply]
    exact (norm_restrictedVarTrunc_le i l (f a)).trans (norm_le_pi_norm f a)

/-- Truncating the family twice has the same effect as truncating it once. -/
@[simp]
theorem discThetaTruncation_discThetaTruncation (i : Fin k) (l : ℕ) (f : Discs[π]) :
    discThetaTruncation i l (discThetaTruncation i l f) = discThetaTruncation i l f := by
  funext a
  simp

/-- The truncated family is killed by partial theta, also over rings with additive torsion. -/
@[simp]
theorem discTheta_discThetaTruncation (i : Fin k) (l : ℕ) (u : Rˣ) (f : Discs[π]) :
    discTheta i l u (discThetaTruncation i l f) = 0 := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero]
  intro a
  simp

/-- Over a ring without additive torsion, truncation fixes precisely the families in the
kernel of partial theta. -/
theorem discThetaTruncation_eq_self_iff [IsAddTorsionFree R]
    {i : Fin k} {l : ℕ} (u : Rˣ) {f : Discs[π]} :
    discThetaTruncation i l f = f ↔ discTheta i l u f = 0 := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero, funext_iff]
  simp only [discThetaTruncation_apply, restrictedVarTrunc_eq_self_iff]

/-- The range of the bounded truncation projection is the kernel of partial theta. -/
theorem range_discThetaTruncation [IsAddTorsionFree R] (i : Fin k) (l : ℕ) (u : Rˣ) :
    LinearMap.range (discThetaTruncation (π := π) i l).toLinearMap =
      LinearMap.ker (discTheta (π := π) i l u).toLinearMap := by
  ext f
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨f, rfl⟩
    exact discTheta_discThetaTruncation i l u f
  · intro hf
    exact ⟨f, (discThetaTruncation_eq_self_iff u).2 hf⟩

namespace AnalyticWeight

variable [NormOneClass R] [CompleteSpace R] {I : Ideal O} {hI : I ≤ Ring.jacobson O}
  {σ : Fin k → O →+* R} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
  (κ : AnalyticWeight R σ r)
  (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i)
  (hr : ∀ i, r i < 1)
  (s : O ⧸ Ideal.span {π} → O)

/-- Using the image of the chart radius as the scale, disc theta of a restricted global
series is the restriction of its global partial derivative. -/
theorem discTheta_toDiscs (i : Fin k) (l : ℕ) (u : Rˣ) (hu : (u : R) = σ i π) (f : Tate₁) :
    discTheta i l u ((κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s f) =
      (κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s ((restrictedPDeriv i)^[l] f) := by
  funext a
  rw [discTheta_apply, κ.iterate_restrictedPDeriv_automorphyFactor_toDiscs hσ hσI hr s,
    ← hu, smul_smul, ← mul_pow]
  simp

/-- Refinement of an analytic weight's residue-disc cover carries the kernel into the
kernel. Each refining chart is affine and hence preserves the degree bound in the
selected variable. -/
theorem discTheta_refineDiscs_eq_zero (π' : O)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
    (s' : O ⧸ Ideal.span {π * π'} → O)
    (hs' : ∀ b, Ideal.Quotient.mk (Ideal.span {π * π'}) (s' b) = b)
    {i : Fin k} {l : ℕ} {u : Rˣ} (u' : Rˣ) {f : Discs[π]}
    (hf : discTheta i l u f = 0) :
    discTheta i l u' ((κ.automorphyFactor (hI := hI) hσ hσI hr).refineDiscs π' s hs s' hs' f) =
      0 := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero] at hf ⊢
  intro b
  rw [RestrictedAutomorphyFactor.refineDiscs_apply, sigma0RefineChart_def,
    automorphyFactor_slash_sigma0Chart_apply, iterate_restrictedPDeriv_restrictedAffine,
    hf, map_zero, smul_zero]

end AnalyticWeight

end TauCeti.MvPowerSeries
