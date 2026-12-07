/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.Perfectoid.IsAlgClosed
public import TauCeti.RingTheory.WittVector.PadicInt

import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.Perfectoid.UniformTilt.IsAlgClosed

/-!
# Perfectoid properties of `ℂ_p` and `ℚ_p`, the pre-tilt of `𝓞_ℂ_[p]`, and Fontaine's `θ`

The `p`-adic complex numbers `ℂ_p` form a perfectoid Tate ring, being a complete algebraically
closed nonarchimedean field with `‖p‖ < 1`
(`TauCeti.Perfectoid.isPerfectoidTateRing_of_isAlgClosed`). The `p`-adic numbers `ℚ_p` do not,
even though Frobenius on `ℤ_p ⧸ p = 𝔽_p` is bijective: no pseudouniformiser `ϖ` of `ℚ_p` has
`ϖ ^ p ∣ p` in `ℤ_p`. In particular `ℚ_p` has no pseudouniformiser with compatible `p`-power
roots.

We also record two basic structural properties of the ring of integers `𝓞_ℂ_[p]` of `ℂ_p`:
its pre-tilt `PreTilt 𝓞_ℂ_[p] p` is absolutely integrally closed
(`PadicComplexInt.instIsAbsolutelyIntegrallyClosedPreTilt`), and composing Fontaine's `θ` with the
canonical Witt-vector map `TauCeti.WittVector.padicIntHom` recovers
`PadicComplex.integralCoefficientMap`
(`PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap`).

## Main results

* `TauCeti.Perfectoid.isPseudoUniformizer_natCast_padicComplex`: `p` is a pseudouniformiser of
  `ℂ_p`.
* `TauCeti.Perfectoid.isPerfectoidTateRing_padicComplex`: `ℂ_p` is a perfectoid Tate ring.
* `TauCeti.Perfectoid.isPerfectoidField_padicComplex`: hence `ℂ_p` is a perfectoid field.
* `TauCeti.Perfectoid.not_pow_dvd_padic`: no pseudouniformiser `ϖ` of `ℚ_p` has `ϖ ^ p ∣ p` in
  `ℤ_p`.
* `TauCeti.Perfectoid.not_isPerfectoidTateRing_padic`: `ℚ_p` is not perfectoid.
* `TauCeti.Perfectoid.isEmpty_pseudoUniformizerRoots_padic`: `ℚ_p` has no pseudouniformiser with
  compatible `p`-power roots.
* `TauCeti.Perfectoid.not_isPerfectoidTateRing_padicComplex_prod_padic`: nor is `ℂ_p × ℚ_p`, a
  factor of a perfectoid product being perfectoid.
* `PadicComplexInt.instIsAbsolutelyIntegrallyClosedPreTilt`: `PreTilt 𝓞_ℂ_[p] p` is absolutely
  integrally closed.
* `PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap`: Fontaine's `θ` along
  `TauCeti.WittVector.padicIntHom` agrees with `PadicComplex.integralCoefficientMap`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Remark 3.3.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime]

/-- `p` is a pseudouniformiser of `ℂ_p`, as `0 < ‖p‖ < 1`. -/
theorem isPseudoUniformizer_natCast_padicComplex : IsPseudoUniformizer (p : ℂ_[p]) :=
  isPseudoUniformizer_iff_norm_lt_one.mpr
    ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, PadicComplex.norm_p_lt_one p⟩

/-- **`ℂ_p` is a perfectoid Tate ring**: it is complete and algebraically closed, and
`‖p‖ = p⁻¹ < 1`. -/
instance isPerfectoidTateRing_padicComplex : IsPerfectoidTateRing p ℂ_[p] :=
  isPerfectoidTateRing_of_isAlgClosed (PadicComplex.norm_p_lt_one p)

/-- **`ℂ_p` is a perfectoid field.** -/
instance isPerfectoidField_padicComplex : IsPerfectoidField p ℂ_[p] :=
  isPerfectoidField_iff_isPerfectoidTateRing.mpr inferInstance

/-- **No pseudouniformiser `ϖ` of `ℚ_p` has `ϖ ^ p ∣ p` in `ℤ_p`**: a pseudouniformiser has
`‖ϖ‖ ≤ p⁻¹`, so `‖ϖ ^ p‖ < ‖p‖` (Scholze, *Étale cohomology of diamonds*, Remark 3.3). -/
theorem not_pow_dvd_padic (ϖ : powerBoundedSubring ℚ_[p]) (hϖ : IsPseudoUniformizer (ϖ : ℚ_[p])) :
    ¬ ϖ ^ p ∣ (p : powerBoundedSubring ℚ_[p]) := by
  rintro ⟨c, hc⟩
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hϖ1 : ‖(ϖ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (ϖ : ℚ_[p]) (-1)).mpr
      (by simpa using (isPseudoUniformizer_iff_norm_lt_one.mp hϖ).2)
    simpa using this
  have hc1 : ‖(c : ℚ_[p])‖ ≤ 1 := isPowerBounded_iff_norm_le_one.mp
      (mem_powerBoundedSubring.mp c.property)
  have hceq : (p : ℚ_[p]) = (ϖ : ℚ_[p]) ^ p * c := by
    simpa using congrArg Subtype.val hc
  have : (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ ^ p := by
    calc (p : ℝ)⁻¹ = ‖(p : ℚ_[p])‖ := Padic.norm_p.symm
      _ = ‖(ϖ : ℚ_[p])‖ ^ p * ‖(c : ℚ_[p])‖ := by rw [hceq, norm_mul, norm_pow]
      _ ≤ (p : ℝ)⁻¹ ^ p * 1 := by gcongr
      _ = (p : ℝ)⁻¹ ^ p := mul_one _
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  exact absurd this (not_le.mpr (pow_lt_self_of_lt_one₀ (by positivity)
    (inv_lt_one_of_one_lt₀ hp) hp2))

/-- **`ℚ_p` is not a perfectoid Tate ring**, although Frobenius on `ℤ_p ⧸ p = 𝔽_p` is bijective:
no pseudouniformiser `ϖ` of `ℚ_p` has `ϖ ^ p ∣ p` in `ℤ_p` (Scholze, *Étale cohomology of
diamonds*, Remark 3.3). -/
theorem not_isPerfectoidTateRing_padic : ¬ IsPerfectoidTateRing p ℚ_[p] := by
  rintro ⟨-, ϖ, hϖ, h, -⟩
  exact not_pow_dvd_padic p ϖ hϖ h

/-- **`ℚ_p` has no pseudouniformiser with compatible `p`-power roots**: already no
pseudouniformiser `ϖ` of `ℚ_p` has `ϖ ^ p ∣ p` in `ℤ_p`. -/
instance isEmpty_pseudoUniformizerRoots_padic : IsEmpty (PseudoUniformizerRoots p ℚ_[p]) :=
  ⟨fun ϖ ↦ not_pow_dvd_padic p _ ϖ.isPseudoUniformizer ϖ.pow_dvd⟩

/-- **`ℂ_p × ℚ_p` is not a perfectoid Tate ring**: its factor `ℚ_p` is not, and both factors of a
perfectoid product are perfectoid. -/
theorem not_isPerfectoidTateRing_padicComplex_prod_padic :
    ¬ IsPerfectoidTateRing p (ℂ_[p] × ℚ_[p]) :=
  fun h ↦ not_isPerfectoidTateRing_padic p (isPerfectoidTateRing_prod_iff.mp h).2

/-- The tilt `PreTilt 𝓞_ℂ_[p] p` of `𝓞_ℂ_[p]` is absolutely integrally closed. -/
instance _root_.PadicComplexInt.instIsAbsolutelyIntegrallyClosedPreTilt :
    TauCeti.IsAbsolutelyIntegrallyClosed (PreTilt 𝓞_ℂ_[p] p) := by
  let e : (NormedField.valuation (K := ℂ_[p])).integer ≃+* 𝓞_ℂ_[p] :=
    (PadicComplexInt.integers_normedFieldValuation p).equivInteger.symm
  have : Fact ¬IsUnit (p : (NormedField.valuation (K := ℂ_[p])).integer) :=
    ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p]))
      (by simpa only [map_natCast] using h.map e.toRingHom)⟩
  have : TauCeti.IsAbsolutelyIntegrallyClosed
      (PreTilt (NormedField.valuation (K := ℂ_[p])).integer p) :=
    PreTilt.instIsAbsolutelyIntegrallyClosed (C := ℂ_[p]) (p := p)
  exact .of_surjective (PreTilt.mapEquiv p e).toRingHom (PreTilt.mapEquiv p e).surjective

/-- Fontaine's `θ` restricted along `TauCeti.WittVector.padicIntHom` agrees with
`PadicComplex.integralCoefficientMap : ℤ_[p] →+* 𝓞_ℂ_[p]`. -/
@[simp]
theorem _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap (x : ℤ_[p]) :
    WittVector.fontaineTheta 𝓞_ℂ_[p] p (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p) x) =
      PadicComplex.integralCoefficientMap p x :=
  DFunLike.congr_fun
    (PadicInt.ringHom_eq_of_isHausdorff
      ((WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp
        (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)))
      (PadicComplex.integralCoefficientMap p)) x

end TauCeti.Perfectoid

namespace PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime]

/-- The valuation subring of `ℂ_p` is a ring of integral elements. -/
theorem isRingOfIntegralElements :
    IsRingOfIntegralElements (𝓞_ℂ_[p]).toSubring := by
  have h : (𝓞_ℂ_[p]).toSubring = powerBoundedSubring ℂ_[p] := by
    ext z
    exact PadicComplexInt.mem_iff_norm_le_one.trans
      (isPowerBounded_iff_norm_le_one.symm.trans mem_powerBoundedSubring.symm)
  rw [h]
  exact isRingOfIntegralElements_powerBoundedSubring ℂ_[p]

/-- For a primitive compatible system of roots of unity in `𝓞_ℂ_[p]`, the cyclotomic
period `ξ` generates Fontaine's kernel. -/
theorem ker_fontaineTheta_eq_span_cyclotomicXi {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) :
    RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {xi p ε} := by
  -- The subring and the valuation subring have the same subtype. Use the instances
  -- registered for the valuation subring when the kernel theorem asks for subring instances.
  have : Fact ¬IsUnit (p : (𝓞_ℂ_[p]).toSubring) :=
    inferInstanceAs (Fact ¬IsUnit (p : 𝓞_ℂ_[p]))
  have : IsAdicComplete (Ideal.span {(p : (𝓞_ℂ_[p]).toSubring)}) (𝓞_ℂ_[p]).toSubring :=
    inferInstanceAs (IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p])
  exact ker_fontaineTheta_eq_span_xi_of_isRingOfIntegralElements isRingOfIntegralElements ε
    hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm

end PadicComplexInt
