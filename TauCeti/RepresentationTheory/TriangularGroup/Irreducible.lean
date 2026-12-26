/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.TriangularGroup
import TauCeti.Analysis.Fourier.STFT.Moyal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Irreducibility and equivalence of the unitary representations of the triangular group

For real `γ` and `ρ`, the unitary representation `TauCeti.triangularRep γ ρ` of the group of the
matrices `[[1, a, b], [0, e^τ, d], [0, 0, 1]]` on `L²(ℝ)` is

  `(T(g) f)(x) = e^{(1/2 + iρ)τ + iγ(dx + b)} f(e^τ x + a)`.

For `γ ≠ 0` the elements `(-x, 0, 2πω/γ, 0)` act by the time-frequency shifts
`f ↦ e^{2πi ω t} f(t - x)`. The operators commuting with all of these are the scalars, so
`triangularRep γ ρ` is topologically irreducible, and already the elements with `τ = 0` have only
scalars in their commutant. The central elements act by `e^{iγb}` and the parameter `ρ` enters only
through the factor `e^{iρτ}`, so for `γ ≠ 0` a nonzero bounded operator intertwines
`triangularRep γ ρ` with `triangularRep γ' ρ'` only when `γ = γ'` and `ρ = ρ'`.

For `γ = 0` both statements fail: the translations and dilations leave the Hardy space invariant,
and the unitary operator of multiplication by `|ξ|^{is}` on the Fourier side carries
`triangularRep 0 ρ` to `triangularRep 0 ρ'` for a suitable real `s`.

## Main results

* `TauCeti.triangularRep_eq_shift`: for `γ ≠ 0`, the time-frequency shifts are operators of
  `triangularRep γ ρ`.
* `TauCeti.triangularRep_centralElement`: the central character `e^{iγb}`.
* `TauCeti.triangularRep_eq_smul_triangularRep`: the dependence on `ρ`.
* `TauCeti.exists_eq_smul_one_of_commute_triangularRep`: for `γ ≠ 0`, the operators commuting with
  the elements `τ = 0` are scalars.
* `TauCeti.isTopologicallyIrreducible_triangularRep`: irreducibility for `γ ≠ 0`.
* `TauCeti.eq_and_eq_of_contIntertwiningMap_triangularRep_ne_zero`: for `γ ≠ 0`, a nonzero
  bounded intertwining operator forces equal parameters.
* `TauCeti.exists_linearIsometryEquiv_triangularRep_iff`: unitary equivalence for `γ ≠ 0`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.1.2, pp. 208–209.
-/

public section

noncomputable section

open MeasureTheory Complex TauCeti.TriangularGroup
open scoped ContRepresentation

namespace TauCeti

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)

/-- For `γ ≠ 0`, the element `(-x, 0, 2πω/γ, 0)` acts in `triangularRep γ ρ` by the time-frequency
shift `f ↦ e^{2πi ω t} f(t - x)`. -/
theorem triangularRep_eq_shift {γ : ℝ} (hγ : γ ≠ 0) (ρ x ω : ℝ) (f : H) :
    triangularRep γ ρ ⟨-x, 0, 2 * Real.pi * ω / γ, 0⟩ f =
      TimeFrequencyAnalysis.shift (x, ω) f := by
  refine Lp.ext ?_
  filter_upwards [triangularRep_ae_eq γ ρ ⟨-x, 0, 2 * Real.pi * ω / γ, 0⟩ f,
    TimeFrequencyAnalysis.coeFn_shift (x, ω) f] with t h₁ h₂
  have hγ' : (γ : ℂ) ≠ 0 := ofReal_ne_zero.2 hγ
  simp only [h₁, h₂, triangularAction_apply, triangularCocycle_def, Real.fourierChar_apply,
    Real.exp_zero, one_mul, ← sub_eq_add_neg, RCLike.inner_apply, conj_trivial]
  refine congrArg (· * f (t - x)) (congrArg cexp ?_)
  push_cast
  field_simp
  ring

/-- **Central character**: the central element `(0, b, 0, 0)` acts in `triangularRep γ ρ` by the
scalar `e^{iγb}`. -/
@[simp]
theorem triangularRep_centralElement (γ ρ b : ℝ) :
    triangularRep γ ρ (centralElement b) = exp (γ * I * b) • 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [triangularRep_ae_eq γ ρ (centralElement b) f,
    Lp.coeFn_smul (exp (γ * I * b)) f] with t h₁ h₂
  rw [h₁, smul_apply, one_apply_eq_self, h₂]
  simp [triangularCocycle_def]

/-- The parameter `ρ` enters `triangularRep γ ρ` only through the factor `e^{iρτ}`. -/
theorem triangularRep_eq_smul_triangularRep (γ ρ ρ' : ℝ) (g : TriangularGroup) :
    triangularRep γ ρ' g = exp ((ρ' - ρ) * I * g.τ) • triangularRep γ ρ g := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [triangularRep_ae_eq γ ρ' g f, triangularRep_ae_eq γ ρ g f,
    Lp.coeFn_smul (exp ((ρ' - ρ) * I * g.τ)) (triangularRep γ ρ g f)] with t h₁ h₂ h₃
  simp only [h₁, smul_apply, h₃, Pi.smul_apply, h₂, triangularAction_apply,
    triangularCocycle_def, smul_eq_mul]
  rw [← mul_assoc, ← exp_add]
  exact congrArg (· * _) (congrArg cexp (by ring))

/-- For `γ ≠ 0`, a bounded operator on `L²(ℝ)` that commutes with `triangularRep γ ρ g` for every
`g` with `τ = 0` is a scalar multiple of the identity. -/
theorem exists_eq_smul_one_of_commute_triangularRep {γ : ℝ} (hγ : γ ≠ 0) (ρ : ℝ) {T : H →L[ℂ] H}
    (hT : ∀ g : TriangularGroup, g.τ = 0 → triangularRep γ ρ g * T = T * triangularRep γ ρ g) :
    ∃ c : ℂ, T = c • 1 := by
  refine ⟨_, TimeFrequencyAnalysis.eq_smul_one_of_commute_shift T (fun ⟨x, ω⟩ f ↦ ?_)
    ((hermiteHilbertBasis ℂ).orthonormal.1 0)⟩
  rw [← triangularRep_eq_shift hγ ρ, ← triangularRep_eq_shift hγ ρ]
  exact (congr($(hT ⟨-x, 0, 2 * Real.pi * ω / γ, 0⟩ rfl) f)).symm

/-- **Irreducibility.** For `γ ≠ 0` the unitary representation `triangularRep γ ρ` of the
triangular group on `L²(ℝ)` is topologically irreducible: its only closed invariant subspaces are
`0` and `L²(ℝ)`. -/
theorem isTopologicallyIrreducible_triangularRep {γ : ℝ} (hγ : γ ≠ 0) (ρ : ℝ) :
    (triangularRep γ ρ).IsTopologicallyIrreducible :=
  have : Nontrivial H := ⟨_, 0, (hermiteHilbertBasis ℂ).orthonormal.ne_zero 0⟩
  (isUnitary_triangularRep γ ρ).isTopologicallyIrreducible_of_forall_exists_eq_smul_one
    fun _ hT ↦ exists_eq_smul_one_of_commute_triangularRep hγ ρ fun g _ ↦ hT g

/-- Two complex exponents with the same exponential `t ↦ e^{a t}` on the real line are equal. -/
private theorem eq_of_forall_cexp_mul_eq {a b : ℂ} (h : ∀ t : ℝ, cexp (a * t) = cexp (b * t)) :
    a = b :=
  eq_of_forall_exp_smul_eq fun t ↦ by
    rw [← exp_eq_exp_ℂ, real_smul, real_smul, mul_comm _ a, mul_comm _ b]
    exact h t

/-- For `γ ≠ 0`, a nonzero bounded operator that intertwines `triangularRep γ ρ` with
`triangularRep γ' ρ'` exists only when `γ = γ'` and `ρ = ρ'`. -/
theorem eq_and_eq_of_contIntertwiningMap_triangularRep_ne_zero {γ ρ γ' ρ' : ℝ} (hγ : γ ≠ 0)
    {T : triangularRep γ ρ →ⁱL triangularRep γ' ρ'} (hT : T ≠ 0) : γ = γ' ∧ ρ = ρ' := by
  obtain ⟨f, hf⟩ : ∃ f, T f ≠ 0 := by
    by_contra! h
    exact hT (DFunLike.ext _ _ h)
  -- the central characters agree
  obtain rfl : γ = γ' := by
    have h : (γ : ℂ) * I = γ' * I := eq_of_forall_cexp_mul_eq fun b ↦ by
      have hb := T.isIntertwining (centralElement b) f
      rw [triangularRep_centralElement, triangularRep_centralElement, smul_apply, smul_apply,
        one_apply_eq_self, one_apply_eq_self, map_smul] at hb
      exact smul_left_injective ℂ hf hb
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero h)
  -- so `T` commutes with the elements `τ = 0` and is a scalar
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_triangularRep hγ ρ (T := T.toContinuousLinearMap)
    fun g hg ↦ by
      have h : triangularRep γ ρ' g = triangularRep γ ρ g := by
        simp [triangularRep_eq_smul_triangularRep γ ρ ρ' g, hg]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, T.isIntertwining', h]
  -- and the dilations give `e^{iρτ} = e^{iρ'τ}` for every `τ`
  have hcf (v : H) : T v = c • v := by simpa using congr($hc v)
  have h : 0 = ((ρ' : ℂ) - ρ) * I := eq_of_forall_cexp_mul_eq fun τ ↦ by
    have hτ := T.isIntertwining (dilation τ) f
    rw [triangularRep_eq_smul_triangularRep γ ρ ρ', smul_apply, hcf, hcf, map_smul] at hτ
    have hne : c • triangularRep γ ρ (dilation τ) f ≠ 0 := by
      rw [← map_smul, ← hcf]
      exact (map_ne_zero_iff _ ((isUnitary_triangularRep γ ρ).injective _)).2 hf
    rw [zero_mul, exp_zero]
    exact smul_left_injective ℂ hne ((one_smul ℂ _).trans hτ)
  refine ⟨rfl, (ofReal_injective (sub_eq_zero.1 ?_)).symm⟩
  exact (mul_eq_zero.1 h.symm).resolve_right I_ne_zero

/-- **Equivalence.** For `γ ≠ 0` the representations `triangularRep γ ρ` and `triangularRep γ' ρ'`
are unitarily equivalent exactly when `γ = γ'` and `ρ = ρ'`. -/
theorem exists_linearIsometryEquiv_triangularRep_iff {γ ρ γ' ρ' : ℝ} (hγ : γ ≠ 0) :
    (∃ U : H ≃ₗᵢ[ℂ] H, ∀ g v, U (triangularRep γ ρ g v) = triangularRep γ' ρ' g (U v)) ↔
      γ = γ' ∧ ρ = ρ' := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, ?_⟩
  · let T : triangularRep γ ρ →ⁱL triangularRep γ' ρ' :=
      { toContinuousLinearMap := U.toContinuousLinearEquiv
        isIntertwining' g := ContinuousLinearMap.ext (hU g) }
    refine eq_and_eq_of_contIntertwiningMap_triangularRep_ne_zero hγ (T := T) fun h ↦ ?_
    exact (hermiteHilbertBasis ℂ).orthonormal.ne_zero 0 (U.map_eq_zero_iff.1 congr($h _))
  · rintro ⟨rfl, rfl⟩
    exact ⟨.refl ℂ _, fun _ _ ↦ by simp⟩

end TauCeti
