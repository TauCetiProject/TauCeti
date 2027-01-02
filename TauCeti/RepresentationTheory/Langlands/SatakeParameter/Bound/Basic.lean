/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Contragredient
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.WeakBaseChange.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.RingTheory.RamificationInertia.Inertia

/-!
# Bounds for Satake parameters

Let `π` be a representation of `GL_n` over the finite adeles of a global field, let `v` be a place
at which `π` has a Satake parameter, and let `q` be the order of the residue field at `v`. For a
real number `θ` we say that `π` satisfies the bound `θ` at `v` if

`q ^ (-θ) ≤ |z| ≤ q ^ θ` for all eigenvalues `z` of the Satake parameter of `π` at `v`.

For `θ = 0` this is the Ramanujan bound `|z| = 1`. For unitary cuspidal representations over a
number field the generalized Ramanujan conjecture asserts it, and Jacquet and Shalika proved the
bound `1 / 2`. This file proves neither statement. It contains the definition and its formal
properties: the bounds are closed conditions on `θ`, and they are invariant under isomorphism, under
the contragredient, and under weak base change.

A lower bound is part of the definition. If `|det t| = 1` for the Satake parameter `t` and `n = 2`,
then the lower bound follows from the upper bound, but not in general.

## Main definitions

* `Representation.IsSatakeBoundedAt`: the representation satisfies the bound `θ` at a place.

## Main results

* `Representation.HasSatakeParameterAt.isSatakeBoundedAt_iff`,
  `Representation.HasSatakeParameterAt.isSatakeBoundedAt_iff_abs_logb_le`,
  `Representation.HasSatakeParameterAt.isSatakeBoundedAt_zero_iff`: one Satake parameter suffices to
  test a bound, also in the form `|log_q |z|| ≤ θ`, and in the form `|z| = 1` for `θ = 0`.
* `Representation.isSatakeBoundedAt_iff_forall_gt`, `Representation.isSatakeBoundedAt_zero_iff`,
  `Representation.isSatakeBoundedAt_zero_of_frequently_div`: bounds with varying `θ`, and `θ = 0`.
* `Representation.isSatakeBoundedAt_smoothDual_iff`: the contragredient of a smooth representation
  satisfies the same bounds.
* `Representation.HasSatakeParameterAt.isSatakeBoundedAt_iff_of_pow_inertiaDeg`: a base change
  satisfies the same bounds, because both the logarithms of the eigenvalues and that of the order of
  the residue field are multiplied by the residue degree.
* `Representation.IsWeakBaseChange.eventually_isSatakeBoundedAt_iff`: a representation satisfies the
  bound `θ` at almost all places exactly if a weak base change does, provided that the map `O → O'`
  of the base change is injective.

## References

* H. Jacquet, J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981).
* P. Sarnak, *Notes on the generalized Ramanujan conjectures*, Clay Math. Proc. 4 (2005).
-/

public section

open Filter IsDedekindDomain Matrix

namespace Representation

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {n : ℕ}

/-- **Bounds for Satake parameters.** The representation `π` of `GL_n` over the finite adeles
satisfies the bound `θ` at the place `v`, with residue field of order `q`, if
`q ^ (-θ) ≤ |z| ≤ q ^ θ` for all eigenvalues `z` of every Satake parameter of `π` at `v`. The Satake
parameter is unique up to conjugation, so it suffices to test one. At a place without a Satake
parameter the condition is empty. For `θ = 0` it is the Ramanujan bound `|z| = 1`. -/
def IsSatakeBoundedAt (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V)
    (v : HeightOneSpectrum O) (θ : ℝ) : Prop :=
  ∀ t, π.HasSatakeParameterAt v t → ∀ z ∈ spectrum ℂ t.val,
    ‖z‖ ∈ Set.Icc ((Ideal.absNorm v.asIdeal : ℝ) ^ (-θ)) ((Ideal.absNorm v.asIdeal : ℝ) ^ θ)

variable {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V} {v : HeightOneSpectrum O}
  {t : GL (Fin n) ℂ} {θ θ' : ℝ}

/-- The definition of a bound for the Satake parameters. -/
theorem isSatakeBoundedAt_iff :
    π.IsSatakeBoundedAt v θ ↔ ∀ t, π.HasSatakeParameterAt v t → ∀ z ∈ spectrum ℂ t.val,
      ‖z‖ ∈ Set.Icc ((Ideal.absNorm v.asIdeal : ℝ) ^ (-θ)) ((Ideal.absNorm v.asIdeal : ℝ) ^ θ) :=
  .rfl

/-- One Satake parameter suffices to test a bound, because the others are conjugate to it. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_iff (ht : π.HasSatakeParameterAt v t) :
    π.IsSatakeBoundedAt v θ ↔ ∀ z ∈ spectrum ℂ t.val,
      ‖z‖ ∈ Set.Icc ((Ideal.absNorm v.asIdeal : ℝ) ^ (-θ)) ((Ideal.absNorm v.asIdeal : ℝ) ^ θ) := by
  rw [Representation.isSatakeBoundedAt_iff]
  refine ⟨fun h ↦ h t ht, fun h s hs z hz ↦ h z ?_⟩
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ht.isConj hs)
  rwa [Units.val_mul, Units.val_mul, spectrum.units_conjugate] at hz

/-- One Satake parameter suffices to test a bound in terms of logarithms. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_iff_abs_logb_le (ht : π.HasSatakeParameterAt v t) :
    π.IsSatakeBoundedAt v θ ↔ ∀ z ∈ spectrum ℂ t.val,
      |Real.logb (Ideal.absNorm v.asIdeal) ‖z‖| ≤ θ := by
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top
  rw [ht.isSatakeBoundedAt_iff]
  refine forall₂_congr fun z hz ↦ ?_
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (spectrum.ne_zero_of_mem_of_unit hz)
  rw [Set.mem_Icc, abs_le, Real.le_logb_iff_rpow_le hq hz0, Real.logb_le_iff_le_rpow hq hz0]

/-- **Bounds and logarithms**: the representation satisfies the bound `θ` exactly if
`|log_q |z|| ≤ θ` for all eigenvalues `z` of its Satake parameters. -/
theorem isSatakeBoundedAt_iff_abs_logb_le :
    π.IsSatakeBoundedAt v θ ↔ ∀ t, π.HasSatakeParameterAt v t → ∀ z ∈ spectrum ℂ t.val,
      |Real.logb (Ideal.absNorm v.asIdeal) ‖z‖| ≤ θ :=
  ⟨fun h _ ht ↦ ht.isSatakeBoundedAt_iff_abs_logb_le.1 h, fun h t ht ↦
    ht.isSatakeBoundedAt_iff.1 (ht.isSatakeBoundedAt_iff_abs_logb_le.2 (h t ht))⟩

/-- A bound holds with every larger exponent. -/
theorem IsSatakeBoundedAt.mono (h : π.IsSatakeBoundedAt v θ) (hθ : θ ≤ θ') :
    π.IsSatakeBoundedAt v θ' := by
  rw [isSatakeBoundedAt_iff_abs_logb_le] at h ⊢
  exact fun t ht z hz ↦ (h t ht z hz).trans hθ

/-- A bound holds exactly if it holds with every larger exponent. -/
theorem isSatakeBoundedAt_iff_forall_gt :
    π.IsSatakeBoundedAt v θ ↔ ∀ θ' > θ, π.IsSatakeBoundedAt v θ' := by
  refine ⟨fun h θ' hθ ↦ h.mono hθ.le, fun h ↦ ?_⟩
  simp only [isSatakeBoundedAt_iff_abs_logb_le] at h ⊢
  exact fun t ht z hz ↦ le_of_forall_gt_imp_ge_of_dense fun θ' hθ ↦ h θ' hθ t ht z hz

/-- **The Ramanujan bound**: the exponent is `0` exactly if all eigenvalues of the Satake
parameters have absolute value `1`. -/
theorem isSatakeBoundedAt_zero_iff :
    π.IsSatakeBoundedAt v 0 ↔
      ∀ t, π.HasSatakeParameterAt v t → ∀ z ∈ spectrum ℂ t.val, ‖z‖ = 1 := by
  simp [isSatakeBoundedAt_iff]

/-- One Satake parameter suffices to test the Ramanujan bound: its eigenvalues have absolute value
`1`. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_zero_iff (ht : π.HasSatakeParameterAt v t) :
    π.IsSatakeBoundedAt v 0 ↔ ∀ z ∈ spectrum ℂ t.val, ‖z‖ = 1 := by
  simp [ht.isSatakeBoundedAt_iff]

/-- If a representation satisfies the bounds `θ / k` at `v` for arbitrarily large `k`, with one `θ`,
then the eigenvalues of its Satake parameters at `v` have absolute value `1`. -/
theorem isSatakeBoundedAt_zero_of_frequently_div
    (h : ∃ᶠ k : ℕ in atTop, π.IsSatakeBoundedAt v (θ / k)) : π.IsSatakeBoundedAt v 0 := by
  refine isSatakeBoundedAt_iff_forall_gt.2 fun ε hε ↦ ?_
  obtain ⟨k, hk, hkε⟩ :=
    (h.and_eventually ((tendsto_const_div_atTop_nhds_zero_nat θ).eventually_lt_const hε)).exists
  exact hk.mono hkε.le

/-- For `n ≠ 0`, the exponent of a bound is nonnegative at a place with a Satake parameter. -/
theorem IsSatakeBoundedAt.nonneg [NeZero n] (h : π.IsSatakeBoundedAt v θ)
    (ht : π.HasSatakeParameterAt v t) : 0 ≤ θ := by
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ t.val
  exact (abs_nonneg _).trans (ht.isSatakeBoundedAt_iff_abs_logb_le.1 h z hz)

/-- Isomorphic representations satisfy the same bounds. -/
theorem Equiv.isSatakeBoundedAt_iff
    {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V'} (e : π.Equiv π') :
    π.IsSatakeBoundedAt v θ ↔ π'.IsSatakeBoundedAt v θ := by
  simp only [Representation.isSatakeBoundedAt_iff, e.hasSatakeParameterAt_iff]

/-- **The contragredient** of a smooth representation satisfies the same bounds. -/
@[simp]
theorem isSatakeBoundedAt_smoothDual_iff [π.IsSmooth] :
    π.smoothDual.IsSatakeBoundedAt v θ ↔ π.IsSatakeBoundedAt v θ := by
  have key (s : GL (Fin n) ℂ) (h : ∀ z ∈ spectrum ℂ s.val,
      |Real.logb (Ideal.absNorm v.asIdeal) ‖z‖| ≤ θ) :
      ∀ z ∈ spectrum ℂ (GeneralLinearGroup.inverseTranspose s).val,
        |Real.logb (Ideal.absNorm v.asIdeal) ‖z‖| ≤ θ := fun z hz ↦ by
    have hz0 : z ≠ 0 := spectrum.ne_zero_of_mem_of_unit hz
    rw [GeneralLinearGroup.coe_inverseTranspose, spectrum_transpose] at hz
    have hz' := h z⁻¹ (by simpa using (spectrum.inv_mem_iff (r := Units.mk0 z hz0)).1 hz)
    rwa [norm_inv, Real.logb_inv, abs_neg] at hz'
  simp only [isSatakeBoundedAt_iff_abs_logb_le, hasSatakeParameterAt_smoothDual_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa using key _ (h (GeneralLinearGroup.inverseTranspose t) (by simpa using ht))
  · simpa using key _ (h _ ht)

/-! ### Base change -/

section BaseChange

variable {O' F' : Type*} [CommRing O'] [IsDedekindDomain O'] [Ring.HasFiniteQuotients O']
  [Field F'] [Algebra O' F'] [IsFractionRing O' F'] [Algebra O O'] [Algebra.IsIntegral O O']
  {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O' F')) V'} {w : HeightOneSpectrum O'}

/-- **Bounds and powers of a Satake parameter.** Let `w` be a place above `v` with residue degree
`f`. The representation `π` with the Satake parameter `t` at `v` satisfies the bound `θ` exactly if
`t ^ f` satisfies it relative to the order of the residue field at `w`. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_under_iff
    (ht : π.HasSatakeParameterAt (w.under O) t) :
    π.IsSatakeBoundedAt (w.under O) θ ↔
      ∀ z ∈ spectrum ℂ (t ^ w.asIdeal.inertiaDeg O).val,
        |Real.logb (Ideal.absNorm w.asIdeal) ‖z‖| ≤ θ := by
  have hw : 1 < Ideal.absNorm w.asIdeal := Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have : Finite (O' ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hN := Ideal.absNorm_pow_inertiaDeg_of_finite _ _ (w.under O).ne_bot w.ne_bot
  rw [← hN] at hw
  have hf : w.asIdeal.inertiaDeg O ≠ 0 := fun h ↦ by simp [h] at hw
  rw [ht.isSatakeBoundedAt_iff_abs_logb_le, Units.val_pow_eq_pow_val,
    spectrum.map_pow_of_pos _ (Nat.pos_of_ne_zero hf), Set.forall_mem_image]
  refine forall₂_congr fun z _ ↦ ?_
  rw [← hN, norm_pow, Nat.cast_pow, Real.logb, Real.logb,
    Real.log_pow, Real.log_pow, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hf)]

/-- **Bounds do not change under base change, at one place.** If `π` has the Satake parameter `t` at
the place below `w`, and `π'` has the Satake parameter `t ^ f` at `w`, for the residue degree `f` of
`w`, then they satisfy the same bounds. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_iff_of_pow_inertiaDeg
    (ht : π.HasSatakeParameterAt (w.under O) t)
    (ht' : π'.HasSatakeParameterAt w (t ^ w.asIdeal.inertiaDeg O)) :
    π'.IsSatakeBoundedAt w θ ↔ π.IsSatakeBoundedAt (w.under O) θ := by
  rw [ht.isSatakeBoundedAt_under_iff, ht'.isSatakeBoundedAt_iff_abs_logb_le]

/-- **Bounds do not change under weak base change**: if `π'` is a weak base change of `π`, then at
almost all places `w` it satisfies the same bounds as `π` at the place below `w`. -/
theorem IsWeakBaseChange.eventually_forall_isSatakeBoundedAt_iff (h : π.IsWeakBaseChange π') :
    ∀ᶠ w : HeightOneSpectrum O' in cofinite, ∀ θ,
      π'.IsSatakeBoundedAt w θ ↔ π.IsSatakeBoundedAt (w.under O) θ :=
  (isWeakBaseChange_iff.1 h).mono fun _ ⟨_, ht, ht'⟩ _ ↦
    ht.isSatakeBoundedAt_iff_of_pow_inertiaDeg ht'

/-- If `O → O'` is injective, then a weak base change of `π` to `O'` satisfies the bound `θ` at
almost all places exactly if `π` does. -/
theorem IsWeakBaseChange.eventually_isSatakeBoundedAt_iff [FaithfulSMul O O']
    (h : π.IsWeakBaseChange π') :
    (∀ᶠ w in cofinite, π'.IsSatakeBoundedAt w θ) ↔ ∀ᶠ v in cofinite, π.IsSatakeBoundedAt v θ := by
  rw [eventually_congr (h.eventually_forall_isSatakeBoundedAt_iff.mono fun _ h ↦ h θ)]
  exact ⟨fun h ↦ (HeightOneSpectrum.under_surjective O O').le_map_cofinite h,
    (HeightOneSpectrum.tendsto_under_cofinite O O').eventually⟩

end BaseChange

end Representation
