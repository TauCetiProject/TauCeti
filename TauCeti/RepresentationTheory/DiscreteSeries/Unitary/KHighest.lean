/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Representation
import TauCeti.RepresentationTheory.DiscreteSeries.CircleMean
import TauCeti.RepresentationTheory.DiscreteSeries.HighestVectorExtension

/-!
# `K`-highest vectors in unitary representations of `U(ε)`

Let `ε : n → ℤˣ` be a sign vector, `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group of
`diag ε` and `K_ε = TauCeti.Fock.maxCompact ε` its maximal compact subgroup. Let `π` be a unitary
representation of exponent `A` of `U(ε)` on a normed space `X`, with invariant form `B`
(`TauCeti.DiscreteSeries.IsUnitaryRep`), and let the `𝔤𝔩_n`-module `ρ` on `M` be its derivative
along `ι : M → X` (`TauCeti.DiscreteSeries.IsDerivedAction`). Write `E a b` for the matrix unit
`Matrix.single a b 1`.

For a vector `v` that is `K`-highest of weight `ν` for the order of `l`
(`TauCeti.IsKHighest`, for the sign blocks of `ε`), this file computes the length of
`ι (E b a v)` for a compact lowering operator, shows that the weight of `v` is dominant as soon as
`ι v ≠ 0`, and computes the projection of the coefficients of `v` onto the products of principal
minors `m_ν` on `K_ε`.

## Main results

* `TauCeti.DiscreteSeries.IsDerivedAction.form_map_single_eq_mul`: the adjoint of `ρ (E a b)` for
  `B` is `ε a ε b • ρ (E b a)`.
* `TauCeti.IsKHighest.form_map_single_eq_mul_form`: if `ε a = ε b` and `l b < l a`, then
  `B (ι (E b a v)) (ι (E b a v)) = (ν a - ν b) * B (ι v) (ι v)`.
* `TauCeti.IsKHighest.weight_le_of_isDerivedAction`: if `ι v ≠ 0`, then `ν b ≤ ν a` in the order
  of `ℂ` whenever `ε a = ε b` and `l b < l a`;
  `TauCeti.IsKHighest.isKDominant_neg_of_isDerivedAction` is the case of integer weights, where it
  says that `ν` is `K`-dominant for the order `-l`.
* `TauCeti.IsKHighest.integral_coeff_mul_conj_principalMinorProd`: for `l` injective and `ν`
  `K`-dominant for `-l`, every continuous linear form `φ` satisfies
  `∫_{K_ε} φ (π k (ι v)) * conj (m_ν k) dk = ‖m_ν‖² * φ (ι v)` for the Haar probability measure.
  Only the strong continuity of `π` is used.

## Provenance

Adapted from `New.IsDerivedAction.form_E_eq_sign_mul` in
`src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean`, and from
`New.HCParam.IsKHighest.isKDominant_of_isUnitaryRep` and
`New.HCParam.IsKHighest.integral_conj_weightMinors_mul` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean`, of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states the dominance only for integer weights and through an auxiliary inner product space; here it
is the inequality `ν b ≤ ν a` for complex weights, with the identity for the length of `ι (E b a v)`
stated separately. The source's `K`-projection takes the parameter of a gap and a unitary
representation; here `l` is any injective order and `π` any strongly continuous representation.
-/

public section

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
  {A : ℕ} {π : TauCeti.Fock.unitaryGroup ε →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}

namespace TauCeti.DiscreteSeries

/-- The adjoint of a matrix unit for the invariant form: if `ρ` is the derivative of `π` along `ι`,
then `B (ι (ρ (E a b) v)) (ι w) = ε a ε b * B (ι v) (ι (ρ (E b a) w))`. -/
theorem IsDerivedAction.form_map_single_eq_mul (hπ : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (a b : n) (v w : M) :
    B (ι (ρ (single a b 1) v)) (ι w) =
      (((ε a * ε b : ℤˣ) : ℤ) : ℂ) * B (ι v) (ι (ρ (single b a 1) w)) := by
  have h_adj : Fock.signMatrix ε * (single a b (1 : ℂ))ᴴ * Fock.signMatrix ε =
      (((ε a * ε b : ℤˣ) : ℤ) : ℂ) • single b a 1 := by
    ext i j
    simp only [Fock.signMatrix_eq_diagonal, conjTranspose_single, star_one, diagonal_mul,
      mul_diagonal, single_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      push_cast
      ring
    · simp
  rw [hd.form_apply_eq Fock.conjTranspose_signMatrix Fock.signMatrix_mul_signMatrix hπ, h_adj,
    map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul]

end TauCeti.DiscreteSeries

namespace TauCeti.IsKHighest

open DiscreteSeries

variable {α : Type*} [LT α] {l : n → α} {ν : n → ℂ} {v : M}

/-- The length of a compact lowering of a `K`-highest vector: if `v` is `K`-highest of weight `ν`
for the order of `l`, `ε a = ε b` and `l b < l a`, then
`B (ι (E b a v)) (ι (E b a v)) = (ν a - ν b) * B (ι v) (ι v)`. -/
theorem form_map_single_eq_mul_form (hπ : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ)
    (hv : IsKHighest ρ (fun i ↦ decide (ε i = 1)) l ν v) {a b : n} (hab : ε a = ε b)
    (hl : l b < l a) :
    B (ι (ρ (single b a 1) v)) (ι (ρ (single b a 1) v)) = (ν a - ν b) * B (ι v) (ι v) := by
  -- `E a b E b a v = E b a E a b v + (E a a - E b b) v = (ν a - ν b) • v`
  have h_comm : ρ (single a b 1) (ρ (single b a 1) v) = (ν a - ν b) • v := by
    have h := congrArg (fun T : Module.End ℂ M ↦ T v)
      (LieHom.map_lie ρ (single a b (1 : ℂ)) (single b a 1))
    simp only [Ring.lie_def, single_mul_single_same, mul_one, map_sub, LinearMap.sub_apply,
      mul_apply_eq_comp, hv.map_single_self_apply,
      hv.map_single_apply_eq_zero (congrArg (fun s ↦ decide (s = 1)) hab) hl, map_zero,
      sub_zero] at h
    rw [sub_smul]
    exact h.symm
  rw [hd.form_map_single_eq_mul hπ, hab, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul,
    h_comm, map_smul, map_smul, smul_eq_mul]

/-- The weight of a `K`-highest vector with nonzero image is dominant: if `v` is `K`-highest of
weight `ν` for the order of `l` and `ι v ≠ 0`, then `ν b ≤ ν a` in the order of `ℂ` whenever
`ε a = ε b` and `l b < l a`. -/
theorem weight_le_of_isDerivedAction (hπ : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ)
    (hv : IsKHighest ρ (fun i ↦ decide (ε i = 1)) l ν v) (hv0 : ι v ≠ 0) {a b : n}
    (hab : ε a = ε b) (hl : l b < l a) :
    ν b ≤ ν a := by
  have hpos := hπ.form_self_pos hv0
  have h_eq : ν a - ν b =
      B (ι (ρ (single b a 1) v)) (ι (ρ (single b a 1) v)) / B (ι v) (ι v) := by
    rw [hv.form_map_single_eq_mul_form hπ hd hab hl, mul_div_cancel_right₀ _ hpos.ne']
  rw [← sub_nonneg, h_eq]
  exact div_nonneg (hπ.form_self_nonneg _) hpos.le

/-- For integer weights, a `K`-highest vector with nonzero image has a weight `ν` that is
`K`-dominant for the order `-l`: `ν b ≤ ν a` whenever `ε a = ε b` and `l b < l a`. -/
theorem isKDominant_neg_of_isDerivedAction {l ν : n → ℤ} (hπ : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ)
    (hv : IsKHighest ρ (fun i ↦ decide (ε i = 1)) l (fun a ↦ (ν a : ℂ)) v) (hv0 : ι v ≠ 0) :
    IsKDominant ε (-l) ν :=
  isKDominant_iff.2 fun _ _ hab hlt ↦ by
    exact_mod_cast hv.weight_le_of_isDerivedAction hπ hd hv0 hab (by simpa using hlt)

/-- The projection of the coefficients of a `K`-highest vector onto the products of principal
minors on `K_ε`: if `l` is injective, `v` is `K`-highest of weight `ν` for the order of `l` and `ν`
is `K`-dominant for `-l`, then for every continuous linear form `φ` the integral of
`φ (π k (ι v)) * conj (m_ν k)` over `K_ε`, for its Haar probability measure, is
`TauCeti.Fock.kTypeNormSq ε ν * φ (ι v)`. -/
theorem integral_coeff_mul_conj_principalMinorProd {l ν : n → ℤ} (hl : Function.Injective l)
    (hcont : ∀ x, Continuous fun g ↦ π g x) (hd : IsDerivedAction π ι ρ)
    (hv : IsKHighest ρ (fun i ↦ decide (ε i = 1)) l (fun a ↦ (ν a : ℂ)) v)
    (hν : IsKDominant ε (-l) ν) (φ : X →L[ℂ] ℂ) :
    ∫ k : Fock.maxCompact ε,
        φ (π ⟨k.val, Fock.maxCompact_le_unitaryGroup ε k.property⟩ (ι v)) *
          conj (((k : GL n ℂ) : Matrix n n ℂ).principalMinorProd ν)
        ∂haarProb (Fock.maxCompact ε) =
      (Fock.kTypeNormSq ε ν : ℂ) * φ (ι v) := by
  -- The coefficient `g ↦ φ (π g (ι v))` is holomorphic of weight `ν` for the order `-l`.
  have hF := isHolOfWeight_coeffMap (Φ := Unit) (ε' := ε) (o := -l) (u := fun _ ↦ ν)
    (ρ := fun _ ↦ ρ) (x := fun _ ↦ v) (c := fun _ g ↦ (φ ∘L π g).toLinearMap ∘ₗ ι)
    (neg_injective.comp hl) (fun _ ↦ by simpa using hv) (fun _ ↦ hd.isCoeffMap φ)
    (fun _ y ↦ φ.continuous.comp (hcont (ι y))) (ContinuousMultilinearMap.mkPiAlgebra ℂ Unit ℂ)
  simpa using hF.integral_mul_conj_principalMinorProd (neg_injective.comp hl) hν

end TauCeti.IsKHighest
