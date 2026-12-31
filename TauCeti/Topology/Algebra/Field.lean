/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FieldSimp

/-!
# Topological division rings and fields

This file records basic facts about topological division rings and fields.

## Main results

* `DivisionRing.indiscreteTopology_of_not_t1Space`: a non-`T₁` topology on a division ring with
  continuous translations and left multiplications is indiscrete.
* `DivisionRing.charZero_of_continuousSMul_rat`: a `T₁` topological division ring with
  continuous rational scalar multiplication has characteristic zero.
* `RingHom.ext_of_denseRange_div`: continuous ring homomorphisms out of a topological division
  ring `L` into a Hausdorff space agree once they agree on the image of `φ : R →+* L`, provided
  the quotients `φ a / φ b` are dense in `L`.
* `TauCeti.eventually_ne_zero_and_tendsto_div_of_tendsto_sub_mul_div_sub_mul_zero`: in a `T₁`
  topological field, if `x' - σ x` is negligible relative to `x' - ρ x`, then `x' / x → σ`.
-/

public section

universe u v

/-- Inversion away from zero is continuous on a lift when it is continuous downstairs. -/
instance {K : Type u} [Zero K] [Inv K] [TopologicalSpace K] [ContinuousInv₀ K] :
    ContinuousInv₀ (ULift.{v} K) where
  continuousAt_inv₀ := by
    intro x hx
    apply (Topology.IsEmbedding.uliftDown.isInducing.continuousAt_iff).2
    have hx' : x.down ≠ 0 := fun h ↦ hx (ULift.ext (by simpa only [ULift.zero_down] using h))
    simpa only [Function.comp_def, ULift.inv_down] using
      (continuousAt_inv₀ hx').comp continuous_uliftDown.continuousAt

/-- The lifted division ring inherits the topological division ring structure. -/
instance {K : Type u} [DivisionRing K] [TopologicalSpace K] [IsTopologicalDivisionRing K] :
    IsTopologicalDivisionRing (ULift.{v} K) where
  toContinuousInv₀ := inferInstance


namespace DivisionRing

/-- In a division ring with continuous translations and left multiplications, if the topology
is not `T₁`, then it is indiscrete. -/
theorem indiscreteTopology_of_not_t1Space {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [ContinuousConstVAdd K K] [ContinuousConstSMul K K] (h : ¬ T1Space K) :
    IndiscreteTopology K := by
  rw [t1Space_iff_specializes_imp_eq] at h
  push Not at h
  obtain ⟨a, b, hab, hne⟩ := h
  -- Translate the first endpoint to zero, then scale the second to any prescribed value.
  have h₀ : (0 : K) ⤳ (b - a) := by
    simpa only [vadd_eq_add, neg_add_cancel, sub_eq_neg_add] using hab.const_vadd (-a)
  have h₁ (x : K) : (0 : K) ⤳ x := by
    simpa only [smul_eq_mul, mul_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
      using h₀.const_smul (x / (b - a))
  have hz (x : K) : Inseparable 0 x := by
    refine (h₁ x).antisymm ?_
    simpa only [vadd_eq_add, add_zero, add_neg_cancel] using (h₁ (-x)).const_vadd x
  exact .of_forall_inseparable fun x y ↦ (hz x).symm.trans (hz y)

/-- A `T₁` topological division ring with continuous rational scalar multiplication has
characteristic zero. -/
theorem charZero_of_continuousSMul_rat {𝕜 : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] [ContinuousSMul ℚ 𝕜] : CharZero 𝕜 :=
  charZero_of_inj_zero fun m hm ↦ by
    by_contra hm0
    have hidx : Filter.Tendsto (fun n : ℕ ↦ ((m * n + 1 : ℕ) : ℚ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.2 fun q ↦
        let ⟨N, hN⟩ := exists_nat_ge q
        Filter.eventually_atTop.2 ⟨N, fun n hn ↦ hN.trans <| Nat.cast_le.mpr <|
          hn.trans <| Nat.le_succ_of_le <| Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm0)⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ (((m * n + 1 : ℕ) : ℚ)⁻¹) • (1 : 𝕜))
        Filter.atTop (nhds ((0 : ℚ) • (1 : 𝕜))) :=
      (tendsto_inv_atTop_zero.comp hidx).smul tendsto_const_nhds
    have hconst : ∀ n : ℕ, (((m * n + 1 : ℕ) : ℚ)⁻¹) • (1 : 𝕜) = 1 := fun n ↦ by
      rw [Rat.smul_def, Rat.cast_inv_nat]
      simp [hm]
    have hzero : (0 : ℚ) • (1 : 𝕜) = 0 := by simp [Rat.smul_def]
    simp only [hconst, hzero, tendsto_const_nhds_iff] at htend
    exact one_ne_zero htend

end DivisionRing

namespace RingHom

/-- Two continuous ring homomorphisms out of a topological division ring `L` into a Hausdorff
topological semiring agree as soon as they agree on the image of a ring homomorphism
`φ : R →+* L` whose quotients `φ a / φ b` are dense in `L`. -/
theorem ext_of_denseRange_div {R L S : Type*} [Semiring R] [DivisionRing L] [TopologicalSpace L]
    [Semiring S] [TopologicalSpace S] [T2Space S] {φ : R →+* L}
    (hφ : DenseRange fun c : R × R ↦ φ c.1 / φ c.2) {f g : L →+* S} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, f (φ a) = g (φ a)) : f = g := by
  refine RingHom.ext (congrFun (hφ.equalizer hf hg (funext ?_)))
  rintro ⟨a, b⟩
  simp [div_eq_mul_inv, h, eq_on_inv₀ f g (h b)]

end RingHom

namespace TauCeti

open Filter Topology in
/-- In a `T₁` topological field, if `x' - ρ x` is eventually nonzero and
`(x' - σ x) / (x' - ρ x) → 0` along `l`, then `x` is eventually nonzero and `x' / x → σ`. -/
theorem eventually_ne_zero_and_tendsto_div_of_tendsto_sub_mul_div_sub_mul_zero
    {ι 𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalDivisionRing 𝕜] [T1Space 𝕜]
    {l : Filter ι} {x x' : ι → 𝕜} {ρ σ : 𝕜}
    (hz : ∀ᶠ n in l, x' n - ρ * x n ≠ 0)
    (h : Tendsto (fun n => (x' n - σ * x n) / (x' n - ρ * x n)) l (𝓝 0)) :
    (∀ᶠ n in l, x n ≠ 0) ∧ Tendsto (fun n => x' n / x n) l (𝓝 σ) := by
  have hx : ∀ᶠ n in l, x n ≠ 0 := by
    filter_upwards [hz, h.eventually_ne zero_ne_one] with n hzn hn h0
    rw [h0, mul_zero, mul_zero, sub_zero] at hn
    rw [h0, mul_zero, sub_zero] at hzn
    exact hn (div_self hzn)
  refine ⟨hx, ?_⟩
  have hlim := ((h.const_mul (σ - ρ)).div (tendsto_const_nhds.sub h)
    (by simp : (1 : 𝕜) - 0 ≠ 0)).const_add σ
  simp only [mul_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hx, hz, h.eventually_ne zero_ne_one] with n hn hzn hne
  have hρσ : ρ ≠ σ := by
    rintro rfl
    exact hne (div_self hzn)
  have hd : x' n - ρ * x n - (x' n - σ * x n) = (σ - ρ) * x n := by ring
  have hσ : σ - ρ ≠ 0 := sub_ne_zero.2 hρσ.symm
  simp only [Pi.div_apply]
  rw [one_sub_div hzn, hd]
  field_simp
  ring

end TauCeti
