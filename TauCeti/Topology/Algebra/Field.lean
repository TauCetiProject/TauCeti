/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Rat

/-!
# Topological division rings and fields

This file records basic facts about topological division rings and fields.

## Main results

* `DivisionRing.indiscreteTopology_of_not_t1Space`: a non-`T₁` topology on a division ring with
  continuous translations and left multiplications is indiscrete.
* `DivisionRing.charZero_of_continuousSMul_rat`: a `T₁` topological division ring with
  continuous rational scalar multiplication has characteristic zero.
* `Subfield.topologicalClosure_coe`: the topological closure of a subfield has the closure of the
  subfield as its underlying set.
* `RingHom.ext_of_denseRange_div`: continuous ring homomorphisms out of a topological division
  ring `L` into a Hausdorff space agree once they agree on the image of `φ : R →+* L`, provided
  the quotients `φ a / φ b` are dense in `L`.
-/

public section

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

namespace Subfield

/-- The topological closure of a subfield has the closure of the subfield as its underlying set. -/
@[simp]
theorem topologicalClosure_coe {α : Type*} [Field α] [TopologicalSpace α]
    [IsTopologicalDivisionRing α] (s : Subfield α) :
    (s.topologicalClosure : Set α) = _root_.closure (s : Set α) :=
  rfl

end Subfield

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
