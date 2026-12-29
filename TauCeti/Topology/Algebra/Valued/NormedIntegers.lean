/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuativeRel
public import TauCeti.Topology.Algebra.Valued.Integer
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The integers of a normed extension of a valued field

Let `K` be a normed field whose topology is that of a valuation with archimedean value group, for
instance a nonarchimedean local field with a norm inducing its topology, and let `L` be a
nonarchimedean normed field over `K`, for instance the completed algebraic closure of `K`. The
closed unit ball of `L` is an algebra over the valuation ring `𝒪[K]`. It is a linearly topologised
ring, complete when `L` is. This file records it as a subalgebra of `L`, with the instances needed
to evaluate power series over `𝒪[K]` on it, and restricts isometric automorphisms of `L` to it.

As a ring this is Mathlib's `Valued.integer L`. That ring depends on a `Valued` structure on `L`,
and a completion carries one from its norm and one from its construction as a completion; the
subalgebra here refers only to the norm.

## Main definitions

* `TauCeti.normedIntegers K L`: the closed unit ball of `L`, as an `𝒪[K]`-subalgebra.
* `TauCeti.normedIntegersCongr`: the restriction of an isometric automorphism.

## Main results

* `TauCeti.mem_integer_iff_norm_le_one`: `𝒪[K]` is the closed unit ball of `K`.
* `TauCeti.mem_normedIntegers_of_isIntegral`: elements integral over `𝒪[K]` have norm at most `1`.
-/

public section

noncomputable section

open ValuativeRel
open scoped NormedField

namespace TauCeti

variable {K : Type*} [NormedField K] [ValuativeRel K] [IsValuativeTopology K]
  [MulArchimedean (ValueGroupWithZero K)]

/-- If the topology of a normed field is that of a valuation with archimedean value group, then the
valuation ring is the closed unit ball. -/
theorem mem_integer_iff_norm_le_one {x : K} : x ∈ 𝒪[K] ↔ ‖x‖ ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  -- Both conditions fail exactly when `x⁻¹` is topologically nilpotent.
  have h₀ : 0 < valuation K x := pos_iff_ne_zero.2 ((valuation K).ne_zero_iff.2 hx)
  have h : valuation K x⁻¹ < 1 ↔ ‖x⁻¹‖ < 1 :=
    isTopologicallyNilpotent_iff_valuation_lt_one.symm.trans
      tendsto_pow_atTop_nhds_zero_iff_norm_lt_one
  rw [Valuation.mem_integer_iff, ← not_iff_not, not_le, not_le]
  rwa [map_inv₀, inv_lt_one₀ h₀, norm_inv, inv_lt_one₀ (norm_pos_iff.2 hx)] at h

variable {L : Type*} [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L]

variable (K L) in
/-- The ring of integers of a nonarchimedean normed field `L` over `K`, the closed
unit ball of `L`, as an algebra over the valuation ring of `K`. -/
def normedIntegers : Subalgebra 𝒪[K] L where
  toSubsemiring := (Valued.integer L).toSubsemiring
  algebraMap_mem' x := Subsemiring.mem_carrier.2 <| Subring.mem_toSubsemiring.2 <|
    Valued.integer.mem_iff_norm_le_one.2 <| by
      rw [IsScalarTower.algebraMap_apply 𝒪[K] K L, norm_algebraMap']
      exact mem_integer_iff_norm_le_one.1 x.property

/-- The ring of integers of `L` is the closed unit ball. -/
@[simp]
theorem mem_normedIntegers {x : L} : x ∈ normedIntegers K L ↔ ‖x‖ ≤ 1 :=
  Valued.integer.mem_iff_norm_le_one

instance : IsUniformAddGroup (normedIntegers K L) :=
  inferInstanceAs (IsUniformAddGroup (Valued.integer L))

instance [CompleteSpace L] : CompleteSpace (normedIntegers K L) :=
  inferInstanceAs (CompleteSpace (Valued.integer L))

instance : IsLinearTopology (normedIntegers K L) (normedIntegers K L) :=
  inferInstanceAs (IsLinearTopology (Valued.integer L) (Valued.integer L))

instance : FaithfulSMul 𝒪[K] (normedIntegers K L) :=
  have : FaithfulSMul 𝒪[K] L := .trans 𝒪[K] K L
  (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ h ↦
    FaithfulSMul.algebraMap_injective 𝒪[K] L (congrArg Subtype.val h)

/-- An element of `L` integral over the valuation ring of `K` lies in the ring of integers. -/
theorem mem_normedIntegers_of_isIntegral {x : L} (hx : IsIntegral 𝒪[K] x) :
    x ∈ normedIntegers K L := by
  have h : IsIntegral (normedIntegers K L) x := hx.tower_top
  exact (Valuation.integer.integers (Valued.v (R := L))).mem_of_integral h

/-- The nonunits of the valuation ring of `K` are topologically nilpotent in the integers of `L`. -/
theorem isTopologicallyNilpotent_algebraMap_normedIntegers {a : 𝒪[K]} (ha : ¬IsUnit a) :
    IsTopologicallyNilpotent (algebraMap 𝒪[K] (normedIntegers K L) a) := by
  have h : IsTopologicallyNilpotent (a : K) := isTopologicallyNilpotent_of_valuation_lt_one <|
    Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 ha
  have h' := h.map (continuous_algebraMap K L)
  refine tendsto_subtype_rng.2 (h'.congr fun n ↦ ?_)
  rw [SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply 𝒪[K] K L]
  rfl

/-- A norm-preserving continuous automorphism of `L` over `K` restricts to the ring of integers. -/
def normedIntegersCongr (σ : L ≃A[K] L) (hσ : ∀ x, ‖σ x‖ = ‖x‖) :
    normedIntegers K L ≃A[𝒪[K]] normedIntegers K L where
  toFun x := ⟨σ x, mem_normedIntegers.2 ((hσ x).trans_le (mem_normedIntegers.1 x.property))⟩
  invFun x := ⟨σ.symm x, mem_normedIntegers.2 <| (hσ (σ.symm x)).symm.trans_le <|
    (congrArg norm (σ.apply_symm_apply x)).trans_le (mem_normedIntegers.1 x.property)⟩
  left_inv _ := Subtype.ext <| σ.symm_apply_apply _
  right_inv _ := Subtype.ext <| σ.apply_symm_apply _
  map_add' _ _ := Subtype.ext <| map_add σ _ _
  map_mul' _ _ := Subtype.ext <| map_mul σ _ _
  map_smul' a x := Subtype.ext <| map_smul σ (a : K) (x : L)
  continuous_toFun := (σ.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (σ.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The restriction of `σ` to the ring of integers has the values of `σ`. -/
@[simp]
theorem coe_normedIntegersCongr (σ : L ≃A[K] L) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (x : normedIntegers K L) : (normedIntegersCongr σ hσ x : L) = σ x :=
  (rfl)

end TauCeti
