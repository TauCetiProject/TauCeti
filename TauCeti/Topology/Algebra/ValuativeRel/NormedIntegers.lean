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
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.Huber.Normed
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Algebra.ValuativeRel.Norm

/-!
# The integers of a normed extension of a valued field

Let `K` be a normed field whose topology is that of a valuation, for instance a nonarchimedean local
field with a norm inducing its topology, and let `L` be a nonarchimedean normed field over `K`, for
instance the completed algebraic closure of `K`. The closed unit ball of `L` is an algebra over the
valuation ring `𝒪[K]`. It is a linearly topologised ring, complete when `L` is. This file records it
as a subalgebra of `L`, with the instances needed to evaluate power series over `𝒪[K]` on it, and
restricts isomorphisms of topological `K`-algebras to it.

As a ring this is Mathlib's `Valued.integer L`. That ring depends on a `Valued` structure on `L`,
and a completion carries one from its norm and one from its construction as a completion; the
subalgebra here refers only to the norm.

## Main definitions

* `TauCeti.normedIntegers K L`: the closed unit ball of `L`, as an `𝒪[K]`-subalgebra.
* `ContinuousAlgEquiv.normedIntegersCongr`: the restriction of a continuous isomorphism of normed
  extensions to the rings of integers.

## Main results

* `TauCeti.normedIntegers_toSubring`, `TauCeti.normedIntegers_toSubring_eq_powerBoundedSubring`: as
  a subring of `L`, the ring of integers is `Valued.integer L` and the ring of power-bounded
  elements.
* `IsIntegral.mem_normedIntegers`: elements integral over `𝒪[K]` have norm at most `1`.
* `TauCeti.isTopologicallyNilpotent_algebraMap_normedIntegers`: if the value group of `K` is
  archimedean, nonunits of `𝒪[K]` are topologically nilpotent in the ring of integers.

The ring of integers of an algebraically closed `L` is absolutely integrally closed, as an instance.
-/

public section

noncomputable section

open ValuativeRel
open scoped NormedField

namespace TauCeti

variable {K : Type*} [NormedField K] [ValuativeRel K] [IsValuativeTopology K]

variable {L : Type*} [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L]

variable (K L) in
/-- The ring of integers of a nonarchimedean normed field `L` over `K`, the closed
unit ball of `L`, as an algebra over the valuation ring of `K`. -/
def normedIntegers : Subalgebra 𝒪[K] L where
  toSubsemiring := (Valued.integer L).toSubsemiring
  algebraMap_mem' x := Subsemiring.mem_carrier.2 <| Subring.mem_toSubsemiring.2 <|
    Valued.integer.mem_iff_norm_le_one.2 <| by
      rw [IsScalarTower.algebraMap_apply 𝒪[K] K L, Algebra.algebraMap_ofSubsemiring_apply,
        norm_algebraMap']
      exact norm_le_one_of_valuation_le_one x.property

/-- The ring of integers of `L` is the closed unit ball. -/
@[simp]
theorem mem_normedIntegers {x : L} : x ∈ normedIntegers K L ↔ ‖x‖ ≤ 1 :=
  -- The elements of `normedIntegers K L` are by definition those of `Valued.integer L`.
  Valued.integer.mem_iff_norm_le_one

/-- As a subring of `L`, the ring of integers is Mathlib's `Valued.integer L`. -/
theorem normedIntegers_toSubring : (normedIntegers K L).toSubring = Valued.integer L :=
  (rfl)

/-- As a subring of `L`, the ring of integers consists of the power-bounded elements. -/
theorem normedIntegers_toSubring_eq_powerBoundedSubring :
    (normedIntegers K L).toSubring = Huber.powerBoundedSubring L :=
  Subring.ext fun x ↦ by
    rw [Subalgebra.mem_toSubring, mem_normedIntegers, Huber.mem_powerBoundedSubring,
      Huber.isPowerBounded_iff_norm_le_one]

instance : IsUniformAddGroup (normedIntegers K L) :=
  inferInstanceAs (IsUniformAddGroup (Valued.integer L))

instance [CompleteSpace L] : CompleteSpace (normedIntegers K L) :=
  inferInstanceAs (CompleteSpace (Valued.integer L))

instance : IsLinearTopology (normedIntegers K L) (normedIntegers K L) :=
  inferInstanceAs (IsLinearTopology (Valued.integer L) (Valued.integer L))

instance : FaithfulSMul 𝒪[K] (normedIntegers K L) :=
  have : FaithfulSMul 𝒪[K] L := .trans 𝒪[K] K L
  .tower_bot 𝒪[K] (normedIntegers K L) L

/-- Over an algebraically closed field `L` the ring of integers is absolutely integrally closed. -/
instance [IsAlgClosed L] : IsAbsolutelyIntegrallyClosed (normedIntegers K L) :=
  have : IsAbsolutelyIntegrallyClosed (Valued.integer L) := .of_isIntegrallyClosed_of_isAlgClosed L
  inferInstanceAs (IsAbsolutelyIntegrallyClosed (Valued.integer L))

/-- An element of `L` integral over the valuation ring of `K` lies in the ring of integers. -/
theorem _root_.IsIntegral.mem_normedIntegers {x : L} (hx : IsIntegral 𝒪[K] x) :
    x ∈ normedIntegers K L := by
  -- As a ring, `normedIntegers K L` is by definition `Valued.integer L`.
  have h : IsIntegral (normedIntegers K L) x := hx.tower_top
  exact (Valuation.integer.integers (Valued.v (R := L))).mem_of_integral h

/-- If the value group of `K` is archimedean, the nonunits of the valuation ring of `K` are
topologically nilpotent in the integers of `L`. -/
theorem isTopologicallyNilpotent_algebraMap_normedIntegers
    [MulArchimedean (ValueGroupWithZero K)] {a : 𝒪[K]} (ha : ¬IsUnit a) :
    IsTopologicallyNilpotent (algebraMap 𝒪[K] (normedIntegers K L) a) := by
  have h : IsTopologicallyNilpotent (a : K) := isTopologicallyNilpotent_of_valuation_lt_one <|
    Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 ha
  rw [← Topology.IsInducing.subtypeVal.isTopologicallyNilpotent_map_iff
    (φ := (normedIntegers K L).val), Subalgebra.coe_val, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply 𝒪[K] K L, Algebra.algebraMap_ofSubsemiring_apply]
  exact h.map (continuous_algebraMap K L)

end TauCeti

namespace ContinuousAlgEquiv

open TauCeti

variable {K : Type*} [NormedField K] [ValuativeRel K] [IsValuativeTopology K]
  {L L' : Type*} [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L]
  [NormedField L'] [NormedAlgebra K L'] [IsUltrametricDist L']

/-- A continuous isomorphism of normed extensions of `K` restricts to the rings of integers. -/
def normedIntegersCongr (σ : L ≃A[K] L') : normedIntegers K L ≃A[𝒪[K]] normedIntegers K L' where
  toHomeomorph := σ.toHomeomorph.subtype fun x ↦ by
    -- The closed unit balls are the sets of power-bounded elements, which `σ` preserves.
    rw [mem_normedIntegers, mem_normedIntegers, ← Huber.isPowerBounded_iff_norm_le_one,
      ← Huber.isPowerBounded_iff_norm_le_one]
    -- The homeomorphism underlying `σ` has by definition the values of `σ`.
    exact σ.isPowerBounded_apply_iff.symm
  map_add' _ _ := Subtype.ext <| map_add σ _ _
  map_mul' _ _ := Subtype.ext <| map_mul σ _ _
  map_smul' a x := Subtype.ext <| by simp [Subring.smul_def]

/-- The restriction of `σ` to the rings of integers has the values of `σ`. -/
@[simp]
theorem coe_normedIntegersCongr (σ : L ≃A[K] L') (x : normedIntegers K L) :
    (σ.normedIntegersCongr x : L') = σ x :=
  (rfl)

/-- The identity restricts to the identity. -/
@[simp]
theorem normedIntegersCongr_refl :
    (ContinuousAlgEquiv.refl K L).normedIntegersCongr = .refl 𝒪[K] (normedIntegers K L) :=
  ContinuousAlgEquiv.ext <| funext fun x ↦ Subtype.ext <| by simp

/-- Restriction to the rings of integers is compatible with composition. -/
@[simp]
theorem normedIntegersCongr_trans {L'' : Type*} [NormedField L''] [NormedAlgebra K L'']
    [IsUltrametricDist L''] (σ : L ≃A[K] L') (τ : L' ≃A[K] L'') :
    (σ.trans τ).normedIntegersCongr = σ.normedIntegersCongr.trans τ.normedIntegersCongr :=
  ContinuousAlgEquiv.ext <| funext fun x ↦ Subtype.ext <| by simp

/-- The inverse of the restriction of `σ` is the restriction of the inverse. -/
@[simp]
theorem normedIntegersCongr_symm (σ : L ≃A[K] L') :
    σ.normedIntegersCongr.symm = σ.symm.normedIntegersCongr :=
  (rfl)

end ContinuousAlgEquiv
