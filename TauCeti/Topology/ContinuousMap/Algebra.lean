/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sets.Opens
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Algebraic operations on continuous maps

`ContinuousLinearMap.compLeftContinuous_apply_apply` evaluates continuous linear postcomposition
at a point using Mathlib's `ContinuousLinearMap.compLeftContinuous_apply` and
`AddMonoidHom.compLeftContinuous_apply`.

When a bundled continuous map `f : C(X, M₀)` into a topological monoid with zero is a unit,
evaluating `f⁻¹ʳ` at `x : X` agrees with `(f x)⁻¹ʳ` (`ContinuousMap.ringInverse_apply`). Without
`IsUnit f`, `f⁻¹ʳ` vanishes globally even at points where `f x` is individually invertible.

For a continuous map `f : s → X` on a subset `s` of a topological additive group, the
*displacement* `ContinuousMap.displacement f` is the continuous map `z ↦ z - f z`, whose zeros are
the fixed points of `f` (`ContinuousMap.preimage_displacement_zero`).

For continuous maps `i : C(S, X)` and `j : C(S, Y)`, a pair `(f, g)` of functions with values in a
topological algebra lies in the fibre product `AlgHom.pullback` of the restrictions
`ContinuousMap.compRightAlgHom R A i` and `ContinuousMap.compRightAlgHom R A j` exactly when
`f ∘ i = g ∘ j` (`ContinuousMap.mem_pullback_compRightAlgHom_iff`).
-/

public section

open Set TopologicalSpace
open scoped Ring

namespace ContinuousLinearMap

/-- Postcomposing a continuous map with a continuous linear map applies the linear map to
the value at each point. -/
theorem compLeftContinuous_apply_apply {R X V W : Type*} [Semiring R] [TopologicalSpace X]
    [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V] [Module R V] [ContinuousConstSMul R V]
    [AddCommMonoid W] [TopologicalSpace W] [ContinuousAdd W] [Module R W] [ContinuousConstSMul R W]
    (g : V →L[R] W) (f : C(X, V)) (x : X) :
    g.compLeftContinuous R X f x = g (f x) := by
  have hcomp : g.compLeftContinuous R X f =
      (⟨g.toLinearMap.toAddMonoidHom, g.continuous⟩ : C(V, W)).comp f :=
    (compLeftContinuous_apply R X g f).trans
      (AddMonoidHom.compLeftContinuous_apply X g.toLinearMap.toAddMonoidHom g.continuous f)
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, LinearMap.toAddMonoidHom_coe,
    coe_coe] using congrArg (fun c : C(X, W) ↦ c x) hcomp

end ContinuousLinearMap

namespace ContinuousMap

/-- Evaluating `f⁻¹ʳ` at a point `x` gives `(f x)⁻¹ʳ` whenever `f : C(X, M₀)` is a unit. -/
theorem ringInverse_apply {X M₀ : Type*} [TopologicalSpace X] [MonoidWithZero M₀]
    [TopologicalSpace M₀] [ContinuousMul M₀] {f : C(X, M₀)} (hf : IsUnit f) (x : X) :
    f⁻¹ʳ x = (f x)⁻¹ʳ :=
  hf.map_ringInverse ((Pi.evalMonoidHom (fun _ ↦ M₀) x).comp coeFnMonoidHom)

section Displacement

variable {X S : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X] [SetLike S X]
  {s : S}

/-- The **displacement** of a continuous map `f : s → X` on a subset `s` of a topological additive
group: the map `z ↦ z - f z`, whose zeros are the fixed points of `f`
(`ContinuousMap.preimage_displacement_zero`). -/
def displacement (f : C(s, X)) : C(s, X) :=
  subtypeVal (s : Set X) - f

/-- The displacement of `f` sends `z` to `z - f z`. -/
@[simp]
theorem displacement_apply (f : C(s, X)) (z : s) : f.displacement z = z - f z :=
  (rfl)

/-- The zeros of the displacement `z ↦ z - f z` are the fixed points of `f`. -/
theorem preimage_displacement_zero (f : C(s, X)) : f.displacement ⁻¹' {0} = {z | f z = z} := by
  ext z
  rw [mem_preimage, mem_singleton_iff, displacement_apply, sub_eq_zero, mem_ofPred_eq]
  exact eq_comm

/-- The displacement of the restriction of `f : U → X` to an open subset `V ⊆ U` is the
restriction of the displacement of `f`. -/
@[simp]
theorem displacement_comp_inclusion {U V : Opens X} (hVU : V ≤ U) (f : C(U, X)) :
    (f.comp (inclusion hVU)).displacement = f.displacement.comp (inclusion hVU) := by
  ext z
  simp [inclusion]

end Displacement

/-- A pair of functions lies in the fibre product of the restrictions along `i : C(S, X)` and
`j : C(S, Y)` exactly when the two functions agree on `S`. -/
theorem mem_pullback_compRightAlgHom_iff {R A X Y S : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace S] {i : C(S, X)} {j : C(S, Y)} {p : C(X, A) × C(Y, A)} :
    p ∈ AlgHom.pullback (compRightAlgHom R A i) (compRightAlgHom R A j) ↔
      ∀ s, p.1 (i s) = p.2 (j s) := by
  simp [ContinuousMap.ext_iff]

end ContinuousMap
