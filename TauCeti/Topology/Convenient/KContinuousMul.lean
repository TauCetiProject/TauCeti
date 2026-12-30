/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.Topology.Convenient.CompactlyGenerated

/-!
# Multiplications that are continuous on compactly generated spaces

The multiplication of a monoid object in compactly generated spaces is continuous on the compactly
generated product `k(M × M)`, but not always on `M × M` with the product topology. The class
`KContinuousMul M` records the weaker condition for a multiplication on a space `M`. It is what one
needs to multiply continuous families over compactly generated spaces, for instance singular
simplices (`Continuous.mul_of_kContinuousMul`). Every multiplication that is continuous for the
product topology satisfies it, and the two conditions agree when `M × M` is compactly generated
(`TauCeti.KContinuousMul.continuousMul`). The James reduced product of a space is an example whose
multiplication is not known to be continuous for the product topology in general.

The prefix `k` is that of the usual notation `k(X)` for the compactly generated refinement of a
space `X`, and a map that is continuous on `k(X)` is called `k`-continuous.

## Main definitions

* `TauCeti.KContinuousMul`: the multiplication of `M` is continuous on `k(M × M)`.
* `TauCeti.KContinuousMul.mulMap`: the multiplication as a continuous map `k(M × M) → M`.

## References

* N. E. Steenrod, *A convenient category of topological spaces*, Michigan Math. J. 14 (1967),
  133–152.
-/

public section

open Topology

universe u v

namespace TauCeti

/-- The multiplication of `M` is continuous on the compactly generated product `k(M × M)`. This is
weaker than `ContinuousMul M`, which asks for continuity in the product topology. -/
class KContinuousMul (M : Type u) [TopologicalSpace M] [Mul M] : Prop where
  /-- Multiplication is continuous on the compactly generated refinement of `M × M`. -/
  continuous_mul_compactlyGenerated :
    Continuous[TopologicalSpace.compactlyGenerated.{u} (M × M), _] fun p : M × M ↦ p.1 * p.2

variable {M : Type u} [TopologicalSpace M] [Mul M]

/-- A multiplication that is continuous for the product topology is continuous on compactly
generated spaces. -/
instance (priority := 100) [ContinuousMul M] : KContinuousMul M :=
  ⟨continuous_le_dom (TopologicalSpace.compactlyGenerated_le (M × M)) continuous_mul⟩

/-- **Products of continuous families over compactly generated spaces are continuous** when the
multiplication is continuous on `k(M × M)`. -/
@[fun_prop]
theorem _root_.Continuous.mul_of_kContinuousMul [KContinuousMul M] {Z : Type v}
    [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z] {f g : Z → M} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z ↦ f z * g z :=
  @Continuous.comp _ _ _ _ (TopologicalSpace.compactlyGenerated.{u} (M × M)) _ _ _
    KContinuousMul.continuous_mul_compactlyGenerated
    (TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace
      (hf.prodMk hg))

namespace KContinuousMul

/-- If `M × M` is compactly generated, then a multiplication that is continuous on compactly
generated spaces is continuous. -/
theorem continuousMul [KContinuousMul M] [UCompactlyGeneratedSpace.{u} (M × M)] :
    ContinuousMul M :=
  ⟨continuous_fst.mul_of_kContinuousMul continuous_snd⟩

variable (M) in
/-- The multiplication of `M` as a continuous map `k(M × M) → M` on the compactly generated
product. -/
def mulMap [KContinuousMul M] :
    C(WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (M × M), M) where
  toFun z := (WithGeneratedByTopology.equiv z).1 * (WithGeneratedByTopology.equiv z).2
  continuous_toFun :=
    (continuous_fst.comp WithGeneratedByTopology.continuous_equiv).mul_of_kContinuousMul
      (continuous_snd.comp WithGeneratedByTopology.continuous_equiv)

@[simp]
theorem mulMap_apply [KContinuousMul M]
    (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (M × M)) :
    mulMap M z = (WithGeneratedByTopology.equiv z).1 * (WithGeneratedByTopology.equiv z).2 :=
  (rfl)

end KContinuousMul

end TauCeti
