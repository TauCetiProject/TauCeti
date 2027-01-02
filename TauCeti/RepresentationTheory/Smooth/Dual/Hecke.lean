/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Unimodular

/-!
# The integrated action on the smooth dual

Let `ρ` be a smooth representation of a topological group `G`, and let `μ` be a right invariant Haar
measure on `G`. A test function `f` acts on the smooth dual of `ρ` by the transpose of the operator
by which `f^∨(x) = f(x⁻¹)` acts on `ρ`.

## Main results

* `Representation.integratedAction_smoothDual_apply`: the integrated action on the smooth dual.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §2.
-/

public section

open LocallyConstant TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]

/-- For a right invariant Haar measure, the integrated action of `f` on the smooth dual is the
transpose of the integrated action of `f^∨(x) = f(x⁻¹)`. -/
theorem integratedAction_smoothDual_apply {μ : HaarMeasureWithValues A G}
    (hμ : ∀ g, rightTranslation A A G g μ = μ) (f : compactlySupported A G A)
    (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    (integratedAction (V := ρ.dual.smoothVectors.toSubmodule) μ ρ.smoothDual f l).val v =
      l.val (integratedAction μ ρ (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f) v) := by
  let ev : ρ.dual.smoothVectors.toSubmodule →ₗ[A] A :=
    LinearMap.applyₗ v ∘ₗ ρ.dual.smoothVectors.toSubmodule.subtype
  have hev (m : ρ.dual.smoothVectors.toSubmodule) : ev m = m.val v := by simp [ev]
  rw [← hev, integratedAction_apply, integratedAction_apply,
    ← CompactOpensAddContent.integral_comp_comm, ← CompactOpensAddContent.integral_comp_comm,
    ← integral_congrLeftₗ_inv hμ]
  congr 1
  ext x
  simp [hev, Module.Dual.transpose_apply]

end Representation
