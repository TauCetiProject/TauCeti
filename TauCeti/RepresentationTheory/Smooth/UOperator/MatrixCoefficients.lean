/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import TauCeti.RepresentationTheory.Dual

/-!
# The operators `U_g` and matrix coefficients

Let `ρ` be a smooth representation of a group `G` on a module `V` over a commutative ring `A`, and
let `C` be a compact subgroup of `G` of pro-order invertible in `A`. The operator `U_g = e_C ∘ ρ(g)`
on the invariants `V^C` (`Representation.invariantsUOperator`) determines the matrix coefficients
`l (ρ(g) v)` of the `C`-invariant linear forms `l` and vectors `v`, since `l = l ∘ e_C`. If `V^C` is
projective, its linear forms separate its points, and they extend to `C`-invariant linear forms on
`V`. So `U_g` vanishes if and only if all these matrix coefficients vanish at `g`.

## Main results

* `Representation.invariantsUOperator_eq_zero_iff_forall_dual`: if `V^C` is projective, for instance
  over a field, then `U_g = 0` on `V^C` if and only if the matrix coefficients of all `C`-invariant
  linear forms and vectors vanish at `g`.
-/

public section

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

/-- If `V^C` is projective, for instance over a field, then the operator `U_g = e_C ∘ ρ(g)` vanishes
on `V^C` if and only if the matrix coefficients `l (ρ(g) v)` of all `C`-invariant linear forms `l`
and vectors `v` vanish at `g`. -/
theorem invariantsUOperator_eq_zero_iff_forall_dual
    [Module.Projective A (invariants (ρ.comp C.subtype))] {g : G} :
    ρ.invariantsUOperator C hC g = 0 ↔ ∀ l ∈ invariants (ρ.dual.comp C.subtype),
      ∀ v ∈ invariants (ρ.comp C.subtype), ρ.matrixCoefficient l v g = 0 := by
  -- The invariant linear forms are those that vanish on the kernel of the average `e_C`.
  simp only [← dual_comp, ← dualAnnihilator_coinvariantsKer, ← ker_smoothAverage _ hC,
    Submodule.mem_dualAnnihilator, LinearMap.mem_ker, matrixCoefficient_apply]
  refine ⟨fun h l hl v hv ↦ hl _ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · simpa [uOperator_apply] using congrArg Subtype.val (LinearMap.congr_fun h ⟨v, hv⟩)
  · -- A linear form `l` on `V^C` extends to the `C`-invariant form `l ∘ e_C` on `V`.
    let e := (isProj_smoothAverage (ρ.comp C.subtype) hC).codRestrict
    refine (Module.forall_dual_apply_eq_zero_iff A _).1 fun l ↦ ?_
    have he : e (ρ g v) = ρ.invariantsUOperator C hC g v :=
      Subtype.ext (by simp [e, uOperator_apply])
    have hker (w : V) (hw : smoothAverage (ρ.comp C.subtype) hC w = 0) : e w = 0 :=
      Subtype.ext (by simpa [e] using hw)
    rw [← he]
    exact h (l ∘ₗ e) (fun w hw ↦ by rw [LinearMap.comp_apply, hker w hw, map_zero]) v v.property

end Representation
