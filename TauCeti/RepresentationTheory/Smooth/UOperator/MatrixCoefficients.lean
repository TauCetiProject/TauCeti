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
  let σ : Representation A C V := ρ.comp C.subtype
  have hinv {l : Module.Dual A V} (hl : l ∈ invariants σ.dual) (v : V) :
      l (smoothAverage σ hC v) = l v :=
    map_smoothAverage_of_forall_apply_eq σ hC l fun c ↦
      TauCeti.Representation.apply_of_mem_invariants_dual hl c v
  -- The `C`-invariant linear forms on `V` are the linear forms on `V^C`, composed with `e_C`.
  let E := σ.dualInvariantsEquivOfProjection (isProj_smoothAverage σ hC)
    (smoothAverage_apply_apply σ hC) fun _ ↦ hinv
  have hE (l : invariants σ.dual) (v : invariants σ) :
      ρ.matrixCoefficient l v g = E l (ρ.invariantsUOperator C hC g v) := by
    rw [Representation.dualInvariantsEquivOfProjection_apply, coe_invariantsUOperator_apply,
      uOperator_apply, hinv l.property, matrixCoefficient_apply]
  refine ⟨fun h l hl v hv ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · rw [← dual_comp] at hl
    rw [hE ⟨l, hl⟩ ⟨v, hv⟩, h, LinearMap.zero_apply, map_zero]
  · refine (Module.forall_dual_apply_eq_zero_iff A _).1 fun l ↦ ?_
    rw [← E.apply_symm_apply l, ← hE]
    exact h _ (dual_comp ρ C.subtype ▸ (E.symm l).property) v v.property

end Representation
