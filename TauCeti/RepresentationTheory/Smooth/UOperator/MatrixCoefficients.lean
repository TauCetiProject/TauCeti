/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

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
* `Representation.matrixCoefficient_eq_apply_uOperator`: `l (ρ(g) v) = l (U_g v)` for a
  `C`-invariant linear form `l` and every vector `v`.
* `Representation.exists_forall_mem_doubleCoset_matrixCoefficient_eq`: over a field, an eigenvector
  of `U_g` in `V^C` has a matrix coefficient which is equal to the eigenvalue on `C g C`, and the
  linear form does not depend on `g`.
-/

public section

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

/-- The matrix coefficient at `g` of a `C`-invariant linear form `l` is `l (U_g v)`, for the
operator `U_g = e_C ∘ ρ(g)`. -/
theorem matrixCoefficient_eq_apply_uOperator {l : Module.Dual A V}
    (hl : l ∈ invariants (ρ.dual.comp C.subtype)) (v : V) (g : G) :
    ρ.matrixCoefficient l v g = l (ρ.uOperator C hC g v) := by
  rw [← dual_comp] at hl
  rw [matrixCoefficient_apply, uOperator_apply]
  exact (map_smoothAverage_of_forall_apply_eq (ρ.comp C.subtype) hC l fun c ↦
    TauCeti.Representation.apply_of_mem_invariants_dual hl c _).symm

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
      ρ.matrixCoefficient_eq_apply_uOperator C hC (dual_comp ρ C.subtype ▸ l.property)]
  refine ⟨fun h l hl v hv ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · rw [← dual_comp] at hl
    rw [hE ⟨l, hl⟩ ⟨v, hv⟩, h, LinearMap.zero_apply, map_zero]
  · refine (Module.forall_dual_apply_eq_zero_iff A _).1 fun l ↦ ?_
    rw [← E.apply_symm_apply l, ← hE]
    exact h _ (dual_comp ρ C.subtype ▸ (E.symm l).property) v v.property

/-- For a nonzero vector `u` of `V^C`, with `C` compact and open, there is a smooth linear form `l`
such that the matrix coefficient of `l` and `u` has the value `c` on `C g C` for every `g` for which
`u` is an eigenvector of `U_g = e_C ∘ ρ(g)` with eigenvalue `c`. -/
theorem exists_forall_mem_doubleCoset_matrixCoefficient_eq {E G V : Type*} [Field E] [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V] [Module E V]
    (ρ : Representation E G V) [IsSmooth ρ] {C : Subgroup G} [CompactSpace C]
    (hCo : IsOpen (C : Set G)) (hC : TauCeti.HasUnitProOrder E C)
    {u : invariants (ρ.comp C.subtype)} (hu : u ≠ 0) :
    ∃ l ∈ ρ.dual.smoothVectors, ∀ g, ∀ x ∈ DoubleCoset.doubleCoset g (C : Set G) C, ∀ c : E,
      ρ.invariantsUOperator C hC g u = c • u → ρ.matrixCoefficient l u x = c := by
  obtain ⟨l₀, hl₀⟩ := Module.Projective.exists_dual_eq_one E hu
  let l := (ρ.smoothDualInvariantsEquiv ⟨C, hCo⟩ hC).symm l₀
  have hl (v : invariants (ρ.comp C.subtype)) : l.val.val v = l₀ v := by
    rw [← ρ.smoothDualInvariantsEquiv_apply ⟨C, hCo⟩ hC, LinearEquiv.apply_symm_apply]
  have hlC : l.val.val ∈ invariants (ρ.dual.comp C.subtype) := fun c ↦ by
    simpa only [MonoidHom.comp_apply, Subrepresentation.coe_toRepresentation_apply] using
      congrArg Subtype.val (l.property c)
  refine ⟨l.val.val, l.val.property, fun g x hx c hc ↦ ?_⟩
  obtain ⟨k, hk, k', hk', rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
  rw [ρ.matrixCoefficient_eq_apply_uOperator C hC hlC,
    uOperator_mul_mul_apply_of_mem ρ C hC hk hk' g u.property,
    ← coe_invariantsUOperator_apply, hl, hc, map_smul, hl₀, smul_eq_mul, mul_one]

end Representation
