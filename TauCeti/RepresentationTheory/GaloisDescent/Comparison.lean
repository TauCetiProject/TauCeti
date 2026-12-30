/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Fixed
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.RepresentationTheory.PeriodRing.Regular

/-!
# Scalar extension of fixed vectors

Let a monoid `G` act on a field `L` by ring endomorphisms and semilinearly on an `L`-vector space
`D`. The comparison map `fixedVectorsBaseChange` extends the inclusion of the fixed vectors
`Dᴳ → D` along the fixed field `Lᴳ → L`. Its range is the span of the fixed vectors
(`range_fixedVectorsBaseChange`). It is injective (`fixedVectorsBaseChange_injective`), hence
bijective exactly when this span is all of `D` (`fixedVectorsBaseChange_bijective_iff`).

For a normal subgroup `H` of a group `G`, `Subgroup.smul_fixedVectorsBaseChange_tmul` describes
the action on pure tensors using the quotient action on `Dᴴ`.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

/-! ### The comparison map -/

section Monoid

variable (L D G : Type*) [Monoid G] [Field L] [MulSemiringAction G L] [AddCommGroup D] [Module L D]
  [DistribMulAction G D] [SMulDistribClass G L D]

/-- The **comparison map** `L ⊗ Dᴳ → D`, `a ⊗ x ↦ a • x`, over the fixed field `Lᴳ`. -/
noncomputable def fixedVectorsBaseChange :
    L ⊗[FixedPoints.subfield G L] FixedPoints.addSubgroup G D →ₗ[L] D :=
  (fixedPointsLinearSubtype (FixedPoints.subfield G L)).liftBaseChange L

variable {L D G} in
/-- The comparison map sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem fixedVectorsBaseChange_tmul (a : L) (x : FixedPoints.addSubgroup G D) :
    fixedVectorsBaseChange L D G (a ⊗ₜ x) = a • (x : D) := by
  simp [fixedVectorsBaseChange]

/-- The range of the comparison map is the span of the fixed vectors. -/
@[simp]
theorem range_fixedVectorsBaseChange :
    LinearMap.range (fixedVectorsBaseChange L D G) =
      Submodule.span L (FixedPoints.addSubgroup G D : Set D) := by
  rw [fixedVectorsBaseChange, LinearMap.range_liftBaseChange]
  congr 1
  ext x
  simp

/-- The comparison map `L ⊗ Dᴳ → D` is **injective**, with no finiteness assumption on `G`, `L` or
`D`. -/
theorem fixedVectorsBaseChange_injective :
    Function.Injective (fixedVectorsBaseChange L D G) := by
  let b := Module.Basis.ofVectorSpace (FixedPoints.subfield G L) (FixedPoints.addSubgroup G D)
  have hb := b.linearIndependent.map' (fixedPointsLinearSubtype (FixedPoints.subfield G L))
    (LinearMap.ker_eq_bot.2 fun _ _ h ↦ Subtype.ext (by simpa using h))
  -- Fixed vectors that are linearly independent over the fixed field are so over `L`.
  refine (LinearMap.liftBaseChange_injective_iff _ b).2 <|
    hb.of_invariant (G := G) (DistribMulAction.toSemilinearMap L D) (fun g i ↦ ?_)
      (IsRegularPeriodRing.of_field (F := FixedPoints.subfield G L)
        (E := FixedPoints.subfield G L) (G := G)
        fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩).exists_algebraMap_mul_eq
  simpa using (b i).property g

/-- The comparison map is bijective exactly when the fixed vectors span `D`. -/
theorem fixedVectorsBaseChange_bijective_iff :
    Function.Bijective (fixedVectorsBaseChange L D G) ↔
      Submodule.span L (FixedPoints.addSubgroup G D : Set D) = ⊤ := by
  rw [Function.Bijective, and_iff_right (fixedVectorsBaseChange_injective L D G),
    ← LinearMap.range_eq_top, range_fixedVectorsBaseChange]

end Monoid

variable {G L D : Type*} [Group G] [Field L] [MulSemiringAction G L] [AddCommGroup D] [Module L D]
  [DistribMulAction G D] [SMulDistribClass G L D]

/-- For `H` normal, `g` maps the image of a pure tensor `a ⊗ x` to the image of `(g • a) ⊗ (g • x)`,
where `g` acts on the fixed vector `x` through `G ⧸ H`. -/
theorem _root_.Subgroup.smul_fixedVectorsBaseChange_tmul (H : Subgroup G) [H.Normal] (g : G)
    (a : L) (x : FixedPoints.addSubgroup H D) :
    g • fixedVectorsBaseChange L D H (a ⊗ₜ x) =
      fixedVectorsBaseChange L D H ((g • a) ⊗ₜ ((g : G ⧸ H) • x)) := by
  simp [smul_distrib_smul]

end TauCeti.GaloisDescent
