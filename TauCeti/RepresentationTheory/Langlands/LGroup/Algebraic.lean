/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology

/-!
# Algebraic homomorphisms from `SL₂` to the L-group

Let a group `W` act on an affine group `G = Spec H` over a commutative ring `k` through
`σ : W →* Aut H`. A homomorphism `SL₂(k) →* G(k) ⋊ W` is *algebraic* if it comes from a homomorphism
`SL₂ → G` of affine groups. Langlands parameters and Arthur parameters are required to be algebraic
on their `SL₂` factors.

## Main definitions

* `TauCeti.Langlands.LGroup.algebraicHom`: the homomorphism from `SL₂(k)` to the L-group given by a
  homomorphism `SL₂ → G`.
* `TauCeti.Langlands.LGroup.IsAlgebraic`: algebraic homomorphisms from `SL₂(k)` to the L-group.

## Main results

* `TauCeti.Langlands.LGroup.algebraicHom_diag2nUnit`: the value at `diag(u, u⁻¹)`, in terms of the
  simple coroot of `SL₂`.
* `TauCeti.Langlands.LGroup.IsAlgebraic.continuous`: algebraic homomorphisms are continuous.
* `TauCeti.Langlands.LGroup.IsAlgebraic.conj`: algebraic homomorphisms are stable under conjugation
  by elements of the L-group.
* `TauCeti.Langlands.LGroup.IsAlgebraic.isSemisimple_mul_diag2nUnit_iff`: multiplication by a
  commuting value at a diagonal matrix preserves and reflects semisimple elements of the L-group.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H}

variable (σ) in
/-- The homomorphism from `SL₂(k)` to the L-group `G(k) ⋊ W` given on points by a homomorphism
`SL₂ → G` of affine groups, which in turn is given by its map `f` on coordinates. -/
def algebraicHom (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) : SL(2, k) →* LGroup σ k :=
  inl.comp (ArthurHom.ofSl2 W f).sl2Points

@[simp]
theorem algebraicHom_apply (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) (s : SL(2, k)) :
    algebraicHom σ f s = inl (BialgHom.mapDomain f.hom
      ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s)) :=
  congrArg inl (ArthurHom.sl2Points_ofSl2_apply f s)

/-- The conjugate of the homomorphism given by `f : SL₂ → G` by a point `g` of `G` is given by the
conjugate `g • f`. -/
theorem algebraicHom_smul (g : WithConv (H →ₐ[k] k))
    (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    algebraicHom σ (g • f) = (MulAut.conj (inl g)).toMonoidHom.comp (algebraicHom σ f) := by
  refine MonoidHom.ext fun s ↦ ?_
  have h := ArthurHom.sl2Points_smul_apply g (ArthurHom.ofSl2 W f) s
  rw [ArthurHom.smul_ofSl2, ArthurHom.sl2Points_ofSl2_apply, ArthurHom.sl2Points_ofSl2_apply] at h
  simp [algebraicHom_apply, h, -BialgHom.mapDomain_apply]

/-- The value at `diag(u, u⁻¹)` of the homomorphism given by `f : SL₂ → G` is the image under `f` of
the value at `u` of the simple coroot of `SL₂`. -/
theorem algebraicHom_diag2nUnit (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) (u : kˣ) :
    algebraicHom σ f (diag2nUnit zero_ne_one u) = inl (BialgHom.mapDomain f.hom
      (Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) u)) := by
  rw [algebraicHom_apply, ← SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero
    (R := k), MulEquiv.symm_apply_apply]

/-- A homomorphism from `SL₂(k)` to the L-group `G(k) ⋊ W` is **algebraic** if it is given by a
homomorphism `SL₂ → G` of affine groups. -/
def IsAlgebraic (θ : SL(2, k) →* LGroup σ k) : Prop :=
  θ ∈ Set.range (algebraicHom σ)

theorem isAlgebraic_iff {θ : SL(2, k) →* LGroup σ k} :
    IsAlgebraic θ ↔ ∃ f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2, algebraicHom σ f = θ :=
  .rfl

@[simp]
theorem isAlgebraic_algebraicHom (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    IsAlgebraic (algebraicHom σ f) :=
  ⟨f, rfl⟩

/-- The trivial homomorphism is algebraic. -/
@[simp]
theorem isAlgebraic_one : IsAlgebraic (1 : SL(2, k) →* LGroup σ k) :=
  ⟨CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)),
    MonoidHom.ext fun s ↦ by
      rw [algebraicHom_apply, CommHopfAlgCat.hom_ofHom,
        BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]
      simp⟩

namespace IsAlgebraic

variable {θ : SL(2, k) →* LGroup σ k}

/-- An algebraic homomorphism takes values in `G(k)`. -/
theorem right_apply (hθ : IsAlgebraic θ) (s : SL(2, k)) : (θ s).right = 1 := by
  obtain ⟨f, rfl⟩ := hθ
  rw [algebraicHom_apply, right_inl]

/-- An algebraic homomorphism is continuous. -/
theorem continuous [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace W]
    (hθ : IsAlgebraic θ) : Continuous θ := by
  obtain ⟨f, rfl⟩ := hθ
  have h : ⇑(algebraicHom σ f) = fun s ↦ inl (BialgHom.mapDomain f.hom
      ((SpecialLinear.pointsContinuousMulEquiv k k 2).symm s)) := funext fun s ↦ by
    rw [algebraicHom_apply, SpecialLinear.pointsContinuousMulEquiv_symm_apply]
  rw [h]
  exact SemidirectProduct.continuous_inl.comp ((BialgHom.continuous_mapDomain f.hom).comp
    (SpecialLinear.pointsContinuousMulEquiv k k 2).symm.continuous)

/-- The conjugate of an algebraic homomorphism by an element of the L-group is algebraic. -/
theorem conj (hθ : IsAlgebraic θ) (x : LGroup σ k) :
    IsAlgebraic ((MulAut.conj x).toMonoidHom.comp θ) := by
  obtain ⟨f, rfl⟩ := hθ
  refine ⟨x.left • ((σ x.right)⁻¹.asIso.hom ≫ f), MonoidHom.ext fun s ↦ ?_⟩
  -- Conjugation by `x.right` is composition with an automorphism of `G`.
  have h : algebraicHom σ ((σ x.right)⁻¹.asIso.hom ≫ f) s =
      inr x.right * algebraicHom σ f s * (inr x.right)⁻¹ := by
    rw [algebraicHom_apply, algebraicHom_apply, ← map_inv inr, ← inl_aut, pointsAction_apply,
      CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  rw [algebraicHom_smul, MonoidHom.comp_apply, h, MonoidHom.comp_apply]
  conv_rhs => rw [← inl_left_mul_inr_right x]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, mul_assoc]

end IsAlgebraic

/-! ### Semisimple elements over a field -/

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {σ : W →* Aut H}
  {θ : SL(2, k) →* LGroup σ k}

/-- Let `θ` be an algebraic homomorphism from `SL₂(k)` to the L-group, and let `x` commute with its
value at `diag(u, u⁻¹)`. The product of `x` with this value is semisimple exactly when `x` is. -/
theorem IsAlgebraic.isSemisimple_mul_diag2nUnit_iff [Finite σ.range] (hθ : IsAlgebraic θ)
    {x : LGroup σ k} {u : kˣ} (hx : Commute x (θ (diag2nUnit zero_ne_one u))) :
    IsSemisimple (x * θ (diag2nUnit zero_ne_one u)) ↔ IsSemisimple x := by
  obtain ⟨f, rfl⟩ := hθ
  -- In the finite form the value at `diag(u, u⁻¹)` is the value at `u` of a cocharacter.
  have hu : toFiniteForm σ.subtype_comp_rangeRestrict
      (algebraicHom σ f (diag2nUnit zero_ne_one u)) =
      Cocharacter.pointsHom k (((SpecialLinear.simpleCorootCocharacter 1 k 0).comp f.hom).comp
        (ConstantGroup.action σ.range.subtype).coordinateInl.hom) u := by
    rw [algebraicHom_diag2nUnit, toFiniteForm_inl]
    simp [Cocharacter.pointsHom_apply, AlgHom.comp_assoc]
  have h := hx.map (toFiniteForm σ.subtype_comp_rangeRestrict)
  rw [hu] at h
  rw [isSemisimple_def, isSemisimple_def, map_mul, hu]
  exact HopfAlgebra.isSemisimplePoint_mul_pointsHom_iff _ u h

end Field

end TauCeti.Langlands.LGroup
