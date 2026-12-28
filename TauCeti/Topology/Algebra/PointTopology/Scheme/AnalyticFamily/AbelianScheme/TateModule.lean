/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.LocallyNoetherian
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.SeparablyClosed
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme.AbelianVariety
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization.TateModule
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The Tate module of a complex abelian scheme and its period lattice

Let `A` be an abelian scheme over `Spec ℂ`, with its uniformisation `exp : ℂᵍ → A(ℂ)` and period
lattice `Λ = ker exp` (`TauCeti.AlgebraicGeometry.AbelianScheme.periodLattice`). The algebraic
torsion of `A` is determined by `Λ`:

* for `n ≠ 0`, the group `A(ℂ)[n]` of complex points killed by `n` is `Λ / nΛ`, the class of
  `l ∈ Λ` corresponding to `exp (l / n)`; that is, `A(ℂ)[n]` is `(1/n)Λ / Λ`;
* for a prime `ℓ`, the `ℓ`-adic Tate module `T_ℓ A` of the abelian variety `A`, formed from the
  algebraic torsion points over the separable closure of `ℂ`, is `ℤ_ℓ ⊗ Λ`, the element `1 ⊗ l`
  corresponding to the compatible family of the points `exp (l / ℓⁿ)`;
* the rational Tate module `ℚ_ℓ ⊗ T_ℓ A` is `ℚ_ℓ ⊗ Λ`.

All three isomorphisms are natural in `A`, a homomorphism acting on `Λ` by
`TauCeti.AlgebraicGeometry.AbelianScheme.periodLatticeMap`. As `Λ` is the lattice of the homological
Hodge structure of `A` (`TauCeti.AlgebraicGeometry.AbelianScheme.homologicalHodgeStructure`) and
`periodLatticeMap f` the integral map of the morphism of Hodge structures of `f`, the last
isomorphism compares the rational Tate module of `A` with that Hodge structure.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.torsionPeriodLatticeEquiv`: the isomorphism
  `A(ℂ)[n] ≃ Λ / nΛ`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.tateModuleEquiv`: the isomorphism `T_ℓ A ≃ ℤ_ℓ ⊗ Λ`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.rationalTateModuleEquiv`: the isomorphism
  `ℚ_ℓ ⊗ T_ℓ A ≃ ℚ_ℓ ⊗ Λ`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.pointsEquiv_torsionPeriodLatticeEquiv_symm_mk`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.coe_proj_tateModuleEquiv_symm_one_tmul`: the
  isomorphisms on elements.
* `TauCeti.AlgebraicGeometry.AbelianScheme.torsionPeriodLatticeEquiv_apply_eq_factor_of_eq_smul`:
  multiplication by `m` from `A(ℂ)[mn]` to `A(ℂ)[n]` is the reduction `Λ / mnΛ → Λ / nΛ`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.torsionPeriodLatticeEquiv_eq_map_of_eq_mapHom`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.tateModuleEquiv_tateMap`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.rationalTateModuleEquiv_baseChange_tateMap`: naturality.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), § 1.2, p. 3,
  <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Pointwise

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable (A : AbelianScheme (Spec (.of ℂ))) {B : AbelianScheme (Spec (.of ℂ))}

/-! ### Torsion points -/

section Torsion

variable {m n : ℤ}

/-- **The torsion of a complex abelian scheme.** For `n ≠ 0`, the group `A(ℂ)[n]` of complex points
killed by `n` is `Λ / nΛ`, for `Λ` the period lattice: the class of `l` corresponds to
`exp (l / n)`. -/
noncomputable def torsionPeriodLatticeEquiv (hn : n ≠ 0) :
    AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) n ≃+ QuotSMulTop n A.periodLattice :=
  -- The torsion here is `AddSubgroup.torsionBy M n`, and that of `torsionEquiv` is
  -- `Submodule.torsionBy ℤ M n`. Mathlib defines the former as the additive subgroup underlying the
  -- latter, so the two have the same elements and the same addition by definition. The composite
  -- below relies on this, as do the lemmas of this section that apply results on `torsionEquiv`.
  ((A.pointsEquiv ℂ).torsionByCongr n).trans
    (A.isUniformization_uniformization.torsionEquiv hn).toAddEquiv

variable {A}

/-- The torsion isomorphism is that of the chosen uniformisation, on the points of `A` in the form
`TauCeti.SchemePointTopology.Points`. -/
private theorem torsionPeriodLatticeEquiv_apply (hn : n ≠ 0)
    (x : AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) n) :
    A.torsionPeriodLatticeEquiv hn x = A.isUniformization_uniformization.torsionEquiv hn
      ((A.pointsEquiv ℂ).torsionByCongr n x) :=
  -- The two forms of the torsion agree by definition: see the comment in
  -- `torsionPeriodLatticeEquiv`.
  rfl

/-- If the point `x` killed by `n` is `exp v`, it corresponds to the class of the period `n • v`. -/
theorem torsionPeriodLatticeEquiv_eq_mk (hn : n ≠ 0)
    (x : AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) n)
    {v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ}
    (hv : A.uniformization v = A.pointsEquiv ℂ x) {l : A.periodLattice}
    (hl : (l : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) = n • v) :
    A.torsionPeriodLatticeEquiv hn x = Submodule.Quotient.mk l :=
  A.isUniformization_uniformization.torsionEquiv_eq_mk hn _
    (hv.trans (AddEquiv.torsionByCongr_apply_coe _ n x).symm) hl

/-- **The torsion point of a period**: the class of `l ∈ Λ` modulo `n` corresponds to the point
`exp (l / n)`. -/
@[simp]
theorem pointsEquiv_torsionPeriodLatticeEquiv_symm_mk (hn : n ≠ 0) (l : A.periodLattice) :
    A.pointsEquiv ℂ ((A.torsionPeriodLatticeEquiv hn).symm (Submodule.Quotient.mk l) :
        A.toAbelianVariety.Points ℂ) =
      A.uniformization ((n : ℂ)⁻¹ •
        (l : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)) := by
  rw [torsionPeriodLatticeEquiv, AddEquiv.symm_trans_apply, AddEquiv.torsionByCongr_symm_apply_coe,
    AddEquiv.apply_symm_apply]
  exact A.isUniformization_uniformization.coe_torsionEquiv_symm_mk hn l

/-- **Multiplication on torsion is reduction of periods.** If `x` is killed by `m * n` and
`y = m • x`, which is killed by `n`, the class of `y` in `Λ / nΛ` is the reduction of the class of
`x` in `Λ / mnΛ`. -/
theorem torsionPeriodLatticeEquiv_apply_eq_factor_of_eq_smul (hmn : m * n ≠ 0)
    (x : AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) (m * n))
    (y : AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) n)
    (hy : (y : A.toAbelianVariety.Points ℂ) = m • (x : A.toAbelianVariety.Points ℂ)) :
    A.torsionPeriodLatticeEquiv (right_ne_zero_of_mul hmn) y =
      Submodule.factor (by rw [mul_smul]; exact Submodule.smul_le_self_of_tower m _)
        (A.torsionPeriodLatticeEquiv hmn x) := by
  rw [torsionPeriodLatticeEquiv_apply, torsionPeriodLatticeEquiv_apply]
  refine A.isUniformization_uniformization.torsionEquiv_apply_eq_factor_of_eq_smul hmn _ _ ?_
  rw [AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe, hy, map_zsmul]

/-- **The torsion isomorphism is natural**: if a homomorphism `f` of complex abelian schemes sends
the `n`-torsion point `x` to `y`, the class of `y` is the image of the class of `x` under the map of
period lattices of `f`. -/
theorem torsionPeriodLatticeEquiv_eq_map_of_eq_mapHom (f : A ⟶ B) (hn : n ≠ 0)
    (x : AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) n)
    (y : AddSubgroup.torsionBy (B.toAbelianVariety.Points ℂ) n)
    (hy : (y : B.toAbelianVariety.Points ℂ) =
      AbelianVariety.Points.mapHom ℂ (toAbelianVarietyHom f) x) :
    B.torsionPeriodLatticeEquiv hn y =
      QuotSMulTop.map n (periodLatticeMap f) (A.torsionPeriodLatticeEquiv hn x) := by
  rw [periodLatticeMap_def, torsionPeriodLatticeEquiv_apply, torsionPeriodLatticeEquiv_apply]
  refine Eq.trans (congrArg _ (Subtype.ext ?_))
    (A.isUniformization_uniformization.torsionEquiv_torsionByMap
      B.isUniformization_uniformization (toOverHom f) hn ((A.pointsEquiv ℂ).torsionByCongr n x))
  rw [AddEquiv.torsionByCongr_apply_coe, hy, pointsEquiv_mapHom, coe_torsionByMap_apply,
    AddEquiv.torsionByCongr_apply_coe, AddMonoidHom.coe_toIntLinearMap]

end Torsion

/-! ### The Tate module -/

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The Tate module of a complex abelian scheme is `ℤ_ℓ ⊗ Λ`**, for `Λ` the period lattice: the
element `1 ⊗ l` corresponds to the compatible family of the torsion points `exp (l / ℓⁿ)`. -/
noncomputable def tateModuleEquiv :
    A.toAbelianVariety.tateModule ℓ ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] ⊗[ℤ] A.periodLattice :=
  (A.toAbelianVariety.tateModulePointsEquiv ℓ).symm ≪≫ₗ
    TateModule.mapLinearEquiv (A.pointsEquiv ℂ) ≪≫ₗ
      A.isUniformization_uniformization.tateModuleEquiv ℓ

variable {A}

/-- **The Tate-module point of a period**: the `n`-th level of the point of `T_ℓ A` corresponding to
`1 ⊗ l` is the geometric point given by `exp (l / ℓⁿ)`. -/
@[simp]
theorem coe_proj_tateModuleEquiv_symm_one_tmul (l : A.periodLattice) (n : ℕ) :
    (TateModule.proj n ((A.tateModuleEquiv ℓ).symm (1 ⊗ₜ l)) :
        A.toAbelianVariety.Points (SeparableClosure ℂ)) =
      A.toAbelianVariety.geometricPointsEquiv ((A.pointsEquiv ℂ).symm
        (A.uniformization (((ℓ : ℂ) ^ n)⁻¹ •
          (l : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)))) := by
  rw [tateModuleEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    AbelianVariety.coe_proj_tateModulePointsEquiv, TateModule.mapLinearEquiv_symm,
    TateModule.mapLinearEquiv_apply, TateModule.proj_map, TateModule.levelMap_apply]
  exact congrArg (fun P ↦ A.toAbelianVariety.geometricPointsEquiv ((A.pointsEquiv ℂ).symm P))
    (A.isUniformization_uniformization.coe_proj_tateModuleEquiv_symm_one_tmul ℓ l n)

/-- **The isomorphism `T_ℓ A ≃ ℤ_ℓ ⊗ Λ` is natural**: a homomorphism of complex abelian schemes acts
on the Tate module through the base change of its map of period lattices. -/
theorem tateModuleEquiv_tateMap (f : A ⟶ B) (x : A.toAbelianVariety.tateModule ℓ) :
    B.tateModuleEquiv ℓ (AbelianVariety.tateMap ℓ (toAbelianVarietyHom f) x) =
      (periodLatticeMap f).baseChange ℤ_[ℓ] (A.tateModuleEquiv ℓ x) := by
  obtain ⟨y, rfl⟩ := (A.toAbelianVariety.tateModulePointsEquiv ℓ).surjective x
  rw [← AbelianVariety.tateModulePointsEquiv_mapLinearMap, tateModuleEquiv, tateModuleEquiv,
    periodLatticeMap_def]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [← IsUniformization.tateModuleEquiv_mapLinearMap]
  refine congrArg _ (TateModule.ext fun n ↦ Subtype.ext ?_)
  simp only [TateModule.mapLinearEquiv_apply, TateModule.mapLinearMap_apply, TateModule.proj_map,
    TateModule.levelMap_apply]
  exact pointsEquiv_mapHom f _

/-! ### The rational Tate module -/

variable (A) in
/-- **The rational Tate module of a complex abelian scheme is `ℚ_ℓ ⊗ Λ`**, for `Λ` the period
lattice, that is the lattice of the homological Hodge structure of `A`. -/
noncomputable def rationalTateModuleEquiv :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.toAbelianVariety.tateModule ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ] A.periodLattice :=
  (A.tateModuleEquiv ℓ).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] A.periodLattice

/-- The isomorphism of rational Tate modules is `tateModuleEquiv` on the second factor, followed by
the identification `ℚ_ℓ ⊗[ℤ_ℓ] (ℤ_ℓ ⊗ Λ) ≃ ℚ_ℓ ⊗ Λ`. -/
@[simp]
theorem rationalTateModuleEquiv_tmul (a : ℚ_[ℓ]) (x : A.toAbelianVariety.tateModule ℓ) :
    A.rationalTateModuleEquiv ℓ (a ⊗ₜ x) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] A.periodLattice
        (a ⊗ₜ A.tateModuleEquiv ℓ x) := by
  rw [rationalTateModuleEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]

/-- The isomorphism of rational Tate modules sends the class of the point corresponding to `1 ⊗ l`,
multiplied by `a`, to `a ⊗ l`. -/
theorem rationalTateModuleEquiv_tmul_symm_one_tmul (a : ℚ_[ℓ]) (l : A.periodLattice) :
    A.rationalTateModuleEquiv ℓ (a ⊗ₜ (A.tateModuleEquiv ℓ).symm (1 ⊗ₜ l)) = a ⊗ₜ l := by
  simp

/-- **The isomorphism `ℚ_ℓ ⊗ T_ℓ A ≃ ℚ_ℓ ⊗ Λ` is natural** in the complex abelian scheme. -/
theorem rationalTateModuleEquiv_baseChange_tateMap (f : A ⟶ B)
    (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.toAbelianVariety.tateModule ℓ) :
    B.rationalTateModuleEquiv ℓ
        ((AbelianVariety.tateMap ℓ (toAbelianVarietyHom f)).baseChange ℚ_[ℓ] x) =
      (periodLatticeMap f).baseChange ℚ_[ℓ] (A.rationalTateModuleEquiv ℓ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, rationalTateModuleEquiv_tmul, rationalTateModuleEquiv_tmul,
      tateModuleEquiv_tateMap]
    exact (LinearEquiv.eq_symm_apply _).1 (LinearMap.congr_fun
      (LinearMap.baseChange_baseChange (periodLatticeMap f)) (a ⊗ₜ A.tateModuleEquiv ℓ x))

end TauCeti.AlgebraicGeometry.AbelianScheme
