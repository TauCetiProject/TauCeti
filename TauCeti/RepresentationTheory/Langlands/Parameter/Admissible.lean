/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Basic
public import TauCeti.RepresentationTheory.Langlands.Parameter.Inertia
import TauCeti.RepresentationTheory.Langlands.Parameter.LanglandsGroup

/-!
# Langlands parameters and admissible parameters

An admissible parameter `TauCeti.Langlands.AdmissibleParameter σ I` is a homomorphism from
`W × SL₂(K)` to the L-group that satisfies the conditions of a Langlands parameter
`TauCeti.Langlands.Parameter σ S` with `S = SL₂`, and in addition takes finitely many
`G(K)`-coordinates on the subgroup `I` of `W`. Let `W` be the Weil group of a nonarchimedean local
field and `I` its inertia group, let `G` be of finite type, and let `K` be a normed field whose norm
is homogeneous under integer multiplication, for example `ℂ` or `ℝ`. Then the additional condition
holds for every Langlands parameter, by `TauCeti.Langlands.Parameter.finite_range_inertia`. So the
two notions agree.

## Main definitions

* `TauCeti.Langlands.Parameter.admissibleParameterEquiv`: admissible parameters as the Langlands
  parameters with auxiliary group `SL₂` that satisfy the finiteness condition on `I`.
* `TauCeti.Langlands.Parameter.inertiaAdmissibleParameterEquiv`: for a nonarchimedean local field,
  `G` of finite type and a normed field `K` whose norm is homogeneous under integer multiplication,
  every Langlands parameter with auxiliary group `SL₂` is admissible.
* `TauCeti.Langlands.ParameterClass.inertiaAdmissibleParameterEquiv`: the induced equivalence of the
  classes up to conjugation by `G(K)`, if moreover the multiplication of the L-group is separately
  continuous. This is needed for conjugation of parameters to be defined.

## Main results

* `TauCeti.Langlands.Parameter.coe_admissibleParameterEquiv_symm_smul` and
  `TauCeti.Langlands.Parameter.inertiaAdmissibleParameterEquiv_smul`: if the multiplication of the
  L-group is separately continuous, then these equivalences are compatible with conjugation. The
  point `h` of `G` acts on admissible parameters as the element `(h, 1)` of the kernel of the
  projection of the L-group to `W`.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat
open scoped MatrixGroups

namespace TauCeti.Langlands

universe u

namespace Parameter

section Admissible

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  {H : _root_.CommHopfAlgCat.{u} K} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut H} [Finite σ.range]

/-- **Admissible parameters are Langlands parameters.** The admissible parameters relative to a
subgroup `I` of `W` are the Langlands parameters with auxiliary group `SL₂` that take finitely many
`G(K)`-coordinates on `I`. -/
def admissibleParameterEquiv (I : Subgroup W) :
    {φ : Parameter σ (SpecialLinear.coordinateHopfAlgebra K 2) //
      ((fun w ↦ (φ (w, 1)).left) '' (I : Set W)).Finite} ≃
      AdmissibleParameter σ I where
  toFun φ :=
    { toMonoidHom := (sl2Equiv φ.val).val.toMonoidHom
      rightHom_comp_toMonoidHom := MonoidHom.ext (sl2Equiv φ.val).property.1
      continuous_toMonoidHom := (sl2Equiv φ.val).val.continuous
      finite_image_left := by simpa using φ.property
      isSemisimple_toMonoidHom := (sl2Equiv φ.val).property.2.1
      isAlgebraic_comp_inr := (sl2Equiv φ.val).property.2.2 }
  invFun ψ := ⟨sl2Equiv.symm ⟨⟨ψ.toMonoidHom, ψ.continuous_toMonoidHom⟩, ψ.right_apply,
      ψ.isSemisimple_toMonoidHom, ψ.isAlgebraic_comp_inr⟩, by
    refine (congrArg Set.Finite (Set.image_congr fun w _ ↦ ?_)).mpr ψ.finite_image_left
    rw [sl2Equiv_symm_apply, map_one, ContinuousMonoidHom.coe_mk]⟩
  left_inv φ := Subtype.ext (sl2Equiv.symm_apply_apply φ.val)
  right_inv ψ := AdmissibleParameter.ext fun x ↦ by
    simp [← AdmissibleParameter.coe_toMonoidHom]

@[simp]
theorem admissibleParameterEquiv_apply (I : Subgroup W) (φ) (x : W × SL(2, K)) :
    admissibleParameterEquiv (σ := σ) I φ x =
      φ.val (x.1, (SpecialLinear.pointsMulEquiv (R := K) (A := K) 2).symm x.2) :=
  coe_sl2Equiv_apply φ.val x

@[simp]
theorem coe_admissibleParameterEquiv_symm_apply (I : Subgroup W)
    (ψ : AdmissibleParameter σ I)
    (x : W × WithConv (SpecialLinear.coordinateHopfAlgebra K 2 →ₐ[K] K)) :
    ((admissibleParameterEquiv I).symm ψ).val x =
      ψ (x.1, SpecialLinear.pointsMulEquiv (R := K) (A := K) 2 x.2) :=
  sl2Equiv_symm_apply _ x

/-- The equivalence with admissible parameters is compatible with conjugation if the multiplication
of the L-group is separately continuous: an element `(h, 1)` of the kernel of the projection of the
L-group to `W` acts on the underlying Langlands parameter as the point `h` of `G`. -/
@[simp]
theorem coe_admissibleParameterEquiv_symm_smul [SeparatelyContinuousMul (LGroup σ K)]
    (I : Subgroup W) (x : (rightHom : LGroup σ K →* W).ker) (ψ : AdmissibleParameter σ I) :
    ((admissibleParameterEquiv I).symm (x • ψ)).val =
      x.val.left • ((admissibleParameterEquiv I).symm ψ).val := by
  have hx : inl x.val.left = x.val := SemidirectProduct.ext rfl x.property.symm
  refine ext fun y ↦ ?_
  rw [coe_admissibleParameterEquiv_symm_apply, AdmissibleParameter.smul_apply, smul_apply,
    coe_admissibleParameterEquiv_symm_apply, hx]

end Admissible

section Inertia

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Type u} [NormedField K] [NormSMulClass ℤ K]
  {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  {σ : WeilGroup F →* Aut H} [Finite σ.range]

/-- **Langlands parameters of a nonarchimedean local field are admissible** if `G` is of finite type
and `K` is a normed field whose norm is homogeneous under integer multiplication, for example `ℂ` or
`ℝ`. The finiteness condition on inertia in the definition of an admissible parameter is automatic,
so the admissible parameters relative to the inertia group are all Langlands parameters with
auxiliary group `SL₂`. -/
def inertiaAdmissibleParameterEquiv :
    Parameter σ (SpecialLinear.coordinateHopfAlgebra K 2) ≃
      AdmissibleParameter σ (inertiaToWeil F).range :=
  (Equiv.subtypeUnivEquiv fun φ ↦ by
    rw [MonoidHom.coe_range, ← Set.range_comp]
    exact φ.finite_range_inertia).symm.trans (admissibleParameterEquiv _)

@[simp]
theorem inertiaAdmissibleParameterEquiv_apply
    (φ : Parameter σ (SpecialLinear.coordinateHopfAlgebra K 2)) (x : WeilGroup F × SL(2, K)) :
    inertiaAdmissibleParameterEquiv φ x =
      φ (x.1, (SpecialLinear.pointsMulEquiv (R := K) (A := K) 2).symm x.2) :=
  admissibleParameterEquiv_apply _ _ x

@[simp]
theorem inertiaAdmissibleParameterEquiv_symm_apply
    (ψ : AdmissibleParameter σ (inertiaToWeil F).range)
    (x : WeilGroup F × WithConv (SpecialLinear.coordinateHopfAlgebra K 2 →ₐ[K] K)) :
    inertiaAdmissibleParameterEquiv.symm ψ x =
      ψ (x.1, SpecialLinear.pointsMulEquiv (R := K) (A := K) 2 x.2) :=
  coe_admissibleParameterEquiv_symm_apply _ ψ x

/-- If the multiplication of the L-group is separately continuous, then the equivalence with
admissible parameters takes conjugation by the point `h` of `G` to conjugation by the element
`(h, 1)` of the L-group. -/
@[simp]
theorem inertiaAdmissibleParameterEquiv_smul [SeparatelyContinuousMul (LGroup σ K)]
    (h : WithConv (H →ₐ[K] K)) (φ : Parameter σ (SpecialLinear.coordinateHopfAlgebra K 2)) :
    inertiaAdmissibleParameterEquiv (h • φ) =
      mulEquivKerRightHom (φ := pointsAction σ K) h • inertiaAdmissibleParameterEquiv φ :=
  AdmissibleParameter.ext fun x ↦ by
    rw [inertiaAdmissibleParameterEquiv_apply, AdmissibleParameter.smul_apply,
      inertiaAdmissibleParameterEquiv_apply, coe_mulEquivKerRightHom_apply]
    exact smul_apply h φ _

/-- If the multiplication of the L-group is separately continuous, then the inverse of
`inertiaAdmissibleParameterEquiv` takes conjugation by an element `(h, 1)` of the kernel of the
projection of the L-group to the Weil group to conjugation by the point `h` of `G`. -/
@[simp]
theorem inertiaAdmissibleParameterEquiv_symm_smul [SeparatelyContinuousMul (LGroup σ K)]
    (x : (rightHom : LGroup σ K →* WeilGroup F).ker)
    (ψ : AdmissibleParameter σ (inertiaToWeil F).range) :
    inertiaAdmissibleParameterEquiv.symm (x • ψ) =
      x.val.left • inertiaAdmissibleParameterEquiv.symm ψ :=
  coe_admissibleParameterEquiv_symm_smul _ x ψ

end Inertia

end Parameter

namespace ParameterClass

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Type u} [NormedField K] [NormSMulClass ℤ K]
  {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  {σ : WeilGroup F →* Aut H} [Finite σ.range] [SeparatelyContinuousMul (LGroup σ K)]

/-- **Classes of Langlands parameters are classes of admissible parameters.** For a nonarchimedean
local field, `G` of finite type and a normed field `K` whose norm is homogeneous under integer
multiplication, for example `ℂ` or `ℝ`, let the multiplication of the L-group be separately
continuous, so that conjugation of parameters is defined. Then the classes of Langlands parameters
with auxiliary group `SL₂` up to conjugation by `G(K)` are the classes of admissible parameters
relative to the inertia group up to conjugation by the kernel of the projection of the L-group to
the Weil group. -/
def inertiaAdmissibleParameterEquiv :
    ParameterClass σ (SpecialLinear.coordinateHopfAlgebra K 2) ≃
      AdmissibleParameterClass σ (inertiaToWeil F).range :=
  MulAction.orbitRelQuotientCongr (mulEquivKerRightHom (φ := pointsAction σ K))
    Parameter.inertiaAdmissibleParameterEquiv Parameter.inertiaAdmissibleParameterEquiv_smul

@[simp]
theorem inertiaAdmissibleParameterEquiv_mk
    (φ : Parameter σ (SpecialLinear.coordinateHopfAlgebra K 2)) :
    inertiaAdmissibleParameterEquiv (Quotient.mk _ φ) =
      Quotient.mk _ (Parameter.inertiaAdmissibleParameterEquiv φ) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ φ

@[simp]
theorem inertiaAdmissibleParameterEquiv_symm_mk
    (ψ : AdmissibleParameter σ (inertiaToWeil F).range) :
    inertiaAdmissibleParameterEquiv.symm (Quotient.mk _ ψ) =
      Quotient.mk _ (Parameter.inertiaAdmissibleParameterEquiv.symm ψ) :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ ψ

end ParameterClass

end TauCeti.Langlands
