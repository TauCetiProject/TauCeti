/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Basic
public import TauCeti.RepresentationTheory.Langlands.Parameter.Inertia
import TauCeti.RepresentationTheory.Langlands.Parameter.LanglandsGroup

/-!
# Langlands parameters and admissible parameters

An admissible parameter `TauCeti.Langlands.AdmissibleParameter σ I` is a homomorphism from
`W × SL₂(K)` to the L-group that satisfies the conditions of a Langlands parameter
`TauCeti.Langlands.Parameter ρ η S` with `S = SL₂`, and in addition takes finitely many
`G(K)`-coordinates on the subgroup `I` of `W`. For the Weil group `W` of a nonarchimedean local
field, its inertia group `I` and `K = ℂ`, the additional condition holds for every Langlands
parameter, by `TauCeti.Langlands.Parameter.finite_range_inertia`. So the two notions agree.

## Main definitions

* `TauCeti.Langlands.Parameter.admissibleParameterEquiv`: admissible parameters as the Langlands
  parameters with auxiliary group `SL₂` that satisfy the finiteness condition on `I`.
* `TauCeti.Langlands.Parameter.inertiaAdmissibleParameterEquiv`: for a nonarchimedean local field
  and `K = ℂ`, every Langlands parameter with auxiliary group `SL₂` is admissible.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.ClassFieldTheory
open scoped MatrixGroups

namespace TauCeti.Langlands.Parameter

universe u

section Admissible

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  {H : _root_.CommHopfAlgCat.{u} K} {W Q : Type*} [Group W] [TopologicalSpace W] [Group Q]
  [TopologicalSpace Q] {ρ : Q →* Aut H} [Finite ρ.range] {η : W →ₜ* Q}

/-- **Admissible parameters are Langlands parameters.** The admissible parameters relative to a
subgroup `I` of `W` are the Langlands parameters with auxiliary group `SL₂` that take finitely many
`G(K)`-coordinates on `I`. -/
def admissibleParameterEquiv (I : Subgroup W) :
    {φ : Parameter ρ η (SpecialLinear.coordinateHopfAlgebra K 2) //
      ((fun w ↦ (φ (w, 1)).left) '' (I : Set W)).Finite} ≃
      AdmissibleParameter (ρ.comp (η : W →* Q)) I where
  toFun φ :=
    { toMonoidHom := (sl2Equiv φ.val).val.toMonoidHom
      rightHom_comp_toMonoidHom := MonoidHom.ext (sl2Equiv φ.val).property.1
      continuous_toMonoidHom := (sl2Equiv φ.val).val.continuous
      finite_image_left := by simpa using φ.property
      isSemisimple_toMonoidHom := (sl2Equiv φ.val).property.2.1
      exists_algebraic := (sl2Equiv φ.val).property.2.2.imp fun s hs g ↦ by
        rw [← SpecialLinear.pointsContinuousMulEquiv_symm_apply]
        exact hs g }
  invFun ψ := ⟨sl2Equiv.symm ⟨⟨ψ.toMonoidHom, ψ.continuous_toMonoidHom⟩, ψ.right_apply,
      ψ.isSemisimple_toMonoidHom, ψ.exists_algebraic.imp fun s hs g ↦ by
        rw [SpecialLinear.pointsContinuousMulEquiv_symm_apply]
        exact hs g⟩, by
    refine (congrArg Set.Finite (Set.image_congr fun w _ ↦ ?_)).mpr ψ.finite_image_left
    rw [sl2Equiv_symm_apply, map_one]
    rfl⟩
  left_inv φ := Subtype.ext (sl2Equiv.symm_apply_apply φ.val)
  right_inv ψ := AdmissibleParameter.ext fun x ↦ by
    simp [← AdmissibleParameter.coe_toMonoidHom]

@[simp]
theorem admissibleParameterEquiv_apply (I : Subgroup W) (φ) (x : W × SL(2, K)) :
    admissibleParameterEquiv (ρ := ρ) (η := η) I φ x =
      φ.val (x.1, (SpecialLinear.pointsMulEquiv (R := K) (A := K) 2).symm x.2) :=
  coe_sl2Equiv_apply φ.val x

@[simp]
theorem coe_admissibleParameterEquiv_symm_apply (I : Subgroup W)
    (ψ : AdmissibleParameter (ρ.comp (η : W →* Q)) I)
    (x : W × WithConv (SpecialLinear.coordinateHopfAlgebra K 2 →ₐ[K] K)) :
    ((admissibleParameterEquiv I).symm ψ).val x =
      ψ (x.1, SpecialLinear.pointsMulEquiv (R := K) (A := K) 2 x.2) :=
  sl2Equiv_symm_apply _ x

end Admissible

section Inertia

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : _root_.CommHopfAlgCat.{0} ℂ} [Algebra.FiniteType ℂ H]
  {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : WeilGroup F →ₜ* Q}

/-- **Complex Langlands parameters of a nonarchimedean local field are admissible.** The finiteness
condition on inertia in the definition of an admissible parameter is automatic, so the admissible
parameters relative to the inertia group are all Langlands parameters with auxiliary group `SL₂`. -/
def inertiaAdmissibleParameterEquiv :
    Parameter ρ η (SpecialLinear.coordinateHopfAlgebra ℂ 2) ≃
      AdmissibleParameter (ρ.comp (η : WeilGroup F →* Q)) (inertiaToWeil F).range :=
  (Equiv.subtypeUnivEquiv fun φ ↦ by
    rw [MonoidHom.coe_range, ← Set.range_comp]
    exact φ.finite_range_inertia).symm.trans (admissibleParameterEquiv _)

@[simp]
theorem inertiaAdmissibleParameterEquiv_apply
    (φ : Parameter ρ η (SpecialLinear.coordinateHopfAlgebra ℂ 2)) (x : WeilGroup F × SL(2, ℂ)) :
    inertiaAdmissibleParameterEquiv φ x =
      φ (x.1, (SpecialLinear.pointsMulEquiv (R := ℂ) (A := ℂ) 2).symm x.2) :=
  admissibleParameterEquiv_apply _ _ x

@[simp]
theorem inertiaAdmissibleParameterEquiv_symm_apply
    (ψ : AdmissibleParameter (ρ.comp (η : WeilGroup F →* Q)) (inertiaToWeil F).range)
    (x : WeilGroup F × WithConv (SpecialLinear.coordinateHopfAlgebra ℂ 2 →ₐ[ℂ] ℂ)) :
    inertiaAdmissibleParameterEquiv.symm ψ x =
      ψ (x.1, SpecialLinear.pointsMulEquiv (R := ℂ) (A := ℂ) 2 x.2) :=
  coe_admissibleParameterEquiv_symm_apply _ ψ x

end Inertia

end TauCeti.Langlands.Parameter
