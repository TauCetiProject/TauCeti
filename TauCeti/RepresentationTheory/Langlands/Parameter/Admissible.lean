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
* `TauCeti.Langlands.ParameterClass.inertiaAdmissibleParameterEquiv`: the induced equivalence of the
  classes up to conjugation by `G(ℂ)`.

## Main results

* `TauCeti.Langlands.Parameter.coe_admissibleParameterEquiv_symm_smul` and
  `TauCeti.Langlands.Parameter.inertiaAdmissibleParameterEquiv_smul`: these equivalences are
  compatible with conjugation. The point `h` of `G` acts on admissible parameters as the element
  `(h, 1)` of the kernel of the projection of the L-group to `W`.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.ClassFieldTheory
open scoped MatrixGroups

namespace TauCeti.Langlands

universe u

namespace Parameter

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
    rw [sl2Equiv_symm_apply, map_one, ContinuousMonoidHom.coe_mk]⟩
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

/-- The equivalence with admissible parameters is compatible with conjugation: an element `(h, 1)`
of the kernel of the projection of the L-group to `W` acts on the underlying Langlands parameter as
the point `h` of `G`. -/
@[simp]
theorem coe_admissibleParameterEquiv_symm_smul [DiscreteTopology Q] [IsTopologicalGroup W]
    (I : Subgroup W) (x : (rightHom : LGroup (ρ.comp (η : W →* Q)) K →* W).ker)
    (ψ : AdmissibleParameter (ρ.comp (η : W →* Q)) I) :
    ((admissibleParameterEquiv I).symm (x • ψ)).val =
      x.val.left • ((admissibleParameterEquiv I).symm ψ).val := by
  have hx : inl x.val.left = x.val := SemidirectProduct.ext rfl x.property.symm
  refine ext fun y ↦ ?_
  rw [coe_admissibleParameterEquiv_symm_apply, AdmissibleParameter.smul_apply, smul_apply,
    coe_admissibleParameterEquiv_symm_apply, hx]

end Admissible

section Inertia

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : _root_.CommHopfAlgCat.{0} ℂ} [Algebra.FiniteType ℂ H]
  {Q : Type*} [Group Q] [TopologicalSpace Q]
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

/-- The equivalence with admissible parameters takes conjugation by the point `h` of `G` to
conjugation by the element `(h, 1)` of the L-group. -/
@[simp]
theorem inertiaAdmissibleParameterEquiv_smul [DiscreteTopology Q] (h : WithConv (H →ₐ[ℂ] ℂ))
    (φ : Parameter ρ η (SpecialLinear.coordinateHopfAlgebra ℂ 2)) :
    inertiaAdmissibleParameterEquiv (h • φ) =
      (⟨inl h, by simp⟩ :
        (rightHom : LGroup (ρ.comp (η : WeilGroup F →* Q)) ℂ →* WeilGroup F).ker) •
          inertiaAdmissibleParameterEquiv φ :=
  AdmissibleParameter.ext fun x ↦ by
    rw [inertiaAdmissibleParameterEquiv_apply, AdmissibleParameter.smul_apply,
      inertiaAdmissibleParameterEquiv_apply]
    exact smul_apply h φ _

/-- The inverse of `inertiaAdmissibleParameterEquiv` takes conjugation by an element `(h, 1)` of the
kernel of the projection of the L-group to the Weil group to conjugation by the point `h` of `G`. -/
@[simp]
theorem inertiaAdmissibleParameterEquiv_symm_smul [DiscreteTopology Q]
    (x : (rightHom : LGroup (ρ.comp (η : WeilGroup F →* Q)) ℂ →* WeilGroup F).ker)
    (ψ : AdmissibleParameter (ρ.comp (η : WeilGroup F →* Q)) (inertiaToWeil F).range) :
    inertiaAdmissibleParameterEquiv.symm (x • ψ) =
      x.val.left • inertiaAdmissibleParameterEquiv.symm ψ :=
  coe_admissibleParameterEquiv_symm_smul _ x ψ

end Inertia

end Parameter

namespace ParameterClass

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : _root_.CommHopfAlgCat.{0} ℂ} [Algebra.FiniteType ℂ H]
  {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : WeilGroup F →ₜ* Q}

/-- **Classes of complex Langlands parameters are classes of admissible parameters.** For a
nonarchimedean local field, the classes of Langlands parameters with auxiliary group `SL₂` up to
conjugation by `G(ℂ)` are the classes of admissible parameters relative to the inertia group up to
conjugation by the kernel of the projection of the L-group to the Weil group. -/
def inertiaAdmissibleParameterEquiv :
    ParameterClass ρ η (SpecialLinear.coordinateHopfAlgebra ℂ 2) ≃
      MulAction.orbitRel.Quotient
        (rightHom : LGroup (ρ.comp (η : WeilGroup F →* Q)) ℂ →* WeilGroup F).ker
        (AdmissibleParameter (ρ.comp (η : WeilGroup F →* Q)) (inertiaToWeil F).range) :=
  MulAction.orbitRelQuotientEquivOfIff Parameter.inertiaAdmissibleParameterEquiv
    (fun φ φ' ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x.val.left, by
        rw [← Parameter.inertiaAdmissibleParameterEquiv.symm_apply_apply φ', ← hx,
          Parameter.inertiaAdmissibleParameterEquiv_symm_smul, Equiv.symm_apply_apply]⟩,
      fun ⟨h, hh⟩ ↦
        ⟨_, (Parameter.inertiaAdmissibleParameterEquiv_smul h φ).symm.trans (congrArg _ hh)⟩⟩)
    fun ψ ↦ ⟨Parameter.inertiaAdmissibleParameterEquiv.symm ψ, 1, by
      rw [one_smul, Equiv.apply_symm_apply]⟩

@[simp]
theorem inertiaAdmissibleParameterEquiv_mk
    (φ : Parameter ρ η (SpecialLinear.coordinateHopfAlgebra ℂ 2)) :
    inertiaAdmissibleParameterEquiv (Quotient.mk _ φ) =
      Quotient.mk _ (Parameter.inertiaAdmissibleParameterEquiv φ) :=
  MulAction.orbitRelQuotientEquivOfIff_mk _ _ _ φ

@[simp]
theorem inertiaAdmissibleParameterEquiv_symm_mk
    (ψ : AdmissibleParameter (ρ.comp (η : WeilGroup F →* Q)) (inertiaToWeil F).range) :
    inertiaAdmissibleParameterEquiv.symm (Quotient.mk _ ψ) =
      Quotient.mk _ (Parameter.inertiaAdmissibleParameterEquiv.symm ψ) := by
  rw [Equiv.symm_apply_eq, inertiaAdmissibleParameterEquiv_mk, Equiv.apply_symm_apply]

end ParameterClass

end TauCeti.Langlands
