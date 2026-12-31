/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation

/-!
# Shapiro's isomorphism and conjugation

For a subgroup `H` of `G`, a homomorphism `β : B →* G` and `s : G` with
`s⁻¹ β(b) s ∈ H` for all `b`,
Shapiro's isomorphism `Hⁿ(G, Coind_H^G Res_H M) ≅ Hⁿ(H, M)` followed by
`TauCeti.groupCohomology.conjRes` is the map along `β` induced by the coefficient map
`Ψ ↦ s • Ψ(s⁻¹)`.

## Main results

* `TauCeti.groupCohomology.coindConjResCoeff`: the coefficient map `Ψ ↦ s • Ψ(s⁻¹)`.
* `TauCeti.groupCohomology.coindIso_hom_comp_conjRes`: compatibility of Shapiro's
  isomorphism with conjugation and restriction.
-/

public section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

section Shapiro

variable {B : Type u} [Group B] (H : Subgroup G) (M : Rep.{u} k G) (β : B →* G) (s : G)

/-- The coefficient map `Ψ ↦ s • Ψ(s⁻¹)`, from `Coind_H^G Res_H M` to `M`, pulled back along a
homomorphism `β` with `s⁻¹ β(B) s ⊆ H`. Shapiro's isomorphism carries the map it induces to
`conjRes` (`coindIso_hom_comp_conjRes`). -/
noncomputable def coindConjResCoeff (h : ∀ b, s⁻¹ * β b * s ∈ H) :
    res β (coind H.subtype (res H.subtype M)) ⟶ res β M :=
  Rep.ofHom
    { toFun Ψ := M.ρ s (Ψ.val s⁻¹)
      map_add' Ψ Ψ' := by simp
      map_smul' c Ψ := by simp
      isIntertwining' b := by
        ext Ψ
        -- `Ψ` is `H`-equivariant, and `s⁻¹ β(b) = (s⁻¹ β(b) s) s⁻¹` with `s⁻¹ β(b) s ∈ H`.
        have hΨ := Ψ.property ⟨s⁻¹ * β b * s, h b⟩ s⁻¹
        simp only [Subgroup.coe_subtype, res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply]
          at hΨ
        simp only [LinearMap.coe_comp, Function.comp_apply, res_obj_ρ, MonoidHom.coe_comp,
          LinearMap.coe_mk, AddHom.coe_mk, Representation.coe_coind_apply]
        rw [show s⁻¹ * β b = s⁻¹ * β b * s * s⁻¹ by group, hΨ, ← mul_apply_eq_comp,
          ← map_mul, ← mul_apply_eq_comp, ← map_mul]
        congr 2
        group }

/-- `coindConjResCoeff` evaluates `Ψ` at `s⁻¹` and acts by `s`. -/
@[simp]
theorem coindConjResCoeff_hom_apply (h : ∀ b, s⁻¹ * β b * s ∈ H)
    (Ψ : coind H.subtype (res H.subtype M)) :
    (coindConjResCoeff H M β s h).hom Ψ = M.ρ s (Ψ.val s⁻¹) :=
  (rfl)

/-- **Shapiro's isomorphism carries conjugation and restriction to a coefficient map.** Shapiro's
isomorphism `Hⁿ(G, Coind_H^G Res_H M) ≅ Hⁿ(H, M)` followed by `conjRes` for `(H, β, s)` is the map
along `β` induced by `Ψ ↦ s • Ψ(s⁻¹)`: the inner automorphism by `s` absorbs the conjugation. -/
@[reassoc]
theorem coindIso_hom_comp_conjRes (h : ∀ b, s⁻¹ * β b * s ∈ H) (n : ℕ) :
    (coindIso (res H.subtype M) n).hom ≫ conjRes M H β s h n =
      map β (coindConjResCoeff H M β s h) n := by
  let C := (coindFunctor k H.subtype).obj (res H.subtype M)
  -- The inner automorphism `x ↦ s x s⁻¹` of `G`, with the action of `s⁻¹`, is trivial on
  -- `Hⁿ(G, C)`.
  have hφ (x : G) : (MulAut.conj s).toMonoidHom x = s⁻¹⁻¹ * x * s⁻¹ := by simp
  have hinner := map_eq_id_of_inner s⁻¹ _ hφ C (innerConjCoeff s⁻¹ _ hφ C)
    (innerConjCoeff_hom_apply _ _ hφ C) n
  rw [coindIso_hom, conjRes_def, ← map_comp, ← Category.id_comp (map _ _ n), ← hinner,
    ← map_comp]
  refine map_congr (MonoidHom.ext fun b ↦ by simp [mul_assoc]) ?_ n
  ext Ψ
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
    conjResCoeff_hom_toLinearMap, innerConjCoeff_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- The counit evaluates at `1` and `s⁻¹ • Ψ` is `x ↦ Ψ (x * s⁻¹)`, so both sides are
  -- `s • Ψ(s⁻¹)`.
  rw [Rep.resCoindAdjunction_counit_app_hom_apply, coindConjResCoeff_hom_apply]
  simp only [C, coindFunctor_obj, Rep.of_ρ, Representation.coe_coind_apply, one_mul]

end Shapiro

end TauCeti.groupCohomology
