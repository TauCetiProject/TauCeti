/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual

/-!
# The Pontryagin dual of a quotient

Precomposition with the quotient map identifies the dual of a group quotient by a normal
subgroup with the annihilator of that subgroup. The quotient need not be Hausdorff and the
subgroup need not be closed. Continuity of the inverse follows by descending joint evaluation
through the open quotient map on the second coordinate.

## References

* W. Rudin, *Fourier Analysis on Groups*, Theorem 2.1.2.
-/

public section

noncomputable section

namespace PontryaginDual

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [LocallyCompactPair G Circle]

/-- The dual of a quotient by a normal subgroup is the subgroup of characters that are trivial
on it. This does not require a closed subgroup or a Hausdorff quotient. -/
def quotientEquivAnnihilator (H : Subgroup G) [H.Normal] :
    PontryaginDual (G ⧸ H) ≃ₜ* H.pontryaginAnnihilator where
  toFun χ := ⟨map (Subgroup.quotientMkContinuousMonoidHom H) χ,
    Subgroup.mem_pontryaginAnnihilator.mpr fun x hx ↦ by
      have hx' : x ∈ (Subgroup.quotientMkContinuousMonoidHom H).ker := by
        rw [Subgroup.ker_quotientMkContinuousMonoidHom]
        exact hx
      have hq : Subgroup.quotientMkContinuousMonoidHom H x = 1 := by
        simpa only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass] using
          MonoidHom.mem_ker.mp hx'
      rw [map_apply, hq]
      exact _root_.map_one χ⟩
  invFun χ := ContinuousMonoidHom.quotientLift χ.val H fun x hx ↦
    MonoidHom.mem_ker.mpr (Subgroup.mem_pontryaginAnnihilator.mp χ.property x hx)
  left_inv χ := by
    refine (ContinuousMonoidHom.quotientLift_unique _ H _ χ ?_).symm
    intro x
    change χ (x : G ⧸ H) = map (Subgroup.quotientMkContinuousMonoidHom H) χ x
    simpa only [Subgroup.quotientMkContinuousMonoidHom_apply] using
      (map_apply (Subgroup.quotientMkContinuousMonoidHom H) χ x).symm
  right_inv χ := by
    apply Subtype.ext
    exact ContinuousMonoidHom.quotientLift_comp_quotientMk χ.val H _
  map_mul' χ ψ := by
    apply Subtype.ext
    ext x
    simp
  continuous_toFun := (map (Subgroup.quotientMkContinuousMonoidHom H)).continuous.subtype_mk _
  continuous_invFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    rw [← (IsOpenQuotientMap.id.prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := H))).continuous_comp_iff]
    have he : Continuous fun p : H.pontryaginAnnihilator × G ↦
        (p.1 : PontryaginDual G) p.2 :=
      (continuous_eval (F := G →ₜ* Circle)).comp
        (continuous_subtypeVal.prodMap continuous_id)
    apply he.congr
    intro p
    exact (ContinuousMonoidHom.quotientLift_mk _ _ _ _).symm

/-- Precomposition with the quotient map is the inclusion of the annihilator under the dual
quotient isomorphism. -/
@[simp]
theorem quotientEquivAnnihilator_apply_coe (H : Subgroup G) [H.Normal]
    (χ : PontryaginDual (G ⧸ H)) :
    (quotientEquivAnnihilator H χ : PontryaginDual G) =
      map (Subgroup.quotientMkContinuousMonoidHom H) χ := (rfl)

/-- The quotient character corresponding to an annihilator character evaluates on a coset by
evaluating that character on a representative. -/
@[simp]
theorem quotientEquivAnnihilator_symm_apply_mk (H : Subgroup G) [H.Normal]
    (χ : H.pontryaginAnnihilator) (x : G) :
    (quotientEquivAnnihilator H).symm χ (x : G ⧸ H) = χ.val x :=
  ContinuousMonoidHom.quotientLift_mk _ _ _ _

end PontryaginDual
