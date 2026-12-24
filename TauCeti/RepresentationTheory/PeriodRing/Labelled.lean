/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.WeightSpace

/-!
# Labelled period spaces

Fix a representation over E and a label E → C over F. Take a weight space
for the diagonal action on C ⊗[F] V, project to C ⊗[E] V at the label,
then take the C-span. A group element may move the label. We use no action
on the tensor product over E.

For the cyclotomic character the convention is HT(χ_cyc) = +1. Thus a
Hodge–Tate space of weight m uses eigencharacter χ_cyc^m, or equivalently
invariants after the twist by −m. Its de Rham filtration index is −m.

See GaloisParametersForLAlgebraicRepresentations §5.2 and
Buzzard–Gee §2.4 (arXiv:1009.0785).
-/

public section

noncomputable section

open TensorProduct

namespace Representation

variable {F Γ V : Type*} [CommSemiring F] [Monoid Γ] [AddCommMonoid V] [Module F V]
  (C : Type*) [CommSemiring C] [Algebra F C] [MulSemiringAction Γ C] [SMulCommClass Γ F C]
  (χ : Γ →* Fˣ)

theorem periodAction_charTwist (ρ : Representation F Γ V) (g : Γ) (x : C ⊗[F] V) :
    (ρ.charTwist χ).periodAction C g x = (χ g : F) • ρ.periodAction C g x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [periodAction_tmul, periodAction_tmul, charTwist_apply_apply, tmul_smul, smul_tmul']
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

/-- The character space for the diagonal action consists of the periods
fixed after the inverse twist. -/
theorem weightSpace_periodRepresentation_eq_periodInvariants (ρ : Representation F Γ V) :
    (ρ.periodRepresentation C).weightSpace ((Units.coeHom F).comp χ) =
      (ρ.charTwist χ⁻¹).periodInvariants C F := by
  ext x
  rw [mem_weightSpace, mem_periodInvariants_iff]
  refine forall_congr' fun g ↦ ?_
  rw [periodRepresentation_apply, periodAction_charTwist, inv_apply,
    MonoidHom.comp_apply, Units.coeHom_apply, ← Units.smul_def, ← Units.smul_def,
    inv_smul_eq_iff]

variable {E : Type*} [CommSemiring E] [Algebra F E] [Algebra E C] [IsScalarTower F E C]
  [Module E V] [IsScalarTower F E V] (ρ : Representation E Γ V)

/-- The C-span of the projected eigenvectors. The E-algebra structure on C
specifies the label. For HT(χ_cyc) = +1, use χ = χ_cyc^m for weight m.
Test the eigencondition before projection, or take invariants after
twisting by −m. The corresponding filtration index is −m. -/
def labelledPeriodSpace : Submodule C (C ⊗[E] V) :=
  Submodule.span C (mapOfCompatibleSMul E F C C V ''
    (((ρ.restrictScalars F).periodRepresentation C).weightSpace
      ((Units.coeHom F).comp χ) : Set (C ⊗[F] V)))

/-- The description by invariants still takes place before projection. -/
theorem labelledPeriodSpace_eq_span_periodInvariants :
    ρ.labelledPeriodSpace C χ = Submodule.span C (mapOfCompatibleSMul E F C C V ''
      (((ρ.restrictScalars F).charTwist χ⁻¹).periodInvariants C F : Set (C ⊗[F] V))) := by
  rw [labelledPeriodSpace, weightSpace_periodRepresentation_eq_periodInvariants]

theorem labelledPeriodSpace_le_iff (U : Submodule C (C ⊗[E] V)) :
    ρ.labelledPeriodSpace C χ ≤ U ↔
      ∀ x : C ⊗[F] V, (∀ g : Γ, (ρ.restrictScalars F).periodAction C g x = (χ g : F) • x) →
        mapOfCompatibleSMul E F C C V x ∈ U := by
  rw [labelledPeriodSpace, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, SetLike.mem_coe, mem_weightSpace, periodRepresentation_apply,
    MonoidHom.comp_apply, Units.coeHom_apply, Set.mem_preimage]

theorem mapOfCompatibleSMul_mem_labelledPeriodSpace {x : C ⊗[F] V}
    (hx : ∀ g : Γ, (ρ.restrictScalars F).periodAction C g x = (χ g : F) • x) :
    mapOfCompatibleSMul E F C C V x ∈ ρ.labelledPeriodSpace C χ :=
  (ρ.labelledPeriodSpace_le_iff C χ _).mp le_rfl x hx

/-- A scalar action through χ fills the entire labelled space for χ. -/
theorem labelledPeriodSpace_eq_top_of_scalar (h : ∀ g v, ρ g v = (χ g : F) • v) :
    ρ.labelledPeriodSpace C χ = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    have hv : mapOfCompatibleSMul E F C C V (1 ⊗ₜ[F] v) ∈ ρ.labelledPeriodSpace C χ := by
      apply mapOfCompatibleSMul_mem_labelledPeriodSpace
      intro g
      rw [periodAction_tmul, smul_one, restrictScalars_apply, h, tmul_smul, smul_tmul']
    simpa only [mapOfCompatibleSMul_tmul, smul_tmul', smul_eq_mul, mul_one] using
      (ρ.labelledPeriodSpace C χ).smul_mem c hv
  | add x y hx hy => exact Submodule.add_mem _ hx hy

end Representation
