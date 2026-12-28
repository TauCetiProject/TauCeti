/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Twist
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Labelled period spaces

Fix a representation over E and a label E → C over F. Take a weight space
for the diagonal action on C ⊗[F] V, project to C ⊗[E] V at the label,
then take the C-span. A group element may move the label. We use no action
on the tensor product over E.

For the cyclotomic character the convention is HT(χ_cyc) = +1. Thus a
Hodge–Tate space of weight m uses eigencharacter χ_cyc^m, or equivalently
invariants after the twist by −m. Its de Rham filtration index is −m.

The labelled spaces are functorial for intertwining maps. A representation
equivalence over E carries the labelled space onto the labelled space
for the same character and label.

See K. Buzzard and T. Gee, *The conjectural connections between automorphic
representations and Galois representations*, §2.4 (arXiv:1009.0785).
-/

public section

noncomputable section

open TensorProduct

namespace Representation

variable {F Γ V : Type*} [CommSemiring F] [Monoid Γ] [AddCommMonoid V] [Module F V]
  (C : Type*) [CommSemiring C] [Algebra F C] [MulSemiringAction Γ C] [SMulCommClass Γ F C]
  (χ : Γ →* F)

variable {E : Type*} [CommSemiring E] [Algebra F E] [Algebra E C] [IsScalarTower F E C]
  [Module E V] [IsScalarTower F E V] (ρ : Representation E Γ V)

/-- The C-span in `C ⊗[E] V` of the images of vectors in `C ⊗[F] V` on which the
diagonal action is through the character χ. The E-algebra structure on C
specifies the label. For HT(χ_cyc) = +1, use χ = χ_cyc^m for weight m.
Test the eigencondition before projection, or take invariants after
twisting by −m. The corresponding filtration index is −m. -/
def labeledPeriodSpace : Submodule C (C ⊗[E] V) :=
  Submodule.span C (mapOfCompatibleSMul E F C C V ''
    (((ρ.restrictScalars F).periodRepresentation C).weightSpace χ : Set (C ⊗[F] V)))

theorem labeledPeriodSpace_def :
    ρ.labeledPeriodSpace C χ = Submodule.span C (mapOfCompatibleSMul E F C C V ''
      (((ρ.restrictScalars F).periodRepresentation C).weightSpace χ : Set (C ⊗[F] V))) :=
  (rfl)

/-- A vector lies in the labeled space precisely when it is a finite linear combination
of projections of eigenvectors for the diagonal action. -/
theorem mem_labeledPeriodSpace_iff (x : C ⊗[E] V) :
    x ∈ ρ.labeledPeriodSpace C χ ↔
      ∃ l ∈ Finsupp.supported C C
        (((ρ.restrictScalars F).periodRepresentation C).weightSpace χ : Set (C ⊗[F] V)),
        Finsupp.linearCombination C (mapOfCompatibleSMul E F C C V) l = x := by
  rw [labeledPeriodSpace_def, Finsupp.mem_span_image_iff_linearCombination]

/-- The labelled period space for χ is the C-span of the images in `C ⊗[E] V` of the
period invariants of the twist by χ⁻¹. Take these invariants in `C ⊗[F] V` before
projecting to the label. For Hodge–Tate weight m this is the twist by −m, since
HT(χ_cyc) = +1. -/
theorem labeledPeriodSpace_eq_span_periodInvariants_charTwist_inv (χ : Γ →* Fˣ) :
    ρ.labeledPeriodSpace C ((Units.coeHom F).comp χ) =
      Submodule.span C (mapOfCompatibleSMul E F C C V ''
        (((ρ.restrictScalars F).charTwist χ⁻¹).periodInvariants C F : Set (C ⊗[F] V))) := by
  rw [labeledPeriodSpace_def, weightSpace_periodRepresentation_eq_periodInvariants_charTwist_inv]

/-- A submodule contains the labelled space exactly when it contains every projected
χ-eigenvector for the diagonal period action. -/
theorem labeledPeriodSpace_le_iff (U : Submodule C (C ⊗[E] V)) :
    ρ.labeledPeriodSpace C χ ≤ U ↔
      ∀ x : C ⊗[F] V, (∀ g : Γ, (ρ.restrictScalars F).periodAction C g x = χ g • x) →
        mapOfCompatibleSMul E F C C V x ∈ U := by
  rw [labeledPeriodSpace_def, Submodule.span_image_le_iff]
  simp only [SetLike.mem_coe, mem_weightSpace, periodRepresentation_apply]

/-- A χ-eigenvector for the period action projects into the labelled space. -/
theorem mapOfCompatibleSMul_mem_labeledPeriodSpace {x : C ⊗[F] V}
    (hx : ∀ g : Γ, (ρ.restrictScalars F).periodAction C g x = χ g • x) :
    mapOfCompatibleSMul E F C C V x ∈ ρ.labeledPeriodSpace C χ :=
  (ρ.labeledPeriodSpace_le_iff C χ _).mp le_rfl x hx

/-- A scalar action through χ fills the entire labelled space for χ. -/
theorem labeledPeriodSpace_eq_top_of_scalar (h : ∀ g v, ρ g v = χ g • v) :
    ρ.labeledPeriodSpace C χ = ⊤ := by
  rw [← top_le_iff, ← TauCeti.span_one_tmul_eq_top (R := E) (A := C) (X := (id : V → V))
    (by simp), Submodule.span_le, Set.range_subset_iff]
  intro v
  have hv : mapOfCompatibleSMul E F C C V (1 ⊗ₜ[F] v) ∈ ρ.labeledPeriodSpace C χ := by
    apply mapOfCompatibleSMul_mem_labeledPeriodSpace
    intro g
    rw [periodAction_tmul, smul_one, restrictScalars_apply, h, tmul_smul, smul_tmul']
  simpa only [mapOfCompatibleSMul_tmul, id_eq, SetLike.mem_coe] using hv

variable {W : Type*} [AddCommMonoid W] [Module F W] [Module E W] [IsScalarTower F E W]
  {ρ} {σ : Representation E Γ W}

/-- The scalar extension of an intertwining map carries the labelled period space into
the space with the same character and label. -/
theorem IntertwiningMap.labeledPeriodSpace_le_comap (f : ρ.IntertwiningMap σ) :
    ρ.labeledPeriodSpace C χ ≤
      (σ.labeledPeriodSpace C χ).comap (f.toLinearMap.baseChange C) := by
  let f₀ : (ρ.restrictScalars F).IntertwiningMap (σ.restrictScalars F) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (f.toLinearMap.restrictScalars F)
      fun g v ↦ by
        rw [Representation.restrictScalars_apply, Representation.restrictScalars_apply]
        exact f.isIntertwining ρ σ g v
  have hmap : (f.toLinearMap.baseChange C).comp (mapOfCompatibleSMul E F C C V) =
      (mapOfCompatibleSMul E F C C W).comp (f₀.toLinearMap.baseChange C) := by
    ext v
    simp [f₀]
  rw [labeledPeriodSpace_le_iff]
  intro x hx
  rw [Submodule.mem_comap, ← LinearMap.comp_apply, hmap, LinearMap.comp_apply]
  apply mapOfCompatibleSMul_mem_labeledPeriodSpace
  intro g
  rw [periodAction_baseChange f₀, hx, LinearMap.map_smul_of_tower]

/-- A representation equivalence identifies the labelled period spaces after scalar
extension along the given label. -/
theorem Equiv.map_labeledPeriodSpace (e : ρ.Equiv σ) :
    (ρ.labeledPeriodSpace C χ).map (e.toLinearEquiv.toLinearMap.baseChange C) =
      σ.labeledPeriodSpace C χ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr
    (e.toIntertwiningMap.labeledPeriodSpace_le_comap C χ)) ?_
  rw [← LinearEquiv.coe_baseChange, Submodule.map_equiv_eq_comap_symm,
    ← LinearEquiv.baseChange_symm, LinearEquiv.coe_baseChange]
  exact e.symm.toIntertwiningMap.labeledPeriodSpace_le_comap C χ

end Representation
