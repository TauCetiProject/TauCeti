/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Algebra.Regular.SMul

/-!
# Covariant functions and subrepresentations

For an action of a group on a domain, a covariant function transforms by a scalar factor and
a representation. Its value span is invariant. Restricting the codomain to a subrepresentation
containing its values preserves covariance.
-/

public section

namespace Representation

variable {R G X V : Type*}

section Covariance

variable [Semiring R] [AddCommMonoid V] [Module R V] [Monoid G] [MulAction G X]

/-- A function is covariant if it satisfies `F (g • x) = factor g x • ρ g (F x)`. -/
def IsCovariant (ρ : Representation R G V) (factor : G → X → R) (F : X → V) : Prop :=
  ∀ g x, F (g • x) = factor g x • ρ g (F x)

/-- The pointwise transformation law for a covariant function. -/
theorem isCovariant_iff {ρ : Representation R G V} {factor : G → X → R} {F : X → V} :
    ρ.IsCovariant factor F ↔ ∀ g x, F (g • x) = factor g x • ρ g (F x) := Iff.rfl

/-- Codomain restriction to a subrepresentation preserves and reflects covariance. -/
@[simp↓]
theorem _root_.Subrepresentation.isCovariant_codRestrict_iff {ρ : Representation R G V}
    (S : Subrepresentation ρ)
    {factor : G → X → R} {F : X → V} (hF : ∀ x, F x ∈ S.toSubmodule) :
    S.toRepresentation.IsCovariant factor (Set.codRestrict F S.toSubmodule hF) ↔
      ρ.IsCovariant factor F := by
  simp only [isCovariant_iff, ← Subtype.coe_inj, Submodule.coe_smul,
    Subrepresentation.coe_toRepresentation_apply, Set.val_codRestrict_apply]

end Covariance

section Eigenspace

variable [CommRing R] [AddCommGroup V] [Module R V] [Monoid G] [MulAction G X]

/-- At a fixed point, the value of a covariant function lies in the eigenspace
for the inverse of the scalar factor. -/
theorem IsCovariant.mem_eigenspace {ρ : Representation R G V} {z : G} {ε : R}
    {factor : G → X → R} {F : X → V} (hF : ρ.IsCovariant factor F)
    {x : X} (hzX : z • x = x) (hε : ε * factor z x = 1) :
    F x ∈ Module.End.eigenspace (ρ z) ε := by
  rw [Module.End.mem_eigenspace_iff]
  have h := (isCovariant_iff.mp hF) z x
  rw [hzX] at h
  simpa only [smul_smul, hε, one_smul] using (congrArg (ε • ·) h).symm

end Eigenspace

section Span

variable [Semiring R] [AddCommMonoid V] [Module R V] [Group G] [MulAction G X]

/-- The span of the values of a covariant function is invariant under the representation. -/
theorem IsCovariant.span_range_le_comap {ρ : Representation R G V} {factor : G → X → R}
    {F : X → V} (hF : ρ.IsCovariant factor F) (g : G) :
    Submodule.span R (Set.range F) ≤ (Submodule.span R (Set.range F)).comap (ρ g) := by
  rw [Submodule.span_le, Set.range_subset_iff]
  intro x
  have h := congrArg (ρ g) ((isCovariant_iff.mp hF) g⁻¹ (g • x))
  rw [inv_smul_smul, LinearMap.map_smul, ρ.self_inv_apply] at h
  rw [SetLike.mem_coe, Submodule.mem_comap, h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g • x, rfl⟩)

end Span

variable [CommRing R] [AddCommGroup V] [Module R V] [Group G]

/-- If multiplication by `2` is injective, a function with values in the `ε`-eigenspace
of `ρ z` vanishes when `ρ z = -ε • 1`. -/
theorem eq_zero_of_eq_neg_smul_one {ρ : Representation R G V} {z : G} {ε : R}
    {F : X → V} (h2 : IsSMulRegular V (2 : R))
    (hF : ∀ x, F x ∈ Module.End.eigenspace (ρ z) ε) (hwrong : ρ z = -ε • 1) :
    F = 0 := by
  funext x
  have hpos := Module.End.mem_eigenspace_iff.mp (hF x)
  have hneg : ρ z (F x) = -(ε • F x) := by simp [hwrong]
  have hzero := h2.eq_zero_of_eq_neg
    (hneg.trans (congrArg Neg.neg hpos.symm))
  simpa only [ρ.inv_self_apply, map_zero, Pi.zero_apply] using congrArg (ρ z⁻¹) hzero

end Representation
