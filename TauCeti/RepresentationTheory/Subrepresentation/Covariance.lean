/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Covariant functions and subrepresentations

For an action of a group on a domain, a covariant function transforms by a scalar factor and
a representation. Its value span is invariant. Restricting the codomain to a subrepresentation
containing its values preserves covariance.
-/

public section

namespace Representation

variable {G X V : Type*} [AddCommGroup V] [Module ℂ V]

section Monoid

variable [Monoid G] [MulAction G X]

/-- A function is covariant if it satisfies `F (g • x) = factor g x • ρ g (F x)`. -/
def IsCovariant (ρ : Representation ℂ G V) (factor : G → X → ℂ) (F : X → V) : Prop :=
  ∀ g x, F (g • x) = factor g x • ρ g (F x)

/-- The pointwise transformation law for a covariant function. -/
theorem isCovariant_iff {ρ : Representation ℂ G V} {factor : G → X → ℂ} {F : X → V} :
    ρ.IsCovariant factor F ↔ ∀ g x, F (g • x) = factor g x • ρ g (F x) := Iff.rfl

/-- Codomain restriction to a subrepresentation preserves and reflects covariance. -/
theorem isCovariant_codRestrict_iff {ρ : Representation ℂ G V} (S : Subrepresentation ρ)
    {factor : G → X → ℂ} {F : X → V} (hF : ∀ x, F x ∈ S.toSubmodule) :
    S.toRepresentation.IsCovariant factor (Set.codRestrict F S.toSubmodule hF) ↔
      ρ.IsCovariant factor F := by
  simp only [isCovariant_iff, ← Subtype.coe_inj, Submodule.coe_smul,
    Subrepresentation.coe_toRepresentation_apply, Set.val_codRestrict_apply]

/-- Including a covariant function from a subrepresentation preserves covariance. -/
theorem isCovariant_subtype_val_comp {ρ : Representation ℂ G V} (S : Subrepresentation ρ)
    {factor : G → X → ℂ} {F : X → S.toSubmodule}
    (hF : S.toRepresentation.IsCovariant factor F) :
    ρ.IsCovariant factor (Subtype.val ∘ F) := by
  rw [isCovariant_iff] at hF ⊢
  intro g x
  simpa only [Function.comp_apply, Submodule.coe_smul, Subrepresentation.coe_toRepresentation_apply]
    using congrArg Subtype.val (hF g x)

/-- At a fixed point of an element with scalar factor `ε`, the value of a covariant function
lies in its `ε`-eigenspace if `ε * ε = 1`. -/
theorem IsCovariant.mem_eigenspace {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    {factor : G → X → ℂ} {F : X → V} (hF : ρ.IsCovariant factor F)
    (hε : ε * ε = 1) {x : X} (hzX : z • x = x) (hzFactor : factor z x = ε) :
    F x ∈ Module.End.eigenspace (ρ z) ε := by
  rw [Module.End.mem_eigenspace_iff]
  have h := (isCovariant_iff.mp hF) z x
  rw [hzX, hzFactor] at h
  simpa only [smul_smul, hε, one_smul] using (congrArg (ε • ·) h).symm

end Monoid

variable [Group G]

section MulAction

variable [MulAction G X]

/-- The span of the values of a covariant function is invariant under the representation. -/
theorem IsCovariant.span_range_le_comap {ρ : Representation ℂ G V} {factor : G → X → ℂ}
    {F : X → V} (hF : ρ.IsCovariant factor F) (g : G) :
    Submodule.span ℂ (Set.range F) ≤ (Submodule.span ℂ (Set.range F)).comap (ρ g) := by
  rw [Submodule.span_le, Set.range_subset_iff]
  intro x
  have h := congrArg (ρ g) ((isCovariant_iff.mp hF) g⁻¹ (g • x))
  rw [inv_smul_smul, LinearMap.map_smul, ρ.self_inv_apply] at h
  rw [SetLike.mem_coe, Submodule.mem_comap, h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g • x, rfl⟩)

end MulAction

/-- A function with values in the `ε`-eigenspace of `ρ z` vanishes if `ρ z = -ε • 1`. -/
theorem eq_zero_of_eq_neg_smul_one {ρ : Representation ℂ G V} {z : G} {ε : ℂ}
    {F : X → V} (hF : ∀ x, F x ∈ Module.End.eigenspace (ρ z) ε) (hwrong : ρ z = -ε • 1) :
    F = 0 := by
  funext x
  have hpos := Module.End.mem_eigenspace_iff.mp (hF x)
  have hneg : ρ z (F x) = -(ε • F x) := by simp [hwrong]
  have htwo : (2 : ℂ) • ρ z (F x) = 0 := by
    rw [two_smul]
    exact (congrArg₂ (· + ·) hpos hneg).trans (add_neg_cancel _)
  have hzero := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  simpa only [ρ.inv_self_apply, map_zero, Pi.zero_apply] using congrArg (ρ z⁻¹) hzero

end Representation
