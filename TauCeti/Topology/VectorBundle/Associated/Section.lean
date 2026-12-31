/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Section
public import TauCeti.Topology.VectorBundle.Associated.Basic

/-!
# Additivity of the representing function of a section

For a linear representation `F` of `G`, the sections of the associated bundle `P ×_G F` and the
functions `u` on the total space of `P` with `u(p • g) = g⁻¹ • u(p)` are both vector spaces. This
file records that the correspondence between them (`TauCeti.AssociatedBundle.sectionFunction`) is
additive. It also commutes with every scalar action commuting with the action of `G`, for a fibre
which need not be a vector space (`TauCeti.AssociatedBundle.sectionFunction_const_smul`).

## Main results

* `TauCeti.AssociatedBundle.sectionFunction_add`: the representing function of a sum of sections.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, §10.12 (sections of associated bundles).
-/

public section

open Bundle

namespace TauCeti.AssociatedBundle

variable {𝕜 B G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [DistribMulAction G F] [ContinuousSMul G F]

/-- The representing function of a sum of sections is the sum of the representing functions. -/
@[simp]
theorem sectionFunction_add (σ τ : ∀ b, AssociatedBundle G P F b) (p : TotalSpace G P) :
    sectionFunction (σ + τ) p = sectionFunction σ p + sectionFunction τ p := by
  obtain ⟨b, p⟩ := p
  rw [sectionFunction_eq_iff, mk_add, mk_sectionFunction, mk_sectionFunction, Pi.add_apply]

end TauCeti.AssociatedBundle
