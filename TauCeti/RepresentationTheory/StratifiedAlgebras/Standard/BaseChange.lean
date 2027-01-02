/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.BaseChange
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Basic

/-!
# Standard quotients under flat base change

For a fixed label `i`, the standard quotient kills the traces of the modules at labels
`j` with `¬j ≤ i`. Only these excluded modules need to be finitely presented for
`CentralBaseChange.submodule_traceFamily` to identify the new standard kernel.
The resulting comparison of standard quotients respects their projections.

In particular this compares the quotients of a family of finite projectives after
a field extension. Whether the extended family still consists of projective covers
of individual simple modules is a separate question.
-/

public section

open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra

namespace TauCeti.StratifiedAlgebras

attribute [local instance low] CentralBaseChange.module

universe u v w

variable (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
  {A : Type u} [Ring A] [Algebra R A] {I : Type w} [LE I] (P : I → ModuleCat.{v} A) (i : I)
  [∀ j : {j // ¬j ≤ i}, Module.FinitePresentation A (P j)]

local notation "Pₛ" => (fun j ↦ ModuleCat.of (S ⊗[R] A) (S ⊗[R] P j))

/-- The standard kernel of the extended family is the image of the original standard
kernel under flat base change. -/
theorem submodule_standardKernel :
    CentralBaseChange.submodule (A := R) S (standardKernel P i) = standardKernel Pₛ i := by
  rw [standardKernel_def, standardKernel_def]
  exact CentralBaseChange.submodule_traceFamily (R := R) (A := A) S
    (fun j : {j // ¬j ≤ i} ↦ ↥(P j)) (P i)

/-- The standard quotient of the extended family identifies canonically with the
extension of the standard quotient. -/
noncomputable def standardQuotientBaseChangeIso :
    standardQuotient Pₛ i ≅ ModuleCat.of (S ⊗[R] A) (S ⊗[R] standardQuotient P i) := by
  let π := (standardQuotientπ P i).hom
  let g := ModuleCat.ofHom (CentralBaseChange.map (A := R) S π)
  have hπ := (ModuleCat.epi_iff_surjective (standardQuotientπ P i)).mp inferInstance
  haveI : Epi g := (ModuleCat.epi_iff_surjective g).mpr (CentralBaseChange.map_surjective S hπ)
  refine standardQuotientIsoOfKerEq Pₛ i g ?_
  have he := CentralBaseChange.map_exact (A := R) S (LinearMap.exact_subtype_ker_map π) hπ
  rw [← submodule_standardKernel R S P i, ← ker_standardQuotientπ,
    CentralBaseChange.submodule_def]
  exact he.linearMap_ker_eq

/-- Under the comparison, the new projection is the scalar extension of the old one. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardQuotientBaseChangeIso_hom :
    standardQuotientπ Pₛ i ≫ (standardQuotientBaseChangeIso R S P i).hom =
      ModuleCat.ofHom (CentralBaseChange.map (A := R) S (standardQuotientπ P i).hom) := by
  simp only [standardQuotientBaseChangeIso, standardQuotientπ_standardQuotientIsoOfKerEq_hom]

/-- The comparison sends the class of `s ⊗ x` to `s` tensored with the class of `x`. -/
@[simp↓]
theorem standardQuotientBaseChangeIso_hom_π_tmul (s : S) (x : P i) :
    (standardQuotientBaseChangeIso R S P i).hom (standardQuotientπ Pₛ i (s ⊗ₜ[R] x)) =
      s ⊗ₜ[R] standardQuotientπ P i x := by
  rw [← ModuleCat.comp_apply, standardQuotientπ_standardQuotientBaseChangeIso_hom,
    ModuleCat.ofHom_apply, CentralBaseChange.map_tmul]

/-- The inverse sends a tensor of a class to the class of the tensor. -/
@[simp↓]
theorem standardQuotientBaseChangeIso_inv_tmul_π (s : S) (x : P i) :
    (standardQuotientBaseChangeIso R S P i).inv (s ⊗ₜ[R] standardQuotientπ P i x) =
      standardQuotientπ Pₛ i (s ⊗ₜ[R] x) := by
  rw [← standardQuotientBaseChangeIso_hom_π_tmul, ModuleCat.inv_hom_apply]

end TauCeti.StratifiedAlgebras
