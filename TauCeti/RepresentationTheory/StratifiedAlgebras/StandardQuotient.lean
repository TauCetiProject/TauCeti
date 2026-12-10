/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Quotient
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Standard quotients of an ordered family of modules

For a family `P`, the standard quotient at `i` is the quotient of `P i` by the traces
of all `P j` for which `j ≤ i` fails. When the excluded modules are projective, this
quotient receives no nonzero maps from any of them. Every map from `P i` into a module
with that vanishing property factors uniquely through the standard quotient.

This is the trace-quotient construction of StratifiedAlgebras S0.2. It uses native
`ModuleCat` objects over an arbitrary ring, without finite generation or cover hypotheses.
The construction only needs a relation `≤`; its intended application is a preorder.
Pointwise isomorphisms of the family and surjective relabellings preserving the relevant
order comparisons preserve the standard quotients, compatibly with their projections.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w w'

variable {R : Type u} [Ring R] {I : Type w} [LE I]
  (P : I → ModuleCat.{v} R) (i : I)

/-- The sum of the traces in `P i` of the modules whose labels are not at most `i`. -/
@[expose]
noncomputable def standardKernel : Submodule R (P i) :=
  Module.traceFamily (fun j : {j // ¬j ≤ i} ↦ P j) (P i)

/-- The quotient by the traces of the excluded labels. -/
noncomputable abbrev standardQuotient : ModuleCat.{v} R :=
  Module.traceQuotient (fun j : {j // ¬j ≤ i} ↦ P j) (P i)

/-- The canonical projection onto the standard quotient. -/
@[expose]
noncomputable def standardQuotientπ : P i ⟶ standardQuotient P i :=
  Module.traceQuotientπ (fun j : {j // ¬j ≤ i} ↦ P j) (P i)

instance : Epi (standardQuotientπ P i) := by
  exact inferInstanceAs (Epi (Module.traceQuotientπ (fun j : {j // ¬j ≤ i} ↦ P j) (P i)))

/-- A map kills the standard kernel exactly when it kills every map from an excluded label. -/
theorem standardKernel_le_ker_iff {N : ModuleCat.{v} R} (g : P i ⟶ N) :
    standardKernel P i ≤ LinearMap.ker g.hom ↔
      ∀ j, ¬j ≤ i → ∀ f : P j ⟶ P i, f ≫ g = 0 := by
  simpa only [standardKernel, Subtype.forall] using
    Module.traceFamily_le_ker_iff (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N g

/-- Precomposition with the quotient projection identifies maps out of the standard quotient
with maps out of `P i`, when the target receives no maps from the excluded labels. -/
noncomputable def standardQuotientHomEquiv (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) :
    (standardQuotient P i ⟶ N) ≃+ (P i ⟶ N) :=
  Module.traceQuotientHomEquiv (fun j : {j // ¬j ≤ i} ↦ P j) (P i) N
    (fun j ↦ hN j j.property)

/-- The forward map of the universal property is precomposition with the projection. -/
@[simp]
theorem standardQuotientHomEquiv_apply (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0)
    (f : standardQuotient P i ⟶ N) :
    standardQuotientHomEquiv P i N hN f = standardQuotientπ P i ≫ f := by
  exact Module.traceQuotientHomEquiv_apply _ _ _ _ f

/-- The map supplied by the universal property factors the original map. -/
@[simp, reassoc]
theorem standardQuotientπ_comp_homEquiv_symm (N : ModuleCat.{v} R)
    (hN : ∀ j, ¬j ≤ i → ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    standardQuotientπ P i ≫ (standardQuotientHomEquiv P i N hN).symm g = g := by
  simpa only [standardQuotientHomEquiv_apply] using
    (standardQuotientHomEquiv P i N hN).apply_symm_apply g

/-- An excluded projective module has no nonzero map to the standard quotient. Projectivity
is required only of this excluded source, not of `P i` or the rest of the family. -/
theorem hom_standardQuotient_eq_zero (j : I) (hji : ¬j ≤ i)
    [Module.Projective R (P j)] (f : P j ⟶ standardQuotient P i) : f = 0 :=
  Module.hom_traceQuotient_eq_zero (fun j : {j // ¬j ≤ i} ↦ P j) (P i) ⟨j, hji⟩ f

/-- A surjective map whose kernel is the standard kernel presents the standard quotient. -/
noncomputable def standardQuotientIsoOfKerEq {N : ModuleCat.{v} R} (g : P i ⟶ N) [Epi g]
    (hg : LinearMap.ker g.hom = standardKernel P i) : standardQuotient P i ≅ N :=
  ((Submodule.quotEquivOfEq _ _ hg.symm).trans
    (g.hom.quotKerEquivOfSurjective ((ModuleCat.epi_iff_surjective g).1 inferInstance))).toModuleIso

/-- The quotient recognition isomorphism commutes with the given surjection. -/
@[simp, reassoc]
theorem standardQuotientπ_isoOfKerEq_hom {N : ModuleCat.{v} R} (g : P i ⟶ N) [Epi g]
    (hg : LinearMap.ker g.hom = standardKernel P i) :
    standardQuotientπ P i ≫ (standardQuotientIsoOfKerEq P i g hg).hom = g := by
  ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, standardQuotientπ,
    Module.traceQuotientπ_hom]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk g.hom
    ((ModuleCat.epi_iff_surjective g).1 inferInstance) x

variable {P i}

/-- Isomorphisms of the chosen modules carry the standard kernels onto each other. -/
theorem map_standardKernel {P' : I → ModuleCat.{v} R} (e : ∀ j, P j ≅ P' j) (i : I) :
    (standardKernel P i).map (e i).hom.hom = standardKernel P' i := by
  change (Module.traceFamily (fun j : {j // ¬j ≤ i} ↦ P j) (P i)).map _ = _
  rw [Module.map_traceFamily_iso]
  exact Module.traceFamily_congr _ _ (fun j : {j // ¬j ≤ i} ↦ e j)

/-- Pointwise isomorphisms of a family induce isomorphisms of its standard quotients. -/
noncomputable def standardQuotientIso {P' : I → ModuleCat.{v} R}
    (e : ∀ j, P j ≅ P' j) (i : I) : standardQuotient P i ≅ standardQuotient P' i :=
  (Submodule.Quotient.equiv _ _ (e i).toLinearEquiv (map_standardKernel e i)).toModuleIso

/-- The standard quotient comparison is induced by the selected isomorphism at the label. -/
@[simp, reassoc]
theorem standardQuotientπ_iso_hom {P' : I → ModuleCat.{v} R}
    (e : ∀ j, P j ≅ P' j) (i : I) :
    standardQuotientπ P i ≫ (standardQuotientIso e i).hom =
      (e i).hom ≫ standardQuotientπ P' i := by
  ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, standardQuotientπ,
    Module.traceQuotientπ_hom]
  rfl

variable {J : Type w'} [LE J]

/-- A surjective relabelling preserving comparison with the chosen label does not change the
standard kernel. An order isomorphism supplies these hypotheses, but repeated labels are allowed. -/
theorem standardKernel_comp_of_surjective (e : J → I) (he : Function.Surjective e)
    (P : I → ModuleCat.{v} R) (i : J) (hi : ∀ j, e j ≤ e i ↔ j ≤ i) :
    standardKernel (P ∘ e) i = standardKernel P (e i) := by
  let e' : {j : J // ¬j ≤ i} → {j : I // ¬j ≤ e i} :=
    fun j ↦ ⟨e j, fun h ↦ j.property ((hi j).1 h)⟩
  have he' : Function.Surjective e' := by
    rintro ⟨j, hj⟩
    obtain ⟨k, rfl⟩ := he j
    exact ⟨⟨k, fun h ↦ hj ((hi k).2 h)⟩, rfl⟩
  simpa only [standardKernel, Function.comp_def, e'] using
    Module.traceFamily_comp_of_surjective
      (fun j : {j : I // ¬j ≤ e i} ↦ P j) (P (e i)) e' he'

/-- A surjective relabelling preserving comparison with the chosen label preserves its standard
quotient. In particular, the construction is invariant under order isomorphisms. -/
noncomputable def standardQuotientReindexIso (e : J → I) (he : Function.Surjective e)
    (P : I → ModuleCat.{v} R) (i : J) (hi : ∀ j, e j ≤ e i ↔ j ≤ i) :
    standardQuotient (P ∘ e) i ≅ standardQuotient P (e i) :=
  (Submodule.quotEquivOfEq _ _ (standardKernel_comp_of_surjective e he P i hi)).toModuleIso

/-- The reindexing comparison commutes with the quotient projection. -/
@[simp, reassoc]
theorem standardQuotientπ_reindexIso_hom (e : J → I) (he : Function.Surjective e)
    (P : I → ModuleCat.{v} R) (i : J) (hi : ∀ j, e j ≤ e i ↔ j ≤ i) :
    standardQuotientπ (P ∘ e) i ≫ (standardQuotientReindexIso e he P i hi).hom =
      standardQuotientπ P (e i) := by
  ext x
  simp only [Function.comp_def, ModuleCat.hom_comp, LinearMap.comp_apply, standardQuotientπ,
    Module.traceQuotientπ_hom]
  rfl

end TauCeti.StratifiedAlgebras
