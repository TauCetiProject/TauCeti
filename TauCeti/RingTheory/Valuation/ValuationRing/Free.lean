/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Finite torsion-free modules over valuation rings

Over a valuation ring, finitely generated torsion-free modules are free
(`Module.free_of_finite_of_isTorsionFree_of_valuationRing`), as are finitely generated submodules
of torsion-free modules (`Submodule.free_of_fg_of_valuationRing`). These results are useful
for studying Fitting ideals over valuation rings. Consequently the torsion submodule of a finitely
generated module is a direct summand, hence finitely generated
(`Submodule.finite_torsion_of_valuationRing`).
More generally, the kernel of a linear map from a finitely generated module to a torsion-free
module is a direct summand (`LinearMap.isComplemented_ker_of_valuationRing`).
-/

public section

variable {R M : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
  [AddCommMonoid M] [Module R M]

/-- A finitely generated torsion-free module over a valuation ring is free
(Stacks, Tags 0539 and 00NZ). -/
instance (priority := 100) Module.free_of_finite_of_isTorsionFree_of_valuationRing
    [Module.Finite R M] [Module.IsTorsionFree R M] : Module.Free R M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  exact Module.free_of_flat_of_isLocalRing

/-- A finitely generated submodule of a torsion-free module over a valuation ring is free.
In particular, the ambient module can be free of any rank (cf. Stacks, Tag 0ASU). -/
theorem Submodule.free_of_fg_of_valuationRing [Module.IsTorsionFree R M] {S : Submodule R M}
    (hS : S.FG) : Module.Free R S := by
  have : Module.Finite R S := Module.Finite.of_fg hS
  infer_instance

example [Module.Free R M] (S : Submodule R M) (hS : S.FG) : Module.Free R S :=
  Submodule.free_of_fg_of_valuationRing hS

/-- Over a valuation ring, the kernel of a linear map from a finitely generated module to a
torsion-free module is a direct summand: the range is finitely generated and torsion-free, hence
free. -/
theorem LinearMap.isComplemented_ker_of_valuationRing {N P : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]
    (f : N →ₗ[R] P) : IsComplemented (LinearMap.ker f) := by
  have : Module.Free R (LinearMap.range f) :=
    Submodule.free_of_fg_of_valuationRing (LinearMap.range_eq_map f ▸ Module.Finite.fg_top.map f)
  simpa using isComplemented_ker_of_surjective f.rangeRestrict f.surjective_rangeRestrict

/-- Over a valuation ring, the torsion submodule of a finitely generated module is finitely
generated: the quotient by it is finitely generated and torsion-free, hence free, so the torsion
submodule is a direct summand. -/
instance Submodule.finite_torsion_of_valuationRing {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] : Module.Finite R (Submodule.torsion R N) := by
  let T := Submodule.torsion R N
  -- A section `s` of `N → N ⧸ T` gives the projection `y ↦ y - s (T.mkQ y)` of `N` onto `T`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let q : N →ₗ[R] T := (LinearMap.id - s ∘ₗ T.mkQ).codRestrict T fun y ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [sub_eq_zero] using (LinearMap.congr_fun hs (T.mkQ y)).symm
  exact .of_surjective q fun t ↦ ⟨t, Subtype.ext <| by
    simp [q, (Submodule.Quotient.mk_eq_zero T).mpr t.property]⟩

/-- Over a valuation ring, the intersection of two finitely generated submodules `S` and `T` of a
torsion-free module is finitely generated: it is the kernel of the surjection from `S` onto
`(S ⊔ T) ⧸ T`, which is finitely presented because `S ⊔ T` is free. -/
theorem Submodule.FG.inf_of_valuationRing {N : Type*} [AddCommGroup N] [Module R N]
    [Module.IsTorsionFree R N] {S T : Submodule R N} (hS : S.FG) (hT : T.FG) : (S ⊓ T).FG := by
  have : Module.Free R ↥(S ⊔ T) := free_of_fg_of_valuationRing (hS.sup hT)
  have : Module.Finite R ↥(S ⊔ T) := .of_fg (hS.sup hT)
  have := Module.finitePresentation_of_projective R ↥(S ⊔ T)
  have : Module.Finite R S := .of_fg hS
  let T' := T.comap (S ⊔ T).subtype
  have hT' : T'.FG := fg_of_fg_map_injective _ (S ⊔ T).injective_subtype <| by
    rwa [map_comap_subtype, inf_eq_right.2 le_sup_right]
  have := Module.FinitePresentation.quotient hT'
  let f : S →ₗ[R] (↥(S ⊔ T) ⧸ T') := T'.mkQ ∘ₗ inclusion le_sup_left
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := T'.mkQ_surjective y
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hx
    refine ⟨⟨s, hs⟩, (Submodule.Quotient.eq T').2 ?_⟩
    simpa [T'] using T.neg_mem ht
  have hker : LinearMap.ker f = T.comap S.subtype := by
    ext x
    simp [f, T']
  have := Module.FinitePresentation.fg_ker f hf
  rw [hker] at this
  simpa [map_comap_subtype, inf_comm] using this.map S.subtype

/-- Over a valuation ring, for finitely generated submodules `S` and `T` of a torsion-free module,
the quotient `S ⧸ (S ⊓ T)` is finitely presented. -/
theorem Submodule.finitePresentation_quotient_comap_subtype_of_valuationRing {N : Type*}
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] {S T : Submodule R N} (hS : S.FG)
    (hT : T.FG) : Module.FinitePresentation R (S ⧸ T.comap S.subtype) := by
  have : Module.Free R S := free_of_fg_of_valuationRing hS
  have : Module.Finite R S := .of_fg hS
  have := Module.finitePresentation_of_projective R S
  refine Module.FinitePresentation.quotient (fg_of_fg_map_injective _ S.injective_subtype ?_)
  rw [map_comap_subtype]
  exact hS.inf_of_valuationRing hT
