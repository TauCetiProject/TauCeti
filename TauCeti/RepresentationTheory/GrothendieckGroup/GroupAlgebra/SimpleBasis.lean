/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfModule

/-!
# Exhaustive simple families from irreducible representations

A classification of irreducible representations gives an exhaustive family of simple
group-algebra modules. This bridge lets simple-class bases use representation classifications
without repeating the transport from a module to its associated representation.

Conversely, an exhaustive family of pairwise non-isomorphic simple modules `S i` gives a complete
family of pairwise inequivalent irreducible representations `Representation.ofModule' (S i)`
(`TauCeti.Representation.pairwise_isEmpty_equiv_ofModule'` and
`TauCeti.IsExhaustiveSimpleFamily.exists_equiv_ofModule'`).
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u v w

variable {k : Type u} {G : Type v} [Field k] [Monoid G] {I : Type w}

/-- A family of finitely generated group-algebra modules is exhaustive if the module attached
to every irreducible representation is isomorphic to a member of the family. No finiteness
assumption on the monoid or on the representations being classified is needed. -/
theorem isExhaustiveSimpleFamily_of_forall_isIrreducible
    (S : I → FGModuleCat.{max u v} k[G])
    (h : ∀ {V : Type (max u v)} [AddCommGroup V] [Module k V]
      (ρ : _root_.Representation k G V), ρ.IsIrreducible →
        ∃ i, Nonempty (ρ.asModule ≃ₗ[k[G]] S i)) :
    IsExhaustiveSimpleFamily S := by
  rw [isExhaustiveSimpleFamily_iff]
  intro M hM
  let := Module.restrictScalars k k[G] M
  let := IsScalarTower.restrictScalars k k[G] M
  obtain ⟨i, ⟨e⟩⟩ := h (_root_.Representation.ofModule' (k := k) (G := G) M)
    ((Representation.isIrreducible_ofModule'_iff M).mpr hM)
  exact ⟨i, ⟨(Representation.ofModule'AsModuleEquiv M).symm.trans e⟩⟩

/-- Pairwise inequivalent representations give pairwise non-isomorphic bundled modules
`(σ c).asModuleFG`. -/
theorem pairwise_isEmpty_asModuleFG_linearEquiv {U : I → Type*} [∀ c, AddCommGroup (U c)]
    [∀ c, Module k (U c)] (σ : ∀ c, _root_.Representation k G (U c))
    [∀ c, Module.Finite k[G] (σ c).asModule]
    (hσ : Pairwise fun c d ↦ IsEmpty ((σ c).Equiv (σ d))) :
    Pairwise fun c d ↦ IsEmpty ((σ c).asModuleFG ≃ₗ[k[G]] (σ d).asModuleFG) :=
  -- The carrier of `(σ c).asModuleFG = FGModuleCat.of k[G] (σ c).asModule` is `(σ c).asModule`.
  fun c d hcd ↦ show IsEmpty ((σ c).asModule ≃ₗ[k[G]] (σ d).asModule) from
    Representation.isEmpty_equiv_iff.mp (hσ hcd)

/-- **A complete family of irreducible representations gives an exhaustive simple family.** For a
finite monoid `G`, if every finite-dimensional irreducible representation is equivalent to one of
the `σ c`, then the bundled modules `(σ c).asModuleFG` form an exhaustive family of simple
`k[G]`-modules. -/
theorem isExhaustiveSimpleFamily_asModuleFG [Finite G] {U : I → Type (max u v)}
    [∀ c, AddCommGroup (U c)] [∀ c, Module k (U c)] (σ : ∀ c, _root_.Representation k G (U c))
    [∀ c, Module.Finite k[G] (σ c).asModule]
    (hcomp : ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (σ' : _root_.Representation k G V), σ'.IsIrreducible → ∃ c, Nonempty (σ'.Equiv (σ c))) :
    IsExhaustiveSimpleFamily fun c ↦ (σ c).asModuleFG :=
  isExhaustiveSimpleFamily_of_forall_isIrreducible _ fun {V} _ _ σ' hσ' ↦ by
    -- An irreducible representation is a simple, hence cyclic, `k[G]`-module; it is therefore
    -- finite-dimensional, since `k[G]` is. `V` and `σ'.asModule` are the same type.
    have := (_root_.Representation.irreducible_iff_isSimpleModule_asModule σ').mp hσ'
    have : FiniteDimensional k V := inferInstanceAs (Module.Finite k σ'.asModule)
    obtain ⟨c, hc⟩ := hcomp V σ' hσ'
    -- The carrier of `(σ c).asModuleFG = FGModuleCat.of k[G] (σ c).asModule` is
    -- `(σ c).asModule`, so the target is a `k[G]`-module isomorphism of the `asModule`s.
    exact ⟨c, show Nonempty (σ'.asModule ≃ₗ[k[G]] (σ c).asModule) from
      Representation.nonempty_equiv_iff.mp hc⟩

/-- Pairwise non-isomorphic `k[G]`-modules give pairwise inequivalent representations
`Representation.ofModule'`. -/
theorem Representation.pairwise_isEmpty_equiv_ofModule' {S : I → Type*} [∀ i, AddCommGroup (S i)]
    [∀ i, Module k (S i)] [∀ i, Module k[G] (S i)] [∀ i, IsScalarTower k k[G] (S i)]
    (hS : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[k[G]] S j)) :
    Pairwise fun i j ↦ IsEmpty ((_root_.Representation.ofModule' (k := k) (G := G) (S i)).Equiv
      (_root_.Representation.ofModule' (k := k) (G := G) (S j))) := fun i j hij ↦
  ⟨fun φ ↦ (hS hij).elim ((ofModule'AsModuleEquiv (S i)).symm.trans
    ((asModuleLinearEquivOfEquiv φ).trans (ofModule'AsModuleEquiv (S j))))⟩

/-- If `(S i)` is an exhaustive family of simple `k[G]`-modules, every finite-dimensional
irreducible representation of `G` over `k` is equivalent to some
`Representation.ofModule' (S i)`. -/
theorem IsExhaustiveSimpleFamily.exists_equiv_ofModule' {S : I → FGModuleCat.{max u v} k[G]}
    [∀ i, Module k (S i).obj] [∀ i, IsScalarTower k k[G] (S i).obj]
    (hS : IsExhaustiveSimpleFamily S) (W : Type (max u v)) [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ : _root_.Representation k G W) (hρ : ρ.IsIrreducible) :
    ∃ i, Nonempty (ρ.Equiv (_root_.Representation.ofModule' (k := k) (G := G) (S i).obj)) := by
  have hsimple : IsSimpleModule k[G] ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hS
    (@FGModuleCat.of k[G] _ ρ.asModule _ _
      (Module.Finite.of_restrictScalars_finite k k[G] ρ.asModule)) hsimple
  exact ⟨i, ⟨Representation.equivOfAsModuleLinearEquiv
    (e.trans (Representation.ofModule'AsModuleEquiv (S i).obj).symm)⟩⟩

end TauCeti
