/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Simple.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.PGroup
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Unipotent.PowerOrder

/-!
# Inflation of simple representations

Let `f : G →* H` be a surjective homomorphism of monoids, for instance the quotient map
`G →* G ⧸ N` of a normal subgroup of a group. Composing representations of `H` with `f` preserves
simplicity, so it defines a map `TauCeti.SimpleFDRepClasses.inflate` from the isomorphism classes of
simple finite-dimensional representations of `H` to those of `G`. It is injective.

If `G` and `H` are groups and `N` is the kernel of `f`, the image is the set of classes of the
simple representations on which `N` acts trivially. If moreover `N` is a `p`-group and the field has
characteristic `p`, then `N` acts trivially on every simple representation and the map is a
bijection.

## Main definitions

* `TauCeti.SimpleFDRepClasses.inflate f hf`: inflation of simple classes along `f`.

## Main results

* `TauCeti.SimpleFDRepClasses.inflate_id`, `TauCeti.SimpleFDRepClasses.inflate_comp`: inflation
  along the identity and along a composite.
* `TauCeti.SimpleFDRepClasses.inflate_injective`: inflation is injective.
* `TauCeti.SimpleFDRepClasses.mk_mem_range_inflate_iff`: its image.
* `TauCeti.SimpleFDRepClasses.inflate_bijective_of_isPGroup`: it is a bijection for `N` a
  `p`-group in characteristic `p`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §4.2, p. 53.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Theorem 1.14, p. 6.
-/

public section

open CategoryTheory

namespace TauCeti.SimpleFDRepClasses

universe u v w

section Monoid

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Monoid G] [Monoid H] (f : G →* H)
  (hf : Function.Surjective f)

/-- The inflation of a simple representation along a surjective homomorphism is simple. -/
theorem _root_.FDRep.simple_comp_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (X : FDRep k H) [Simple X] : Simple (FDRep.of (X.ρ.comp f : Representation k G X)) :=
  have := (f.isIrreducible_comp_surjective_iff hf X.ρ).2 (FDRep.isIrreducible_of_simple X)
  FDRep.simple_of_of_isIrreducible _

/-- **Inflation of simple classes**: the class of `X` is sent to the class of `X` with `G` acting
through the surjection `f : G →* H`. -/
noncomputable def inflate : SimpleFDRepClasses k H → SimpleFDRepClasses k G :=
  lift (fun X _ ↦
      have := FDRep.simple_comp_of_surjective hf X
      mk (FDRep.of (X.ρ.comp f : Representation k G X))) fun X Y _ _ h ↦ by
    have := FDRep.simple_comp_of_surjective hf X
    have := FDRep.simple_comp_of_surjective hf Y
    rw [mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ']
    exact ((nonempty_fdRepIso_iff (X := X) (Y := Y)).1 h).map (·.res f)

/-- The inflation of the class of `X` is the class of `X` with `G` acting through `f`. -/
@[simp]
theorem inflate_mk (X : FDRep k H) [Simple X] :
    haveI := FDRep.simple_comp_of_surjective hf X
    inflate f hf (mk X) = mk (FDRep.of (X.ρ.comp f : Representation k G X)) :=
  lift_mk X

/-- Inflation along the identity is the identity. -/
@[simp]
theorem inflate_id (hf : Function.Surjective (MonoidHom.id G)) :
    inflate (k := k) (MonoidHom.id G) hf = id := by
  funext c
  induction c using ind with | h X hX
  have := FDRep.simple_comp_of_surjective hf X
  rw [inflate_mk, id_eq, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', MonoidHom.comp_id]
  exact ⟨.refl _⟩

/-- Inflation along a composite is the composite of the inflations, in the opposite order. -/
theorem inflate_comp {K : Type*} [Monoid K] (g : H →* K) (hg : Function.Surjective g)
    (f : G →* H) (hf : Function.Surjective f) :
    inflate (k := k) (g.comp f) (hg.comp hf) = inflate f hf ∘ inflate g hg := by
  funext c
  induction c using ind with | h X hX
  have := FDRep.simple_comp_of_surjective (f := g.comp f) (hg.comp hf) X
  have := FDRep.simple_comp_of_surjective hg X
  have := FDRep.simple_comp_of_surjective hf (FDRep.of (X.ρ.comp g : Representation k H X))
  rw [Function.comp_apply, inflate_mk, inflate_mk, inflate_mk, mk_eq_mk_iff,
    nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ', FDRep.of_ρ', MonoidHom.comp_assoc]
  exact ⟨.refl _⟩

/-- **Inflation of simple classes is injective.** -/
theorem inflate_injective : Function.Injective (inflate (k := k) f hf) := by
  intro c d
  induction c using ind with | h X hX
  induction d using ind with | h Y hY
  have := FDRep.simple_comp_of_surjective hf X
  have := FDRep.simple_comp_of_surjective hf Y
  rw [inflate_mk, inflate_mk, mk_eq_mk_iff, mk_eq_mk_iff, nonempty_fdRepIso_iff,
    nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ']
  exact (Representation.nonempty_equiv_comp_iff_of_surjective f hf).1

end Monoid

section Group

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Group G] [Group H] (f : G →* H)
  (hf : Function.Surjective f)

/-- **The simple classes inflated along `f`** are those of the simple representations on which the
kernel of `f` acts trivially. -/
theorem mk_mem_range_inflate_iff (X : FDRep k G) [Simple X] :
    mk X ∈ Set.range (inflate (k := k) f hf) ↔ f.ker ≤ X.ρ.ker := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · induction c using ind with | h Y hY
    have := FDRep.simple_comp_of_surjective hf Y
    rw [inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ'] at hc
    obtain ⟨e⟩ := hc
    rw [← e.ker_eq, ← Representation.exists_comp_eq_iff_ker_le _ hf]
    exact ⟨Y.ρ, rfl⟩
  · obtain ⟨σ, hσ⟩ := (Representation.exists_comp_eq_iff_ker_le X.ρ hf).2 h
    have hX := FDRep.isIrreducible_of_simple X
    have : σ.IsIrreducible := (f.isIrreducible_comp_surjective_iff hf σ).1 (hσ ▸ hX)
    have := FDRep.simple_comp_of_surjective hf (FDRep.of σ)
    refine ⟨mk (FDRep.of σ), ?_⟩
    rw [inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ', hσ]
    exact ⟨.refl _⟩

/-- **Inflation along a surjection with `p`-group kernel is a bijection of simple classes** in
characteristic `p`: a normal `p`-subgroup acts trivially on every simple representation. -/
theorem inflate_bijective_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : IsPGroup p f.ker) : Function.Bijective (inflate (k := k) f hf) := by
  refine ⟨inflate_injective f hf, fun c ↦ ?_⟩
  induction c using ind with | h X hX
  have : ExpChar k p := .prime Fact.out
  exact (mk_mem_range_inflate_iff f hf X).2 <|
    (FDRep.isIrreducible_of_simple X).le_ker_of_isPGroup hp

end Group

end TauCeti.SimpleFDRepClasses
