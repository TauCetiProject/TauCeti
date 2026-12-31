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
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Unipotent.Semisimple

/-!
# Inflation of simple representations

Let `f : G →* H` be a surjective homomorphism of groups with kernel `N`, for instance the quotient
map `G →* G ⧸ N` of a normal subgroup. Composing representations of `H` with `f` preserves
simplicity, so it defines a map `TauCeti.SimpleFDRepClasses.inflate` from the isomorphism classes of
simple finite-dimensional representations of `H` to those of `G`. It is injective, and its image is
the set of classes of the simple representations on which `N` acts trivially. If `N` is a
`p`-group and the field has characteristic `p`, then `N` acts trivially on every simple
representation and the map is a bijection.

## Main definitions

* `TauCeti.SimpleFDRepClasses.inflate f hf`: inflation of simple classes along `f`.

## Main results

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

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Group G] [Group H] (f : G →* H)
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

theorem inflate_mk (X : FDRep k H) [Simple X] :
    haveI := FDRep.simple_comp_of_surjective hf X
    inflate f hf (mk X) = mk (FDRep.of (X.ρ.comp f : Representation k G X)) :=
  lift_mk X

/-- **Inflation of simple classes is injective.** -/
theorem inflate_injective : Function.Injective (inflate (k := k) f hf) := by
  intro c d
  induction c using ind with | h X hX
  induction d using ind with | h Y hY
  have := FDRep.simple_comp_of_surjective hf X
  have := FDRep.simple_comp_of_surjective hf Y
  rw [inflate_mk, inflate_mk, mk_eq_mk_iff, mk_eq_mk_iff, nonempty_fdRepIso_iff,
    nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ']
  refine Nonempty.map fun e ↦ .mk e.toLinearEquiv fun h ↦ ?_
  obtain ⟨g, rfl⟩ := hf h
  exact e.toIntertwiningMap.isIntertwining' g

/-- **The simple classes inflated along `f`** are those of the simple representations on which the
kernel of `f` acts trivially. -/
theorem mk_mem_range_inflate_iff (X : FDRep k G) [Simple X] :
    mk X ∈ Set.range (inflate (k := k) f hf) ↔ f.ker ≤ X.ρ.ker := by
  refine ⟨fun ⟨c, hc⟩ g hg ↦ ?_, fun h ↦ ?_⟩
  · induction c using ind with | h Y hY
    have := FDRep.simple_comp_of_surjective hf Y
    rw [inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ'] at hc
    obtain ⟨e⟩ := hc
    refine MonoidHom.mem_ker.2 (LinearMap.ext fun v ↦ ?_)
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective v
    have := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) y
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one] at this
    exact this.symm
  · have := (Representation.isTrivial_comp_subtype_iff_le_ker (ρ := X.ρ)).2 h
    have hX := FDRep.isIrreducible_of_simple X
    have : (Representation.ofSurjective X.ρ f hf).IsIrreducible := by
      rwa [← f.isIrreducible_comp_surjective_iff hf, Representation.ofSurjective_comp]
    have := FDRep.simple_comp_of_surjective hf (FDRep.of (Representation.ofSurjective X.ρ f hf))
    refine ⟨mk (FDRep.of (Representation.ofSurjective X.ρ f hf)), ?_⟩
    rw [inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ',
      Representation.ofSurjective_comp]
    exact ⟨.refl _⟩

/-- **Inflation along a surjection with `p`-group kernel is a bijection of simple classes** in
characteristic `p`: a normal `p`-subgroup acts trivially on every simple representation. -/
theorem inflate_bijective_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : IsPGroup p f.ker) : Function.Bijective (inflate (k := k) f hf) := by
  refine ⟨inflate_injective f hf, fun c ↦ ?_⟩
  induction c using ind with | h X hX
  have := FDRep.isIrreducible_of_simple X
  refine (mk_mem_range_inflate_iff f hf X).2 fun n hn ↦ ?_
  have : ExpChar k p := .prime Fact.out
  have hss : Representation.IsSemisimpleRepresentation (X.ρ.comp f.ker.subtype) :=
    Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible X.ρ
  exact DFunLike.congr_fun (hss.eq_trivial_of_isPGroup hp) (⟨n, hn⟩ : f.ker)

end TauCeti.SimpleFDRepClasses
