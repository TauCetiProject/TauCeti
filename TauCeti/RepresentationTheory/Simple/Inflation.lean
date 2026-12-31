/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Unipotent.PowerOrder

/-!
# Inflation of isomorphism classes of simple representations

Let `f : G → H` be a surjective homomorphism of monoids, for instance the quotient map of a group by
a normal subgroup. The inflation `ρ ∘ f` of an irreducible representation `ρ` of `H` is an
irreducible representation of `G`, since the images of `ρ` and `ρ ∘ f` are the same. This gives an
injective map from the isomorphism classes of simple finite-dimensional representations of `H` to
those of `G`.

If `G` and `H` are groups and `N` is the kernel of `f`, the image is the set of classes of the
simple representations on which `N` acts trivially. If moreover `N` is a `p`-group and the field has
characteristic `p`, then `N` acts trivially on every finite-dimensional simple representation and
the map is a bijection.

## Main definitions

* `TauCeti.SimpleFDRepClasses.inflate f hf`: the map on isomorphism classes of simple
  representations sending the class of `X` to the class of `X.ρ.comp f`.

## Main results

* `FDRep.simple_of_ρ_comp`: the inflation of a simple representation is simple.
* `TauCeti.SimpleFDRepClasses.inflate_id`, `TauCeti.SimpleFDRepClasses.inflate_comp`: inflation is
  functorial.
* `TauCeti.SimpleFDRepClasses.inflate_injective`: inflation is injective on isomorphism classes.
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

universe u v w

section Monoid

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Monoid G] [Monoid H]

/-- The inflation of a simple representation along a surjective monoid homomorphism is simple. -/
theorem FDRep.simple_of_ρ_comp (f : G →* H) (hf : Function.Surjective f) (X : FDRep k H)
    [Simple X] : Simple (FDRep.of (X.ρ.comp f)) :=
  have : Representation.IsIrreducible (X.ρ.comp f) :=
    (f.isIrreducible_comp_surjective_iff hf X.ρ).2 (FDRep.isIrreducible_of_simple X)
  FDRep.simple_of_of_isIrreducible (X.ρ.comp f)

namespace TauCeti.SimpleFDRepClasses

/-- **Inflation of isomorphism classes** along a surjective monoid homomorphism `f : G →* H`: the
class of a simple representation `X` of `H` goes to the class of the representation `X.ρ.comp f` of
`G`. -/
noncomputable def inflate (f : G →* H) (hf : Function.Surjective f) :
    SimpleFDRepClasses k H → SimpleFDRepClasses k G :=
  lift (fun X _ ↦ have := FDRep.simple_of_ρ_comp f hf X; mk (FDRep.of (X.ρ.comp f)))
    fun X Y _ _ h ↦ by
      have := FDRep.simple_of_ρ_comp f hf X
      have := FDRep.simple_of_ρ_comp f hf Y
      rw [mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ']
      exact (Representation.nonempty_equiv_comp_iff_of_surjective f hf).2
        (nonempty_fdRepIso_iff.1 h)

/-- The inflation of the class of `X` is the class of `X.ρ.comp f`. -/
@[simp]
theorem inflate_mk (f : G →* H) (hf : Function.Surjective f) (X : FDRep k H) [Simple X] :
    inflate f hf (mk X) =
      haveI := FDRep.simple_of_ρ_comp f hf X
      mk (FDRep.of (X.ρ.comp f)) :=
  lift_mk X

/-- Inflation along the identity is the identity. -/
@[simp]
theorem inflate_id (x : SimpleFDRepClasses k G) :
    inflate (MonoidHom.id G) Function.surjective_id x = x := by
  induction x using SimpleFDRepClasses.ind with
  | h X hX =>
    rw [inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', MonoidHom.comp_id]
    exact ⟨.refl X.ρ⟩

/-- Inflation along a composite is the composite of the inflations. -/
theorem inflate_comp {K : Type*} [Monoid K] (g : H →* K) (hg : Function.Surjective g) (f : G →* H)
    (hf : Function.Surjective f) (x : SimpleFDRepClasses k K) :
    inflate (g.comp f) (hg.comp hf) x = inflate f hf (inflate g hg x) := by
  induction x using SimpleFDRepClasses.ind with
  | h X hX =>
    have := FDRep.simple_of_ρ_comp g hg X
    rw [inflate_mk, inflate_mk, inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ',
      FDRep.of_ρ', FDRep.of_ρ', MonoidHom.comp_assoc]
    exact ⟨.refl _⟩

/-- **Inflation is injective** on isomorphism classes: two simple representations of `H` whose
inflations to `G` are isomorphic are isomorphic. -/
theorem inflate_injective (f : G →* H) (hf : Function.Surjective f) :
    Function.Injective (inflate (k := k) f hf) := by
  intro a b
  induction a using SimpleFDRepClasses.ind with
  | h X hX =>
    induction b using SimpleFDRepClasses.ind with
    | h Y hY =>
      rw [inflate_mk, inflate_mk, mk_eq_mk_iff, mk_eq_mk_iff,
        nonempty_fdRepIso_iff, nonempty_fdRepIso_iff, FDRep.of_ρ',
        FDRep.of_ρ']
      exact (Representation.nonempty_equiv_comp_iff_of_surjective f hf).1

end TauCeti.SimpleFDRepClasses

end Monoid

section Group

namespace TauCeti.SimpleFDRepClasses

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Group G] [Group H] (f : G →* H)
  (hf : Function.Surjective f)

/-- **The simple classes inflated along `f`** are those of the simple representations on which the
kernel of `f` acts trivially. -/
theorem mk_mem_range_inflate_iff (X : FDRep k G) [Simple X] :
    mk X ∈ Set.range (inflate (k := k) f hf) ↔ f.ker ≤ X.ρ.ker := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · induction c using ind with | h Y hY
    have := FDRep.simple_of_ρ_comp f hf Y
    rw [inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ'] at hc
    obtain ⟨e⟩ := hc
    rw [← e.ker_eq, ← Representation.exists_comp_eq_iff_ker_le _ hf]
    exact ⟨Y.ρ, rfl⟩
  · obtain ⟨σ, hσ⟩ := (Representation.exists_comp_eq_iff_ker_le X.ρ hf).2 h
    have hX := FDRep.isIrreducible_of_simple X
    have : σ.IsIrreducible := (f.isIrreducible_comp_surjective_iff hf σ).1 (hσ ▸ hX)
    have := FDRep.simple_of_ρ_comp f hf (FDRep.of σ)
    refine ⟨mk (FDRep.of σ), ?_⟩
    rw [inflate_mk, mk_eq_mk_iff, nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ', hσ]
    exact ⟨.refl _⟩

/-- **Inflation along a surjection with `p`-group kernel is a bijection of simple classes** in
exponential characteristic `p`: a normal `p`-subgroup acts trivially on every finite-dimensional
simple representation. -/
theorem inflate_bijective_of_isPGroup (p : ℕ) [ExpChar k p]
    (hp : IsPGroup p f.ker) : Function.Bijective (inflate (k := k) f hf) := by
  refine ⟨inflate_injective f hf, fun c ↦ ?_⟩
  induction c using ind with | h X hX
  exact (mk_mem_range_inflate_iff f hf X).2 <|
    (FDRep.isIrreducible_of_simple X).le_ker_of_isPGroup hp

end TauCeti.SimpleFDRepClasses

end Group
