/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.Map
public import TauCeti.SetTheory.Forcing.PName

/-!
# Mapping the conditions of poset names

A map `f : P → Q` of forcing conditions acts on poset names by applying `f` to the condition of
every child, recursively: `τ.map f` has the same tree of children as `τ`, the child labelled `p`
now labelled `f p`. For an order automorphism `π` of `P` this is the recursive lift of `π` to
`P`-names along which forcing is equivariant, used in the symmetry arguments of forcing such as
weak homogeneity.

Valuation commutes with the action once sets of conditions are pulled back along `f`, so that
for an automorphism `π` and a set of conditions `G`, the valuation of `τ.map π` at `π '' G` is the
valuation of `τ` at `G`. Canonical names of pre-sets are fixed by every map preserving `⊤`.
Relabelling poset names as Boolean-weighted names intertwines this action with the action
`TauCeti.Forcing.BName.map` of maps of truth values: mapping the conditions along `f` and then
relabelling along `g`, or relabelling along `g` and mapping the truth values along `h`, both give
the relabelling along the composite.

## Main declarations

* `TauCeti.Forcing.PName.map`: the action of a map of conditions on poset names.
* `TauCeti.Forcing.PName.val_map`: valuation of a mapped name.
* `TauCeti.Forcing.PName.map_toPName`: canonical names are fixed.
* `TauCeti.Forcing.PName.relabel_map`, `TauCeti.Forcing.PName.map_relabel`: compatibility with
  relabelling as Boolean-weighted names.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (automorphisms
  of forcing notions acting on names).
-/

public section

universe u u' u'' v v' w

namespace TauCeti.Forcing.PName

variable {P : Type u} {Q : Type u'} {R : Type u''}

/-- The name obtained from `τ` by applying `f` to the conditions of all its children, recursively:
the child labelled `p` is labelled `f p`. -/
def map (f : P → Q) : PName.{u, w} P → PName.{u', w} Q
  | mk ι c p => mk ι (fun i ↦ map f (c i)) fun i ↦ f (p i)

@[simp]
theorem map_mk (f : P → Q) (ι : Type w) (c : ι → PName.{u, w} P) (p : ι → P) :
    (mk ι c p).map f = mk ι (fun i ↦ (c i).map f) fun i ↦ f (p i) := by
  rw [map]

/-- The name `τ.map f` has the children of `τ`, mapped recursively, the child labelled `p` carrying
the condition `f p`. -/
theorem map_def (f : P → Q) (τ : PName.{u, w} P) :
    τ.map f = mk τ.Index (fun i ↦ (τ.child i).map f) fun i ↦ f (τ.cond i) := by
  cases τ
  exact map_mk _ _ _ _

@[simp]
theorem map_id (τ : PName.{u, w} P) : τ.map id = τ := by
  induction τ with
  | mk ι c p ih => simp only [map_mk, ih, id]

@[simp]
theorem map_map (f : P → Q) (g : Q → R) (τ : PName.{u, w} P) :
    (τ.map f).map g = τ.map (g ∘ f) := by
  induction τ with
  | mk ι c p ih => simp only [map_mk, ih, Function.comp_apply]

/-- A mapped name and the original one have the same valuation once a set `G` of conditions is
pulled back along `f`: a child labelled `p` is kept on one side exactly when the child labelled
`f p` is kept on the other. -/
theorem val_map (f : P → Q) (G : Set Q) (τ : PName.{u, w} P) :
    (τ.map f).val G = τ.val (f ⁻¹' G) := by
  induction τ with
  | mk ι c p ih =>
    rw [map_mk, val_mk, val_mk]
    simp only [ih]
    -- The index types `{i // f (p i) ∈ G}` and `{i // p i ∈ f ⁻¹' G}` agree because membership
    -- in a preimage unfolds to membership of the image (`Set.mem_preimage` is proved by `rfl`);
    -- `simp` cannot rewrite it, as the family of children depends on the index type.
    rfl

/-- For an injective map of conditions, in particular an automorphism, the valuation of a mapped
name at the image of a set of conditions is the valuation of the original name. -/
theorem val_map_image {f : P → Q} (hf : f.Injective) (G : Set P) (τ : PName.{u, w} P) :
    (τ.map f).val (f '' G) = τ.val G := by
  rw [val_map, hf.preimage_image]

/-- A map preserving `⊤` fixes the canonical name of every pre-set. -/
@[simp]
theorem map_toPName [Top P] [Top Q] {f : P → Q} (hf : f ⊤ = ⊤) (x : PSet.{w}) :
    (x.toPName : PName.{u, w} P).map f = x.toPName := by
  induction x with
  | mk α A ih =>
    rw [PSet.toPName_mk, map_mk, PSet.toPName_mk]
    simp only [ih, hf]

variable {B : Type v} {C : Type v'}

/-- Mapping the conditions along `f` and then relabelling along `g` is relabelling along `g ∘ f`. -/
@[simp]
theorem relabel_map (f : P → Q) (g : Q → B) (τ : PName.{u, w} P) :
    (τ.map f).relabel g = τ.relabel (g ∘ f) := by
  induction τ with
  | mk ι c p ih => simp only [map_mk, relabel_mk, ih, Function.comp_apply]

/-- Relabelling along `f` and then mapping the truth values along `g` is relabelling along
`g ∘ f`. -/
@[simp]
theorem map_relabel (f : P → B) (g : B → C) (τ : PName.{u, w} P) :
    (τ.relabel f).map g = τ.relabel (g ∘ f) := by
  induction τ with
  | mk ι c p ih => simp only [relabel_mk, BName.map_mk, ih, Function.comp_apply]

end TauCeti.Forcing.PName
