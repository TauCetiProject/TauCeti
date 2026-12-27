/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Small.Set
import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Constructions.Pi

/-!
# Small support in products

A size bound on the support gives a subset of a product that can fail to be closed even
though its inverse image under every continuous map from a small space is closed.

## Main results

* `dense_setOf_small_support` gives density for products of a space with zero.
* `not_isClosed_setOf_small_support` gives nonclosedness for a nontrivial factor and an
  index type exceeding the size bound.
* `isClosed_preimage_setOf_small_support` gives closed inverse images for continuous maps
  from small spaces when the factor is Hausdorff.
* `compHaus_large_cube_dense`, `compHaus_large_cube_not_closed` and
  `compHaus_large_cube_small_preimage` specialize these statements to `Type → ZMod 2`
  with size bound `Small.{0}`.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Examples 11.12 and 11.16, for the
  compact Hausdorff context.
-/

public section

open Set Function

namespace TauCeti

universe u

/-- Functions with small support are dense in the product topology. -/
theorem dense_setOf_small_support {ι M : Type*} [Zero M] [TopologicalSpace M] :
    Dense {x : ι → M | Small.{u} x.support} := by
  apply dense_setOf_support_finite.mono
  intro x hx
  have : Finite x.support := hx.to_subtype
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin x.support
  exact small_of_injective e.injective

/-- If the index type is not small and the factor is nontrivial, the small-support
subset of the product is not closed. -/
theorem not_isClosed_setOf_small_support {ι M : Type*} [Zero M] [Nontrivial M]
    [TopologicalSpace M] (hι : ¬Small.{u} ι) :
    ¬IsClosed {x : ι → M | Small.{u} x.support} := by
  intro hc
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  have heq := hc.closure_eq.symm.trans (dense_iff_closure_eq.mp dense_setOf_small_support)
  have hs : Small.{u} (support (fun _ : ι ↦ a)) :=
    eq_univ_iff_forall.mp heq _
  rw [support_const ha] at hs
  exact hι (small_univ_iff.mp hs)

/-- For a Hausdorff factor, the inverse image of the small-support subset under a
continuous map from a small space is closed. -/
theorem isClosed_preimage_setOf_small_support {ι M S : Type*} [Zero M]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace S] [Small.{u} S]
    {h : S → ι → M} (hh : Continuous h) :
    IsClosed (h ⁻¹' {x | Small.{u} x.support}) := by
  let B := h ⁻¹' {x | Small.{u} x.support}
  let J := ⋃ s : B, (h s).support
  have : ∀ s : B, Small.{u} (h s).support := fun s ↦ s.property
  have : Small.{u} J := small_iUnion _
  have heq : h ⁻¹' {x | Small.{u} x.support} = ⋂ i : ↥(Jᶜ), {s | h s i = 0} := by
    ext s
    rw [mem_iInter]
    constructor
    · intro hs i
      by_contra hn
      exact i.property (mem_iUnion.mpr ⟨⟨s, hs⟩, hn⟩)
    · intro hs
      exact small_subset (s := J) fun i hi ↦ by
        by_contra hn
        exact hi (hs ⟨i, hn⟩)
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_eq ((continuous_apply i.val).comp hh) continuous_const

/-- The points of the large binary cube with small support are dense. -/
theorem compHaus_large_cube_dense :
    Dense {t : Type → ZMod 2 | Small.{0} t.support} :=
  dense_setOf_small_support

/-- The points of the large binary cube with small support do not form a closed set. -/
theorem compHaus_large_cube_not_closed :
    ¬IsClosed {t : Type → ZMod 2 | Small.{0} t.support} :=
  not_isClosed_setOf_small_support not_small_type

/-- A continuous map from a space in `Type` to the large binary cube has closed
inverse image of the small-support subset. -/
theorem compHaus_large_cube_small_preimage {S : Type} [TopologicalSpace S]
    {h : S → Type → ZMod 2} (hh : Continuous h) :
    IsClosed (h ⁻¹' {t | Small.{0} t.support}) :=
  isClosed_preimage_setOf_small_support hh

end TauCeti
