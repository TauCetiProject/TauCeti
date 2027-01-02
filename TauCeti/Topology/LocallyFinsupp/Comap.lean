/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinsupp

/-!
# Pulling back functions with locally finite support along injective continuous maps

If `e : X' → X` is continuous and injective and `D : X → Y` has locally finite support, then
`D ∘ e` has locally finite support: a neighbourhood of `e x'` meeting finitely many points of the
support of `D` pulls back to a neighbourhood of `x'`, and injectivity keeps the intersection with
the support of `D ∘ e` finite. This is `Function.locallyFinsupp.comap`.

For an open or closed immersion of schemes it restricts an algebraic cycle to the subscheme.
For a jointly surjective family of open embeddings, compatible functions with locally finite
support glue uniquely by `Function.locallyFinsupp.existsUnique_comap_eq`.
-/

public section

open Set Filter Topology

namespace Function.locallyFinsupp

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X']

section Zero

variable [Zero Y]

/-- The pullback `D ∘ e` of a function with locally finite support along an injective continuous
map. -/
noncomputable def comap (e : X' → X) (he : Continuous e) (he' : Injective e)
    (D : locallyFinsupp X Y) : locallyFinsupp X' Y where
  toFun := D ∘ e
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' (e z) (mem_univ _)
    refine ⟨e ⁻¹' t, he.continuousAt.preimage_mem_nhds ht, ?_⟩
    refine (hfin.preimage he'.injOn).subset ?_
    rintro x ⟨hxt, hx⟩
    exact ⟨hxt, hx⟩

variable (e : X' → X) (he : Continuous e) (he' : Injective e)

@[simp]
lemma comap_apply (D : locallyFinsupp X Y) (x : X') : comap e he he' D x = D (e x) :=
  (rfl)

/-- The support of a pullback is the preimage of the support. -/
@[simp]
lemma support_comap (D : locallyFinsupp X Y) :
    (comap e he he' D).support = e ⁻¹' D.support :=
  (rfl)

/-- A compatible family of functions with locally finite support on a cover by open embeddings
is the family of restrictions of a unique such function. Local finiteness at a point follows
from a single neighbourhood in any chart containing that point.

Adapted from the GromovWitten contributors' [CycleGluing.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/CycleGluing.lean#L73-L175)
under Apache 2.0. -/
theorem existsUnique_comap_eq {ι : Type*} {U : ι → Type*} [∀ i, TopologicalSpace (U i)]
    (e : ∀ i, U i → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hcover : ∀ x, ∃ i y, e i y = x) (c : ∀ i, locallyFinsupp (U i) Y)
    (hc : ∀ i j x y, e i x = e j y → c i x = c j y) :
    ∃! d : locallyFinsupp X Y, ∀ i, comap (e i) (he i).continuous (he i).injective d = c i := by
  choose i y hy using hcover
  let f (x : X) := c (i x) (y x)
  have hf (j : ι) (z : U j) : f (e j z) = c j z := hc _ _ _ _ (hy _)
  let d : locallyFinsupp X Y :=
    { toFun := f
      supportWithinDomain' := subset_univ _
      supportLocallyFiniteWithinDomain' := by
        intro x _
        obtain ⟨t, ht, hfin⟩ := (c (i x)).supportLocallyFiniteWithinDomain (y x) (mem_univ _)
        refine ⟨e (i x) '' t, ?_, (hfin.image (e (i x))).subset ?_⟩
        · have h := (he (i x)).image_mem_nhds.mpr ht
          rwa [hy x] at h
        · rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
          exact ⟨z, ⟨hz, fun h ↦ hne ((hf _ _).trans h)⟩, rfl⟩ }
  refine ⟨d, fun j ↦ locallyFinsuppWithin.ext (hf j), fun b hb ↦ locallyFinsuppWithin.ext ?_⟩
  intro x
  exact (congrArg (fun z ↦ b z) (hy x).symm).trans
    (congrArg (fun g : locallyFinsupp (U (i x)) Y ↦ g (y x)) (hb (i x)))

end Zero

variable (e : X' → X) (he : Continuous e) (he' : Injective e)

@[simp]
lemma comap_zero [Zero Y] : comap e he he' (0 : locallyFinsupp X Y) = 0 :=
  (rfl)

@[simp]
lemma comap_add [AddMonoid Y] (D D' : locallyFinsupp X Y) :
    comap e he he' (D + D') = comap e he he' D + comap e he he' D' :=
  (rfl)

end Function.locallyFinsupp
