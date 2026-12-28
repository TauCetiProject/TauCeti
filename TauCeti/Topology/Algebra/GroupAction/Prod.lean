/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Algebra.GroupAction.Prod
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Orbit spaces of independent product actions

The independent product of actions by homeomorphisms has orbit space homeomorphic to the product
of the orbit spaces. The inverse is continuous because the product of the two open orbit
projections is a quotient map. Proper discontinuity is also preserved by independent products.

A map `f : X × Y → Z` which is equivariant in the first variable, where the factor `Y` carries no
action, induces a map `(X / G) × Y → Z / G` (`TauCeti.MulAction.orbitRelQuotientMapOfProd`). If `f`
is an open embedding and `G` acts on `Z` by homeomorphisms, the induced map is an open embedding
(`TauCeti.MulAction.isOpenEmbedding_orbitRelQuotientMapOfProd`).

Use `open scoped TauCeti.IndependentProd` for the coordinatewise action and its topological
instances.
-/

public section

open scoped TauCeti.IndependentProd

namespace TauCeti.IndependentProd

variable {G K X Y : Type*} [SMul G X] [SMul K Y]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Independent products of continuous action maps are continuous. -/
@[to_additive /-- Independent products of continuous additive action maps are continuous. -/]
scoped instance continuousConstSMul [ContinuousConstSMul G X] [ContinuousConstSMul K Y] :
    ContinuousConstSMul (G × K) (X × Y) where
  continuous_const_smul g := (continuous_const_smul g.1).prodMap (continuous_const_smul g.2)

/-- Independent products of properly discontinuous actions are properly discontinuous. -/
@[to_additive /-- Independent products of properly discontinuous additive actions are properly
 discontinuous. -/]
scoped instance properlyDiscontinuousSMul [ProperlyDiscontinuousSMul G X]
    [ProperlyDiscontinuousSMul K Y] : ProperlyDiscontinuousSMul (G × K) (X × Y) where
  finite_disjoint_inter_image {A B} hA hB := by
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hA.image continuous_fst) (hB.image continuous_fst)).prod
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := K)
        (hA.image continuous_snd) (hB.image continuous_snd))).subset ?_
    rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
    exact ⟨⟨g.1 • x.1, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, ⟨g • x, hgx, rfl⟩⟩,
      ⟨g.2 • x.2, ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩, ⟨g • x, hgx, rfl⟩⟩⟩

end TauCeti.IndependentProd

namespace TauCeti

variable {G K X Y : Type*} [Group G] [Group K] [MulAction G X] [MulAction K Y]
  [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul G X] [ContinuousConstSMul K Y]

/-- The orbit space of the independent product action is homeomorphic to the product of the
orbit spaces. No freeness, separation, or proper discontinuity is required. -/
@[to_additive AddAction.orbitRelQuotientProdHomeomorph /-- The orbit space of the independent
product additive action is homeomorphic to the product of the orbit spaces. -/]
def MulAction.orbitRelQuotientProdHomeomorph :
    MulAction.orbitRel.Quotient (G × K) (X × Y) ≃ₜ
      MulAction.orbitRel.Quotient G X × MulAction.orbitRel.Quotient K Y where
  toEquiv := MulAction.orbitRelQuotientProdEquiv
  continuous_toFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    apply ((continuous_quotient_mk' (s := MulAction.orbitRel G X)).prodMap
      (continuous_quotient_mk' (s := MulAction.orbitRel K Y))).congr
    intro x
    exact (MulAction.orbitRelQuotientProdEquiv_mk x).symm
  continuous_invFun := by
    rw [(MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).prodMap
      (MulAction.isOpenQuotientMap_quotientMk (Γ := K) (T := Y)) |>.isQuotientMap.continuous_iff]
    apply (continuous_quotient_mk' (s := MulAction.orbitRel (G × K) (X × Y))).congr
    intro x
    exact (MulAction.orbitRelQuotientProdEquiv_symm_mk x.1 x.2).symm

/-- The quotient-product homeomorphism has the canonical orbit-space equivalence. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientProdHomeomorph_toEquiv /-- The
quotient-product homeomorphism has the canonical orbit-space equivalence. -/]
theorem MulAction.orbitRelQuotientProdHomeomorph_toEquiv :
    (MulAction.orbitRelQuotientProdHomeomorph (G := G) (K := K) (X := X) (Y := Y)).toEquiv =
      MulAction.orbitRelQuotientProdEquiv := (rfl)

/-- The homeomorphism sends the orbit of a pair to the pair of component orbits. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientProdHomeomorph_mk /-- The homeomorphism
sends the orbit of a pair to the pair of component orbits. -/]
theorem MulAction.orbitRelQuotientProdHomeomorph_mk (x : X × Y) :
    MulAction.orbitRelQuotientProdHomeomorph (G := G) (K := K) (Quotient.mk _ x) =
      (Quotient.mk _ x.1, Quotient.mk _ x.2) :=
  MulAction.orbitRelQuotientProdEquiv_mk x

/-- The inverse homeomorphism sends a pair of orbits to the orbit of a pair. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientProdHomeomorph_symm_mk /-- The inverse
homeomorphism sends a pair of orbits to the orbit of a pair. -/]
theorem MulAction.orbitRelQuotientProdHomeomorph_symm_mk (x : X) (y : Y) :
    (MulAction.orbitRelQuotientProdHomeomorph (G := G) (K := K)).symm
      (Quotient.mk _ x, Quotient.mk _ y) = Quotient.mk _ (x, y) :=
  MulAction.orbitRelQuotientProdEquiv_symm_mk x y

section MapOfProd

variable {G X Y Z : Type*} [Group G] [MulAction G X] [MulAction G Z] {f : X × Y → Z}

/-- **The map of orbit spaces induced by a map equivariant in one variable.** If `f : X × Y → Z`
satisfies `f (g • x, y) = g • f (x, y)`, this is the map `(X / G) × Y → Z / G`,
`([x], y) ↦ [f (x, y)]`. The factor `Y` carries no action. -/
@[to_additive AddAction.orbitRelQuotientMapOfProd /-- **The map of orbit spaces induced by a map
equivariant in one variable.** If `f : X × Y → Z` satisfies `f (g +ᵥ x, y) = g +ᵥ f (x, y)`, this is
the map `(X / G) × Y → Z / G`, `([x], y) ↦ [f (x, y)]`. The factor `Y` carries no action. -/]
def MulAction.orbitRelQuotientMapOfProd (f : X × Y → Z)
    (hfG : ∀ (g : G) x y, f (g • x, y) = g • f (x, y)) (z : MulAction.orbitRel.Quotient G X × Y) :
    MulAction.orbitRel.Quotient G Z :=
  MulActionHom.orbitRelQuotientMap (σ := @id G) ⟨fun x ↦ f (x, z.2), fun g x ↦ hfG g x z.2⟩ z.1

/-- The induced map sends `([x], y)` to `[f (x, y)]`. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientMapOfProd_mk /-- The induced map sends
`([x], y)` to `[f (x, y)]`. -/]
theorem MulAction.orbitRelQuotientMapOfProd_mk (hfG : ∀ (g : G) x y, f (g • x, y) = g • f (x, y))
    (x : X) (y : Y) :
    MulAction.orbitRelQuotientMapOfProd f hfG (Quotient.mk (MulAction.orbitRel G X) x, y) =
      Quotient.mk (MulAction.orbitRel G Z) (f (x, y)) :=
  MulActionHom.orbitRelQuotientMap_mk _ x

/-- The image of the induced map consists of the orbits meeting the image of `f`. -/
@[to_additive AddAction.range_orbitRelQuotientMapOfProd /-- The image of the induced map consists of
the orbits meeting the image of `f`. -/]
theorem MulAction.range_orbitRelQuotientMapOfProd
    (hfG : ∀ (g : G) x y, f (g • x, y) = g • f (x, y)) :
    Set.range (MulAction.orbitRelQuotientMapOfProd f hfG) =
      Quotient.mk (MulAction.orbitRel G Z) '' Set.range f := by
  rw [← Set.range_comp, ← (Quotient.mk_surjective.prodMap Function.surjective_id).range_comp]
  exact congrArg Set.range (funext fun z ↦ MulAction.orbitRelQuotientMapOfProd_mk hfG z.1 z.2)

/-- **An open embedding equivariant in one variable descends to an open embedding.** If
`f : X × Y → Z` is an open embedding with `f (g • x, y) = g • f (x, y)`, and `G` acts on `Z` by
homeomorphisms, then the induced map `(X / G) × Y → Z / G` is an open embedding. -/
@[to_additive AddAction.isOpenEmbedding_orbitRelQuotientMapOfProd /-- **An open embedding
equivariant in one variable descends to an open embedding.** If `f : X × Y → Z` is an open embedding
with `f (g +ᵥ x, y) = g +ᵥ f (x, y)`, and `G` acts on `Z` by homeomorphisms, then the induced map
`(X / G) × Y → Z / G` is an open embedding. -/]
theorem MulAction.isOpenEmbedding_orbitRelQuotientMapOfProd [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [ContinuousConstSMul G Z]
    (hfG : ∀ (g : G) x y, f (g • x, y) = g • f (x, y)) (hf : Topology.IsOpenEmbedding f) :
    Topology.IsOpenEmbedding (MulAction.orbitRelQuotientMapOfProd f hfG) := by
  obtain _ | ⟨⟨y₀⟩⟩ := isEmpty_or_nonempty Y
  · exact .of_isEmpty _
  -- The action on `X` is by homeomorphisms, as `X` embeds equivariantly into `Z`.
  have : ContinuousConstSMul G X :=
    (hf.isEmbedding.comp (isEmbedding_prodMkLeft y₀)).isInducing.continuousConstSMul id
      fun {g x} ↦ hfG g x y₀
  -- `π` is the projection `X × Y → (X / G) × Y`, and `[f] ∘ π` is `f` followed by `Z → Z / G`.
  have hπ : IsOpenQuotientMap
      (Prod.map (Quotient.mk (MulAction.orbitRel G X)) id : X × Y → _ × Y) :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap .id
  have hcomp : MulAction.orbitRelQuotientMapOfProd f hfG ∘
      Prod.map (Quotient.mk (MulAction.orbitRel G X)) id =
        Quotient.mk (MulAction.orbitRel G Z) ∘ f :=
    funext fun z ↦ MulAction.orbitRelQuotientMapOfProd_mk hfG z.1 z.2
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact hπ.isQuotientMap.continuous_iff.2 (hcomp ▸ continuous_quotient_mk'.comp hf.continuous)
  · rintro ⟨q, y⟩ ⟨q', y'⟩ h
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨x', rfl⟩ := Quotient.mk_surjective q'
    rw [MulAction.orbitRelQuotientMapOfProd_mk, MulAction.orbitRelQuotientMapOfProd_mk] at h
    obtain ⟨g, hg⟩ : ∃ g : G, g • f (x', y') = f (x, y) := Quotient.exact h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf.injective ((hfG g x' y').trans hg))
    exact congrArg (·, y') (Quotient.sound ⟨g, rfl⟩)
  · exact IsOpenMap.of_comp hπ.continuous hπ.surjective
      (hcomp ▸ (isOpenMap_quotient_mk'_mul (Γ := G) (T := Z)).comp hf.isOpenMap)

end MapOfProd

end TauCeti
