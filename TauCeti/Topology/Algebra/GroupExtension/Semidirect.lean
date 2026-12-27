/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Semidirect.Product
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension

/-!
# The neutral topological extension

A semidirect product `N ⋊[φ] G` with the product topology is a topological extension of `G` by `N`.
The inclusion of `G` is a continuous splitting, so it gives a local split chart over all of `G`.
For a Galois group `G` acting on the points `N` of an algebraic group, this is the topological
extension that underlies the neutral Galois gerb.

The construction asks for no continuity of the action. When `N` and `G` are topological groups, the
total group is one exactly when the action is jointly continuous
(`SemidirectProduct.isTopologicalGroup_iff`).

## Main definitions

* `SemidirectProduct.toTopologicalExtension`: the semidirect product as a topological extension.
* `SemidirectProduct.localSplitChart`: its local split chart over the whole quotient.

## References

* M. Kisin, *mod `p` points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  819–914, §3.1.1.
-/

public section

open scoped SemidirectProduct

namespace SemidirectProduct

open TauCeti

variable {N G : Type*} [Group N] [TopologicalSpace N] [Group G] [TopologicalSpace G]
  (φ : G →* MulAut N)

/-- **The neutral topological extension**: the semidirect product with the product topology, as a
topological extension of the acting group by the normal factor. -/
def toTopologicalExtension : TopologicalExtension N (N ⋊[φ] G) G where
  toGroupExtension := toGroupExtension φ
  isEmbedding_inl := by
    rw [toGroupExtension_inl]
    exact isEmbedding_inl
  isQuotientMap_rightHom := by
    rw [toGroupExtension_rightHom]
    exact isOpenMap_rightHom.isQuotientMap continuous_rightHom rightHom_surjective

/-- The underlying extension of groups is the one of the semidirect product. -/
theorem toTopologicalExtension_toGroupExtension :
    (toTopologicalExtension φ).toGroupExtension = toGroupExtension φ :=
  (rfl)

/-- The kernel inclusion of the neutral extension is the inclusion of the normal factor. -/
@[simp]
theorem toTopologicalExtension_inl : (toTopologicalExtension φ).inl = inl :=
  (rfl)

/-- The projection of the neutral extension is the projection onto the acting group. -/
@[simp]
theorem toTopologicalExtension_rightHom : (toTopologicalExtension φ).rightHom = rightHom :=
  (rfl)

/-- The local split chart of the neutral extension over the whole acting group, with the inclusion
of the acting group as section. -/
def localSplitChart : (toTopologicalExtension φ).LocalSplitChart :=
  .ofSplitting (inr_splitting φ) continuous_inr

/-- The chart of the neutral extension is defined over the whole acting group. -/
@[simp]
theorem localSplitChart_domain : (localSplitChart φ).domain = ⊤ :=
  (rfl)

/-- The section of the chart of the neutral extension is the inclusion of the acting group. -/
@[simp]
theorem localSplitChart_localSection_apply (g : (localSplitChart φ).domain) :
    (localSplitChart φ).localSection g = inr (g : G) :=
  (rfl)

end SemidirectProduct
