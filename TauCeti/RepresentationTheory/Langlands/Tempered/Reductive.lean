/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.Reductive.PositiveCenter
public import TauCeti.RepresentationTheory.Langlands.Tempered.Basic
import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Essentially tempered crossed cocycles of complex reductive groups

Let `G = Spec H` be a connected reductive group over `ℂ` and let `W` act on `G` by automorphisms.
Continuous crossed cocycles `c : W → G(ℂ)` are the continuous L-homomorphisms `W → G(ℂ) ⋊ W`, for
instance those of the L-group of a reductive group over a local field, with `W` its Weil group. The
restriction to `W` of a Langlands parameter is one of these, with semisimple values; that condition
is not needed here. This file proves the central-twist criterion: `c` is relatively compact modulo
the centre of `G(ℂ)` if and only if some continuous crossed cocycle `a` with values in that centre
makes `a * c` relatively compact. The quotient of `G(ℂ)` here is by its centre as an abstract group.

The projection required by
`TauCeti.CrossedCocycle.isEssentiallyTempered_iff_exists_isTempered_centralTwist` is
`TauCeti.reductiveCommHopfAlgProperty.centerPositiveProjection`. Its values on `c` form the positive
part of `c`, and if `c` is essentially tempered then its twist by the inverse of this is tempered.

If `W` acts through finitely many automorphisms, then both notions are invariant under conjugation
by `G(ℂ)`: apply `TauCeti.CrossedCocycle.isTempered_smul_iff_of_finite_range` and
`TauCeti.CrossedCocycle.isEssentiallyTempered_smul_iff_of_finite_range` to
`TauCeti.CommHopfAlgCat.finite_range_pointsAction`. This does not need `G` to be reductive.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.centerPositiveProjection_pointsAction`: the projection to
  the positive part of the centre is equivariant.
* `TauCeti.reductiveCommHopfAlgProperty.isTempered_centralTwist_inv_centerPositiveProjection`: the
  canonical tempered twist of an essentially tempered crossed cocycle.
* `TauCeti.reductiveCommHopfAlgProperty.isEssentiallyTempered_iff_exists_isTempered_centralTwist`:
  **the central-twist criterion** for reductive groups.

## References

* A. Borel, *Automorphic L-functions*, §§8, 10.
* J. Arthur, *The endoscopic classification of representations*.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.PointTopology WithConv
open scoped IsMulCommutative

namespace TauCeti.reductiveCommHopfAlgProperty

variable {H : FiniteTypeCommHopfAlgCat.{0, 0} ℂ} (hH : reductiveCommHopfAlgProperty ℂ H)
  {W : Type*} [Monoid W]

/-- The projection to the positive part of the centre is equivariant for every action by
automorphisms. -/
theorem centerPositiveProjection_pointsAction (ρ : W →* Aut H.obj) (w : W)
    (x : WithConv (H.obj →ₐ[ℂ] ℂ)) :
    hH.centerPositiveProjection (pointsAction ρ ℂ w x) =
      CrossedCocycle.centerAction (pointsAction ρ ℂ) w (hH.centerPositiveProjection x) := by
  apply Subtype.ext
  rw [pointsAction_apply, coe_centerPositiveProjection_mapDomain hH hH,
    CrossedCocycle.coe_centerAction_apply, pointsAction_apply]

/-- **The canonical tempered twist.** The twist of an essentially tempered crossed cocycle `c` by
the inverse of its positive part is tempered. -/
theorem isTempered_centralTwist_inv_centerPositiveProjection {ρ : W →* Aut H.obj}
    {c : CrossedCocycle (pointsAction ρ ℂ)} (hc : c.IsEssentiallyTempered) :
    (c.centralTwist (c.map hH.centerPositiveProjection
      (hH.centerPositiveProjection_pointsAction ρ))⁻¹).IsTempered :=
  hc.isTempered_centralTwist_inv_map hH.continuous_centerPositiveProjection _
    (fun z ↦ hH.centerPositiveProjection_coe_centerPositiveProjection z)
    hH.isCompact_setOf_centerPositiveProjection_eq_one

include hH in
/-- **The central-twist criterion.** Let `W` act by automorphisms on a connected reductive group
`G = Spec H` over `ℂ`. A continuous crossed cocycle `W → G(ℂ)` is essentially tempered if and only
if some continuous central twist of it is tempered. -/
theorem isEssentiallyTempered_iff_exists_isTempered_centralTwist [TopologicalSpace W]
    {ρ : W →* Aut H.obj} {c : CrossedCocycle (pointsAction ρ ℂ)} (hc : Continuous c) :
    c.IsEssentiallyTempered ↔
      ∃ a : CrossedCocycle (CrossedCocycle.centerAction (pointsAction ρ ℂ)),
        Continuous a ∧ (c.centralTwist a).IsTempered :=
  CrossedCocycle.isEssentiallyTempered_iff_exists_isTempered_centralTwist hc
    hH.continuous_centerPositiveProjection (hH.centerPositiveProjection_pointsAction ρ)
    (fun z ↦ hH.centerPositiveProjection_coe_centerPositiveProjection z)
    hH.isCompact_setOf_centerPositiveProjection_eq_one

end TauCeti.reductiveCommHopfAlgProperty
