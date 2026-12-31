/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup

/-!
# The averaging projectors of the compact open subgroups of a subgroup

Let `N` be a subgroup of a group `G` and `ρ` a representation of `G` whose restriction to `N` is
smooth. Every compact open subgroup `U` of `N` whose pro-order is invertible in the coefficient ring
has an averaging projector `e_U` (`Representation.smoothAverage`) for the restriction of `ρ` to `U`.
This file writes it as a linear endomorphism `Representation.averageOver ρ U hU` of the module
underlying `ρ`, so that the projectors of different `U` can be compared with each other and with the
action of `G`. In general it does not commute with the action of `G`: conjugation carries it to the
projector of a conjugate of `U`.

## Main definitions

* `Representation.averageOver ρ U hU`: the averaging projector `e_U`.

## Main results

* `Representation.averageOver_def`: `e_U` is the averaging projector of the restriction of `ρ`.
* `Representation.apply_averageOver_apply`, `Representation.averageOver_apply_apply`: `e_U` absorbs
  the action of `U` on both sides.
* `Representation.averageOver_averageOver_of_ge`, `Representation.averageOver_averageOver_of_le`:
  `e_{U'} e_U = e_U e_{U'} = e_{U'}` for `U ≤ U'`.
* `Representation.map_averageOver_congr`: linear maps that agree on the `U`-orbit of `f` agree at
  `e_U f`.
* `Representation.averageOver_normalizerConj_smul`: `e_{g U g⁻¹} ρ(g) = ρ(g) e_U` for `g` in the
  normalizer of `N`.
* `Representation.IntertwiningMap.map_averageOver`: `e_U` commutes with `N`-equivariant maps.
-/

public section

open TauCeti
open scoped Pointwise

noncomputable section

namespace Representation

variable {A G E : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module A E] {N : Subgroup G} (ρ : Representation A G E)
  [IsSmooth (ρ.comp N.subtype)]

section Projector

variable [SeparatelyContinuousMul N]

/-- The averaging projector `e_U` of a compact open subgroup `U` of `N`, as a linear endomorphism of
the module underlying a representation of `G` whose restriction to `N` is smooth. -/
def averageOver (U : CompactOpenSubgroup N) (hU : HasUnitProOrder A U.toSubgroup) : E →ₗ[A] E :=
  smoothAverage ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU

variable {U U' : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup)
  (hU' : HasUnitProOrder A U'.toSubgroup) (f : E)

/-- The projector `e_U` is the averaging projector of the restriction of `ρ` to `U`. -/
theorem averageOver_def : averageOver ρ U hU =
    smoothAverage ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU :=
  (rfl)

/-- The average over `U` is fixed by `U`. -/
@[simp]
theorem apply_averageOver_apply {u : N} (hu : u ∈ U) :
    ρ u (averageOver ρ U hU f) = averageOver ρ U hU f :=
  apply_smoothAverage_apply ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU ⟨u, hu⟩ f

/-- Translates by `U` have the same average over `U`. -/
@[simp]
theorem averageOver_apply_apply {u : N} (hu : u ∈ U) :
    averageOver ρ U hU (ρ u f) = averageOver ρ U hU f :=
  smoothAverage_apply_apply ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU ⟨u, hu⟩ f

/-- A vector fixed by `U` is its own average over `U`. -/
theorem averageOver_of_forall_apply_eq {f : E} (h : ∀ u ∈ U, ρ (u : N) f = f) :
    averageOver ρ U hU f = f :=
  smoothAverage_apply_of_mem_invariants ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU
    fun u ↦ h u u.property

/-- **Nested averages** over compact open subgroups `U ≤ U'`: `e_{U'} ∘ e_U = e_{U'}`. -/
@[simp]
theorem averageOver_averageOver_of_ge (h : U ≤ U') :
    averageOver ρ U' hU' (averageOver ρ U hU f) = averageOver ρ U' hU' f :=
  smoothAverage_smoothAverage_of_ge (ρ.comp N.subtype) h hU hU' f

/-- **Nested averages** over compact open subgroups `U ≤ U'`: `e_U ∘ e_{U'} = e_{U'}`. -/
@[simp]
theorem averageOver_averageOver_of_le (h : U ≤ U') :
    averageOver ρ U hU (averageOver ρ U' hU' f) = averageOver ρ U' hU' f :=
  smoothAverage_smoothAverage_of_le (ρ.comp N.subtype) h hU hU' f

/-- Two linear maps that agree on the `U`-orbit of `f` agree at the average of `f`. -/
theorem map_averageOver_congr {W : Type*} [AddCommMonoid W] [Module A W] {φ ψ : E →ₗ[A] W}
    {f : E} (h : ∀ u ∈ U, φ (ρ (u : N) f) = ψ (ρ (u : N) f)) :
    φ (averageOver ρ U hU f) = ψ (averageOver ρ U hU f) :=
  map_smoothAverage_congr ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU fun u ↦ h u u.property

/-- The averaging projector of `U` commutes with maps between representations of `G`, smooth on `N`,
that are equivariant under `N`. -/
theorem IntertwiningMap.map_averageOver {E' : Type*} [AddCommGroup E'] [Module A E']
    {ρ' : Representation A G E'} [IsSmooth (ρ'.comp N.subtype)]
    (T : IntertwiningMap (ρ.comp N.subtype) (ρ'.comp N.subtype)) :
    T (averageOver ρ U hU f) = averageOver ρ' U hU (T f) := by
  rw [averageOver_def, averageOver_def]
  simpa only [IntertwiningMap.coe_res] using
    IntertwiningMap.map_smoothAverage ((ρ.comp N.subtype).comp U.toSubgroup.subtype) hU
      (T.res U.toSubgroup.subtype) f

/-- A vector and its average over `U` have the same class in the coinvariants of `N`. -/
theorem averageOver_sub_mem_ker :
    averageOver ρ U hU f - f ∈ Coinvariants.ker (ρ.comp N.subtype) :=
  coinvariantsKer_comp_le _ U.toSubgroup.subtype (smoothAverage_apply_sub_mem_ker _ hU f)

end Projector

/-- **Conjugation of averaging projectors.** For `g` in the normalizer of `N`, conjugating `U` by
`g` conjugates its averaging projector: `e_{g U g⁻¹} ρ(g) = ρ(g) e_U`. -/
@[simp]
theorem averageOver_normalizerConj_smul [SeparatelyContinuousMul G]
    {U : CompactOpenSubgroup N} (hU : HasUnitProOrder A U.toSubgroup) (f : E)
    (g : Subgroup.normalizer (N : Set G)) :
    averageOver ρ (N.normalizerConj g • U) (hU.smul_compactOpenSubgroup _) (ρ g f) =
      ρ g (averageOver ρ U hU f) := by
  have hmap : U.toSubgroup.map ((N.normalizerConj g).toMulEquiv : N →* N) =
      (N.normalizerConj g • U).toSubgroup :=
    (ContinuousAut.smul_compactOpenSubgroup_toSubgroup (N.normalizerConj g) U).symm
  -- conjugation as an isomorphism `U ≃* g U g⁻¹`
  let e := ((N.normalizerConj g).toMulEquiv.subgroupMap U.toSubgroup).trans
    (MulEquiv.subgroupCongr hmap)
  have he (u : U.toSubgroup) : ((e u : N) : G) = g * (u : N) * (g : G)⁻¹ := by
    rw [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, MulEquiv.coe_subgroupMap_apply]
    exact N.coe_normalizerConj_apply g u
  rw [averageOver_def, averageOver_def]
  refine (map_smoothAverage_of_surjective hU _ e.surjective (ρ g) (fun u v ↦ ?_) f).symm
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply]
  rw [he, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right]

end Representation
