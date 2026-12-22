/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Filtration.Restrict
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.GroupTheory.Index.Basic

/-!
# The tower law for Herbrand functions

Let `F` be a filtration of a group `G` and `H' ≤ H` subgroups such that every `G(t)·H'` has finite
index, for instance open subgroups of a compact group. The Herbrand function of `H'` factors
through `H`:

`ψ_{H'} = ψ^H_{H'} ∘ ψ_H`,

where `ψ^H_{H'}` is the Herbrand function of `H'`, read as a subgroup of `H`, for the restricted
filtration `H(w) = G(φ_H(w)) ∩ H`. Equivalently `φ_{H'} = φ_H ∘ φ^H_{H'}`, and restriction is
transitive: restricting `F` to `H` and then to `H'` is restricting `F` to `H'`. For the upper
filtration of the absolute Galois group of a local field `K` and finite separable extensions
`L'/L/K`, this is the transitivity `ψ_{L'/K} = ψ_{L'/L} ∘ ψ_{L/K}` of Herbrand functions
[Serre, *Local Fields*, IV §3, Prop. 15].

The proof differentiates both sides. Since `G(t)` is normal, the modular law gives the
multiplicativity of indices

`[G : G(t)·H'] = [G : G(t)·H] · [H : H(ψ_H(t))·H']`,

using `H(ψ_H(t)) = G(t) ∩ H`. Off the countable set of jumps of the indices, the derivative of
`ψ^H_{H'} ∘ ψ_H` at `t > 0` is therefore `[G : G(t)·H'] / f_{H'}`, the derivative of `ψ_{H'}`,
and both functions vanish at `0`.

## Main results

* `TauCeti.GroupFiltration.index_sup_eq_mul_index_restrict_sup`: the multiplicativity of indices
  in the tower `H' ≤ H ≤ G`.
* `TauCeti.GroupFiltration.herbrandPsi_restrict_herbrandPsi`: the tower law
  `ψ^H_{H'}(ψ_H(u)) = ψ_{H'}(u)`, and its form for the order automorphisms,
  `TauCeti.GroupFiltration.herbrandPsiOrderIso_trans_restrict`.
* `TauCeti.GroupFiltration.herbrandPsiOrderIso_symm_restrict_symm`: the tower law for the inverse
  Herbrand functions, `φ_H(φ^H_{H'}(w)) = φ_{H'}(w)`.
* `TauCeti.GroupFiltration.mem_restrict_restrict`: restriction is transitive.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Chapter IV, §3.
-/

public section

open MeasureTheory Set

namespace TauCeti

namespace GroupFiltration

variable {G : Type*} [Group G] [TopologicalSpace G] (F : GroupFiltration G) {H H' : Subgroup G}
  [∀ t, (F t ⊔ H).FiniteIndex]

/-- **Indices multiply in a tower**: for subgroups `H' ≤ H`,
`[G : G(t)·H'] = [G : G(t)·H] · [H : H(ψ_H(t))·H']`, where `H(ψ_H(t)) = G(t) ∩ H` is the step of
the restricted filtration. -/
theorem index_sup_eq_mul_index_restrict_sup (hH : H' ≤ H) (t : ℝ) :
    (F t ⊔ H').index =
      (F t ⊔ H).index * (F.restrict H (F.herbrandPsi H t) ⊔ H'.subgroupOf H).index := by
  have hsup : (F t).subgroupOf H ⊔ H'.subgroupOf H = (F t ⊔ H').subgroupOf H := by
    refine Subgroup.map_injective H.subtype_injective ?_
    rw [Subgroup.map_sup, Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
      Subgroup.subgroupOf_map_subtype, inf_of_le_left hH, sup_comm (F t) H',
      Subgroup.sup_inf_assoc_of_le_of_normal _ hH, sup_comm]
  rw [restrict_herbrandPsi, hsup, ← Subgroup.relIndex, mul_comm,
    ← Subgroup.relIndex_sup_left_of_le le_sup_left H,
    Subgroup.relIndex_mul_index (sup_le_sup_left hH _)]

/-- If every `G(t)·H'` has finite index and `H' ≤ H`, then every `H(w)·H'` has finite index in
`H`, for the restricted filtration of `H`. -/
theorem finiteIndex_restrict_sup_subgroupOf [∀ t, (F t ⊔ H').FiniteIndex] (hH : H' ≤ H)
    (w : ℝ) : (F.restrict H w ⊔ H'.subgroupOf H).FiniteIndex := by
  obtain ⟨t, rfl⟩ := surjective_herbrandPsi (F := F) (H := H) w
  refine ⟨fun h ↦ Subgroup.FiniteIndex.index_ne_zero (H := F t ⊔ H') ?_⟩
  rw [F.index_sup_eq_mul_index_restrict_sup hH t, h, mul_zero]

/-- **The tower law for Herbrand functions**: for subgroups `H' ≤ H` with every `G(t)·H'` of
finite index, `ψ_{H'} = ψ^H_{H'} ∘ ψ_H`, where `ψ^H_{H'}` is the Herbrand function of `H'`, read
in `H`, for the restricted filtration of `H`. -/
@[simp]
theorem herbrandPsi_restrict_herbrandPsi [∀ t, (F t ⊔ H').FiniteIndex] (hH : H' ≤ H) (u : ℝ) :
    (F.restrict H).herbrandPsi (H'.subgroupOf H) (F.herbrandPsi H u) = F.herbrandPsi H' u := by
  have := F.finiteIndex_restrict_sup_subgroupOf hH
  rcases le_total u 0 with hu | hu
  · rw [herbrandPsi_of_nonpos hu, herbrandPsi_of_nonpos hu, herbrandPsi_of_nonpos hu]
  -- `[G : G(t)·H'] = [G : G(t)·H] · [H : H(ψ_H(t))·H']`, and all three indices are monotone in
  -- `t`, hence have countably many jumps.
  have hb (t : ℝ) : ((F t ⊔ H').index : ℝ) =
      (F t ⊔ H).index * (F.restrict H (F.herbrandPsi H t) ⊔ H'.subgroupOf H).index := by
    exact_mod_cast F.index_sup_eq_mul_index_restrict_sup hH t
  have hb0 := hb 0
  rw [herbrandPsi_zero] at hb0
  have ha : Monotone fun t ↦ ((F t ⊔ H).index : ℝ) := Nat.mono_cast.comp monotone_index_sup
  have hc : Monotone fun w ↦ ((F.restrict H w ⊔ H'.subgroupOf H).index : ℝ) :=
    Nat.mono_cast.comp monotone_index_sup
  have hs := ha.countable_not_continuousAt.union
    (hc.countable_not_continuousAt.preimage (strictMono_herbrandPsi (F := F) (H := H)).injective)
  -- Off the jumps, `ψ^H_{H'} ∘ ψ_H` has the derivative `[G : G(t)·H'] / f_{H'}` of `ψ_{H'}`.
  have key := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t ↦ (F.restrict H).herbrandPsi (H'.subgroupOf H) (F.herbrandPsi H t))
    (fun t ↦ ((F t ⊔ H').index : ℝ) / (F 0 ⊔ H').index) hu hs
    (by fun_prop : Continuous _).continuousOn (fun t ht ↦ ?_)
    ((Nat.mono_cast.comp (monotone_index_sup (F := F) (H := H'))).intervalIntegrable.div_const _)
  · rw [herbrandPsi_zero, herbrandPsi_zero, sub_zero, intervalIntegral.integral_div] at key
    rw [← key, herbrandPsi_of_nonneg hu]
  · simp only [mem_sdiff, mem_Ioo, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at ht
    obtain ⟨⟨ht0, -⟩, hat, hct⟩ := ht
    have hψ := hasDerivAt_herbrandPsi (F := F) (H := H) ht0.le hat
    have hψ' := hasDerivAt_herbrandPsi (F := F.restrict H) (H := H'.subgroupOf H)
      (herbrandPsi_zero (F := F) (H := H) ▸ (strictMono_herbrandPsi ht0).le) hct
    refine (hψ'.comp t hψ).congr_deriv ?_
    have ha0 : ((F 0 ⊔ H).index : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
    have hc0 : ((F.restrict H 0 ⊔ H'.subgroupOf H).index : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
    rw [hb t, hb0]
    field_simp

/-- **The tower law for Herbrand functions**, as composition of functions:
`ψ^H_{H'} ∘ ψ_H = ψ_{H'}` for subgroups `H' ≤ H` with every `G(t)·H'` of finite index. -/
theorem herbrandPsi_restrict_comp_herbrandPsi [∀ t, (F t ⊔ H').FiniteIndex] (hH : H' ≤ H) :
    (F.restrict H).herbrandPsi (H'.subgroupOf H) ∘ F.herbrandPsi H = F.herbrandPsi H' :=
  funext (F.herbrandPsi_restrict_herbrandPsi hH)

/-- **The tower law for Herbrand order automorphisms**: `ψ_{H'} = ψ^H_{H'} ∘ ψ_H` as order
automorphisms of `ℝ`. Pointwise, for the inverses `φ`, this is
`herbrandPsiOrderIso_symm_restrict_symm`. -/
theorem herbrandPsiOrderIso_trans_restrict [∀ t, (F t ⊔ H').FiniteIndex]
    [∀ w, (F.restrict H w ⊔ H'.subgroupOf H).FiniteIndex] (hH : H' ≤ H) :
    (F.herbrandPsiOrderIso H).trans ((F.restrict H).herbrandPsiOrderIso (H'.subgroupOf H)) =
      F.herbrandPsiOrderIso H' :=
  OrderIso.ext <| by
    rw [OrderIso.coe_trans, coe_herbrandPsiOrderIso, coe_herbrandPsiOrderIso,
      coe_herbrandPsiOrderIso, herbrandPsi_restrict_comp_herbrandPsi F hH]

/-- **The tower law for the inverse Herbrand functions**: `φ_H(φ^H_{H'}(w)) = φ_{H'}(w)` for
subgroups `H' ≤ H` with every `G(t)·H'` of finite index, where `φ^H_{H'}` is the inverse of the
Herbrand function of `H'`, read in `H`, for the restricted filtration of `H`. -/
@[simp]
theorem herbrandPsiOrderIso_symm_restrict_symm [∀ t, (F t ⊔ H').FiniteIndex]
    [∀ w, (F.restrict H w ⊔ H'.subgroupOf H).FiniteIndex] (hH : H' ≤ H) (w : ℝ) :
    (F.herbrandPsiOrderIso H).symm (((F.restrict H).herbrandPsiOrderIso (H'.subgroupOf H)).symm w) =
      (F.herbrandPsiOrderIso H').symm w := by
  rw [← F.herbrandPsiOrderIso_trans_restrict hH, OrderIso.symm_trans_apply]

/-- **Restriction is transitive**: for subgroups `H' ≤ H` with every `G(t)·H'` of finite index,
an element of `H'`, read in `H`, lies in the step at `w` of the restriction to `H'` of the
restricted filtration of `H` exactly when it lies in `G(φ_{H'}(w))`, that is, in the step at `w`
of the restriction of `F` to `H'`. -/
theorem mem_restrict_restrict [∀ t, (F t ⊔ H').FiniteIndex]
    [∀ w, (F.restrict H w ⊔ H'.subgroupOf H).FiniteIndex] (hH : H' ≤ H) {w : ℝ}
    {x : H'.subgroupOf H} :
    x ∈ (F.restrict H).restrict (H'.subgroupOf H) w ↔
      ((x : H) : G) ∈ F ((F.herbrandPsiOrderIso H').symm w) := by
  rw [mem_restrict, mem_restrict, F.herbrandPsiOrderIso_symm_restrict_symm hH]

end GroupFiltration

end TauCeti
