/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Transgression on locally constant cochains

Let `N` be a closed central subgroup of a profinite group `G` and let `χ : N → D` be a character
with open kernel. Extending `χ` along a continuous section of `G → G ⧸ N` gives a locally constant
function on `G` whose coboundary descends to a locally constant `2`-cocycle on `G ⧸ N`, for the
trivial action on `D`. The class of this cocycle is the transgression of `χ`.

## Main results

* `TauCeti.exists_isLocallyConstant_eq_add_sub_of_le_center`: the extension of `χ` and the
  `2`-cocycle on the quotient.
-/

public section

namespace TauCeti

variable {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Transgression of a character of a central subgroup, on cochains.** Let `N` be a closed central
subgroup of a profinite group `G` and `χ` a character of `N` with open kernel. Then `χ` extends to a
locally constant `β : G → D` with `β (g * n) = β g + χ n`, and the coboundary of `β` descends to a
locally constant `2`-cocycle `c` on `G ⧸ N`. In the terms of
`TauCeti.ContCohomology.IsTransgressionLift`, `β` is a transgression lift of `χ` and `c` represents
its transgression, for trivial discrete coefficients written without a topology on `D`. -/
theorem exists_isLocallyConstant_eq_add_sub_of_le_center [CompactSpace G]
    [TotallyDisconnectedSpace G] [AddCommGroup D] {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) (hNc : N ≤ Subgroup.center G) {χ : N →* Multiplicative D}
    (hχ : IsOpen (χ.ker : Set N)) :
    ∃ (β : G → D) (c : G ⧸ N → G ⧸ N → D), IsLocallyConstant β ∧
      IsLocallyConstant (Function.uncurry c) ∧
      (∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z) ∧
      (∀ (g : G) (n : N), β (g * n) = β g + (χ n).toAdd) ∧
      ∀ g h : G, c g h = β g + β h - β (g * h) := by
  obtain ⟨w, -, hw, -, -, hwmul, -, -⟩ := exists_continuous_leftCosetFactorization N hN
  let β : G → D := fun g ↦ (χ (w g)).toAdd
  have hβ : IsLocallyConstant β :=
    ((χ.isLocallyConstant_of_isOpen_ker hχ).comp_continuous hw).comp Multiplicative.toAdd
  have hβmul (g : G) (n : N) : β (g * n) = β g + (χ n).toAdd := by
    simp only [β, hwmul, map_mul, toAdd_mul]
  let c : G ⧸ N → G ⧸ N → D := fun x y ↦ β x.out + β y.out - β (x.out * y.out)
  have hc (g h : G) : c g h = β g + β h - β (g * h) := by
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul N g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N h
    have hmn : g * m * (h * n) = g * h * (m * n : N) := by
      rw [Subgroup.coe_mul, mul_assoc, ← mul_assoc (m : G),
        ← Subgroup.mem_center_iff.1 (hNc m.property) h]
      simp only [mul_assoc]
    simp only [c, hm, hn, hmn, hβmul, map_mul, toAdd_mul]
    abel
  have hcomp : IsLocallyConstant fun p : G × G ↦ β p.1 + β p.2 - β (p.1 * p.2) :=
    ((hβ.comp_continuous continuous_fst).add (hβ.comp_continuous continuous_snd)).sub
      (hβ.comp_continuous continuous_mul)
  refine ⟨β, c, hβ, fun s ↦ ?_, fun x y z ↦ ?_, hβmul, hc⟩
  · have hq := (QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := N))
    rw [← hq.isQuotientMap.isOpen_preimage, ← Set.preimage_comp]
    convert hcomp s using 2
    exact funext fun p ↦ hc p.1 p.2
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    simp only [← QuotientGroup.mk_mul, hc, mul_assoc]
    abel

end TauCeti
