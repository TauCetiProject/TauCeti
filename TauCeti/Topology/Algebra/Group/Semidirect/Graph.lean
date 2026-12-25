/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.GroupTheory.SemidirectProduct.Graph

/-!
# Topology and coordinate homeomorphism of semidirect graph subgroups

When `G` is a topological group, `ι : H →* G` is continuous, and `U : Subgroup G` is normalized by
the image of `ι`, the semidirect graph subgroup `U.semidirectGraph ι hU : Subgroup (G × H)` is
closed whenever `U` is closed (`Subgroup.isClosed_semidirectGraph`), and
`Subgroup.semidirectGraphHomeomorph` identifies `U × H` homeomorphically with
`U.semidirectGraph ι hU` via `(u, h) ↦ (ι h * u, h)`, with group law
`e (u₁, h₁) * e (u₂, h₂) = e (U.semidirectGraphAction ι hU h₂⁻¹ u₁ * u₂, h₁ * h₂)`
(`Subgroup.semidirectGraphHomeomorph_mul`). Additive counterparts (`AddSubgroup.*`) are provided
via `@[to_additive]` except for the bridge
`Subgroup.semidirectGraphHomeomorph_apply_eq_semidirectGraphMulEquiv` to
`Subgroup.semidirectGraphMulEquiv`.

## Main definitions and results

* `Subgroup.isClosed_semidirectGraph`, `AddSubgroup.isClosed_semidirectGraph`: closedness when `U`
  is closed and `ι` is continuous.
* `Subgroup.semidirectGraphHomeomorph`, `AddSubgroup.semidirectGraphHomeomorph`: the coordinate
  homeomorphism `U × H ≃ₜ U.semidirectGraph ι hU`, `(u, h) ↦ (ι h * u, h)` (resp. `(ι h + u, h)`).
* `Subgroup.semidirectGraphHomeomorph_one`, `Subgroup.semidirectGraphHomeomorph_inv`,
  `Subgroup.semidirectGraphHomeomorph_mul` (and additive counterparts): the group identity, inverse,
  and multiplication in chart coordinates.
* `Subgroup.continuous_semidirectGraphAction`, `AddSubgroup.continuous_semidirectGraphAction`:
  the conjugation action of `H` on `U` is jointly continuous.
* `Subgroup.semidirectGraphHomeomorph_apply_eq_semidirectGraphMulEquiv`: bridge relating
  `semidirectGraphHomeomorph` to `Subgroup.semidirectGraphMulEquiv`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/New/Spanning/Bessel/Average.lean` (`New.Shape.besselGraphChart`),
generalized here from `besselU ⋊ U(κ)` to an arbitrary subgroup `U : Subgroup G` normalized by a
continuous homomorphism `ι : H →* G`.
-/

public section

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H]

/-- The semidirect graph subgroup of a closed subgroup along a continuous homomorphism is
closed. -/
@[to_additive /-- The additive semidirect graph subgroup of a closed additive subgroup along a
continuous homomorphism is closed. -/]
theorem isClosed_semidirectGraph {U : Subgroup G} {ι : H →* G}
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G))
    (hU_closed : IsClosed (U : Set G)) (hι : Continuous ι) :
    IsClosed (U.semidirectGraph ι hU : Set (G × H)) := by
  have h_eq : (U.semidirectGraph ι hU : Set (G × H)) =
      (fun s : G × H ↦ (ι s.2)⁻¹ * s.1) ⁻¹' (U : Set G) :=
    Set.ext fun _ ↦ mem_semidirectGraph
  rw [h_eq]
  exact hU_closed.preimage ((hι.comp continuous_snd).inv.mul continuous_fst)

/-- The coordinate homeomorphism `(u, h) ↦ (ι h * u, h)` from `U × H` onto
`U.semidirectGraph ι hU`, with inverse `(g, h) ↦ ((ι h)⁻¹ * g, h)`. -/
@[to_additive /-- The coordinate homeomorphism `(u, h) ↦ (ι h + u, h)` from `U × H` onto
`U.semidirectGraph ι hU`, with inverse `(g, h) ↦ (-ι h + g, h)`. -/]
def semidirectGraphHomeomorph (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (hι : Continuous ι) :
    U × H ≃ₜ U.semidirectGraph ι hU where
  toFun q := ⟨(ι q.2 * q.1.val, q.2), by simp⟩
  invFun s := (⟨(ι s.val.2)⁻¹ * s.val.1, mem_semidirectGraph.1 s.property⟩, s.val.2)
  left_inv q := by ext <;> simp
  right_inv s := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of `Subgroup.semidirectGraphHomeomorph`. -/
@[to_additive (attr := simp) /-- Evaluation of `AddSubgroup.semidirectGraphHomeomorph`. -/]
theorem semidirectGraphHomeomorph_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} (q : U × H) :
    (U.semidirectGraphHomeomorph ι hU hι q).val = (ι q.2 * q.1.val, q.2) := by
  simp [semidirectGraphHomeomorph]

/-- Evaluation of the inverse of `Subgroup.semidirectGraphHomeomorph`. -/
@[to_additive (attr := simp)
/-- Evaluation of the inverse of `AddSubgroup.semidirectGraphHomeomorph`. -/]
theorem semidirectGraphHomeomorph_symm_apply {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι}
    (s : U.semidirectGraph ι hU) :
    (U.semidirectGraphHomeomorph ι hU hι).symm s =
      (⟨(ι s.val.2)⁻¹ * s.val.1, mem_semidirectGraph.1 s.property⟩, s.val.2) := by
  simp [semidirectGraphHomeomorph]

/-- Group multiplication on `U.semidirectGraph ι hU` in `semidirectGraphHomeomorph` coordinates:
`e (u₁, h₁) * e (u₂, h₂) = e (φ h₂⁻¹ u₁ * u₂, h₁ * h₂)`, where
`e = U.semidirectGraphHomeomorph ι hU hι` and `φ = U.semidirectGraphAction ι hU`. -/
@[to_additive (attr := simp)
/-- Group addition on `U.semidirectGraph ι hU` in `semidirectGraphHomeomorph` coordinates:
`e (u₁, h₁) + e (u₂, h₂) = e (φ (-h₂) u₁ + u₂, h₁ + h₂)`, where
`e = U.semidirectGraphHomeomorph ι hU hι` and `φ = U.semidirectGraphAction ι hU`. -/]
theorem semidirectGraphHomeomorph_mul {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι}
    (q₁ q₂ : U × H) :
    U.semidirectGraphHomeomorph ι hU hι q₁ * U.semidirectGraphHomeomorph ι hU hι q₂ =
      U.semidirectGraphHomeomorph ι hU hι
        (U.semidirectGraphAction ι hU q₂.2⁻¹ q₁.1 * q₂.1, q₁.2 * q₂.2) := by
  ext <;> simp [mul_assoc]

/-- The coordinate homeomorphism maps `(1, 1)` to the identity of `U.semidirectGraph ι hU`. -/
@[to_additive (attr := simp)
/-- The coordinate homeomorphism maps `(0, 0)` to `0` in `U.semidirectGraph ι hU`. -/]
theorem semidirectGraphHomeomorph_one {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} :
    U.semidirectGraphHomeomorph ι hU hι (1, 1) = 1 := by
  ext <;> simp

/-- Group inversion on `U.semidirectGraph ι hU` in `semidirectGraphHomeomorph` coordinates:
`(e (u, h))⁻¹ = e (φ h u⁻¹, h⁻¹)`, where `e = U.semidirectGraphHomeomorph ι hU hι` and
`φ = U.semidirectGraphAction ι hU`. -/
@[to_additive (attr := simp)
/-- Group negation on `U.semidirectGraph ι hU` in `semidirectGraphHomeomorph` coordinates:
`-(e (u, h)) = e (φ h (-u), -h)`, where `e = U.semidirectGraphHomeomorph ι hU hι` and
`φ = U.semidirectGraphAction ι hU`. -/]
theorem semidirectGraphHomeomorph_inv {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} (q : U × H) :
    (U.semidirectGraphHomeomorph ι hU hι q)⁻¹ =
      U.semidirectGraphHomeomorph ι hU hι (U.semidirectGraphAction ι hU q.2 q.1⁻¹, q.2⁻¹) := by
  ext <;> simp [mul_assoc]

/-- The coordinate homeomorphism `(u, h) ↦ (ι h * u, h)` is related to
`Subgroup.semidirectGraphMulEquiv` by conjugating the first coordinate by `ι h`. -/
theorem semidirectGraphHomeomorph_apply_eq_semidirectGraphMulEquiv {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} (q : U × H) :
    U.semidirectGraphHomeomorph ι hU hι q =
      U.semidirectGraphMulEquiv ι hU ⟨U.semidirectGraphAction ι hU q.2 q.1, q.2⟩ := by
  ext
  · simp [mul_assoc]
  · simp

/-- The conjugation action `(h, u) ↦ ι h * u * (ι h)⁻¹` of `H` on `U` is jointly continuous when `ι`
is continuous. -/
@[to_additive (attr := fun_prop) /-- The conjugation action `(h, u) ↦ ι h + u - ι h` of `H` on `U`
is jointly continuous when `ι` is continuous. -/]
theorem continuous_semidirectGraphAction {U : Subgroup G} {ι : H →* G}
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (hι : Continuous ι) :
    Continuous fun p : H × U ↦ U.semidirectGraphAction ι hU p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, semidirectGraphAction_apply_val]
  fun_prop

end Subgroup
