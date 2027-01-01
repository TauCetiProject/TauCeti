/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The commutator map of an endomorphism of a contracted group

For an endomorphism `φ` of a group `G`, `MonoidHom.commutatorMap φ` is the map `g ↦ g / φ g`. If
`φ` is conjugation by an element `m` of a larger group, it is `g ↦ g m g⁻¹ m⁻¹`, so its values,
multiplied by `m`, are the conjugates of `m` by the elements of `G`.

Let `G` be a topological group and suppose that the iterates of an automorphism `D` commuting with
`φ` contract every element of `G` to `1`. Then the commutator map commutes with `D`, and its
behaviour near `1` determines its behaviour everywhere: it is injective if it is injective near `1`,
surjective if its image is a neighbourhood of `1`, and a homeomorphism if in addition `φ` is
continuous and the map is open at `1`.

## Main results

* `MonoidHom.fixedPointFree_of_tendsto_iterate`: injectivity near `1` implies that `φ` fixes only
  `1`, so that the commutator map is injective by
  `MonoidHom.FixedPointFree.commutatorMap_injective`.
* `MonoidHom.commutatorMap_surjective_of_tendsto_iterate`: surjectivity near `1` implies
  surjectivity.
* `MonoidHom.isOpenMap_commutatorMap`: openness at `1` implies openness.
* `MonoidHom.isHomeomorph_commutatorMap_of_tendsto_iterate`: the commutator map is a homeomorphism
  if `φ` is continuous and the map is injective near `1` and open at `1`.
-/

public section

open Filter Function Set Topology

namespace MonoidHom

variable {G : Type*} [Group G] {φ : G →* G}

/-- The commutator map turns left translation by `x` into left translation by `x` followed by right
translation by `(φ x)⁻¹`. -/
theorem commutatorMap_mul (φ : G →* G) (x y : G) :
    commutatorMap φ (x * y) = x * commutatorMap φ y * (φ x)⁻¹ := by
  simp [div_eq_mul_inv, mul_assoc]

/-- The commutator map of `φ` commutes with the endomorphisms that commute with `φ`. -/
theorem commute_commutatorMap {F : Type*} [FunLike F G G] [MonoidHomClass F G G] {D : F}
    (hφD : Function.Commute φ D) : Function.Commute (commutatorMap φ) D := fun g ↦ by
  simp [map_div, hφD g]

/-- An isomorphism of groups that intertwines `φ` and `ψ` intertwines their commutator maps. -/
theorem commutatorMap_semiconj {G' : Type*} [Group G'] {φ : G → G} {ψ : G' → G'} (e : G ≃* G')
    (h : Semiconj e φ ψ) : Semiconj e (commutatorMap φ) (commutatorMap ψ) := fun g ↦ by
  simp only [commutatorMap_apply, map_div, h.eq]

variable [TopologicalSpace G]

section Contraction

variable {D : G ≃* G} (hD : ∀ g, Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1))
  (hφD : Function.Commute φ D)

include hD hφD

/-- Suppose that the iterates of an automorphism commuting with `φ` contract every element to `1`.
If the commutator map of `φ` is injective near `1`, then `φ` fixes no element other than `1`. -/
theorem fixedPointFree_of_tendsto_iterate {V : Set G} (hV : V ∈ 𝓝 1)
    (hinj : InjOn (commutatorMap φ) V) : FixedPointFree φ := fun g hg ↦ by
  obtain ⟨n, hn⟩ := ((hD g).eventually hV).exists
  have h : D^[n] g = 1 := hinj hn (mem_of_mem_nhds hV) <| by
    simp only [commutatorMap_apply, (hφD.iterate_right n).eq g, hg, div_self', map_one]
  exact (D.injective.iterate n) (h.trans (iterate_map_one D n).symm)

/-- Suppose that the iterates of an automorphism commuting with `φ` contract every element to `1`.
If the image of the commutator map of `φ` is a neighbourhood of `1`, then the map is surjective. -/
theorem commutatorMap_surjective_of_tendsto_iterate (h : Set.range (commutatorMap φ) ∈ 𝓝 1) :
    Surjective (commutatorMap φ) := fun g ↦ by
  obtain ⟨n, x, hx⟩ := ((hD g).eventually h).exists
  obtain ⟨y, rfl⟩ := (D.surjective.iterate n) x
  exact ⟨y, (D.injective.iterate n) (((commute_commutatorMap hφD).iterate_right n y).symm.trans hx)⟩

end Contraction

/-- The commutator map is open if it is open at `1`. -/
theorem isOpenMap_commutatorMap [ContinuousMul G]
    (h : 𝓝 1 ≤ map (commutatorMap φ) (𝓝 1)) : IsOpenMap (commutatorMap φ) := by
  refine isOpenMap_iff_nhds_le.2 fun x ↦ ?_
  let e : G ≃ₜ G := (Homeomorph.mulLeft x).trans (Homeomorph.mulRight (φ x)⁻¹)
  have he : commutatorMap φ ∘ Homeomorph.mulLeft x = e ∘ commutatorMap φ :=
    funext fun y ↦ commutatorMap_mul φ x y
  have hx : Homeomorph.mulLeft x 1 = x := mul_one x
  have hex : e 1 = commutatorMap φ x := by simp [e, div_eq_mul_inv]
  calc 𝓝 (commutatorMap φ x) = map e (𝓝 1) := by rw [e.map_nhds_eq, hex]
    _ ≤ map e (map (commutatorMap φ) (𝓝 1)) := map_mono h
    _ = map (commutatorMap φ) (𝓝 x) := by
      rw [map_map, ← he, ← map_map, Homeomorph.map_nhds_eq, hx]

/-- **The commutator map of an endomorphism of a contracted group is a homeomorphism** if it is
injective near `1` and open at `1`. Here `φ` is continuous and the iterates of an automorphism
commuting with `φ` contract every element to `1`. -/
theorem isHomeomorph_commutatorMap_of_tendsto_iterate [IsTopologicalGroup G] (hφ : Continuous φ)
    {D : G ≃* G} (hD : ∀ g, Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1))
    (hφD : Function.Commute φ D) {V : Set G} (hV : V ∈ 𝓝 1) (hinj : InjOn (commutatorMap φ) V)
    (h : 𝓝 1 ≤ map (commutatorMap φ) (𝓝 1)) : IsHomeomorph (commutatorMap φ) where
  continuous := continuous_id.div' hφ
  isOpenMap := isOpenMap_commutatorMap h
  bijective := ⟨(fixedPointFree_of_tendsto_iterate hD hφD hV hinj).commutatorMap_injective,
    commutatorMap_surjective_of_tendsto_iterate hD hφD (h range_mem_map)⟩

end MonoidHom
