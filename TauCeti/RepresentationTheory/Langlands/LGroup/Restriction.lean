/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.RestrictActing
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.Index.Basic

/-!
# Restriction of homomorphisms to an L-group

Let `G = Spec H` be an affine group on which a group `Γ` acts, for example the dual group of a
reductive group over a local field `F` with the action of the Galois group `Γ` of a splitting field.
Let `j : Δ → Γ` be a homomorphism, for example the inclusion of the Galois group over a finite
extension `E` of `F`. A homomorphism `φ : W → G(K) ⋊ Γ`, for example an L-parameter, restricts to a
homomorphism `φ' : W' → G(K) ⋊ Δ` on the preimage `W'` of `Δ` in `W`. This file defines what it
means that `φ'` is the restriction of `φ`. If `j` is injective, then there is at most one
restriction, and there is one if the projection of `φ` to `Γ` is transitive on the cosets of `j(Δ)`.

For finite `Γ` and `Δ` the homomorphism `G(K) ⋊ Δ → G(K) ⋊ Γ` given by `j` is the one on the points
of the affine groups `G ⋊ Δ` and `G ⋊ Γ`.

## Main definitions

* `TauCeti.Langlands.LGroup.IsRestriction`: the restriction of a homomorphism to an L-group.

## Main results

* `TauCeti.Langlands.LGroup.IsRestriction.index_range`: the index of `W'` in `W` is the index of the
  image of `Δ` in `Γ`.
* `TauCeti.Langlands.LGroup.IsRestriction.unique`: uniqueness of the restriction, for injective `j`.
* `TauCeti.Langlands.LGroup.exists_isRestriction`: existence of the restriction, if `j` is injective
  and the projection of `φ` to `Γ` is transitive on the cosets of `j(Δ)`.
* `TauCeti.Langlands.LGroup.mapDomain_restrictActing_semidirectPoint_eq_map`: the homomorphism of
  L-groups given by `j`, on the points of `G ⋊ Δ` and `G ⋊ Γ`.
* `TauCeti.Langlands.LGroup.IsRestriction.mapDomain_comp`: a homomorphism and its restriction agree
  as families of points of `G ⋊ Γ`.
* `TauCeti.Langlands.LGroup.IsRestriction.exists_mapDomain_mul_eq` and
  `TauCeti.Langlands.LGroup.IsRestriction.exists_eq_of_eq_mapDomain`: if the spectrum of `K` is
  connected, then every point of `G ⋊ Γ` is the product of a point of `G ⋊ Δ` and a value of `φ`;
  if `j` is injective and `K` is nontrivial, then `W'` maps onto the fibre product of `W` and the
  points of `G ⋊ Δ`.

## References

* A. Borel, *Automorphic L-functions*, §2, for the L-group.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.ConstantGroup

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ Δ : Type*} [Group Γ]
  [Group Δ] {K : Type*} [CommRing K] [Algebra k K] {W W' : Type*} [Group W] [Group W']

/-- **Restriction of a homomorphism to an L-group.** Let `Γ` act on `G` and let `j : Δ → Γ` be a
homomorphism. The homomorphism `φ' : W' → G(K) ⋊ Δ` is the restriction of `φ : W → G(K) ⋊ Γ` along
`ψ : W' → W` if `ψ` is injective, `φ` and `φ'` agree on `W'`, the image of `W'` is the preimage of
`j(Δ)` under the projection of `φ` to `Γ`, and every coset `j(Δ) γ` contains the projection of an
element of `W`.

The example to have in mind is an L-parameter `φ` of a local field `F` and its restriction `φ'` to
the Weil group of a finite extension `E`, where `Γ` and `Δ` are the Galois groups over `F` and `E`
of a Galois extension of `F` that contains `E`. -/
structure IsRestriction {ρ : Γ →* Aut H} {j : Δ →* Γ} (φ : W →* LGroup ρ K)
    (φ' : W' →* LGroup (ρ.comp j) K) (ψ : W' →* W) : Prop where
  /-- `W'` is a subgroup of `W`. -/
  injective : Function.Injective ψ
  /-- `φ` and `φ'` agree on `W'`. -/
  map_comp : (map (𝟙 H) j (fun _ ↦ by simp) K).comp φ' = φ.comp ψ
  /-- `W'` contains the preimage of `j(Δ)`. -/
  mem_range (w : W) : (φ w).right ∈ j.range → w ∈ ψ.range
  /-- `W` acts transitively on the cosets of `j(Δ)`. -/
  exists_mul_eq (γ : Γ) : ∃ (δ : Δ) (w : W), j δ * (φ w).right = γ

variable {ρ : Γ →* Aut H} {j : Δ →* Γ} {φ : W →* LGroup ρ K} {φ' : W' →* LGroup (ρ.comp j) K}
  {ψ : W' →* W}

namespace IsRestriction

/-- The components in `Γ` of `φ` and `φ'` agree. -/
theorem map_right (h : IsRestriction φ φ' ψ) (w : W') : j (φ' w).right = (φ (ψ w)).right := by
  simpa using congrArg SemidirectProduct.right (DFunLike.congr_fun h.map_comp w)

/-- The components in `G(K)` of `φ` and `φ'` agree. -/
theorem map_left (h : IsRestriction φ φ' ψ) (w : W') : (φ' w).left = (φ (ψ w)).left := by
  simpa using congrArg SemidirectProduct.left (DFunLike.congr_fun h.map_comp w)

/-- The image of `W'` is the preimage of the image of `Δ`. -/
theorem range_eq (h : IsRestriction φ φ' ψ) : ψ.range = j.range.comap (rightHom.comp φ) := by
  refine le_antisymm ?_ fun w hw ↦ h.mem_range w hw
  rintro _ ⟨w, rfl⟩
  exact ⟨(φ' w).right, h.map_right w⟩

/-- The index of `W'` in `W` is the index of the image of `Δ` in `Γ`. -/
theorem index_range (h : IsRestriction φ φ' ψ) : ψ.range.index = j.range.index := by
  rw [h.range_eq, Subgroup.index_comap]
  refine Subgroup.relIndex_eq_index_of_mul_eq_univ (Set.eq_univ_of_forall fun γ ↦ ?_)
  obtain ⟨δ, w, hw⟩ := h.exists_mul_eq γ⁻¹
  refine ⟨((φ w).right)⁻¹, inv_mem ⟨w, rfl⟩, (j δ)⁻¹, inv_mem ⟨δ, rfl⟩, ?_⟩
  simp only [← mul_inv_rev, hw, inv_inv]

/-- If the image of `Δ` in `Γ` has finite index, then so does the image of `W'` in `W`. -/
theorem finiteIndex_range [j.range.FiniteIndex] (h : IsRestriction φ φ' ψ) :
    ψ.range.FiniteIndex :=
  ⟨h.index_range ▸ Subgroup.FiniteIndex.index_ne_zero⟩

/-- If `j` is injective, then `φ` has at most one restriction along `ψ`. -/
theorem unique (hj : Function.Injective j) {φ₁ φ₂ : W' →* LGroup (ρ.comp j) K}
    (h₁ : IsRestriction φ φ₁ ψ) (h₂ : IsRestriction φ φ₂ ψ) : φ₁ = φ₂ :=
  (MonoidHom.cancel_left (map_injective _ _ _ K
    (BialgHom.mapDomain_injective_of_surjective _ Function.surjective_id) hj)).mp
    (h₁.map_comp.trans h₂.map_comp.symm)

end IsRestriction

/-- Let `j` be injective, and let `W` act transitively on the cosets of `j(Δ)` in `Γ`. If `ψ` is an
isomorphism from `W'` to the preimage of `j(Δ)` in `W`, then `φ` has a restriction along `ψ`. -/
theorem exists_isRestriction (hj : Function.Injective j) (hψ : Function.Injective ψ)
    (hrange : ψ.range = j.range.comap (rightHom.comp φ))
    (hφ : ∀ γ : Γ, ∃ (δ : Δ) (w : W), j δ * (φ w).right = γ) :
    ∃ φ' : W' →* LGroup (ρ.comp j) K, IsRestriction φ φ' ψ := by
  have hmem (w : W') : (φ.comp ψ) w ∈
      (map (σ := ρ.comp j) (𝟙 H) j (fun _ ↦ by simp) K).range := by
    obtain ⟨δ, hδ⟩ : ψ w ∈ j.range.comap (rightHom.comp φ) := hrange ▸ ⟨w, rfl⟩
    exact ⟨⟨(φ (ψ w)).left, δ⟩, SemidirectProduct.ext (by simp) (by simpa using hδ)⟩
  exact ⟨(φ.comp ψ).codLift _ (map_injective _ _ _ K
    (BialgHom.mapDomain_injective_of_surjective _ Function.surjective_id) hj) hmem, hψ,
    MonoidHom.comp_codLift .., fun w hw ↦ hrange ▸ Subgroup.mem_comap.mpr hw, hφ⟩

/-- On points, restriction of functions to `G ⋊ Δ` is the homomorphism of L-groups given by `j`. -/
theorem mapDomain_restrictActing_semidirectPoint_eq_map {Γ Δ K : Type u} [Group Γ] [Finite Γ]
    [Group Δ] [Finite Δ] [CommRing K] [Algebra k K] (ρ : Γ →* Aut H) {j : Δ →* Γ}
    (x : LGroup (ρ.comp j) K) :
    BialgHom.mapDomain (restrictActing ρ j).hom (semidirectPoint (ρ.comp j) K x) =
      semidirectPoint ρ K (map (𝟙 H) j (fun _ ↦ by simp) K x) :=
  (mapDomain_restrictActing_semidirectPoint ρ j x.left x.right).trans <|
    congrArg _ <| SemidirectProduct.ext (by simp) (by simp)

/-- Let `φ'` be the restriction of `φ` along `ψ`. Then the points of `G ⋊ Δ` given by `φ'` have as
images in `G ⋊ Γ` the points given by `φ ∘ ψ`. -/
theorem IsRestriction.mapDomain_comp {Γ Δ K : Type u} [Group Γ] [Finite Γ] [Group Δ] [Finite Δ]
    [CommRing K] [Algebra k K] {ρ : Γ →* Aut H} {j : Δ →* Γ} {φ : W →* LGroup ρ K}
    {φ' : W' →* LGroup (ρ.comp j) K} (h : IsRestriction φ φ' ψ) :
    (BialgHom.mapDomain (restrictActing ρ j).hom).comp ((semidirectPoint (ρ.comp j) K).comp φ') =
      ((semidirectPoint ρ K).comp φ).comp ψ := by
  ext1 w
  exact (mapDomain_restrictActing_semidirectPoint_eq_map ρ (φ' w)).trans
    (congrArg _ (DFunLike.congr_fun h.map_comp w))

/-- Let the spectrum of `K` be connected or empty, and let `φ` have a restriction to `G(K) ⋊ Δ`.
Then every point of `G ⋊ Γ` in `K` is the product of a point of `G ⋊ Δ` and a value of `φ`. -/
theorem IsRestriction.exists_mapDomain_mul_eq {Γ Δ K : Type u} [Group Γ] [Finite Γ] [Group Δ]
    [Finite Δ] [CommRing K] [Algebra k K] [PreconnectedSpace (PrimeSpectrum K)] {ρ : Γ →* Aut H}
    {j : Δ →* Γ} {φ : W →* LGroup ρ K} {φ' : W' →* LGroup (ρ.comp j) K} (h : IsRestriction φ φ' ψ)
    (g : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[k] K)) :
    ∃ x w, BialgHom.mapDomain (restrictActing ρ j).hom x * ((semidirectPoint ρ K).comp φ) w =
      g := by
  obtain ⟨⟨n, γ⟩, rfl⟩ := semidirectPoint_surjective ρ g
  obtain ⟨δ, w, hw⟩ := h.exists_mul_eq γ
  let y : LGroup ρ K := ⟨n, γ⟩ * (φ w)⁻¹
  refine ⟨semidirectPoint (ρ.comp j) K ⟨y.left, δ⟩, w, ?_⟩
  rw [mapDomain_restrictActing_semidirectPoint, MonoidHom.comp_apply, ← map_mul]
  refine congrArg _ (eq_mul_inv_iff_mul_eq.mp ?_)
  exact SemidirectProduct.ext rfl (by simp [← hw])

/-- Let `K` be nontrivial, let `j` be injective, and let `φ'` be the restriction of `φ` along `ψ`.
If `φ w` is the image of a point `x` of `G ⋊ Δ`, then `w` is the image of some `w'` in `W'` with
`φ' w' = x`. -/
theorem IsRestriction.exists_eq_of_eq_mapDomain {Γ Δ K : Type u} [Group Γ] [Finite Γ] [Group Δ]
    [Finite Δ] [CommRing K] [Algebra k K] [Nontrivial K] {ρ : Γ →* Aut H} {j : Δ →* Γ}
    {φ : W →* LGroup ρ K} {φ' : W' →* LGroup (ρ.comp j) K} (hj : Function.Injective j)
    (h : IsRestriction φ φ' ψ) (w : W)
    (x : WithConv ((action (ρ.comp j)).coordinateHopfAlgebra →ₐ[k] K))
    (hw : ((semidirectPoint ρ K).comp φ) w = BialgHom.mapDomain (restrictActing ρ j).hom x) :
    ∃ w', ψ w' = w ∧ ((semidirectPoint (ρ.comp j) K).comp φ') w' = x := by
  classical
  have hr : (φ w).right ∈ j.range := by
    by_contra hr
    -- Otherwise the characteristic function of the component of `φ w` vanishes on `G ⋊ Δ`.
    let c := (semidirectProductAlgEquiv ρ).symm (Pi.single (φ w).right 1)
    have hc : (restrictActing ρ j).hom c = 0 := by
      apply (semidirectProductAlgEquiv (ρ.comp j)).injective
      ext δ
      rw [semidirectProductAlgEquiv_restrictActing, AlgEquiv.apply_symm_apply, map_zero,
        Pi.single_eq_of_ne fun hδ ↦ hr ⟨δ, hδ⟩, Pi.zero_apply]
    have hwc : (semidirectPoint ρ K (φ w)).ofConv c = 0 := by
      rw [← MonoidHom.comp_apply, hw, BialgHom.mapDomain_apply_apply, hc, map_zero]
    rw [ofConv_semidirectPoint_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same, map_one] at hwc
    exact one_ne_zero hwc
  obtain ⟨w', rfl⟩ := h.mem_range w hr
  refine ⟨w', rfl, BialgHom.mapDomain_injective_of_surjective _ (restrictActing_surjective ρ hj) ?_⟩
  exact (DFunLike.congr_fun h.mapDomain_comp w').trans hw

end TauCeti.Langlands.LGroup
