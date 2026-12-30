/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Unramified homomorphisms of L-groups

Let a group `W` act on affine groups `G₁` and `G₂`, and let `ρ : G₁(K) ⋊ W → G₂(K) ⋊ W` be a
homomorphism over `W`, for example an L-homomorphism. For a subgroup `I` of `W`, the homomorphism
`ρ` is **unramified on `I`** if `ρ (1, w) = (1, w)` for all `w ∈ I`. If `W` is the Weil group of a
number field and `I` is the image of the inertia group of a finite place `v` under a local Weil map,
this says that `ρ` is unramified at `v`.

If `W` acts through a quotient `η : W → W'` with kernel `I`, then `ρ` is unramified on `I` exactly
when it induces a homomorphism `G₁(K) ⋊ W' → G₂(K) ⋊ W'`. For the quotient of a local Weil group by
its inertia group, the induced homomorphism acts on the coset of Frobenius, which contains the
Satake parameters of the spherical representations. This is how an L-homomorphism transports Satake
parameters in the statement of functoriality.

Suppose that a neighbourhood of `1` in `W` acts trivially on `G₂` and that `G₂(K)` has no small
subgroups, for example because `K` is `ℂ` and `G₂` has finite type over a field. Then a continuous
`ρ` is unramified on every sufficiently small subgroup of `W`. So it is unramified on almost all
members of a family of subgroups that shrinks to `1`.

## Main definitions

* `TauCeti.Langlands.LGroup.IsUnramifiedOn`: the homomorphism `ρ` is unramified on the subgroup `I`.
* `TauCeti.Langlands.LGroup.IsUnramifiedOn.descend`: the homomorphism induced by `ρ` on the L-groups
  for a quotient of `W` on whose kernel `ρ` is unramified.

## Main results

* `TauCeti.Langlands.LHom.isUnramifiedOn_pointHom_iff`: the point homomorphism of an L-homomorphism
  `(f, a)` is unramified on `I` exactly when the cocycle `a` is trivial on `I`.
* `TauCeti.Langlands.LGroup.isUnramifiedOn_conj_iff` and
  `TauCeti.Langlands.LGroup.isUnramifiedOn_subgroupMap_conj_iff`: if `I` acts trivially on `G₂`,
  then being unramified on `I` depends only on the equivalence class of `ρ` under `G₂(K)` and on the
  conjugacy class of `I`.
* `TauCeti.Langlands.LGroup.isUnramifiedOn_iff_isUnramifiedOn_subgroupMap`: compatibility with
  pull-back along a homomorphism `W' → W`.
* `TauCeti.Langlands.LGroup.exists_comp_map_eq_iff_isUnramifiedOn`: `ρ` descends to a quotient of
  `W` exactly when it is unramified on the kernel.
* `TauCeti.Langlands.LGroup.IsUnramifiedOn.isSemisimple_descend`: if `ρ` preserves semisimple
  elements, then so does the induced homomorphism.
* `TauCeti.Langlands.LGroup.eventually_isUnramifiedOn`: if a neighbourhood of `1` in `W` acts
  trivially on `G₂` and `G₂(K)` has no small subgroups, then a continuous `ρ` is unramified on
  almost all members of a family of subgroups that shrinks to `1`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§8 and 15.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

namespace LGroup

section Algebra

variable {k : Type u} [CommRing k] {H₁ H₂ H₃ : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ₁ : W →* Aut H₁} {σ₂ : W →* Aut H₂} {σ₃ : W →* Aut H₃} {K : Type*} [CommRing K] [Algebra k K]
  {ρ : LGroup σ₁ K →* LGroup σ₂ K} {I J : Subgroup W}

/-- A homomorphism `ρ : G₁(K) ⋊ W → G₂(K) ⋊ W` of L-groups is **unramified on** a subgroup `I` of
`W` if `ρ (1, w) = (1, w)` for all `w ∈ I`. -/
def IsUnramifiedOn (ρ : LGroup σ₁ K →* LGroup σ₂ K) (I : Subgroup W) : Prop :=
  ∀ w ∈ I, ρ (inr w) = inr w

theorem isUnramifiedOn_iff : IsUnramifiedOn ρ I ↔ ∀ w ∈ I, ρ (inr w) = inr w :=
  .rfl

/-- A homomorphism over `W` is unramified on `I` exactly when its cocycle `w ↦ (ρ (1, w)).left` is
trivial on `I`. -/
theorem isUnramifiedOn_iff_left_eq_one (hρ : rightHom.comp ρ = rightHom) :
    IsUnramifiedOn ρ I ↔ ∀ w ∈ I, (ρ (inr w)).left = 1 := by
  simp [isUnramifiedOn_iff, SemidirectProduct.ext_iff, right_apply_of_rightHom_comp hρ]

/-- The subgroups on which `ρ` is unramified are those contained in the subgroup of all `w` with
`ρ (1, w) = (1, w)`. -/
theorem isUnramifiedOn_iff_le_eqLocus :
    IsUnramifiedOn ρ I ↔ I ≤ (ρ.comp inr).eqLocus inr :=
  .rfl

theorem IsUnramifiedOn.mono (h : IsUnramifiedOn ρ J) (hI : I ≤ J) : IsUnramifiedOn ρ I :=
  fun w hw ↦ h w (hI hw)

variable (ρ) in
@[simp]
theorem isUnramifiedOn_bot : IsUnramifiedOn ρ ⊥ := by
  simp [isUnramifiedOn_iff]

@[simp]
theorem isUnramifiedOn_sup :
    IsUnramifiedOn ρ (I ⊔ J) ↔ IsUnramifiedOn ρ I ∧ IsUnramifiedOn ρ J := by
  simp [isUnramifiedOn_iff_le_eqLocus]

/-- The homomorphism of L-groups induced by an equivariant homomorphism of affine groups, for
example the identity, is unramified everywhere. -/
@[simp]
theorem isUnramifiedOn_map_id_right (φ : H₂ ⟶ H₁)
    (h : ∀ w, (σ₂ (MonoidHom.id W w)).asIso.hom ≫ φ = φ ≫ (σ₁ w).asIso.hom) :
    IsUnramifiedOn (map φ (.id W) h K) I :=
  fun w _ ↦ by simp

variable (σ₁ K I) in
@[simp]
theorem isUnramifiedOn_id : IsUnramifiedOn (MonoidHom.id (LGroup σ₁ K)) I :=
  fun _ _ ↦ rfl

/-- A composite of homomorphisms that are unramified on `I` is unramified on `I`. -/
theorem IsUnramifiedOn.comp {ρ' : LGroup σ₂ K →* LGroup σ₃ K} (h' : IsUnramifiedOn ρ' I)
    (h : IsUnramifiedOn ρ I) : IsUnramifiedOn (ρ'.comp ρ) I :=
  fun w hw ↦ by rw [MonoidHom.comp_apply, h w hw, h' w hw]

/-- **Equivalent homomorphisms.** If `I` acts trivially on `G₂`, then conjugating `ρ` by a point of
`G₂` does not change whether it is unramified on `I`. -/
theorem isUnramifiedOn_conj_iff (hI : I ≤ σ₂.ker) (g : WithConv (H₂ →ₐ[k] K)) :
    IsUnramifiedOn ((MulAut.conj (inl g : LGroup σ₂ K)).toMonoidHom.comp ρ) I ↔
      IsUnramifiedOn ρ I := by
  refine forall₂_congr fun w hw ↦ ?_
  have h : MulAut.conj (inl g : LGroup σ₂ K) (inr w) = inr w := by
    rw [MulAut.conj_apply, (commute_inl_inr_of_mem_ker (hI hw) g).eq, mul_inv_cancel_right]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact ⟨fun h' ↦ (MulAut.conj _).injective (h'.trans h.symm), fun h' ↦ by rw [h', h]⟩

/-- **Conjugate subgroups.** If `I` acts trivially on `G₂`, then a homomorphism over `W` is
unramified on a conjugate of `I` exactly when it is unramified on `I`. For an inertia group this
says that the notion does not depend on the choice of the local Weil map in its conjugacy class. -/
theorem isUnramifiedOn_subgroupMap_conj_iff (hρ : rightHom.comp ρ = rightHom) (hI : I ≤ σ₂.ker)
    (u : W) :
    IsUnramifiedOn ρ (I.map (MulAut.conj u).toMonoidHom) ↔ IsUnramifiedOn ρ I := by
  simp only [isUnramifiedOn_iff, Subgroup.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun w hw ↦ ?_
  -- `ρ (1, u) = (a, u)`, and `a` commutes with `(1, u * w * u⁻¹)`, which acts trivially.
  have h : ρ (inr u) * inr w * (ρ (inr u))⁻¹ = inr (u * w * u⁻¹) := by
    have hc := commute_inl_inr_of_mem_ker (K := K) (σ₂.normal_ker.conj_mem w (hI hw) u)
      (ρ (inr u)).left
    rw [← inl_left_mul_inr_right (ρ (inr u)), right_apply_of_rightHom_comp hρ, right_inr]
    simp only [map_mul, map_inv, mul_inv_rev] at hc ⊢
    simpa only [mul_assoc, mul_inv_cancel_right] using hc.mul_inv_cancel
  have h' : ρ (inr (u * w * u⁻¹)) = ρ (inr u) * ρ (inr w) * (ρ (inr u))⁻¹ := by
    simp only [_root_.map_mul, _root_.map_inv]
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h', ← h, mul_left_inj, mul_right_inj]

/-- **Pull-back.** Let `ι : W' → W` be a homomorphism and let `ρ'`, a homomorphism over `W'`, be the
pull-back of `ρ` along `ι`. Then `ρ'` is unramified on `I` exactly when `ρ` is unramified on `ι(I)`.
This applies to the restriction of an L-homomorphism to a place, where `ι` is the local Weil map,
and to the inflation from the Galois form to the Weil form of the L-group. -/
theorem isUnramifiedOn_iff_isUnramifiedOn_subgroupMap {W' : Type*} [Group W'] {ι : W' →* W}
    {ρ' : LGroup (σ₁.comp ι) K →* LGroup (σ₂.comp ι) K} (hρ' : rightHom.comp ρ' = rightHom)
    (h : (map (𝟙 H₂) ι (fun _ ↦ by simp) K).comp ρ' =
      ρ.comp (map (𝟙 H₁) ι (fun _ ↦ by simp) K)) (I : Subgroup W') :
    IsUnramifiedOn ρ' I ↔ IsUnramifiedOn ρ (I.map ι) := by
  simp only [isUnramifiedOn_iff_left_eq_one hρ', isUnramifiedOn_iff, Subgroup.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun w _ ↦ ?_
  have h' := DFunLike.congr_fun h (inr w)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inr] at h'
  rw [← h']
  simp [SemidirectProduct.ext_iff, right_apply_of_rightHom_comp hρ']

section Descend

variable {W' : Type*} [Group W'] {η : W →* W'} {τ₁ : W' →* Aut H₁} {τ₂ : W' →* Aut H₂}
  {τ₃ : W' →* Aut H₃} {ρ : LGroup (τ₁.comp η) K →* LGroup (τ₂.comp η) K}

private theorem IsUnramifiedOn.ker_le (h : IsUnramifiedOn ρ η.ker) :
    (map (𝟙 H₁) η (σ := τ₁.comp η) (σ' := τ₁) (fun _ ↦ by simp) K).ker ≤
      ((map (𝟙 H₂) η (σ := τ₂.comp η) (σ' := τ₂) (fun _ ↦ by simp) K).comp ρ).ker := by
  rw [ker_map _ _ _ K Function.surjective_id]
  rintro _ ⟨w, hw, rfl⟩
  simp [h w hw, MonoidHom.mem_ker.mp hw]

/-- **The induced homomorphism.** Let `W` act on `G₁` and `G₂` through a surjection `η : W → W'`,
and let `ρ : G₁(K) ⋊ W → G₂(K) ⋊ W` be unramified on the kernel of `η`. This is the homomorphism
`G₁(K) ⋊ W' → G₂(K) ⋊ W'` induced by `ρ`. -/
def IsUnramifiedOn.descend (h : IsUnramifiedOn ρ η.ker) (hη : Function.Surjective η) :
    LGroup τ₁ K →* LGroup τ₂ K :=
  MonoidHom.liftOfSurjective _ (map_id_left_surjective K hη) ⟨_, h.ker_le⟩

/-- The induced homomorphism maps the class of `x` to the class of `ρ x`. -/
@[simp]
theorem IsUnramifiedOn.descend_map (h : IsUnramifiedOn ρ η.ker) (hη : Function.Surjective η)
    (x : LGroup (τ₁.comp η) K) :
    h.descend hη (map (𝟙 H₁) η (fun _ ↦ by simp) K x) =
      map (𝟙 H₂) η (fun _ ↦ by simp) K (ρ x) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-- The induced homomorphism maps a point `g` of `G₁` to the class of `ρ (g, 1)`. -/
@[simp]
theorem IsUnramifiedOn.descend_inl (h : IsUnramifiedOn ρ η.ker) (hη : Function.Surjective η)
    (g : WithConv (H₁ →ₐ[k] K)) :
    h.descend hη (inl g) = map (𝟙 H₂) η (fun _ ↦ by simp) K (ρ (inl g)) := by
  rw [← h.descend_map hη, map_inl]
  simp

/-- The induced homomorphism maps the image of `w ∈ W` to the class of `ρ (1, w)`. -/
@[simp]
theorem IsUnramifiedOn.descend_inr (h : IsUnramifiedOn ρ η.ker) (hη : Function.Surjective η)
    (w : W) :
    h.descend hη (inr (η w)) = map (𝟙 H₂) η (fun _ ↦ by simp) K (ρ (inr w)) := by
  rw [← h.descend_map hη, map_inr]

/-- The induced homomorphism is characterised by its compatibility with `ρ`. -/
theorem IsUnramifiedOn.eq_descend (h : IsUnramifiedOn ρ η.ker) (hη : Function.Surjective η)
    {ρ' : LGroup τ₁ K →* LGroup τ₂ K}
    (hρ' : ρ'.comp (map (𝟙 H₁) η (fun _ ↦ by simp) K) =
      (map (𝟙 H₂) η (fun _ ↦ by simp) K).comp ρ) : ρ' = h.descend hη :=
  MonoidHom.eq_liftOfRightInverse _ _ _ _ h.ker_le _ hρ'

/-- A homomorphism over `W` induces a homomorphism over `W'`. In particular the homomorphism induced
on the quotient by inertia maps the coset of Frobenius to the coset of Frobenius. -/
theorem IsUnramifiedOn.rightHom_comp_descend (h : IsUnramifiedOn ρ η.ker)
    (hη : Function.Surjective η) (hρ : rightHom.comp ρ = rightHom) :
    rightHom.comp (h.descend hη) = rightHom := by
  refine MonoidHom.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := map_id_left_surjective K hη y
  simp [right_apply_of_rightHom_comp hρ]

/-- **Descent and ramification.** A homomorphism over `W` induces a homomorphism of the L-groups for
the quotient `W'` of `W` exactly when it is unramified on the kernel of `W → W'`. -/
theorem exists_comp_map_eq_iff_isUnramifiedOn (hη : Function.Surjective η)
    (hρ : rightHom.comp ρ = rightHom) :
    (∃ ρ' : LGroup τ₁ K →* LGroup τ₂ K, ρ'.comp (map (𝟙 H₁) η (fun _ ↦ by simp) K) =
      (map (𝟙 H₂) η (fun _ ↦ by simp) K).comp ρ) ↔ IsUnramifiedOn ρ η.ker := by
  refine ⟨fun ⟨ρ', h⟩ ↦ (isUnramifiedOn_iff_left_eq_one hρ).mpr fun w hw ↦ ?_,
    fun h ↦ ⟨h.descend hη, MonoidHom.ext (h.descend_map hη)⟩⟩
  have hw' := congrArg SemidirectProduct.left (DFunLike.congr_fun h (inr w))
  simpa [MonoidHom.mem_ker.mp hw] using hw'.symm

variable (τ₁ K) in
/-- The identity induces the identity. -/
@[simp]
theorem IsUnramifiedOn.descend_id (hη : Function.Surjective η) :
    (isUnramifiedOn_id (τ₁.comp η) K η.ker).descend hη = MonoidHom.id (LGroup τ₁ K) :=
  (IsUnramifiedOn.eq_descend _ hη rfl).symm

/-- A composite induces the composite of the induced homomorphisms. -/
theorem IsUnramifiedOn.descend_comp {ρ' : LGroup (τ₂.comp η) K →* LGroup (τ₃.comp η) K}
    (h' : IsUnramifiedOn ρ' η.ker) (h : IsUnramifiedOn ρ η.ker) (hη : Function.Surjective η) :
    (h'.comp h).descend hη = (h'.descend hη).comp (h.descend hη) :=
  (IsUnramifiedOn.eq_descend _ hη (MonoidHom.ext fun x ↦ by simp)).symm

/-- Conjugating `ρ` by a point `g` of `G₂` conjugates the induced homomorphism by `g`. So the map
that `ρ` induces on conjugacy classes depends only on the equivalence class of `ρ`. -/
theorem IsUnramifiedOn.descend_conj (h : IsUnramifiedOn ρ η.ker) (hη : Function.Surjective η)
    (g : WithConv (H₂ →ₐ[k] K)) :
    ((isUnramifiedOn_conj_iff ((η.ker_le_comap τ₂.ker).trans_eq (τ₂.comap_ker η)) g).mpr
      h).descend hη = (MulAut.conj (inl g : LGroup τ₂ K)).toMonoidHom.comp (h.descend hη) :=
  (IsUnramifiedOn.eq_descend _ hη (MonoidHom.ext fun x ↦ by simp)).symm

end Descend

end Algebra

section Semisimple

variable {k : Type u} [Field k] {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} {W W' : Type*} [Group W]
  [Group W'] {η : W →* W'} {τ₁ : W' →* Aut H₁} {τ₂ : W' →* Aut H₂} [Finite τ₁.range]
  [Finite τ₂.range] {K : Type u} [Field K] [PerfectField K] [Algebra k K]
  {ρ : LGroup (τ₁.comp η) K →* LGroup (τ₂.comp η) K}

/-- **Semisimple classes.** If `ρ` preserves semisimple elements, as an admissible L-homomorphism
does, then so does the homomorphism induced on a quotient. For the quotient by inertia this gives
the map from semisimple conjugacy classes of `G₁` to those of `G₂` over Frobenius. -/
theorem IsUnramifiedOn.isSemisimple_descend (h : IsUnramifiedOn ρ η.ker)
    (hη : Function.Surjective η)
    (hρ : ∀ x, IsSemisimple x → IsSemisimple (ρ x)) {y : LGroup τ₁ K}
    (hy : IsSemisimple y) : IsSemisimple (h.descend hη y) := by
  obtain ⟨x, rfl⟩ := map_id_left_surjective K hη y
  rw [h.descend_map, isSemisimple_map_id_left_iff]
  exact hρ x ((isSemisimple_map_id_left_iff x).mp hy)

end Semisimple

section Topology

open Filter Topology

variable {k : Type u} [CommRing k] {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  [TopologicalSpace W] {σ₁ : W →* Aut H₁} {σ₂ : W →* Aut H₂} {K : Type*} [CommRing K] [Algebra k K]
  [TopologicalSpace K] {ρ : LGroup σ₁ K →* LGroup σ₂ K}

omit [TopologicalSpace W] [TopologicalSpace K] in
/-- The first coordinate of a homomorphism over `W` is a crossed cocycle on `W`, and its kernel
contains exactly the subgroups on which the homomorphism is unramified. -/
private theorem exists_crossedCocycle (hρ : rightHom.comp ρ = rightHom) :
    ∃ c : CrossedCocycle (pointsAction σ₂ K), (∀ w, c w = (ρ (inr w)).left) ∧
      ∀ I : Subgroup W, I ≤ c.ker ↔ IsUnramifiedOn ρ I := by
  let c' : CrossedCocycle ((pointsAction σ₂ K).comp (.id W)) :=
    .ofSemidirectHom (ρ.comp inr) (by rw [← MonoidHom.comp_assoc, hρ, rightHom_comp_inr])
  let c : CrossedCocycle (pointsAction σ₂ K) :=
    c'.comapOfEq (.id W) (by simp only [MonoidHom.comp_id])
  have hc (w : W) : c w = (ρ (inr w)).left := by
    rw [CrossedCocycle.comapOfEq_apply, CrossedCocycle.ofSemidirectHom_apply, MonoidHom.id_apply,
      MonoidHom.comp_apply]
  refine ⟨c, hc, fun I ↦ ?_⟩
  simp only [isUnramifiedOn_iff_left_eq_one hρ, IsMemLE.le_iff_mem_imp_mem,
    CrossedCocycle.mem_ker, hc]

/-- **A continuous homomorphism of L-groups is unramified on small subgroups.** Let `ρ` be a
homomorphism over `W` whose restriction to `W` is continuous at `1`, let a neighbourhood of `1` in
`W` act trivially on `G₂`, and suppose that `G₂(K)` has no small subgroups. The last condition holds
if `G₂` is of finite type over a field and `K` is `ℂ`
(`TauCeti.PointTopology.hasNoSmallSubgroups_of_finiteType`). Then there is a neighbourhood of `1`
such that `ρ` is unramified on every subgroup of `W` that is contained in it. -/
theorem exists_mem_nhds_one_forall_isUnramifiedOn (hρ : rightHom.comp ρ = rightHom)
    (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1) (hσ : (σ₂.ker : Set W) ∈ 𝓝 1)
    (hK : HasNoSmallSubgroups (WithConv (H₂ →ₐ[k] K))) :
    ∃ N ∈ 𝓝 (1 : W), ∀ I : Subgroup W, (I : Set W) ⊆ N → IsUnramifiedOn ρ I := by
  obtain ⟨c, hcρ, hker⟩ := exists_crossedCocycle hρ
  obtain ⟨N, hN, h⟩ := CrossedCocycle.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups
    ((continuous_left.continuousAt.comp hc).congr (.of_forall fun w ↦ (hcρ w).symm))
    (mem_of_superset hσ (ker_le_ker_pointsAction σ₂ K)) hK
  exact ⟨N, hN, fun I hI ↦ (hker I).mp ((h I hI).trans inf_le_right)⟩

/-- **A continuous homomorphism of L-groups is unramified almost everywhere.** Let `I i` be a family
of subgroups of `W` that shrinks to `1` along a filter. Under the hypotheses of
`TauCeti.Langlands.LGroup.exists_mem_nhds_one_forall_isUnramifiedOn` the homomorphism `ρ` is
unramified on `I i` for almost all `i`. -/
theorem eventually_isUnramifiedOn (hρ : rightHom.comp ρ = rightHom)
    (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1) (hσ : (σ₂.ker : Set W) ∈ 𝓝 1)
    (hK : HasNoSmallSubgroups (WithConv (H₂ →ₐ[k] K))) {ι : Type*} {l : Filter ι}
    {I : ι → Subgroup W} (hI : Tendsto (fun i ↦ (I i : Set W)) l (𝓝 1).smallSets) :
    ∀ᶠ i in l, IsUnramifiedOn ρ (I i) := by
  obtain ⟨N, hN, h⟩ := exists_mem_nhds_one_forall_isUnramifiedOn hρ hc hσ hK
  exact (tendsto_smallSets_iff.mp hI N hN).mono fun i ↦ h (I i)

/-- On a nonarchimedean group, for example a Galois group, `ρ` is unramified on some open subgroup,
under the hypotheses of `TauCeti.Langlands.LGroup.exists_mem_nhds_one_forall_isUnramifiedOn`. -/
theorem exists_openSubgroup_isUnramifiedOn [NonarchimedeanGroup W]
    (hρ : rightHom.comp ρ = rightHom) (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1)
    (hσ : (σ₂.ker : Set W) ∈ 𝓝 1) (hK : HasNoSmallSubgroups (WithConv (H₂ →ₐ[k] K))) :
    ∃ U : OpenSubgroup W, IsUnramifiedOn ρ U.toSubgroup := by
  obtain ⟨N, hN, h⟩ := exists_mem_nhds_one_forall_isUnramifiedOn hρ hc hσ hK
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean N hN
  exact ⟨U, h U hU⟩

end Topology

end LGroup

/-- **Unramified L-homomorphisms.** The point homomorphism of an L-homomorphism `(f, a)` is
unramified on `I` exactly when the crossed cocycle `a` is trivial on `I`. The results on
homomorphisms over `W` apply to it by `TauCeti.Langlands.LHom.rightHom_comp_pointHom`. -/
@[simp]
theorem LHom.isUnramifiedOn_pointHom_iff {E : Type u} [CommRing E] [TopologicalSpace E]
    [IsTopologicalSemiring E] {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W]
    [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} (φ : LHom σ τ) {I : Subgroup W} :
    LGroup.IsUnramifiedOn (φ.pointHom : LGroup σ E →* LGroup τ E) I ↔ I ≤ φ.cocycle.ker := by
  simp [LGroup.isUnramifiedOn_iff_left_eq_one φ.rightHom_comp_pointHom, IsMemLE.le_iff_mem_imp_mem,
    CrossedCocycle.mem_ker]

end TauCeti.Langlands
