/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.DominantCocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Stable
public import TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Torus
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Standard Levi subgroups of the L-group

Let `G = Spec H` be a reductive group over an algebraically closed field `k` of characteristic zero,
and let a group `W` act on it through `σ`, preserving a Borel subgroup `B` and a maximal torus `T`
of `B`. For the dual group `G` of a reductive group over a local field with its pinned Galois
action, the Weil group `W` and `k = ℂ`, the semidirect product `G(k) ⋊ W` is the L-group.

A cocharacter `l` of `T` that is dominant for `B` (`BialgHom.IsDominant`) and fixed by `W` defines
the *standard* parabolic subgroup `P(l)(k) ⋊ W` of the L-group
(`TauCeti.Langlands.LGroup.isParabolic_semidirectSubgroup_of_le`). It is the semidirect product of
its normal subgroup `U(l)(k)` and the *standard Levi subgroup* `Z(l)(k) ⋊ W`. The standard Levi
subgroup is the centralizer of `l` in the L-group.

This file shows that the centralizers of tori in the L-group are standard up to conjugacy. Let `S`
be a torus of `G` whose centralizer in the L-group surjects onto `W`. Then an element of `G(k)`
conjugates this centralizer to `Z(l)(k) ⋊ W`, for a dominant cocharacter `l` of `T` fixed by `W`.
The hypothesis holds if `S(k)` commutes with the image of a homomorphism to the L-group over `W`, so
such a homomorphism takes values in a standard Levi subgroup after conjugation. This applies to a
Langlands parameter and a maximal torus of its centralizer in `G`.

For the proof, choose a cocharacter `m` of `S` with the same centralizer, and let `l` be the
dominant cocharacter conjugate to it. An element `(g, w)` of the L-group that centralizes `l`
conjugates the cocharacter `w l`, which is again dominant, to `l`. Conjugate dominant cocharacters
are equal, so `w l = l` and `g ∈ Z(l)(k)`.

For a given torus the subgroup `Z(l)(k) ⋊ W` is not unique in general: two standard Levi subgroups
can be conjugate, as `GL₁ × GL₂` and `GL₂ × GL₁` are in `GL₃`. For a given cocharacter `m` the
dominant cocharacter `l` is unique.

## Main results

* `TauCeti.Langlands.LGroup.mem_centralizer_pointsHom_iff` and
  `TauCeti.Langlands.LGroup.centralizer_pointsHom_eq`: the centralizer of a cocharacter in the
  L-group, which is `Z(l)(K) ⋊ W` if `W` fixes `l`.
* `TauCeti.Langlands.LGroup.normal_map_inl_unipotent_subgroupOf_semidirectSubgroup`,
  `TauCeti.Langlands.LGroup.map_inl_unipotent_sup_semidirectSubgroup` and
  `TauCeti.Langlands.LGroup.map_inl_unipotent_inf_semidirectSubgroup`: the Levi decomposition of
  `P(l)(K) ⋊ W`.
* `BialgHom.IsDominant.map_rightHom_centralizer_eq_top_iff`: the centralizer of a dominant
  cocharacter surjects onto `W` exactly when `W` fixes the cocharacter.
* `TauCeti.Langlands.LGroup.exists_centralizer_pointsHom_eq_centralizer_quotientPointsSubgroup`: if
  the centralizer of a split torus surjects onto `W`, then it is the centralizer of a cocharacter.
* `TauCeti.Langlands.LGroup.existsUnique_isDominant_conj_inl_smul_centralizer_eq`: if the
  centralizer of a cocharacter surjects onto `W`, then it is conjugate to a standard Levi subgroup.
* `TauCeti.Langlands.LGroup.exists_isDominant_conj_inl_smul_centralizer_eq`: if the centralizer of a
  torus surjects onto `W`, then it is conjugate to a standard Levi subgroup.
* `TauCeti.Langlands.LGroup.exists_isDominant_conj_inl_smul_le_semidirectSubgroup`: a subgroup of
  the L-group that surjects onto `W` and centralizes a torus has a conjugate contained in a standard
  Levi subgroup.

## References

* A. Borel, *Automorphic L-functions*, §3.
* J. Adams, D. A. Vogan, *Contragredient representations and characterizing the local Langlands
  correspondence*, §6.
-/

public section

open CategoryTheory Pointwise SemidirectProduct Subgroup TauCeti.CommHopfAlgCat TauCeti.HopfIdeal
  TauCeti.Cocharacter

namespace TauCeti.Langlands.LGroup

universe u v

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H} {l : H →ₐc[k] LaurentPolynomial k}

/-- **The Levi decomposition of `P(l)(K) ⋊ W`**, for a cocharacter `l` of `G` that `W` fixes: the
subgroup `U(l)(K)` is normal in `P(l)(K) ⋊ W`. By `map_inl_unipotent_sup_semidirectSubgroup` and
`map_inl_unipotent_inf_semidirectSubgroup` the subgroup `Z(l)(K) ⋊ W` is a complement. -/
theorem normal_map_inl_unipotent_subgroupOf_semidirectSubgroup
    (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l) (K : Type*) [CommRing K] [Algebra k K] :
    (((unipotent K l).map inl).subgroupOf
      ((isStable_parabolicDefiningHopfIdeal hl).semidirectSubgroup K)).Normal := by
  refine ⟨fun ⟨_, _⟩ h ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_subgroupOf.mp h
  rw [IsStable.mem_semidirectSubgroup, quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hx
  have hw := (isStable_unipotentDefiningHopfIdeal hl).pointsAction_mem K x.right u
  rw [BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal] at hw
  exact mem_subgroupOf.mpr ⟨_, conj_mem_unipotent hx (hw hu), (mul_inl_mul_inv x u).symm⟩

/-- **The Levi decomposition of `P(l)(K) ⋊ W`**, for a cocharacter `l` of `G` that `W` fixes: this
subgroup of the L-group is generated by `U(l)(K)` and `Z(l)(K) ⋊ W`. -/
theorem map_inl_unipotent_sup_semidirectSubgroup (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l)
    (K : Type*) [CommRing K] [Algebra k K] :
    (unipotent K l).map inl ⊔ (isStable_leviDefiningHopfIdeal hl).semidirectSubgroup K =
      (isStable_parabolicDefiningHopfIdeal hl).semidirectSubgroup K := by
  have hP : quotientPointsSubgroup H (parabolicDefiningHopfIdeal l) (.of k K) = parabolic K l :=
    quotientPointsSubgroup_parabolicDefiningHopfIdeal l
  have hZ : quotientPointsSubgroup H (leviDefiningHopfIdeal l) (.of k K) = levi K l :=
    quotientPointsSubgroup_leviDefiningHopfIdeal l _
  refine le_antisymm (sup_le ?_ ?_) fun x hx ↦ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [IsStable.mem_semidirectSubgroup, hP, left_inl]
    exact unipotent_le_parabolic hu
  · exact IsStable.semidirectSubgroup_le_of_le _ K _
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)
  · rw [IsStable.mem_semidirectSubgroup, hP] at hx
    obtain ⟨u, hu, z, hz, h⟩ := exists_mem_unipotent_mem_levi hx
    rw [← inl_left_mul_inr_right x, h, map_mul, mul_assoc]
    refine mul_mem_sup (mem_map_of_mem inl hu) ?_
    rw [IsStable.mem_semidirectSubgroup, hZ]
    simpa using hz

/-- **The Levi decomposition of `P(l)(K) ⋊ W`**, for a cocharacter `l` of `G` that `W` fixes: the
subgroups `U(l)(K)` and `Z(l)(K) ⋊ W` of the L-group meet trivially. -/
theorem map_inl_unipotent_inf_semidirectSubgroup (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l)
    (K : Type*) [CommRing K] [Algebra k K] :
    (unipotent K l).map inl ⊓ (isStable_leviDefiningHopfIdeal hl).semidirectSubgroup K = ⊥ := by
  have hZ : quotientPointsSubgroup H (leviDefiningHopfIdeal l) (.of k K) = levi K l :=
    quotientPointsSubgroup_leviDefiningHopfIdeal l _
  refine (eq_bot_iff_forall _).mpr ?_
  rintro _ ⟨⟨u, hu, rfl⟩, hz⟩
  have hz' := (IsStable.mem_semidirectSubgroup _ K).mp hz
  rw [hZ, left_inl] at hz'
  rw [eq_one_of_mem_unipotent_of_mem_levi hu hz', map_one]

/-- **The centralizer of an invariant cocharacter in the L-group.** If `W` fixes the cocharacter `l`
of `G`, then the centralizer of the values of `l` over a domain `K` with infinitely many units is
`Z(l)(K) ⋊ W`. -/
theorem centralizer_pointsHom_eq (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l) (K : Type*) [CommRing K]
    [IsDomain K] [Infinite Kˣ] [Algebra k K] :
    centralizer (inl '' (pointsHom K l).range : Set (LGroup σ K)) =
      (isStable_leviDefiningHopfIdeal hl).semidirectSubgroup K := by
  ext x
  -- As `W` fixes the values of `l`, only the coordinate of `x` in `G(K)` matters.
  have h (t : Kˣ) : x * inl (pointsHom K l t) * x⁻¹ =
      inl (x.left * pointsHom K l t * x.left⁻¹) := by
    rw [mul_inl_mul_inv, l.pointsAction_pointsHom, hl]
  rw [IsStable.mem_semidirectSubgroup, quotientPointsSubgroup_leviDefiningHopfIdeal,
    mem_centralizer_iff]
  refine ⟨fun hx ↦ l.mem_levi_of_infinite_commute_pointsHom (Set.infinite_univ.mono fun t _ ↦ ?_),
    ?_⟩
  · refine mul_inv_eq_iff_eq_mul.mp (inl_injective (φ := pointsAction σ K) ?_)
    rw [← h, ← hx _ ⟨_, ⟨t, rfl⟩, rfl⟩, mul_inv_cancel_right]
  · rintro hx _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have ht := h t
    rw [(l.commute_pointsHom_of_mem_levi hx t).eq, mul_inv_cancel_right] at ht
    exact (mul_inv_eq_iff_eq_mul.mp ht).symm

/-- Conjugation by a point `g` of `G` carries the centralizer of a cocharacter `l` in the L-group to
the centralizer of `g l g⁻¹`. -/
theorem _root_.BialgHom.conj_inl_smul_centralizer_pointsHom (l : H →ₐc[k] LaurentPolynomial k)
    (g : WithConv (H →ₐ[k] k)) :
    MulAut.conj (inl g : LGroup σ k) •
        centralizer (inl '' (pointsHom k l).range : Set (LGroup σ k)) =
      centralizer (inl '' (pointsHom k (l.conjCocharacter g)).range : Set (LGroup σ k)) := by
  rw [← centralizer_pointwise_smul]
  congr 1
  ext x
  simp [Set.mem_smul_set, BialgHom.pointsHom_conjCocharacter]

/-- An element `(g, w)` of the L-group centralizes the values of a cocharacter `l` of `G` exactly
when `g` conjugates `w l` to `l`. On coordinate rings, `w l` is the composite of `l` with the action
of `w⁻¹`. -/
theorem mem_centralizer_pointsHom_iff [IsDomain k] [Infinite kˣ] {x : LGroup σ k} :
    x ∈ centralizer (inl '' (pointsHom k l).range : Set (LGroup σ k)) ↔
      (l.comp (σ x.right⁻¹).asIso.hom.hom).conjCocharacter x.left = l := by
  have h (t : kˣ) : x * inl (pointsHom k l t) * x⁻¹ = inl (pointsHom k
      ((l.comp (σ x.right⁻¹).asIso.hom.hom).conjCocharacter x.left) t) := by
    rw [mul_inl_mul_inv, l.pointsAction_pointsHom, BialgHom.pointsHom_conjCocharacter,
      Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]
  rw [mem_centralizer_iff]
  constructor
  · intro hx
    refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := k) Function.injective_id ?_
    refine Set.infinite_univ.mono fun t _ ↦ inl_injective (φ := pointsAction σ k) ?_
    rw [← h, ← hx _ ⟨_, ⟨t, rfl⟩, rfl⟩, mul_inv_cancel_right]
  · rintro hx _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have ht := h t
    rw [hx] at ht
    exact (mul_inv_eq_iff_eq_mul.mp ht).symm

end CommRing

section SplitTorus

variable {k : Type u} [CommRing k] [IsDomain k] [Infinite kˣ]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} {W : Type v} [Group W] {σ : W →* Aut H.obj}
  {I : HopfIdeal k H.obj}

/-- **The centralizer of a split torus in the L-group is the centralizer of a cocharacter** if it
surjects onto `W`. Here `I` cuts out a split torus `S` in an affine group of finite type over a
domain with infinitely many units, and the cocharacter `m` has values in `S`. Over an algebraically
closed field every torus is split, see `TauCeti.torusCommHopfAlgProperty.split`. -/
theorem exists_centralizer_pointsHom_eq_centralizer_quotientPointsSubgroup
    (hI : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hC : (centralizer (inl '' quotientPointsSubgroup H.obj I (CommAlgCat.of k k) :
      Set (LGroup σ k))).map rightHom = ⊤) :
    ∃ m : H.obj →ₐc[k] LaurentPolynomial k, (∀ x ∈ I, m x = 0) ∧
      centralizer (inl '' (pointsHom k m).range : Set (LGroup σ k)) =
        centralizer (inl '' quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) := by
  -- Choose a cocharacter `m` of the torus `S` with the same centralizer in `G`.
  obtain ⟨m, hmI, hm⟩ := exists_levi_eq_centralizer_quotientPointsSubgroup hI
  have hle := centralizer_le (Set.image_mono (f := (inl : _ →* LGroup σ k))
    ((range_pointsHom_le_quotientPointsSubgroup_iff I m).mpr hmI))
  -- An element of the centralizer of `m` is the product of a point of `G` and an element of the
  -- centralizer of `S`, because the latter surjects onto `W`.
  refine ⟨m, hmI, le_antisymm (fun x hx ↦ ?_) hle⟩
  obtain ⟨g, y, hy, rfl⟩ := exists_inl_mul_eq_of_map_rightHom_eq_top hC x
  refine mul_mem ?_ hy
  rw [Subgroup.mul_mem_cancel_right _ (hle hy), ← Subgroup.mem_comap,
    comap_centralizer_image_of_injective inl_injective] at hx
  rw [← Subgroup.mem_comap, comap_centralizer_image_of_injective inl_injective]
  exact hm.le (m.mem_levi_of_infinite_commute_pointsHom <| Set.infinite_univ.mono fun t _ ↦
    (mem_centralizer_iff.mp hx _ ⟨t, rfl⟩).symm)

end SplitTorus

section Field

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {W : Type v} [Group W]
  {σ : W →* Aut H.obj} {l : H.obj →ₐc[k] LaurentPolynomial k} {B T I : HopfIdeal k H.obj}

/-- **The centralizer of a dominant cocharacter in the L-group surjects onto `W` exactly when `W`
fixes the cocharacter.** Here `B` is a stable Borel subgroup of `G` that is its own normalizer on
rational points, and `T` is a stable commutative closed subgroup of `G`. -/
theorem _root_.BialgHom.IsDominant.map_rightHom_centralizer_eq_top_iff
    [Coalgebra.IsCocomm k (H.obj ⧸ T.toIdeal)] (hB : IsBorelOverAlgClosed k H B)
    (hN : ∀ g : WithConv (H →ₐ[k] k), B.conjugate g = B →
      g ∈ quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
    (hBσ : B.IsStable σ) (hTσ : T.IsStable σ) (hl : l.IsDominant B T) :
    (centralizer (inl '' (pointsHom k l).range : Set (LGroup σ k))).map rightHom = ⊤ ↔
      ∀ w, l.comp (σ w).asIso.hom.hom = l := by
  have := hB.isParabolicOverAlgClosed.isAlgClosed
  constructor
  · intro h w
    obtain ⟨x, hx, hxw⟩ : w⁻¹ ∈ (centralizer _).map rightHom := h ▸ mem_top _
    have hw : (l.comp (σ w).asIso.hom.hom).IsDominant B T :=
      hl.comp (σ w).asIso.hom.hom (fun y ↦ (hBσ.apply_mem_iff w y).mp)
        (HopfIdeal.isStable_iff.mp hTσ w)
    rw [SetLike.mem_coe, mem_centralizer_pointsHom_iff, ← rightHom_eq_right, hxw, inv_inv] at hx
    exact ((hw.conjCocharacter_eq_iff hB hN hl).mp hx).1
  · intro h
    rw [centralizer_pointsHom_eq h k, IsStable.map_rightHom_semidirectSubgroup]

section Reductive

variable [CharZero k] (hH : reductiveCommHopfAlgProperty k H)
  (hB : IsBorelOverAlgClosed k H B) (hT : IsMaximalTorus k H.obj T) (hBT : B ≤ T)
  (hBσ : B.IsStable σ) (hTσ : T.IsStable σ)
include hH hB hT hBT hBσ hTσ

/-- **The centralizer of a cocharacter in the L-group is conjugate to a standard Levi subgroup** if
it surjects onto `W`. More precisely, let `m` be a cocharacter of `G` whose centralizer in the
L-group surjects onto `W`. There is exactly one dominant cocharacter `l` that `W` fixes and that is
conjugate to `m` by an element `g` of `G(k)` which conjugates the centralizer to `Z(l)(k) ⋊ W`. -/
theorem existsUnique_isDominant_conj_inl_smul_centralizer_eq {m : H.obj →ₐc[k] LaurentPolynomial k}
    (hm : (centralizer (inl '' (pointsHom k m).range : Set (LGroup σ k))).map rightHom = ⊤) :
    ∃! l : H.obj →ₐc[k] LaurentPolynomial k, l.IsDominant B T ∧
      ∃ (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l) (g : WithConv (H →ₐ[k] k)),
        m.conjCocharacter g = l ∧
        MulAut.conj (inl g : LGroup σ k) •
            centralizer (inl '' (pointsHom k m).range : Set (LGroup σ k)) =
          (isStable_leviDefiningHopfIdeal hl).semidirectSubgroup k := by
  have := hT.torus.isCocomm
  obtain ⟨_, ⟨hl, g, rfl⟩, huniq⟩ :=
    BialgHom.existsUnique_isDominant_conjCocharacter_eq hH hB hT hBT m
  rw [← map_rightHom_conj_inl_smul g, BialgHom.conj_inl_smul_centralizer_pointsHom,
    hl.map_rightHom_centralizer_eq_top_iff hB
      (fun _ ↦ hH.mem_quotientPointsSubgroup_of_conjugate_eq_self hB) hBσ hTσ] at hm
  refine ⟨_, ⟨hl, hm, g, rfl, ?_⟩, fun ν ⟨hν, _, g', h, _⟩ ↦ huniq ν ⟨hν, g', h⟩⟩
  have := hB.isParabolicOverAlgClosed.isAlgClosed
  rw [BialgHom.conj_inl_smul_centralizer_pointsHom, centralizer_pointsHom_eq hm k]

/-- **The centralizer of a torus in the L-group is conjugate to a standard Levi subgroup** if it
surjects onto `W`. More precisely, let `I` cut out a torus `S` of `G` whose centralizer in the
L-group surjects onto `W`. There are a dominant cocharacter `l` that `W` fixes and an element `g` of
`G(k)` such that `T` contains `g S g⁻¹`, the cocharacter `l` has values in `g S g⁻¹`, and `g`
conjugates the centralizer of `S` to `Z(l)(k) ⋊ W`. -/
theorem exists_isDominant_conj_inl_smul_centralizer_eq
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hC : (centralizer (inl '' quotientPointsSubgroup H.obj I (CommAlgCat.of k k) :
      Set (LGroup σ k))).map rightHom = ⊤) :
    ∃ (l : H.obj →ₐc[k] LaurentPolynomial k) (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l)
      (g : WithConv (H →ₐ[k] k)), l.IsDominant B T ∧ T ≤ I.conjugate g ∧
        (∀ x ∈ I.conjugate g, l x = 0) ∧
        MulAut.conj (inl g : LGroup σ k) •
            centralizer (inl '' quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) =
          (isStable_leviDefiningHopfIdeal hl).semidirectSubgroup k := by
  have := hB.isParabolicOverAlgClosed.isAlgClosed
  obtain ⟨m, hmI, heq⟩ := exists_centralizer_pointsHom_eq_centralizer_quotientPointsSubgroup
    (torusCommHopfAlgProperty.split k _ hI) hC
  rw [← heq] at hC
  obtain ⟨_, ⟨hl, hlσ, g, rfl, hg⟩, -⟩ :=
    existsUnique_isDominant_conj_inl_smul_centralizer_eq hH hB hT hBT hBσ hTσ hC
  -- The torus `S` lies in a maximal torus `J`. Both `g J g⁻¹` and `T` lie in `Z(l)`, so they are
  -- conjugate by a point `z` of `Z(l)`, and `z` fixes `l`.
  obtain ⟨J, hJI, hJ⟩ := exists_isMaximalTorus_le H hI
  have := hT.torus.isCocomm
  have := (hJ.conjugate g).torus.isCocomm
  have hlI : ∀ x ∈ I.conjugate g, m.conjCocharacter g x = 0 := fun x hx ↦ by
    rw [BialgHom.conjCocharacter_apply]
    exact hmI _ (HopfIdeal.mem_conjugate.mp hx)
  obtain ⟨z, hz, hzT⟩ := (hJ.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hT
    (BialgHom.leviDefiningHopfIdeal_le_of_forall_apply_eq_zero fun x hx ↦
      hlI x (conjugate_mono g hJI hx))
    (BialgHom.leviDefiningHopfIdeal_le_of_forall_apply_eq_zero hl.apply_eq_zero)
  have hz' : (m.conjCocharacter g).conjCocharacter z = m.conjCocharacter g := by
    rw [BialgHom.conjCocharacter_eq_self_iff]
    exact (quotientPointsSubgroup_leviDefiningHopfIdeal _ (.of k k)).le hz
  refine ⟨_, hlσ, z * g, hl, ?_, fun x hx ↦ ?_, ?_⟩
  · rw [conjugate_mul, ← hzT]
    exact conjugate_mono z (conjugate_mono g hJI)
  · rw [conjugate_mul] at hx
    rw [← hz', BialgHom.conjCocharacter_apply]
    exact hlI _ (HopfIdeal.mem_conjugate.mp hx)
  · rw [map_mul, map_mul, mul_smul, ← heq, hg]
    exact conj_smul_eq_self_of_mem ((IsStable.mem_semidirectSubgroup _ k).mpr (by simpa using hz))

/-- **A subgroup of the L-group that surjects onto `W` and centralizes a torus lies in a standard
Levi subgroup**, up to conjugacy, namely in the conjugate of the centralizer of the torus. More
precisely, let `P` be such a subgroup, for instance the image of a Langlands parameter, and let `I`
cut out the torus `S` of `G`. There are a dominant cocharacter `l` that `W` fixes and an element `g`
of `G(k)` such that `T` contains `g S g⁻¹`, the cocharacter `l` has values in `g S g⁻¹`, the
conjugate by `g` of the centralizer of `S` is `Z(l)(k) ⋊ W`, and this group contains `g P g⁻¹`. -/
theorem exists_isDominant_conj_inl_smul_le_semidirectSubgroup
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    {P : Subgroup (LGroup σ k)} (hP : P.map rightHom = ⊤)
    (hPI : P ≤ centralizer (inl '' quotientPointsSubgroup H.obj I (CommAlgCat.of k k))) :
    ∃ (l : H.obj →ₐc[k] LaurentPolynomial k) (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l)
      (g : WithConv (H →ₐ[k] k)), l.IsDominant B T ∧ T ≤ I.conjugate g ∧
        (∀ x ∈ I.conjugate g, l x = 0) ∧
        MulAut.conj (inl g : LGroup σ k) •
            centralizer (inl '' quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) =
          (isStable_leviDefiningHopfIdeal hl).semidirectSubgroup k ∧
        MulAut.conj (inl g : LGroup σ k) • P ≤
          (isStable_leviDefiningHopfIdeal hl).semidirectSubgroup k := by
  obtain ⟨l, hl, g, hlB, hTI, hlI, h⟩ := exists_isDominant_conj_inl_smul_centralizer_eq hH hB hT
    hBT hBσ hTσ hI (top_unique (hP.ge.trans (map_mono hPI)))
  exact ⟨l, hl, g, hlB, hTI, hlI, h, h ▸ pointwise_smul_le_pointwise_smul_iff.mpr hPI⟩

end Reductive

end Field

end TauCeti.Langlands.LGroup
