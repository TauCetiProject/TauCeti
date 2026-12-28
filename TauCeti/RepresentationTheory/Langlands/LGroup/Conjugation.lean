/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.AutAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.GroupTheory.SemidirectProduct

/-!
# The conjugation action of the L-group and normalizers of closed subgroups

Let a group `W` act through `σ` on an affine group `G = Spec H` over `k`. The normal subgroup `G(k)`
of the L-group `G(k) ⋊ W` is acted on by conjugation. This action comes from an action of the
L-group on the affine group `G`: the element `(g, w)` acts by `x ↦ g (w x) g⁻¹`. So the L-group also
acts on the closed subgroups of `G`, which are given by Hopf ideals.

If `k` is an algebraically closed field and `N` is a reduced closed subgroup of finite type of `G`,
then an element of the L-group normalizes `N(k)` exactly when its action on `G`
preserves `N`. For `W = 1` this is `TauCeti.HopfIdeal.conjugate_eq_self_iff_mem_normalizer`.

## Main definitions

* `TauCeti.Langlands.LGroup.conjAut`: the action of the L-group on `G` by conjugation.

## Main results

* `TauCeti.Langlands.LGroup.comap_inl_conj_smul`: the intersection of a conjugate subgroup of the
  L-group with `G(k)`.
* `TauCeti.Langlands.LGroup.mem_normalizer_map_inl_iff`: an element of the L-group normalizes the
  points of a reduced closed subgroup of `G` exactly when its action on `G` preserves the subgroup.

## References

* A. Borel, *Automorphic L-functions*, §§2–3.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat
open scoped Pointwise

namespace TauCeti.Langlands.LGroup

universe u v

section Conjugation

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  (σ : W →* Aut H)

/-- **The conjugation action of the L-group on `G`.** The element `(g, w)` of `G(k) ⋊ W` acts on
`G = Spec H` by the automorphism `x ↦ g (w x) g⁻¹`. -/
def conjAut : LGroup σ k →* Aut H :=
  SemidirectProduct.lift H.innerAut σ fun w ↦ by
    ext g : 1
    exact eq_mul_inv_of_mul_eq (innerAut_pointsAction σ w g)

/-- The automorphism of `(g, w)` is the inner automorphism of `g` composed with the one of `w`. -/
theorem conjAut_apply (x : LGroup σ k) : conjAut σ x = H.innerAut x.left * σ x.right :=
  SemidirectProduct.lift_apply ..

/-- An element `g` of `G(k)` acts on `G` by its inner automorphism. -/
@[simp]
theorem conjAut_inl (g : WithConv (H →ₐ[k] k)) : conjAut σ (inl g) = H.innerAut g :=
  SemidirectProduct.lift_inl ..

/-- An element `w` of `W` acts on `G` by `σ w`. -/
@[simp]
theorem conjAut_inr (w : W) : conjAut σ (inr w) = σ w :=
  SemidirectProduct.lift_inr ..

/-- The action of `x` on closed subgroups of `G`: first `x.right` acts, then conjugation by
`x.left`. -/
theorem conjAut_smul (x : LGroup σ k) (I : HopfIdeal k H) :
    conjAut σ x • I = (σ x.right • I).conjugate x.left := by
  rw [conjAut_apply, mul_smul, HopfIdeal.innerAut_smul]

/-- Conjugation by `x` in the L-group is the action of `conjAut σ x` on `G(k)`. -/
theorem mul_inl_mul_inv_eq (x : LGroup σ k) (g : WithConv (H →ₐ[k] k)) :
    x * inl g * x⁻¹ = inl (pointsAction (conjAut σ) k x g) := by
  rw [SemidirectProduct.mul_inl_mul_inv]
  congr 1
  have h : pointsAction (conjAut σ) k x g =
      pointsAction H.innerAut k x.left (pointsAction σ k x.right g) := by
    ext h
    simp only [pointsAction_apply_apply, conjAut_apply, mul_inv_rev, Aut.mul_asIso, Iso.trans_hom,
      _root_.CommHopfAlgCat.comp_apply]
  rw [h, pointsAction_innerAut, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- Let `I` cut out the closed subgroup `P` of `G`. Then `x⁻¹ g x` lies in `P(k)` exactly when `g`
lies in the points of `x P x⁻¹`, the closed subgroup cut out by `conjAut σ x • I`. -/
theorem symm_mem_quotientPointsSubgroup_iff (x : LGroup σ k) (I : HopfIdeal k H)
    (g : WithConv (H →ₐ[k] k)) :
    (pointsAction (conjAut σ) k x).symm g ∈ quotientPointsSubgroup H I (CommAlgCat.of k k) ↔
      g ∈ quotientPointsSubgroup H (conjAut σ x • I) (CommAlgCat.of k k) := by
  rw [← HopfIdeal.pointsAction_mem_quotientPointsSubgroup_smul_iff (conjAut σ) x I k,
    MulEquiv.apply_symm_apply]

/-- If a subgroup `P` of the L-group meets `G(k)` in the points of the closed subgroup cut out by
`I`, then `x P x⁻¹` meets `G(k)` in the points of the closed subgroup cut out by
`conjAut σ x • I`. -/
theorem comap_inl_conj_smul {P : Subgroup (LGroup σ k)} {I : HopfIdeal k H}
    (hPI : P.comap inl = quotientPointsSubgroup H I (CommAlgCat.of k k)) (x : LGroup σ k) :
    (MulAut.conj x • P).comap inl =
      quotientPointsSubgroup H (conjAut σ x • I) (CommAlgCat.of k k) := by
  ext g
  obtain ⟨g, rfl⟩ := (pointsAction (conjAut σ) k x).surjective g
  refine Iff.trans ?_ ((SetLike.ext_iff.mp hPI g).trans
    (HopfIdeal.pointsAction_mem_quotientPointsSubgroup_smul_iff (conjAut σ) x I k g).symm)
  rw [Subgroup.mem_comap, ← mul_inl_mul_inv_eq, ← MulAut.conj_apply, ← MulAut.smul_def,
    Subgroup.smul_mem_pointwise_smul_iff, Subgroup.mem_comap]

variable {σ} in
/-- An element of the L-group that preserves a closed subgroup `P` of `G` normalizes `P(k)`. -/
theorem mem_normalizer_map_inl_of_smul_eq {I : HopfIdeal k H} {x : LGroup σ k}
    (h : conjAut σ x • I = I) :
    x ∈ Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
      (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k)) := by
  rw [Subgroup.mem_normalizer_iff]
  refine fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    rw [mul_inl_mul_inv_eq]
    refine Subgroup.mem_map_of_mem _ ?_
    simpa only [h] using (HopfIdeal.pointsAction_mem_quotientPointsSubgroup_smul_iff
      (conjAut σ) x I k g).mpr hg
  · rintro ⟨g, hg, hgy⟩
    refine ⟨(pointsAction (conjAut σ) k x).symm g,
      (symm_mem_quotientPointsSubgroup_iff σ x I g).mpr (h.symm ▸ hg), ?_⟩
    rw [← mul_right_inj x, ← mul_left_inj x⁻¹, mul_inl_mul_inv_eq, MulEquiv.apply_symm_apply, hgy]

end Conjugation

section Normalizer

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H}

/-- **The normalizer of a closed subgroup in the L-group.** Let `P` be a reduced closed subgroup of
finite type of `G`, cut out by `I`. An element of the L-group normalizes `P(k)` exactly when its
action on `G` preserves `P`. -/
theorem mem_normalizer_map_inl_iff [IsAlgClosed k] (I : HopfIdeal k H)
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H I)]
    [IsReduced (CommHopfAlgCat.quotient H I)] (x : LGroup σ k) :
    x ∈ Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
        (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k)) ↔
      conjAut σ x • I = I := by
  -- If `x` normalizes `P(k)`, then the points of `P` lie in `x P x⁻¹`. Apply this to `x` and `x⁻¹`.
  have key {y : LGroup σ k} (hy : y ∈ Subgroup.normalizer
      (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
        (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k))) :
      conjAut σ y • I ≤ I := by
    refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) fun g hg ↦ ?_
    have h := Subgroup.mem_normalizer_iff.mp hy (inl ((pointsAction (conjAut σ) k y).symm g))
    rw [mul_inl_mul_inv_eq, MulEquiv.apply_symm_apply, Subgroup.mem_map_iff_mem inl_injective,
      Subgroup.mem_map_iff_mem inl_injective, symm_mem_quotientPointsSubgroup_iff] at h
    exact h.mpr hg
  refine ⟨fun hx ↦ le_antisymm (key hx) ?_, mem_normalizer_map_inl_of_smul_eq⟩
  rw [← HopfIdeal.aut_smul_le_aut_smul_iff (conjAut σ x)⁻¹, inv_smul_smul, ← map_inv]
  exact key (inv_mem hx)

end Normalizer

end TauCeti.Langlands.LGroup
