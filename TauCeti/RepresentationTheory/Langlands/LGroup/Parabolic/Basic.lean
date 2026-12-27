/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Parabolic subgroups of the L-group

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, with an
action `σ` of a group `W`. A **parabolic subgroup** of the L-group `G(k) ⋊ W` is a subgroup `P` that
projects onto `W`, meets `G(k)` in the points of a parabolic subgroup `P°` of `G`, and is the
normalizer of `P°(k)` in the L-group. Not every parabolic subgroup of `G` occurs as a `P°`: the
condition on the projection says that `w P°` is conjugate to `P°` under `G(k)` for every `w` in `W`.
For the L-group of a reductive group over a local field, the parabolic subgroups are the
counterpart on the dual side of the rational parabolic subgroups of the group.

Let `B` be a Borel subgroup of `G` that is stable under `W`, as for a pinned action on a reductive
group. The **standard parabolic subgroups** are the subgroups `Q(k) ⋊ W` for the parabolic subgroups
`Q` of `G` that contain `B` and are stable under `W`. The main result is that every parabolic
subgroup of the L-group is conjugate under `G(k)` to exactly one of them. The proof uses that `B` is
its own normalizer on rational points. This hypothesis has the same form as in
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.existsUnique_le_and_exists_conjugate_eq`. It holds for
smooth connected `G` by Chevalley's normalizer theorem, and
`TauCeti.GeneralLinear.UpperTriangular.conjugate_eq_self_iff` proves it for `GLₙ₊₁`.

An element of the L-group acts on `G` by conjugation, and so on the closed subgroups of `G`. These
are given by Hopf ideals, and the order is reversed: `Q ≤ B` says that the subgroup cut out by `Q`
contains the one cut out by `B`.

## Main definitions

In the namespace `TauCeti.Langlands.LGroup`:

* `conjAut`: the action of the L-group on `G` by conjugation.
* `semidirectSubgroup`: the subgroup `P(K) ⋊ W` for a closed subgroup `P` of `G` stable under `W`.
* `IsParabolic`: parabolic subgroups of the L-group.

## Main results

* `mem_normalizer_map_inl_iff`: an element of the L-group normalizes `P(k)` exactly when its action
  on `G` preserves `P`.
* `isParabolic_normalizer_iff`: a parabolic subgroup of `G` is the intersection of `G` with a
  parabolic subgroup of the L-group exactly when `W` preserves its conjugacy class.
* `isParabolic_normalizer_iff_forall_smul_eq`: for a parabolic subgroup that contains `B` this means
  that it is stable under `W`.
* `IsParabolic.existsUnique_conj_smul_eq`: a parabolic subgroup of the L-group is conjugate to
  exactly one standard parabolic subgroup.
* `isParabolic_iff_exists_conj_smul_eq`: the parabolic subgroups of the L-group are the conjugates
  of the standard ones.
* `IsParabolic.isClosed`: parabolic subgroups of the L-group are closed.

## References

* A. Borel, *Automorphic L-functions*, §3.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1 and §30.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat
open scoped Pointwise

namespace TauCeti.Langlands.LGroup

universe u v w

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

end Conjugation

section Semidirect

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H} {I : HopfIdeal k H} (hI : ∀ w, σ w • I = I)
  (K : Type w) [CommRing K] [Algebra k K]

/-- **The subgroup `P(K) ⋊ W` of the L-group**, for a closed subgroup `P` of `G` that is stable
under `W`. The subgroup `P` is given by its Hopf ideal `I`. -/
def semidirectSubgroup : Subgroup (LGroup σ K) where
  carrier := {x | x.left ∈ quotientPointsSubgroup H I (CommAlgCat.of k K)}
  one_mem' := one_mem (quotientPointsSubgroup H I (CommAlgCat.of k K))
  mul_mem' {x y} hx hy := mul_mem (S := Subgroup (WithConv (H →ₐ[k] K))) hx <| by
    simpa only [hI] using (HopfIdeal.pointsAction_mem_quotientPointsSubgroup_smul_iff
      σ x.right I K y.left).mpr hy
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq, SemidirectProduct.inv_left]
    simpa only [hI] using (HopfIdeal.pointsAction_mem_quotientPointsSubgroup_smul_iff
      σ x.right⁻¹ I K x.left⁻¹).mpr (inv_mem hx)

/-- `(g, w)` lies in `P(K) ⋊ W` exactly when `g` lies in `P(K)`. -/
@[simp]
theorem mem_semidirectSubgroup {x : LGroup σ K} : x ∈ semidirectSubgroup hI K ↔
    x.left ∈ quotientPointsSubgroup H I (CommAlgCat.of k K) :=
  Iff.rfl

/-- The intersection of `P(K) ⋊ W` with `G(K)` is `P(K)`. -/
@[simp]
theorem comap_inl_semidirectSubgroup : (semidirectSubgroup hI K).comap inl =
    quotientPointsSubgroup H I (CommAlgCat.of k K) :=
  (rfl)

/-- `P(K) ⋊ W` projects onto `W`. -/
@[simp]
theorem map_rightHom_semidirectSubgroup : (semidirectSubgroup hI K).map rightHom = ⊤ :=
  top_unique fun w _ ↦ ⟨inr w, one_mem (quotientPointsSubgroup H I (CommAlgCat.of k K)), rfl⟩

/-- For `P = G` the subgroup `P(K) ⋊ W` is the whole L-group. -/
@[simp]
theorem semidirectSubgroup_bot (h : ∀ w, σ w • (⊥ : HopfIdeal k H) = ⊥) :
    semidirectSubgroup h K = ⊤ :=
  top_unique fun x _ ↦ (quotientPointsSubgroup_bot H (CommAlgCat.of k K)).ge
    (Subgroup.mem_top x.left)

end Semidirect

section Normalizer

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H}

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

/-- **The normalizer of a closed subgroup in the L-group.** Let `P` be a reduced closed subgroup of
`G`, cut out by `I`. An element of the L-group normalizes `P(k)` exactly when its action on `G`
preserves `P`. -/
theorem mem_normalizer_map_inl_iff [IsAlgClosed k] [Algebra.FiniteType k H] (I : HopfIdeal k H)
    [IsReduced (CommHopfAlgCat.quotient H I)] (x : LGroup σ k) :
    x ∈ Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
        (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k)) ↔
      conjAut σ x • I = I := by
  refine ⟨fun hx ↦ ?_, mem_normalizer_map_inl_of_smul_eq⟩
  have : IsReduced (CommHopfAlgCat.quotient H (conjAut σ x • I)) :=
    (HopfIdeal.isReduced_quotient_aut_smul_iff _ I).mpr inferInstance
  refine HopfIdeal.eq_of_quotientPointsSubgroup_eq (K := k) ?_
  ext g
  have h := Subgroup.mem_normalizer_iff.mp hx (inl ((pointsAction (conjAut σ) k x).symm g))
  rw [mul_inl_mul_inv_eq, MulEquiv.apply_symm_apply] at h
  exact (symm_mem_quotientPointsSubgroup_iff σ x I g).symm.trans <|
    (Subgroup.mem_map_iff_mem inl_injective).symm.trans <|
      h.trans (Subgroup.mem_map_iff_mem inl_injective)

end Normalizer

section Parabolic

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {W : Type v} [Group W] {σ : W →* Aut H}

/-- **Parabolic subgroups of the L-group.** A subgroup `P` of the L-group `G(k) ⋊ W` is parabolic if
it meets `G(k)` in the points of a parabolic subgroup of `G`, is the normalizer of this
intersection, and projects onto `W`. Such a subgroup is closed (`IsParabolic.isClosed`), so
closedness is not part of the definition. -/
structure IsParabolic (P : Subgroup (LGroup σ k)) : Prop where
  /-- The intersection with `G(k)` is the group of points of a parabolic subgroup of `G`. -/
  exists_comap_inl_eq : ∃ I : HopfIdeal k H,
    HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I ∧
      P.comap inl = quotientPointsSubgroup H I (CommAlgCat.of k k)
  /-- The subgroup is the normalizer of its intersection with `G(k)`. -/
  normalizer_eq : Subgroup.normalizer
    (((P.comap inl).map inl : Subgroup (LGroup σ k)) : Set (LGroup σ k)) = P
  /-- The subgroup projects onto `W`. -/
  map_rightHom : P.map rightHom = ⊤

/-- **Parabolic subgroups of the L-group in terms of closed subgroups of `G`.** A subgroup `P` of
the L-group is parabolic exactly when there is a parabolic subgroup `P°` of `G`, cut out by `I`,
such that `P` meets `G(k)` in the points of `P°`, the elements of `P` are those whose action on `G`
preserves `P°`, and `w P°` is conjugate to `P°` for every `w` in `W`. -/
theorem isParabolic_iff {P : Subgroup (LGroup σ k)} : IsParabolic P ↔ ∃ I : HopfIdeal k H,
    HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I ∧
      P.comap inl = quotientPointsSubgroup H I (CommAlgCat.of k k) ∧
      (∀ x, x ∈ P ↔ conjAut σ x • I = I) ∧
      ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • I).conjugate g = I := by
  have hsurj (I : HopfIdeal k H) (h : ∀ x, x ∈ P ↔ conjAut σ x • I = I) :
      P.map rightHom = ⊤ ↔ ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • I).conjugate g = I := by
    simp only [Subgroup.eq_top_iff', Subgroup.mem_map, h, conjAut_smul]
    exact forall_congr' fun w ↦ ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x.left, by rwa [← hw]⟩,
      fun ⟨g, hg⟩ ↦ ⟨⟨g, w⟩, hg, rfl⟩⟩
  constructor
  · rintro ⟨⟨I, hI, hPI⟩, hN, hr⟩
    have := hI.isAlgClosed
    have := hI.isReduced_quotient
    have h (x : LGroup σ k) : x ∈ P ↔ conjAut σ x • I = I := by
      rw [← mem_normalizer_map_inl_iff, ← hPI]
      exact (SetLike.ext_iff.mp hN x).symm
    exact ⟨I, hI, hPI, h, (hsurj I h).mp hr⟩
  · rintro ⟨I, hI, hPI, h, hr⟩
    have := hI.isAlgClosed
    have := hI.isReduced_quotient
    refine ⟨⟨I, hI, hPI⟩, ?_, (hsurj I h).mpr hr⟩
    ext x
    rw [h, ← mem_normalizer_map_inl_iff, ← hPI]

/-- **Conjugates of parabolic subgroups of the L-group are parabolic.** -/
theorem IsParabolic.conj_smul {P : Subgroup (LGroup σ k)} (hP : IsParabolic P) (x : LGroup σ k) :
    IsParabolic (MulAut.conj x • P) := by
  obtain ⟨I, hI, hPI, h, -⟩ := isParabolic_iff.mp hP
  have hr := hP.map_rightHom
  have := hI.isAlgClosed
  have := (hI.aut_smul (conjAut σ x)).isReduced_quotient
  refine ⟨⟨_, hI.aut_smul (conjAut σ x), comap_inl_conj_smul σ hPI x⟩, ?_, ?_⟩
  · ext y
    rw [comap_inl_conj_smul σ hPI x, mem_normalizer_map_inl_iff,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, h, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv, mul_smul, mul_smul,
      inv_smul_eq_iff]
  · refine top_unique fun w _ ↦ ?_
    obtain ⟨y, hy, hyw⟩ : x.right⁻¹ * w * x.right ∈ P.map rightHom := hr ▸ Subgroup.mem_top _
    refine ⟨_, Subgroup.smul_mem_pointwise_smul y (MulAut.conj x) P hy, ?_⟩
    replace hyw : y.right = x.right⁻¹ * w * x.right := hyw
    simp [MulAut.smul_def, hyw, mul_assoc]

/-- A subgroup of the L-group is parabolic exactly when a given conjugate of it is. -/
@[simp]
theorem isParabolic_conj_smul_iff {P : Subgroup (LGroup σ k)} (x : LGroup σ k) :
    IsParabolic (MulAut.conj x • P) ↔ IsParabolic P :=
  ⟨fun h ↦ by simpa only [map_inv, inv_smul_smul] using h.conj_smul x⁻¹, fun h ↦ h.conj_smul x⟩

/-- **The L-group is a parabolic subgroup of itself** if `G` is smooth. -/
theorem isParabolic_top [IsAlgClosed k] (hH : smoothCommHopfAlgProperty k H) :
    IsParabolic (⊤ : Subgroup (LGroup σ k)) :=
  isParabolic_iff.mpr ⟨⊥, (HopfIdeal.isParabolicOverAlgClosed_bot_iff _).mpr ⟨inferInstance, hH⟩,
    (Subgroup.comap_top _).trans (quotientPointsSubgroup_bot H (CommAlgCat.of k k)).symm,
    fun x ↦ by simp, fun w ↦ ⟨1, by simp⟩⟩

/-- **Parabolic subgroups of the L-group are closed**, if the L-group is a topological group, for
example by `LGroup.isTopologicalGroup`, and `W` is a `T₁` space. -/
theorem IsParabolic.isClosed {P : Subgroup (LGroup σ k)} (hP : IsParabolic P) [TopologicalSpace k]
    [T1Space k] [TopologicalSpace W] [T1Space W]
    [IsTopologicalGroup (LGroup σ k)] : IsClosed (P : Set (LGroup σ k)) := by
  obtain ⟨I, -, hPI⟩ := hP.exists_comap_inl_eq
  rw [← hP.normalizer_eq]
  refine Subgroup.isClosed_normalizer ?_
  rw [hPI, Subgroup.coe_map]
  exact (isClosedEmbedding_inl_iff.mpr isClosed_singleton).isClosedMap _
    (PointTopology.isClosed_quotientPointsSubgroup k H I)

end Parabolic

section Standard

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {W : Type v} [Group W] {σ : W →* Aut H} {B I Q : HopfIdeal k H}
  (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
  (hN : ∀ g : WithConv (H →ₐ[k] k), B.conjugate g = B →
    g ∈ quotientPointsSubgroup H B (CommAlgCat.of k k))
include hB hN

/-- **When a parabolic subgroup of `G` extends to the L-group.** Let `G` have a Borel subgroup that
is its own normalizer on rational points, and let `P` be a parabolic subgroup of `G`. The normalizer
of `P(k)` in the L-group is parabolic exactly when `w P` is conjugate to `P` under `G(k)` for every
`w` in `W`. -/
theorem isParabolic_normalizer_iff
    (hI : HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I) :
    IsParabolic (Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
        (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k))) ↔
      ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • I).conjugate g = I := by
  have := hI.isAlgClosed
  have := hI.isReduced_quotient
  obtain ⟨C, hC, hIC⟩ := hI.exists_le_isBorelOverAlgClosed
  have hcomap : (Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
      (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k))).comap inl =
      quotientPointsSubgroup H I (CommAlgCat.of k k) := by
    ext g
    rw [Subgroup.mem_comap, mem_normalizer_map_inl_iff, conjAut_inl, HopfIdeal.innerAut_smul]
    exact hB.conjugate_eq_self_iff_of_le hN hC hIC g
  refine ⟨fun h ↦ ?_, fun h ↦ isParabolic_iff.mpr
    ⟨I, hI, hcomap, fun x ↦ mem_normalizer_map_inl_iff I x, h⟩⟩
  obtain ⟨J, hJ, hJI, -, hr⟩ := isParabolic_iff.mp h
  have := hJ.isReduced_quotient
  obtain rfl : I = J := HopfIdeal.eq_of_quotientPointsSubgroup_eq (K := k) (hcomap.symm.trans hJI)
  exact hr

/-- If `P` contains a `W`-stable Borel subgroup and is conjugate to `w P`, then `w P = P`. -/
private theorem smul_eq_of_exists_conjugate_eq (hσ : ∀ w, σ w • B = B) (hQ : Q ≤ B)
    (h : ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • Q).conjugate g = Q) (w : W) : σ w • Q = Q := by
  obtain ⟨g, hg⟩ := h w
  have hle : σ w • Q ≤ B := by
    rw [← hσ w]
    exact (HopfIdeal.aut_smul_le_aut_smul_iff _).mpr hQ
  exact ((hB.conjugate_eq_iff hN hle hQ).mp hg).1

/-- **Which standard parabolic subgroups of `G` extend to the L-group.** Let `B` be a `W`-stable
Borel subgroup of `G` that is its own normalizer on rational points, and let `P` be a parabolic
subgroup that contains `B`. The normalizer of `P(k)` in the L-group is parabolic exactly when `P` is
stable under `W`. -/
theorem isParabolic_normalizer_iff_forall_smul_eq (hσ : ∀ w, σ w • B = B)
    (hI : HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I) (hIB : I ≤ B) :
    IsParabolic (Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
        (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k))) ↔
      ∀ w, σ w • I = I :=
  (isParabolic_normalizer_iff hB hN hI).trans
    ⟨smul_eq_of_exists_conjugate_eq hB hN hσ hIB, fun h w ↦ ⟨1, by simp [h w]⟩⟩

/-- `P(k) ⋊ W` consists of the elements whose action on `G` preserves `P`. -/
private theorem mem_semidirectSubgroup_iff_smul_eq
    (hI : HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I)
    (hIσ : ∀ w, σ w • I = I) (x : LGroup σ k) :
    x ∈ semidirectSubgroup hIσ k ↔ conjAut σ x • I = I := by
  obtain ⟨C, hC, hIC⟩ := hI.exists_le_isBorelOverAlgClosed
  rw [conjAut_smul, hIσ]
  exact (hB.conjugate_eq_self_iff_of_le hN hC hIC x.left).symm

/-- **Semidirect products with parabolic subgroups.** Let `G` have a Borel subgroup that is its own
normalizer on rational points. If `P` is a parabolic subgroup of `G` that is stable under `W`, then
`P(k) ⋊ W` is a parabolic subgroup of the L-group. -/
theorem isParabolic_semidirectSubgroup
    (hI : HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I)
    (hIσ : ∀ w, σ w • I = I) : IsParabolic (semidirectSubgroup hIσ k) :=
  isParabolic_iff.mpr ⟨I, hI, comap_inl_semidirectSubgroup hIσ k,
    mem_semidirectSubgroup_iff_smul_eq hB hN hI hIσ, fun w ↦ ⟨1, by simp [hIσ w]⟩⟩

/-- **Standard representatives of parabolic subgroups of the L-group.** Let `B` be a `W`-stable
Borel subgroup of `G` that is its own normalizer on rational points. Every parabolic subgroup of the
L-group is conjugate under `G(k)` to `Q(k) ⋊ W` for exactly one parabolic subgroup `Q` of `G` that
contains `B`, and `Q` is stable under `W`. -/
theorem IsParabolic.existsUnique_conj_smul_eq (hσ : ∀ w, σ w • B = B)
    {P : Subgroup (LGroup σ k)} (hP : IsParabolic P) :
    ∃! Q : HopfIdeal k H,
      HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) Q ∧ Q ≤ B ∧
        ∃ (hQ : ∀ w, σ w • Q = Q) (g : WithConv (H →ₐ[k] k)),
          MulAut.conj (inl g : LGroup σ k) • P = semidirectSubgroup hQ k := by
  obtain ⟨I, hI, hPI, -, -⟩ := isParabolic_iff.mp hP
  have := hI.isAlgClosed
  have key (J : HopfIdeal k H) (x : LGroup σ k)
      (hJ : HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) J)
      (h : (MulAut.conj x • P).comap inl = quotientPointsSubgroup H J (CommAlgCat.of k k)) :
      conjAut σ x • I = J := by
    have := hJ.isReduced_quotient
    have := (hI.aut_smul (conjAut σ x)).isReduced_quotient
    exact HopfIdeal.eq_of_quotientPointsSubgroup_eq (K := k)
      ((comap_inl_conj_smul σ hPI x).symm.trans h)
  obtain ⟨g, hg⟩ := hI.exists_conjugate_le hB
  have hQ := hI.conjugate g
  refine ⟨I.conjugate g, ⟨hQ, hg, ?_⟩, ?_⟩
  · obtain ⟨J, hJ, hPJ, hm, hr⟩ := isParabolic_iff.mp (hP.conj_smul (inl g))
    obtain rfl : I.conjugate g = J := by simpa using key J _ hJ hPJ
    have hs := smul_eq_of_exists_conjugate_eq hB hN hσ hg hr
    refine ⟨hs, g, ?_⟩
    ext x
    rw [hm, mem_semidirectSubgroup_iff_smul_eq hB hN hQ hs]
  · rintro Q ⟨hQ', hQB, hs, g', hg'⟩
    have hQI : I.conjugate g' = Q := by
      simpa using key Q (inl g') hQ' (hg' ▸ comap_inl_semidirectSubgroup hs k)
    refine ((hB.conjugate_eq_iff hN hQB hg (g := g * g'⁻¹)).mp ?_).1
    rw [← hQI, HopfIdeal.conjugate_mul, HopfIdeal.conjugate_inv_conjugate]

/-- **Classification of the parabolic subgroups of the L-group.** Let `B` be a `W`-stable Borel
subgroup of `G` that is its own normalizer on rational points. The parabolic subgroups of the
L-group are the conjugates under `G(k)` of the subgroups `Q(k) ⋊ W`, for the `W`-stable parabolic
subgroups `Q` of `G` that contain `B`. -/
theorem isParabolic_iff_exists_conj_smul_eq (hσ : ∀ w, σ w • B = B) {P : Subgroup (LGroup σ k)} :
    IsParabolic P ↔ ∃ Q : HopfIdeal k H,
      HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) Q ∧ Q ≤ B ∧
        ∃ (hQ : ∀ w, σ w • Q = Q) (g : WithConv (H →ₐ[k] k)),
          MulAut.conj (inl g : LGroup σ k) • P = semidirectSubgroup hQ k := by
  refine ⟨fun hP ↦ (hP.existsUnique_conj_smul_eq hB hN hσ).exists, ?_⟩
  rintro ⟨Q, hQ, -, hs, g, hg⟩
  rw [← isParabolic_conj_smul_iff (inl g), hg]
  exact isParabolic_semidirectSubgroup hB hN hQ hs

end Standard

end TauCeti.Langlands.LGroup
