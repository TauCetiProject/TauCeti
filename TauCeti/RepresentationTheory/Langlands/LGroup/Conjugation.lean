/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.AutAction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect
public import TauCeti.RepresentationTheory.Langlands.LGroup.StableSubgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation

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

* `TauCeti.Langlands.LGroup.pointsAction_conjAut`: the formula `y ↦ g (w y) g⁻¹` for this action on
  the points of `G` in any `k`-algebra.
* `TauCeti.Langlands.LGroup.comap_inl_conj_smul`: the intersection of a conjugate subgroup of the
  L-group with `G(k)`.
* `TauCeti.Langlands.LGroup.mem_semidirectSubgroup_iff_conjAut_smul_eq`: for a stable closed
  subgroup `Q` of `G` that is its own normalizer on rational points, the elements of `Q(k) ⋊ W` are
  those whose action on `G` preserves `Q`.
* `TauCeti.Langlands.LGroup.mem_normalizer_map_inl_iff`: over an algebraically closed field `k`, an
  element of the L-group normalizes `N(k)`, for a reduced closed subgroup `N` of finite type of `G`,
  exactly when its action on `G` preserves `N`.
* `TauCeti.Langlands.LGroup.semidirectAdjointDerivation_mem_lieSubalgebra`: if the action on `G` of
  an element of the L-group preserves `N`, then its adjoint action preserves the Lie algebra of `N`.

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
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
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

/-- **The conjugation action on points.** On the points of `G` in a `k`-algebra `A`, the element
`(g, w)` of the L-group acts by `y ↦ g (w y) g⁻¹`, where `g` is viewed as a point in `A`. -/
theorem pointsAction_conjAut (A : Type*) [CommRing A] [Algebra k A] (x : LGroup σ k)
    (y : WithConv (H →ₐ[k] A)) :
    pointsAction (conjAut σ) A x y =
      AlgHom.mapValue (Algebra.ofId k A) x.left * pointsAction σ A x.right y *
        (AlgHom.mapValue (Algebra.ofId k A) x.left)⁻¹ := by
  rw [← pointsAction_innerAut]
  ext h
  simp only [pointsAction_apply_apply, conjAut_apply, mul_inv_rev, Aut.mul_asIso, Iso.trans_hom,
    _root_.CommHopfAlgCat.comp_apply]

/-- Conjugation by `x` in the L-group is the action of `conjAut σ x` on `G(k)`. -/
theorem mul_inl_mul_inv_eq (x : LGroup σ k) (g : WithConv (H →ₐ[k] k)) :
    x * inl g * x⁻¹ = inl (pointsAction (conjAut σ) k x g) := by
  rw [SemidirectProduct.mul_inl_mul_inv, pointsAction_conjAut, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply]

/-- If a subgroup `P` of the L-group meets `G(k)` in the points of the closed subgroup cut out by
`I`, then `x P x⁻¹` meets `G(k)` in the points of the closed subgroup cut out by
`conjAut σ x • I`. -/
theorem comap_inl_conj_smul {P : Subgroup (LGroup σ k)} {I : HopfIdeal k H}
    (hPI : P.comap inl = quotientPointsSubgroup H I (CommAlgCat.of k k)) (x : LGroup σ k) :
    (MulAut.conj x • P).comap inl =
      quotientPointsSubgroup H (conjAut σ x • I) (CommAlgCat.of k k) := by
  simp [SemidirectProduct.comap_inl_conj_smul, hPI, conjAut_smul]

variable {σ}

/-- An element `x` of the L-group normalizes `P(k)`, for a closed subgroup `P` of `G`, exactly when
`P` and its image under the action of `x` on `G` have the same points in `k`. -/
theorem mem_normalizer_map_inl_iff_quotientPointsSubgroup_eq (I : HopfIdeal k H) (x : LGroup σ k) :
    x ∈ Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
        (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k)) ↔
      quotientPointsSubgroup H (conjAut σ x • I) (CommAlgCat.of k k) =
        quotientPointsSubgroup H I (CommAlgCat.of k k) := by
  -- The inclusion of `G(k)` intertwines the action of `x` on `G(k)` with conjugation by `x`.
  have h : (MulAut.conj x : LGroup σ k →* LGroup σ k).comp inl =
      (inl : _ →* LGroup σ k).comp (pointsAction (conjAut σ) k x).toMonoidHom :=
    MonoidHom.ext fun g ↦ mul_inl_mul_inv_eq σ x g
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_map, h, ← Subgroup.map_map,
    (Subgroup.map_injective inl_injective).eq_iff,
    ← HopfIdeal.pointsAction_smul_quotientPointsSubgroup]
  -- The pointwise action of `MulAut G` on subgroups is defined as `Subgroup.map`.
  rfl

/-- An element of the L-group that preserves a closed subgroup `P` of `G` normalizes `P(k)`. -/
theorem mem_normalizer_map_inl_of_smul_eq {I : HopfIdeal k H} {x : LGroup σ k}
    (h : conjAut σ x • I = I) :
    x ∈ Subgroup.normalizer (((quotientPointsSubgroup H I (CommAlgCat.of k k)).map
      (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) : Set (LGroup σ k)) := by
  rw [mem_normalizer_map_inl_iff_quotientPointsSubgroup_eq, h]

/-- Let `Q` be a stable closed subgroup of `G` such that every element of `G(k)` whose conjugation
action preserves `Q` lies in `Q(k)`; this holds if `Q(k)` is its own normalizer in `G(k)`. Then
`Q(k) ⋊ W` consists of the elements of the L-group whose action on `G` preserves `Q`.

If some Borel subgroup of `G` is its own normalizer on rational points, the hypothesis holds for
every `Q` containing a Borel subgroup, by
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_le`. -/
theorem mem_semidirectSubgroup_iff_conjAut_smul_eq {Q : HopfIdeal k H}
    (hQ : ∀ g : WithConv (H →ₐ[k] k), Q.conjugate g = Q →
      g ∈ quotientPointsSubgroup H Q (CommAlgCat.of k k))
    (hQσ : Q.IsStable σ) (x : LGroup σ k) :
    x ∈ hQσ.semidirectSubgroup k ↔ conjAut σ x • Q = Q := by
  rw [conjAut_smul, HopfIdeal.isStable_iff_forall_smul_eq.mp hQσ,
    HopfIdeal.IsStable.mem_semidirectSubgroup]
  exact ⟨HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup Q, hQ _⟩

end Conjugation

section Normalizer

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H}

/-- **The normalizer of a closed subgroup in the L-group.** Let `k` be algebraically closed, and let
`P` be a reduced closed subgroup of finite type of `G`, cut out by `I`. An element of the L-group
normalizes `P(k)` exactly when its action on `G` preserves `P`. -/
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
      conjAut σ y • I ≤ I :=
    HopfIdeal.le_of_quotientPointsSubgroup_le (K := k)
      ((mem_normalizer_map_inl_iff_quotientPointsSubgroup_eq I y).mp hy).ge
  refine ⟨fun hx ↦ le_antisymm (key hx) ?_, mem_normalizer_map_inl_of_smul_eq⟩
  rw [← TauCeti.smul_le_smul_iff (conjAut σ x)⁻¹, inv_smul_smul, ← map_inv]
  exact key (inv_mem hx)

end Normalizer

section Tangent

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H} [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]

/-- If the action on `G` of an element of the L-group preserves a closed subgroup `N`, then its
adjoint action preserves the Lie algebra of `N`. -/
theorem semidirectAdjointDerivation_mem_lieSubalgebra {I : HopfIdeal k H} {x : LGroup σ k}
    (hx : conjAut σ x • I = I) {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hd : d ∈ I.lieSubalgebra (B := k)) :
    semidirectAdjointDerivation k σ x d ∈ I.lieSubalgebra (B := k) := by
  rw [conjAut_smul] at hx
  have h := HopfIdeal.adjointRepresentation_apply_mem_lieSubalgebra (B := k) hx.ge
    (d := derivationComp ((σ x.right)⁻¹).asIso.hom.hom d) <| by
      rw [HopfIdeal.aut_smul_eq_comapOfSurjective]
      exact (HopfIdeal.derivationComp_mem_lieSubalgebra_comapOfSurjective_iff ..).mpr hd
  rwa [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply,
    ← semidirectAdjointDerivation_apply] at h

end Tangent

end TauCeti.Langlands.LGroup
