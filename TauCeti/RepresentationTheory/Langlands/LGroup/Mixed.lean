/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.BaseChange
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Mixed elements of the L-group

Let a group `W` act on an affine group `G = Spec H` over a field through a homomorphism
`σ : W →* Aut H` with finite range, let `K` be a field of characteristic zero, and let `q` be a real
number. An element `x = (g, w)` of the L-group `G(K) ⋊ W` is *mixed* relative to `q` if its image in
the `K`-points of the affine group `G ⋊ σ(W)` is mixed: on every finite-dimensional algebraic
representation of `G ⋊ σ(W)` its eigenvalues are Weil `q`-numbers of integer weights. This is the
condition of Ciubotaru and Harris on the image of a Frobenius element under a geometric parameter.

The notion does not depend on the finite form: if `σ` factors through a finite group `Q`, then `x`
is mixed exactly when its image in `G ⋊ Q` is. For `q > 1` it is enough that `x` has such
eigenvalues on one faithful representation of `G ⋊ Q`. The independence of the finite form follows
from a criterion that does not mention finite forms. If `w ^ n` acts trivially on `G`, for `n ≠ 0`,
and `q ≥ 0`, then `(g, w)` is mixed relative to `q` exactly when the twisted norm
`g * w(g) * ⋯ * w ^ (n - 1)(g)` is a mixed point of `G` relative to `q ^ n`. The base has to change
with the power. For a Frobenius element `w`, this is the passage to the unramified extension of
degree `n`, whose residue field has `q ^ n` elements.

## Main definitions

* `TauCeti.Langlands.LGroup.IsMixed`: mixed elements of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.isMixed_iff_twistedNorm`: the criterion by twisted norms.
* `TauCeti.Langlands.LGroup.isMixedPoint_toFiniteForm_iff`: independence of the finite form.
* `TauCeti.Langlands.LGroup.isMixed_iff_isMixed_endOfPoint_of_isFaithful`: for `q > 1`, mixedness
  can be tested on one faithful representation of one finite form.
* `TauCeti.Langlands.LGroup.isMixed_conj_iff`: invariance under conjugation.
* `TauCeti.Langlands.LGroup.isMixed_inl_iff` and `TauCeti.Langlands.LGroup.isMixed_inr_iff`: the
  elements `(g, 1)` and `(1, w)`.
* `TauCeti.Langlands.LGroup.IsMixed.map` and
  `TauCeti.Langlands.LGroup.isMixed_map_iff_of_surjective`: homomorphisms of L-groups preserve mixed
  elements, and closed immersions detect them.
* `TauCeti.Langlands.LGroup.isMixed_mapValue_iff`,
  `TauCeti.Langlands.LGroup.isMixed_baseChangeMulEquiv_iff` and
  `TauCeti.Langlands.LGroup.isMixed_baseChange_iff`: independence of the field of coefficients.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
* A. Borel, *Automorphic L-functions*, §§2 and 8.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {K : Type u} [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}

section Definition

variable {σ : W →* Aut H} [Finite σ.range]

/-- **Mixed elements of the L-group.** An element of `G(K) ⋊ W` is mixed relative to `q` if its
image in the `K`-points of the affine group `G ⋊ σ(W)` is a mixed point: on every finite-dimensional
representation of this group, all its eigenvalues are Weil `q`-numbers of integer weights. By
`isMixedPoint_toFiniteForm_iff` any other finite form gives the same notion. -/
def IsMixed (q : ℝ) (x : LGroup σ K) : Prop :=
  IsMixedPoint q (toFiniteForm σ.subtype_comp_rangeRestrict x)

/-- The definition of mixed elements by the finite form with group `σ(W)`. -/
theorem isMixed_def (x : LGroup σ K) :
    IsMixed q x ↔ IsMixedPoint q (toFiniteForm σ.subtype_comp_rangeRestrict x) :=
  .rfl

/-- The base `q` of a mixed element is greater than `1`. -/
theorem IsMixed.one_lt {x : LGroup σ K} (hx : IsMixed q x) : 1 < q :=
  ((isMixed_def x).mp hx).one_lt

/-- The identity of the L-group is mixed exactly relative to the real numbers `q > 1`. -/
@[simp]
theorem isMixed_one_iff : IsMixed q (1 : LGroup σ K) ↔ 1 < q := by
  rw [isMixed_def, map_one, isMixedPoint_one_iff]

/-- An element of the L-group is mixed exactly when its inverse is. -/
@[simp]
theorem isMixed_inv_iff (x : LGroup σ K) : IsMixed q x⁻¹ ↔ IsMixed q x := by
  simp only [isMixed_def, map_inv, isMixedPoint_inv_iff]

/-- Mixedness is invariant under conjugation in the L-group. -/
@[simp]
theorem isMixed_conj_iff (x y : LGroup σ K) : IsMixed q (y * x * y⁻¹) ↔ IsMixed q x := by
  simp only [isMixed_def, map_mul, map_inv, isMixedPoint_conj_iff]

/-- Natural powers of a mixed element are mixed. -/
theorem IsMixed.pow {x : LGroup σ K} (hx : IsMixed q x) (n : ℕ) : IsMixed q (x ^ n) := by
  rw [isMixed_def, map_pow]
  exact ((isMixed_def x).mp hx).pow n

/-- Integer powers of a mixed element are mixed. -/
theorem IsMixed.zpow {x : LGroup σ K} (hx : IsMixed q x) (n : ℤ) : IsMixed q (x ^ n) := by
  rw [isMixed_def, map_zpow]
  exact ((isMixed_def x).mp hx).zpow n

/-- For `n ≠ 0` and `q ≥ 0`, the power `x ^ n` is mixed relative to `q ^ n` exactly when `x` is
mixed relative to `q`. -/
theorem isMixed_pow_iff {n : ℕ} (hn : n ≠ 0) (hq : 0 ≤ q) (x : LGroup σ K) :
    IsMixed (q ^ n) (x ^ n) ↔ IsMixed q x := by
  simp only [isMixed_def, map_pow, isMixedPoint_pow_iff hn hq]

/-- The product of two commuting mixed elements is mixed. -/
theorem IsMixed.mul_of_commute {x y : LGroup σ K} (hx : IsMixed q x) (hy : IsMixed q y)
    (hxy : Commute x y) : IsMixed q (x * y) := by
  rw [isMixed_def, map_mul]
  exact ((isMixed_def x).mp hx).mul_of_commute ((isMixed_def y).mp hy) (hxy.map _)

/-- For `q > 1`, the elements of a subgroup of the L-group with finitely many `G(K)`-coordinates
are mixed, because their images in the finite form have finite order. -/
theorem isMixed_of_finite_image_left (hq : 1 < q) {S : Subgroup (LGroup σ K)}
    (hS : (SemidirectProduct.left '' (S : Set (LGroup σ K))).Finite) {x : LGroup σ K} (hx : x ∈ S) :
    IsMixed q x := by
  rw [← finite_image_toFiniteForm_iff σ.subtype_comp_rangeRestrict, ← Subgroup.coe_map] at hS
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp <| finite_zpowers.mp <|
    hS.subset <| Subgroup.zpowers_le.mpr <| Subgroup.mem_map_of_mem _ hx
  exact (isMixed_def x).mpr (isMixedPoint_of_pow_eq_one hq hn.ne' h)

/-- The element `(1, w)` of the L-group is mixed exactly relative to the real numbers `q > 1`. -/
@[simp]
theorem isMixed_inr_iff (w : W) : IsMixed q (inr w : LGroup σ K) ↔ 1 < q :=
  ⟨IsMixed.one_lt, fun hq ↦ isMixed_of_finite_image_left hq (S := (inr : W →* LGroup σ K).range)
    ((Set.finite_singleton 1).subset (by rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; simp)) ⟨w, rfl⟩⟩

end Definition

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} {σ : W →* Aut H}

/-- **Mixedness in a finite form is detected by a twisted norm.** Let `(g, w)` be an element of the
L-group, and let `n ≠ 0` be such that `w ^ n` is trivial in `Q`. For `q ≥ 0`, the image of `(g, w)`
in the finite form `G ⋊ Q` is mixed relative to `q` exactly when the point
`g * w(g) * ⋯ * w ^ (n - 1)(g)` of `G` is mixed relative to `q ^ n`. -/
theorem isMixedPoint_toFiniteForm_iff_twistedNorm (h : ρ.comp η = σ) {n : ℕ} (hn : n ≠ 0)
    (hq : 0 ≤ q) {x : LGroup σ K} (hx : η x.right ^ n = 1) :
    IsMixedPoint q (toFiniteForm h x) ↔
      IsMixedPoint (q ^ n) ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left) := by
  rw [← isMixedPoint_pow_iff hn hq, ← map_pow,
    toFiniteForm_of_map_right_eq_one h (by rw [pow_right, map_pow, hx]), pow_left,
    isMixedPoint_mapDomain_iff_of_surjective (ConstantGroup.action ρ).coordinateInl_surjective]

-- This lemma and `isMixedPoint_toFiniteForm_iff` are not `@[simp]`: `simp` rewrites the carrier of
-- `coordinateHopfAlgebra` to a tensor product, so their left sides are not in `simp` normal form.
/-- All weights of the element `(1, w)` of the L-group on a representation of a finite form are
zero. -/
theorem weightMultiset_endOfPoint_toFiniteForm_inr (h : ρ.comp η = σ) (w : W)
    (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra M] [Module.Finite k M] :
    weightMultiset q (Comodule.endOfPoint M (toFiniteForm h (inr w : LGroup σ K)).ofConv) =
      Multiset.replicate (Module.finrank k M) 0 := by
  refine Comodule.weightMultiset_endOfPoint_of_pow_eq_one (orderOf_pos (η w)).ne' ?_
  rw [toFiniteForm_inr, ← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]

variable [Finite σ.range]

/-- **The criterion for mixedness by twisted norms.** Let `(g, w)` be an element of the L-group, and
let `n ≠ 0` be such that `w ^ n` acts trivially on `G`. For `q ≥ 0`, the element `(g, w)` is mixed
relative to `q` exactly when the point `g * w(g) * ⋯ * w ^ (n - 1)(g)` of `G` is mixed relative to
`q ^ n`. -/
theorem isMixed_iff_twistedNorm {n : ℕ} (hn : n ≠ 0) (hq : 0 ≤ q) {x : LGroup σ K}
    (hx : σ x.right ^ n = 1) :
    IsMixed q x ↔
      IsMixedPoint (q ^ n) ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left) :=
  (isMixed_def x).trans <| isMixedPoint_toFiniteForm_iff_twistedNorm _ hn hq <|
    Subtype.ext <| by rwa [Subgroup.coe_pow, MonoidHom.coe_rangeRestrict, Subgroup.coe_one]

/-- **Mixedness does not depend on the finite form.** If the action of `W` factors through a finite
group `Q`, then an element of the L-group is mixed exactly when its image in the finite form `G ⋊ Q`
is. -/
theorem isMixedPoint_toFiniteForm_iff (h : ρ.comp η = σ) {x : LGroup σ K} :
    IsMixedPoint q (toFiniteForm h x) ↔ IsMixed q x := by
  by_cases hq : 1 < q
  · have hq0 := zero_le_one.trans hq.le
    have hσ : σ x.right ^ orderOf (η x.right) = 1 := by
      simp [← h, ← map_pow, pow_orderOf_eq_one]
    have hn := (orderOf_pos (η x.right)).ne'
    rw [isMixedPoint_toFiniteForm_iff_twistedNorm h hn hq0 (pow_orderOf_eq_one _),
      isMixed_iff_twistedNorm hn hq0 hσ]
  · exact iff_of_false (fun hx ↦ hq hx.one_lt) fun hx ↦ hq hx.one_lt

/-- **Mixedness can be tested on one faithful representation of one finite form.** Let `q > 1`, let
the action of `W` factor through a finite group `Q`, and let `V` be a faithful finite-dimensional
representation of the affine group `G ⋊ Q`. An element of the L-group is mixed exactly when all its
eigenvalues on `V` are Weil `q`-numbers of integer weights. -/
theorem isMixed_iff_isMixed_endOfPoint_of_isFaithful (h : ρ.comp η = σ) {V : Type u}
    [AddCommGroup V] [Module k V] [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V]
    [Module.Finite k V] (hV : Comodule.IsFaithful (k := k)
      (H := (ConstantGroup.action ρ).coordinateHopfAlgebra) (V := V)) (hq : 1 < q)
    {x : LGroup σ K} :
    IsMixed q x ↔ TauCeti.IsMixed q (Comodule.endOfPoint V (toFiniteForm h x).ofConv) := by
  rw [← isMixedPoint_toFiniteForm_iff h, isMixedPoint_iff_isMixed_endOfPoint_of_isFaithful hV hq]

end FiniteForm

variable {σ : W →* Aut H} [Finite σ.range]

/-- If `w` fixes the point `g`, then `(g, w)` is mixed exactly when `g` is. -/
theorem isMixed_iff_of_pointsAction_eq_self {x : LGroup σ K}
    (hx : pointsAction σ K x.right x.left = x.left) : IsMixed q x ↔ IsMixedPoint q x.left := by
  by_cases hq : 1 < q
  · have hq0 := zero_le_one.trans hq.le
    have hn := (σ.orderOf_apply_pos_of_finite_range x.right).ne'
    rw [isMixed_iff_twistedNorm hn hq0 (pow_orderOf_eq_one _),
      MonoidHom.twistedNorm_eq_pow_of_apply_eq_self _ hx, isMixedPoint_pow_iff hn hq0]
  · exact iff_of_false (fun hx ↦ hq hx.one_lt) fun hx ↦ hq hx.one_lt

/-- If `w` acts trivially on `G`, then `(g, w)` is mixed exactly when `g` is. -/
theorem isMixed_iff_of_map_right_eq_one {x : LGroup σ K} (hx : σ x.right = 1) :
    IsMixed q x ↔ IsMixedPoint q x.left :=
  isMixed_iff_of_pointsAction_eq_self (by simp [pointsAction_apply, hx])

/-- A point of `G` is mixed in the L-group exactly when it is a mixed point of `G`. -/
@[simp]
theorem isMixed_inl_iff (g : WithConv (H →ₐ[k] K)) :
    IsMixed q (inl g : LGroup σ K) ↔ IsMixedPoint q g :=
  isMixed_iff_of_map_right_eq_one (by simp)

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  [Finite σ'.range] {φ : H' ⟶ H} {f : W →* W'}
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

/- The criterion for the image of `x` under a homomorphism of L-groups: the homomorphism takes the
twisted norm of `x.left` to that of its image. -/
omit [Finite σ.range] in
private theorem isMixed_map_iff_twistedNorm {n : ℕ} (hn : n ≠ 0) (hq : 0 ≤ q) {x : LGroup σ K}
    (hx : σ' (f x.right) ^ n = 1) :
    IsMixed q (map φ f h K x) ↔ IsMixedPoint (q ^ n) (BialgHom.mapDomain φ.hom
      ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left)) := by
  rw [isMixed_iff_twistedNorm hn hq (by rwa [map_right]), map_left, map_right,
    MonoidHom.map_twistedNorm _ fun g ↦ ?_]
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, mapDomain_pointsAction φ (h x.right)]

/-- **Homomorphisms of L-groups preserve mixed elements.** This applies to the homomorphism induced
by an equivariant homomorphism of affine groups and to restriction along a homomorphism
`f : W →* W'`. -/
theorem IsMixed.map {x : LGroup σ K} (hx : IsMixed q x) : IsMixed q (map φ f h K x) := by
  have hq := zero_le_one.trans hx.one_lt.le
  -- For the product `n` of the two orders, `w ^ n` acts trivially on both groups.
  have hn := mul_ne_zero (σ.orderOf_apply_pos_of_finite_range x.right).ne'
    (σ'.orderOf_apply_pos_of_finite_range (f x.right)).ne'
  rw [isMixed_map_iff_twistedNorm h hn hq (by
    rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])]
  exact ((isMixed_iff_twistedNorm hn hq (by
    rw [pow_mul, pow_orderOf_eq_one, one_pow])).mp hx).mapDomain _

/-- **Closed immersions detect mixed elements.** Let `G` be a closed subgroup of `G'`, stable under
`W`. An element of the L-group of `G` is mixed exactly when its image in the L-group of `G'` is. -/
theorem isMixed_map_iff_of_surjective (hφ : Function.Surjective φ.hom) {x : LGroup σ K} :
    IsMixed q (LGroup.map φ f h K x) ↔ IsMixed q x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.map h⟩
  have hq := zero_le_one.trans hx.one_lt.le
  have hn := (σ'.orderOf_apply_pos_of_finite_range (f x.right)).ne'
  have hw := pow_orderOf_eq_one (σ' (f x.right))
  -- A power of `w` that acts trivially on `G'` acts trivially on its closed subgroup `G`.
  have hσ : σ x.right ^ orderOf (σ' (f x.right)) = 1 := by
    have : Epi φ := ConcreteCategory.epi_of_surjective φ hφ
    rw [← map_pow]
    exact map_eq_one_of_epi φ (h _) (by rw [map_pow, map_pow, hw])
  rwa [isMixed_map_iff_twistedNorm h hn hq hw, isMixedPoint_mapDomain_iff_of_surjective hφ,
    ← isMixed_iff_twistedNorm hn hq hσ] at hx

end Map

section Coefficients

/-- **Mixedness does not depend on the field of values.** In particular it is invariant under the
automorphisms of the field `K` over `k`. -/
@[simp]
theorem isMixed_mapValue_iff {L : Type u} [Field L] [Algebra k L] [Algebra ℚ L] (f : K →ₐ[k] L)
    {x : LGroup σ K} : IsMixed q (mapValue σ f x) ↔ IsMixed q x := by
  rw [isMixed_def, toFiniteForm_apply, mapValue_left, mapValue_right,
    ← ConstantGroup.mapValue_semidirectPoint σ.range.subtype f ⟨x.left, _⟩, ← toFiniteForm_apply,
    isMixedPoint_mapValue_iff, isMixed_def]

/-- An element of the L-group of `G` is mixed exactly when it is mixed in the L-group of the base
change of `G`. -/
@[simp]
theorem isMixed_baseChangeMulEquiv_iff {L : Type u} [Field L] [Algebra k L] [Algebra L K]
    [IsScalarTower k L K] {x : LGroup σ K} :
    IsMixed q (baseChangeMulEquiv σ L K x) ↔ IsMixed q x := by
  by_cases hq : 1 < q
  · have hq0 := zero_le_one.trans hq.le
    have hn := (σ.orderOf_apply_pos_of_finite_range x.right).ne'
    have hw := pow_orderOf_eq_one (σ x.right)
    rw [isMixed_iff_twistedNorm hn hq0 hw, isMixed_iff_twistedNorm hn hq0 (by
        rw [baseChangeMulEquiv_right, ← orderOf_dvd_iff_pow_eq_one,
          orderOf_baseChangeAction (algebraMap k L).injective]),
      baseChangeMulEquiv_left, baseChangeMulEquiv_right, ← isMixedPoint_baseChangePointsMulEquiv_iff
        (K := L) (g := MonoidHom.twistedNorm _ _ x.left)]
    refine iff_of_eq (congrArg _ ?_)
    exact (MonoidHom.map_twistedNorm
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H)).toMonoidHom
      (τ := (pointsAction σ K x.right).toMonoidHom)
      (τ' := (pointsAction (baseChangeAction L σ) K x.right).toMonoidHom)
      (fun g ↦ algHomBaseChangePointsMulEquiv_pointsAction (K := L) σ x.right g) _ _).symm
  · exact iff_of_false (fun hx ↦ hq hx.one_lt) fun hx ↦ hq hx.one_lt

/-- **Mixedness is invariant under transport of the coefficients**: an element of the L-group of `G`
over `k` is mixed exactly when its base change to an extension `K` is. For an automorphism of `k`
this is the invariance under transport of the group and the element. -/
@[simp]
theorem isMixed_baseChange_iff [Algebra ℚ k] {x : LGroup σ k} :
    IsMixed q (LGroup.baseChange σ K x) ↔ IsMixed q x := by
  rw [baseChange_apply, isMixed_baseChangeMulEquiv_iff, isMixed_mapValue_iff]

end Coefficients

end TauCeti.Langlands.LGroup
