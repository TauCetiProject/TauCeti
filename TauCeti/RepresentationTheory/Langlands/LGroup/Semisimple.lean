/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Algebra.Group.Subgroup.FiniteRange
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.LocallyConstant
import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Semisimple
import TauCeti.Algebra.Group.Hom.Powers
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Semisimple elements of the L-group

Let a group `W` act on an affine group `G = Spec H` over a field through a homomorphism
`σ : W →* Aut H` with finite range, and let `x = (g, w)` be an element of the L-group `G(K) ⋊ W`.
The L-group is not an algebraic group, so semisimplicity of `x` is defined through a finite form:
`x` is semisimple if its image in the `K`-points of the affine group `G ⋊ σ(W)` is semisimple.
Langlands parameters are required to take semisimple values on the Weil group in this sense.

In characteristic zero every finite form gives the same notion: if `σ` factors through a finite
group `Q`, then `x` is semisimple exactly when its image in `G ⋊ Q` is. This is proved by a
criterion that does not mention finite forms. If `w ^ n` acts trivially on `G`, then `x ^ n` has
`G(K)`-coordinate the twisted norm `g * w(g) * ⋯ * w ^ (n - 1)(g)`, and `x` is semisimple exactly
when this point of `G` is semisimple. The reason is that a power `y ^ n` with `n ≠ 0` in `K` is
semisimple only if `y` is.

In characteristic `p` the notion depends on the finite form. For example, let `W` act trivially and
map onto a group `Q` of order `p`. Then `(1, w)` is semisimple, but its image in `G ⋊ Q` has order
`p` if `w` is not trivial in `Q`, and is not semisimple. For the finite group `σ(W)` the order of
the image of `w` is nonzero in `K` if `(g, w)` is semisimple
(`IsSemisimple.natCast_orderOf_apply_right_ne_zero`). The criteria for `(g, w)`, the comparison with
another finite form and the results on homomorphisms to another L-group assume that the order of the
image of `w` in the finite group concerned is nonzero in `K`. This holds automatically in
characteristic zero. If the order of `σ(W)` is nonzero in `K`, then this holds for
the image of every `w` in `σ(W)`, by `isSemisimple_inr` and `isSemisimple_inr_iff`. Restriction of
the action along a homomorphism `W → W'` (`isSemisimple_map_id_left_iff`) needs no such assumption,
because semisimplicity on either side implies it. The isomorphisms
`LGroup.congr` of L-groups, which come from equivariant isomorphisms of affine groups, need none
either (`isSemisimple_congr_iff`), because they induce isomorphisms of the finite forms.

## Main definitions

* `TauCeti.Langlands.LGroup.IsSemisimple`: semisimple elements of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.isSemisimple_iff_twistedNorm`: the criterion by twisted norms.
* `TauCeti.Langlands.LGroup.isSemisimple_map_iff_twistedNorm`: the criterion for the image
  under a homomorphism of L-groups.
* `TauCeti.Langlands.LGroup.isSemisimplePoint_toFiniteForm_iff`: semisimplicity can be tested in any
  finite form in which the image of `w` has order nonzero in `K`.
* `TauCeti.Langlands.LGroup.isUnipotentPoint_toFiniteForm_inl_iff`: unipotence of a point of `G` can
  be tested in any finite form.
* `TauCeti.Langlands.LGroup.isSemisimple_conj_iff`: invariance under conjugation.
* `TauCeti.Langlands.LGroup.isSemisimple_iff_of_pointsAction_eq_self`: if `w` fixes `g` and acts on
  `G` with order nonzero in `K`, then `(g, w)` is semisimple exactly when `g` is.
* `TauCeti.Langlands.LGroup.isSemisimple_inr_iff`: the element `(1, w)` is semisimple exactly when
  the order of the automorphism by which `w` acts is nonzero in `K`.
* `TauCeti.Langlands.LGroup.isSemisimple_mk_mapDomain_iff`: if `w` acts on a diagonalizable group
  `D(X) → G` and `t` is a point of `D(X)`, then the same criterion holds for `(t, w)`.
* `TauCeti.Langlands.LGroup.IsSemisimple.left_eq_one_of_isUnipotentPoint`: if `w` acts trivially and
  `g` is unipotent, then `(g, w)` is semisimple only if `g = 1`.
* `MonoidHom.forall_isSemisimple_lGroup_iff_of_finite_image_ker`: in characteristic zero, for a
  homomorphism to the L-group that takes finitely many `G(K)`-coordinates on the elements of degree
  zero, semisimplicity of all values can be tested at one element of nonzero degree.
* `TauCeti.Langlands.LGroup.isSemisimple_of_twistedNorm`: the sufficiency of the criterion by
  twisted norms, for a field `K` that need not be perfect.
* `TauCeti.Langlands.LGroup.isSemisimple_of_forall_isSemisimplePoint`: if every point of `G` is
  semisimple, for example if `G` is a torus, then `(g, w)` is semisimple as soon as `w` acts on `G`
  with order nonzero in `K`. The field `K` need not be perfect.
* `TauCeti.Langlands.LGroup.forall_isSemisimple_iff`: if `K` is perfect and the order of `σ(W)` is
  nonzero in `K`, then every element of the L-group is semisimple exactly when every point of `G`
  is.
* `TauCeti.Langlands.LGroup.IsSemisimple.map` and
  `TauCeti.Langlands.LGroup.isSemisimple_map_iff_of_surjective`: homomorphisms of L-groups preserve
  semisimple elements, and closed immersions detect them, if `K` is perfect and `f w` acts on `G'`
  with order nonzero in `K`.
* `TauCeti.Langlands.LGroup.isSemisimple_map_id_left_iff`: restriction of the action along a
  homomorphism `W → W'` preserves and detects semisimple elements, if `K` is perfect.
* `TauCeti.Langlands.LGroup.isSemisimple_congr_iff`: the isomorphism `LGroup.congr` of L-groups
  given by an equivariant isomorphism of affine groups preserves and detects semisimple elements,
  over every field.
* `TauCeti.Langlands.LGroup.IsSemisimple.natCast_orderOf_apply_right_ne_zero`: if `(g, w)` is
  semisimple, then `w` acts on `G` with order nonzero in `K`.
* `TauCeti.Langlands.LGroup.IsSemisimple.mapValue`: change of coefficients preserves semisimple
  elements, if `K` is perfect.
* `TauCeti.Langlands.LGroup.IsSemisimple.of_mapValue`: an element is semisimple if its image under a
  change of coefficients to an extension of `K` is semisimple.
* `TauCeti.Langlands.LGroup.isSemisimple_mapValue_iff`: so change of coefficients preserves and
  detects semisimple elements, if `K` is perfect.

## References

* A. Borel, *Automorphic L-functions*, §8.
* T. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {K : Type u} [Field K] [Algebra k K]

section Definition

variable {σ : W →* Aut H} [Finite σ.range]

/-- **Semisimple elements of the L-group.** An element of `G(K) ⋊ W` is semisimple if its image in
the `K`-points of the affine group `G ⋊ σ(W)` is semisimple. By `isSemisimplePoint_toFiniteForm_iff`
any other finite form gives the same notion in characteristic zero. -/
def IsSemisimple (x : LGroup σ K) : Prop :=
  IsSemisimplePoint (toFiniteForm σ.subtype_comp_rangeRestrict x)

/-- The definition of semisimple elements by the finite form with group `σ(W)`. -/
theorem isSemisimple_def (x : LGroup σ K) :
    IsSemisimple x ↔ IsSemisimplePoint (toFiniteForm σ.subtype_comp_rangeRestrict x) :=
  .rfl

/-- An element of the L-group is semisimple exactly when its image in the finite form equals its
semisimple part in the Jordan decomposition. -/
theorem isSemisimple_iff_semisimplePart_toFiniteForm_eq [PerfectField K] (x : LGroup σ K) :
    IsSemisimple x ↔
      Point.semisimplePart k _ K (toFiniteForm σ.subtype_comp_rangeRestrict x) =
        toFiniteForm σ.subtype_comp_rangeRestrict x :=
  (isSemisimple_def x).trans (isSemisimplePoint_iff_semisimplePart_eq_self _)

/-- The identity of the L-group is semisimple. -/
@[simp]
theorem isSemisimple_one : IsSemisimple (1 : LGroup σ K) := by
  simp only [isSemisimple_def, map_one, isSemisimplePoint_one]

/-- An element of the L-group is semisimple exactly when its inverse is. -/
@[simp]
theorem isSemisimple_inv_iff (x : LGroup σ K) : IsSemisimple x⁻¹ ↔ IsSemisimple x := by
  simp only [isSemisimple_def, map_inv, isSemisimplePoint_inv_iff]

/-- Semisimplicity is invariant under conjugation in the L-group. -/
@[simp]
theorem isSemisimple_conj_iff (x y : LGroup σ K) :
    IsSemisimple (y * x * y⁻¹) ↔ IsSemisimple x := by
  simp only [isSemisimple_def, map_mul, map_inv, isSemisimplePoint_conj_iff]

/-- Natural powers of a semisimple element are semisimple. -/
theorem IsSemisimple.pow {x : LGroup σ K} (hx : IsSemisimple x) (n : ℕ) : IsSemisimple (x ^ n) := by
  rw [isSemisimple_def, map_pow]
  exact ((isSemisimple_def x).mp hx).pow n

/-- Integer powers of a semisimple element are semisimple. -/
theorem IsSemisimple.zpow {x : LGroup σ K} (hx : IsSemisimple x) (n : ℤ) :
    IsSemisimple (x ^ n) := by
  rw [isSemisimple_def, map_zpow]
  exact ((isSemisimple_def x).mp hx).zpow n

/-- The product of two commuting semisimple elements is semisimple. -/
theorem IsSemisimple.mul_of_commute [PerfectField K] {x y : LGroup σ K} (hx : IsSemisimple x)
    (hy : IsSemisimple y) (hxy : Commute x y) : IsSemisimple (x * y) := by
  rw [isSemisimple_def, map_mul]
  exact ((isSemisimple_def x).mp hx).mul_of_commute ((isSemisimple_def y).mp hy) (hxy.map _)

/-- A power `x ^ n` with `n` nonzero in `K` is semisimple exactly when `x` is. -/
theorem isSemisimple_pow_iff {n : ℕ} (hn : (n : K) ≠ 0) (x : LGroup σ K) :
    IsSemisimple (x ^ n) ↔ IsSemisimple x := by
  simp only [isSemisimple_def, map_pow, isSemisimplePoint_pow_iff hn]

/-- An integer power `x ^ n` with `n` nonzero in `K` is semisimple exactly when `x` is. -/
theorem isSemisimple_zpow_iff {n : ℤ} (hn : (n : K) ≠ 0) (x : LGroup σ K) :
    IsSemisimple (x ^ n) ↔ IsSemisimple x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, isSemisimple_pow_iff (by simpa using hn)]
  · rw [zpow_neg, zpow_natCast, isSemisimple_inv_iff, isSemisimple_pow_iff (by simpa using hn)]

/-- If `(g, w)` is a semisimple element of the L-group, then the order of the automorphism by which
`w` acts on `G` is nonzero in `K`. -/
theorem IsSemisimple.natCast_orderOf_apply_right_ne_zero {x : LGroup σ K} (hx : IsSemisimple x) :
    (orderOf (σ x.right) : K) ≠ 0 := by
  -- The elements of `σ(W)` give points of the constant group, and this is injective.
  let c := (AlgHom.mapValue (Algebra.ofId k K)).comp (ConstantGroup.toPoints k σ.range)
  have hc (q) : c q = toConv ((Algebra.ofId k K).comp (ConstantGroup.eval k σ.range q)) :=
    ofConv_injective (by simp [c])
  have hinj : Function.Injective c := fun q q' h ↦
    (ConstantGroup.ofId_comp_eval_bijective (R := k) (S := K)).1 <| toConv_injective <| by
      rwa [hc, hc] at h
  -- The projection of the finite form takes `x` to the point of `w`, which is therefore semisimple.
  have hs := ((isSemisimple_def x).mp hx).mapDomain
    (ConstantGroup.action σ.range.subtype).coordinateRightHom.hom
  rw [toFiniteForm_apply, ConstantGroup.mapDomain_coordinateRightHom_semidirectPoint, ← hc] at hs
  have hs' : (orderOf (c (σ.rangeRestrict x.right)) : K) ≠ 0 :=
    hs.natCast_orderOf_ne_zero (c.isOfFinOrder (isOfFinOrder_of_finite _))
  rwa [orderOf_injective c hinj, ← Subgroup.orderOf_coe, MonoidHom.coe_rangeRestrict] at hs'

/-- The element `(1, w)` of the L-group is semisimple exactly when the order of the automorphism by
which `w` acts on `G` is nonzero in `K`. -/
theorem isSemisimple_inr_iff (w : W) :
    IsSemisimple (inr w : LGroup σ K) ↔ (orderOf (σ w) : K) ≠ 0 := by
  refine ⟨fun hs ↦ hs.natCast_orderOf_apply_right_ne_zero, fun hn ↦ ?_⟩
  have hw : σ.rangeRestrict (w ^ orderOf (σ w)) = 1 :=
    Subtype.ext (by simp [pow_orderOf_eq_one])
  rw [isSemisimple_def]
  refine isSemisimplePoint_of_pow_eq_one hn ?_
  rw [← map_pow, ← map_pow, toFiniteForm_inr, hw, map_one, map_one]

/-- After a change of coefficients, semisimplicity of an element of the L-group can be read off from
the change of coefficients of its image in the finite form with group `σ(W)`. -/
theorem isSemisimple_mapValue_iff_isSemisimplePoint {L : Type u} [Field L] [Algebra k L]
    (f : K →ₐ[k] L) (x : LGroup σ K) :
    IsSemisimple (mapValue σ f x) ↔
      IsSemisimplePoint (AlgHom.mapValue f (toFiniteForm σ.subtype_comp_rangeRestrict x)) := by
  rw [isSemisimple_def, ← mapValue_toFiniteForm]

/-- **Change of coefficients preserves semisimple elements** of the L-group, if the field `K` is
perfect. -/
theorem IsSemisimple.mapValue [PerfectField K] {L : Type u} [Field L] [Algebra k L]
    {x : LGroup σ K} (hx : IsSemisimple x) (f : K →ₐ[k] L) : IsSemisimple (mapValue σ f x) :=
  (isSemisimple_mapValue_iff_isSemisimplePoint f x).mpr (((isSemisimple_def x).mp hx).mapValue f)

/-- **Change of coefficients detects semisimple elements** of the L-group: an element of `G(K) ⋊ W`
is semisimple if its image in `G(L) ⋊ W` is, for an extension `L` of `K`. -/
theorem IsSemisimple.of_mapValue {L : Type u} [Field L] [Algebra k L] {x : LGroup σ K}
    (f : K →ₐ[k] L) (hx : IsSemisimple (LGroup.mapValue σ f x)) : IsSemisimple x :=
  (isSemisimple_def x).mpr
    (.of_mapValue f ((isSemisimple_mapValue_iff_isSemisimplePoint f x).mp hx))

/-- Over a perfect field `K`, an element of `G(K) ⋊ W` is semisimple exactly when its image in
`G(L) ⋊ W` is, for an extension `L` of `K`. -/
@[simp]
theorem isSemisimple_mapValue_iff [PerfectField K] {L : Type u} [Field L] [Algebra k L]
    (f : K →ₐ[k] L) (x : LGroup σ K) : IsSemisimple (mapValue σ f x) ↔ IsSemisimple x :=
  ⟨.of_mapValue f, fun hx ↦ hx.mapValue f⟩

/-- If the order of `σ(W)` is nonzero in `K`, then the elements `(1, w)` of the L-group are
semisimple. -/
@[simp]
theorem isSemisimple_inr [NeZero (Nat.card σ.range : K)] (w : W) :
    IsSemisimple (inr w : LGroup σ K) :=
  (isSemisimple_inr_iff w).mpr (σ.range.natCast_orderOf_ne_zero ⟨w, rfl⟩ (NeZero.ne _))

/-- **A semisimple twisted norm gives a semisimple element.** Let `(g, w)` be an element of the
L-group and `n` a natural number, nonzero in `K`, such that `w ^ n` acts trivially on `G`. If the
point `g * w(g) * ⋯ * w ^ (n - 1)(g)` of `G` is semisimple, then `(g, w)` is semisimple. The field
`K` need not be perfect. If it is, then `isSemisimple_iff_twistedNorm` gives the converse. -/
theorem isSemisimple_of_twistedNorm {n : ℕ} (hn : (n : K) ≠ 0) {x : LGroup σ K}
    (hx : σ x.right ^ n = 1)
    (h : IsSemisimplePoint ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left)) :
    IsSemisimple x := by
  -- In the finite form, `x ^ n` goes to the image of the twisted norm.
  rw [← isSemisimple_pow_iff hn, isSemisimple_def, toFiniteForm_of_map_right_eq_one _ (by
    rw [pow_right, map_pow]
    exact Subtype.ext hx), pow_left]
  exact h.mapDomain _

/-- If every point of `G` is semisimple, for example if `G` is a torus, then an element `(g, w)` of
the L-group is semisimple as soon as the order of the automorphism by which `w` acts on `G` is
nonzero in `K`. This holds for all elements if the order of `σ(W)` is nonzero in `K`. If moreover
`K` is perfect, then `forall_isSemisimple_iff` gives the converse. -/
theorem isSemisimple_of_forall_isSemisimplePoint
    (h : ∀ g : WithConv (H →ₐ[k] K), IsSemisimplePoint g) {x : LGroup σ K}
    (hn : (orderOf (σ x.right) : K) ≠ 0) : IsSemisimple x :=
  isSemisimple_of_twistedNorm hn (pow_orderOf_eq_one _) (h _)

/-- If `w` acts trivially on `G` and `g` is a unipotent point, then `(g, w)` is semisimple only if
`g = 1`. Unlike in `isSemisimple_iff_of_map_right_eq_one`, the field `K` need not be perfect. -/
theorem IsSemisimple.left_eq_one_of_isUnipotentPoint {x : LGroup σ K} (hx : IsSemisimple x)
    (hσ : σ x.right = 1) (hu : IsUnipotentPoint x.left) : x.left = 1 := by
  have h := toFiniteForm_of_map_right_eq_one (K := K) σ.subtype_comp_rangeRestrict (x := x)
    (Subtype.ext <| by rwa [MonoidHom.coe_rangeRestrict, Subgroup.coe_one])
  rw [isSemisimple_def, h] at hx
  refine toFiniteForm_inl_injective σ.subtype_comp_rangeRestrict ?_
  simp only [toFiniteForm_inl]
  rw [hx.eq_one_of_isUnipotent (hu.mapDomain _), map_one]

/-- In characteristic zero, the elements of a subgroup of the L-group with finitely many
`G(K)`-coordinates are semisimple, because their images in the finite form have finite order. -/
theorem isSemisimple_of_finite_image_left [CharZero K] {S : Subgroup (LGroup σ K)}
    (hS : (SemidirectProduct.left '' (S : Set (LGroup σ K))).Finite) {x : LGroup σ K} (hx : x ∈ S) :
    IsSemisimple x := by
  rw [← finite_image_toFiniteForm_iff σ.subtype_comp_rangeRestrict, ← Subgroup.coe_map] at hS
  exact (isSemisimple_def x).mpr <| isSemisimplePoint_of_isOfFinOrder <| finite_zpowers.mp <|
    hS.subset <| Subgroup.zpowers_le.mpr <| Subgroup.mem_map_of_mem _ hx

/-- **Frobenius semisimplicity can be tested on one element.** Let `f` be a homomorphism from a
group `Γ` to the L-group and `d` a degree on `Γ`, such that `f` takes finitely many
`G(K)`-coordinates on the elements of degree zero. In characteristic zero, all values of `f` are
semisimple as soon as its value at one element of nonzero degree is. For the Weil group of a
nonarchimedean local field and its degree, the element can be any lift of Frobenius. The proof
follows that of `TauCeti.WeilDeligneParameter.isFrobeniusSemisimple_iff_isSemisimple_r`, the
analogous criterion for Weil–Deligne parameters. -/
theorem _root_.MonoidHom.forall_isSemisimple_lGroup_iff_of_finite_image_ker [CharZero K]
    {Γ : Type*} [Group Γ] (f : Γ →* LGroup σ K) (d : Γ →* Multiplicative ℤ)
    (hd : ((fun γ ↦ (f γ).left) '' (d.ker : Set Γ)).Finite) {γ₀ : Γ} (hγ₀ : d γ₀ ≠ 1) :
    (∀ γ, IsSemisimple (f γ)) ↔ IsSemisimple (f γ₀) := by
  refine ⟨fun h ↦ h γ₀, fun h γ ↦ ?_⟩
  set F := toFiniteForm (K := K) σ.subtype_comp_rangeRestrict
  have hF : ((F.comp f) '' (d.ker : Set Γ)).Finite := by
    rw [MonoidHom.coe_comp, Set.image_comp, finite_image_toFiniteForm_iff, Set.image_image]
    exact hd
  -- `γ ^ d γ₀` and `γ₀ ^ d γ` have the same degree, so their images have a common nonzero power.
  obtain ⟨n, hn, hpow⟩ := (F.comp f).exists_pow_eq_pow_of_finite_image_ker d hF
    (x := γ ^ (d γ₀).toAdd) (y := γ₀ ^ (d γ).toAdd)
    (Multiplicative.toAdd.injective (by simp [mul_comm]))
  rw [← isSemisimple_zpow_iff (Int.cast_ne_zero.mpr (toAdd_eq_zero.not.mpr hγ₀)),
    ← isSemisimple_pow_iff (Nat.cast_ne_zero.mpr hn), isSemisimple_def, map_pow, ← map_zpow]
  have hs := ((isSemisimple_def _).mp (h.zpow (d γ).toAdd)).pow n
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at hpow
  rwa [hpow, map_zpow]

end Definition

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} {σ : W →* Aut H}
  [PerfectField K]

/-- **Semisimplicity in a finite form is detected by a twisted norm.** Let `(g, w)` be an element of
the L-group and `n` a natural number, nonzero in `K`, such that `w ^ n` is trivial in `Q`. The image
of `(g, w)` in the finite form `G ⋊ Q` is semisimple exactly when the point
`g * w(g) * ⋯ * w ^ (n - 1)(g)` of `G` is semisimple. -/
theorem isSemisimplePoint_toFiniteForm_iff_twistedNorm (h : ρ.comp η = σ) {n : ℕ}
    (hn : (n : K) ≠ 0) {x : LGroup σ K} (hx : η x.right ^ n = 1) :
    IsSemisimplePoint (toFiniteForm h x) ↔
      IsSemisimplePoint ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left) := by
  rw [← isSemisimplePoint_pow_iff hn, ← map_pow,
    toFiniteForm_of_map_right_eq_one h (by rw [pow_right, map_pow, hx]), pow_left,
    BialgHom.mapDomain_apply, isSemisimplePoint_mapDomain_iff_of_surjective _
      (ConstantGroup.action ρ).coordinateInl_surjective]

omit [PerfectField K] in
/-- **Unipotence of points of `G` can be tested in any finite form.** A point of `G` is unipotent
exactly when its image in the finite form `G ⋊ Q` is. The field `K` need not be perfect. -/
theorem isUnipotentPoint_toFiniteForm_inl_iff (h : ρ.comp η = σ) {u : WithConv (H →ₐ[k] K)} :
    IsUnipotentPoint (toFiniteForm h (inl u : LGroup σ K)) ↔ IsUnipotentPoint u := by
  -- Unipotence can be tested over the algebraic closure of `K`, which is perfect.
  let f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  rw [toFiniteForm_inl, ← isUnipotentPoint_mapValue_iff_of_injective _ f f.injective,
    ← BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_apply,
    isUnipotentPoint_mapDomain_iff_of_surjective _
      (ConstantGroup.action ρ).coordinateInl_surjective,
    isUnipotentPoint_mapValue_iff_of_injective _ f f.injective]

end FiniteForm

variable {σ : W →* Aut H} [Finite σ.range]

section Congr

/-- The isomorphism `LGroup.congr` of L-groups preserves semisimple elements. By
`isSemisimple_congr_iff` it detects them too. -/
private theorem IsSemisimple.congr {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ' : W' →* Aut H'} [Finite σ'.range] (e : H ≅ H') (f : W ≃* W')
    (h : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' (f w)).asIso.hom) {x : LGroup σ K}
    (hx : IsSemisimple x) : IsSemisimple (LGroup.congr e f h K x) := by
  have hσ (w : W) : e.conjAut (σ w) = σ' (f w) :=
    Aut.ext (Iso.ext (by simp [Iso.conjAut_apply, h]))
  -- Conjugation by `e` takes `σ(W)` to `σ'(W')`, so `e` gives a homomorphism of the finite forms.
  let θ : σ.range →* σ'.range := (e.conjAut.toMonoidHom.comp σ.range.subtype).codRestrict σ'.range
    (by rintro ⟨_, w, rfl⟩; exact ⟨f w, (hσ w).symm⟩)
  have hθ (w : W) : θ (σ.rangeRestrict w) = σ'.rangeRestrict (f w) :=
    Subtype.ext (by simp [θ, hσ])
  have hφ (q : σ.range) : (σ'.range.subtype (θ q)).asIso.hom ≫ e.inv =
      e.inv ≫ (σ.range.subtype q).asIso.hom := by
    obtain ⟨w, rfl⟩ := σ.rangeRestrict_surjective q
    rw [hθ, Subgroup.subtype_apply, Subgroup.subtype_apply, MonoidHom.coe_rangeRestrict,
      MonoidHom.coe_rangeRestrict]
    exact (CommSq.mk (h w).symm).horiz_inv.w.symm
  have hs := ((isSemisimple_def x).mp hx).mapDomain
    (ConstantGroup.restrictActing σ'.range.subtype θ ≫ ConstantGroup.mapNormal e.inv hφ).hom
  rw [toFiniteForm_apply, mapDomain_restrictActing_comp_mapNormal_semidirectPoint_eq_map] at hs
  rw [isSemisimple_def, toFiniteForm_apply]
  convert hs using 2
  exact SemidirectProduct.ext (by simp) (by simp [hθ])

/-- **Equivariant isomorphisms of affine groups preserve and detect semisimple elements of the
L-groups**, over every field: this holds for the isomorphism `LGroup.congr` of L-groups induced by
`G ≅ G'` and `f : W ≃* W'`. -/
@[simp]
theorem isSemisimple_congr_iff {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ' : W' →* Aut H'} [Finite σ'.range] (e : H ≅ H') (f : W ≃* W')
    (h : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' (f w)).asIso.hom) {x : LGroup σ K} :
    IsSemisimple (congr e f h K x) ↔ IsSemisimple x := by
  refine ⟨fun hx ↦ ?_, .congr e f h⟩
  rw [← (congr e f h K).symm_apply_apply x, congr_symm]
  exact hx.congr e.symm f.symm _

end Congr

section Perfect

variable [PerfectField K]

/-- **The criterion for semisimplicity by twisted norms.** Let `(g, w)` be an element of the L-group
and `n` a natural number, nonzero in `K`, such that `w ^ n` acts trivially on `G`. Then `(g, w)` is
semisimple exactly when the point `g * w(g) * ⋯ * w ^ (n - 1)(g)` of `G` is semisimple. -/
theorem isSemisimple_iff_twistedNorm {n : ℕ} (hn : (n : K) ≠ 0) {x : LGroup σ K}
    (hx : σ x.right ^ n = 1) :
    IsSemisimple x ↔
      IsSemisimplePoint ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left) :=
  (isSemisimple_def x).trans <| isSemisimplePoint_toFiniteForm_iff_twistedNorm _ hn <|
    Subtype.ext <| by rwa [Subgroup.coe_pow, MonoidHom.coe_rangeRestrict, Subgroup.coe_one]

/-- **Semisimplicity does not depend on the finite form.** If the action of `W` factors through a
finite group `Q` and the order of the image of `w` in `Q` is nonzero in `K`, then `(g, w)` is
semisimple exactly when its image in the finite form `G ⋊ Q` is. -/
theorem isSemisimplePoint_toFiniteForm_iff {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H}
    {η : W →* Q} (h : ρ.comp η = σ) {x : LGroup σ K} (hn : (orderOf (η x.right) : K) ≠ 0) :
    IsSemisimplePoint (toFiniteForm h x) ↔ IsSemisimple x := by
  have hσ : σ x.right ^ orderOf (η x.right) = 1 := by
    simp [← h, ← map_pow, pow_orderOf_eq_one]
  rw [isSemisimplePoint_toFiniteForm_iff_twistedNorm h hn (pow_orderOf_eq_one _),
    isSemisimple_iff_twistedNorm hn hσ]

/-- If `w` fixes the point `g`, then `(g, w)` is semisimple exactly when `g` is, provided that the
order of the automorphism by which `w` acts on `G` is nonzero in `K`. -/
theorem isSemisimple_iff_of_pointsAction_eq_self {x : LGroup σ K}
    (hn : (orderOf (σ x.right) : K) ≠ 0) (hx : pointsAction σ K x.right x.left = x.left) :
    IsSemisimple x ↔ IsSemisimplePoint x.left := by
  have hpow := (pointsAction σ K x.right).toMonoidHom.twistedNorm_mul_eq_pow (m := 1)
    (δ := x.left) (by rwa [Function.iterate_one, MulEquiv.coe_toMonoidHom]) (orderOf (σ x.right))
  rw [one_mul, MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero, map_one, mul_one] at hpow
  rw [isSemisimple_iff_twistedNorm hn (pow_orderOf_eq_one _), hpow, isSemisimplePoint_pow_iff hn]

/-- If `w` acts trivially on `G`, then `(g, w)` is semisimple exactly when `g` is. This covers every
element of the L-group if the whole action is trivial. -/
theorem isSemisimple_iff_of_map_right_eq_one {x : LGroup σ K} (hx : σ x.right = 1) :
    IsSemisimple x ↔ IsSemisimplePoint x.left :=
  isSemisimple_iff_of_pointsAction_eq_self (by simp [hx]) (by simp [pointsAction_apply, hx])

/-- A point of `G` is semisimple in the L-group exactly when it is semisimple in `G`. -/
@[simp]
theorem isSemisimple_inl_iff (g : WithConv (H →ₐ[k] K)) :
    IsSemisimple (inl g : LGroup σ K) ↔ IsSemisimplePoint g :=
  isSemisimple_iff_of_map_right_eq_one (by simp)

/-- If `K` is perfect and the order of `σ(W)` is nonzero in `K`, then every element of the L-group
is semisimple exactly when every point of `G` is semisimple. -/
theorem forall_isSemisimple_iff [NeZero (Nat.card σ.range : K)] :
    (∀ x : LGroup σ K, IsSemisimple x) ↔ ∀ g : WithConv (H →ₐ[k] K), IsSemisimplePoint g :=
  ⟨fun h g ↦ (isSemisimple_inl_iff g).mp (h _), fun h x ↦
    isSemisimple_of_forall_isSemisimplePoint h <|
      σ.range.natCast_orderOf_ne_zero ⟨x.right, rfl⟩ (NeZero.ne _)⟩

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  [Finite σ'.range] {φ : H' ⟶ H} {f : W →* W'}
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

omit [Finite σ.range] in
/-- **The criterion by twisted norms for the image of `x` under a homomorphism of L-groups.** If
`n ≠ 0` in `K` and `f w ^ n` acts trivially on `G'`, where `w` is the component of `x` in `W`, then
the image of `x` is semisimple exactly when the image in `G'` of the twisted norm of length `n` of
`x.left` is. -/
theorem isSemisimple_map_iff_twistedNorm {n : ℕ} (hn : (n : K) ≠ 0) {x : LGroup σ K}
    (hx : σ' (f x.right) ^ n = 1) :
    IsSemisimple (map φ f h K x) ↔ IsSemisimplePoint (BialgHom.mapDomain φ.hom
      ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left)) := by
  rw [isSemisimple_iff_twistedNorm hn (by rwa [map_right]), map_left, map_right,
    MonoidHom.map_twistedNorm _ fun g ↦ ?_]
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, mapDomain_pointsAction φ (h x.right)]

/-- **Homomorphisms of L-groups preserve semisimple elements**, if `K` is perfect. This applies to
the homomorphism induced by an equivariant homomorphism of affine groups and to restriction along a
homomorphism `f : W →* W'`. The order of the automorphism by which `f w` acts on `G'` is assumed to
be nonzero in `K`, which is automatic in characteristic zero. -/
theorem IsSemisimple.map {x : LGroup σ K} (hx : IsSemisimple x)
    (hσ' : (orderOf (σ' (f x.right)) : K) ≠ 0) : IsSemisimple (map φ f h K x) := by
  -- For the product `n` of the two orders, `w ^ n` acts trivially on both groups.
  have hn : ((orderOf (σ x.right) * orderOf (σ' (f x.right)) : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hx.natCast_orderOf_apply_right_ne_zero hσ'
  rw [isSemisimple_map_iff_twistedNorm h hn (by
    rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])]
  exact ((isSemisimple_iff_twistedNorm hn (by
    rw [pow_mul, pow_orderOf_eq_one, one_pow])).mp hx).mapDomain _

/-- **Closed immersions detect semisimple elements.** Let `G` be a closed subgroup of `G'`, stable
under `W`. If the order of the automorphism by which `f w` acts on `G'` is nonzero in `K`, then an
element `(g, w)` of the L-group of `G` is semisimple exactly when its image in the L-group of `G'`
is. -/
theorem isSemisimple_map_iff_of_surjective (hφ : Function.Surjective φ.hom) {x : LGroup σ K}
    (hσ' : (orderOf (σ' (f x.right)) : K) ≠ 0) :
    IsSemisimple (LGroup.map φ f h K x) ↔ IsSemisimple x := by
  have hw := pow_orderOf_eq_one (σ' (f x.right))
  -- A power of `w` that acts trivially on `G'` acts trivially on its closed subgroup `G`.
  have hσ := pow_apply_eq_one_of_surjective φ f h hφ hw
  rw [isSemisimple_map_iff_twistedNorm h hσ' hw, BialgHom.mapDomain_apply,
    isSemisimplePoint_mapDomain_iff_of_surjective _ hφ, isSemisimple_iff_twistedNorm hσ' hσ]

end Map

/-- **Semisimplicity is insensitive to the group that acts.** Let `W` act on `G` through a
homomorphism `f : W →* W'`, let the action of `W'` have finite image, and let `K` be a perfect field
of any characteristic. Then an element `(g, w)` of the L-group for `W` is semisimple exactly when
`(g, f w)` is semisimple in the L-group for `W'`. -/
@[simp]
theorem isSemisimple_map_id_left_iff {W' : Type*} [Group W'] {f : W →* W'} {σ' : W' →* Aut H}
    [Finite σ'.range] (x : LGroup (σ'.comp f) K) :
    IsSemisimple (map (𝟙 H) f (σ' := σ') (fun _ ↦ by simp) K x) ↔ IsSemisimple x := by
  have h (hn : (orderOf (σ' (f x.right)) : K) ≠ 0) :=
    isSemisimple_map_iff_of_surjective (σ' := σ') (φ := 𝟙 H) (fun _ ↦ by simp)
      Function.surjective_id hn
  -- Each side implies that the order of the automorphism by which `w` acts is nonzero in `K`.
  exact ⟨fun hx ↦ (h (by simpa using hx.natCast_orderOf_apply_right_ne_zero)).mp hx,
    fun hx ↦ (h hx.natCast_orderOf_apply_right_ne_zero).mpr hx⟩

end Perfect

section Diagonalizable

open BialgHom TauCeti.DiagonalizableGroup

/-- **Semisimple elements from points of a stable diagonalizable group.** Let `w` act on `D(X)`
through the endomorphism `f` of `X`. If `t` is a point of `D(X)`, then the element `(t, w)` of the
L-group is semisimple exactly when the order of the automorphism by which `w` acts on `G` is nonzero
in `K`. -/
theorem isSemisimple_mk_mapDomain_iff {X : Type*} [CommGroup X] {f : X →* X}
    {π : H →ₐc[k] MonoidAlgebra k X} {w : W}
    (hσ : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
    {t : WithConv (MonoidAlgebra k X →ₐ[k] K)} :
    IsSemisimple (⟨π.mapDomain t, w⟩ : LGroup σ K) ↔ (orderOf (σ w) : K) ≠ 0 := by
  refine ⟨fun h ↦ h.natCast_orderOf_apply_right_ne_zero, fun hw ↦ ?_⟩
  -- The criterion by twisted norms needs a perfect field, so pass to an algebraic closure.
  let L := AlgebraicClosure K
  let φ : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  have h (s : WithConv (MonoidAlgebra k X →ₐ[k] L)) :
      π.mapDomain (pointsMap f s) = pointsAction σ L w (π.mapDomain s) := by
    rw [pointsAction_apply, pointsMap, ← MonoidHom.comp_apply, ← mapDomain_comp, ← hσ,
      mapDomain_comp, MonoidHom.comp_apply]
  have hx : LGroup.mapValue σ φ ⟨π.mapDomain t, w⟩ = ⟨π.mapDomain (AlgHom.mapValue φ t), w⟩ :=
    SemidirectProduct.ext (by rw [mapValue_left, mapDomain_mapValue_apply]) (by simp)
  have hL : (orderOf (σ w) : L) ≠ 0 := by simpa using (algebraMap K L).injective.ne hw
  refine .of_mapValue φ (hx ▸ ?_)
  refine (isSemisimple_iff_twistedNorm (x := ⟨_, w⟩) hL (pow_orderOf_eq_one _)).mpr ?_
  -- The twisted norm of a point of `D(X)` is again a point of `D(X)`.
  exact MonoidHom.map_twistedNorm (τ' := (pointsAction σ L w).toMonoidHom) π.mapDomain h _ _ ▸
    (isSemisimplePoint _).mapDomain π

end Diagonalizable

end TauCeti.Langlands.LGroup
