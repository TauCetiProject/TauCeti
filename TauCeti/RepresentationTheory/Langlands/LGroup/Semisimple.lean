/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Algebra.Group.Subgroup.Finite
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.RestrictActing
import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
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
`p` if `w` is not trivial in `Q`, and is not semisimple. So the results on an element `(g, w)`
assume that the order of the image of `w` in the finite group is nonzero in `K`, which holds
automatically in characteristic zero. If the order of `σ(W)` is nonzero in `K`, then this holds for
the image of every `w` in `σ(W)`, by `isSemisimple_inr` and `isSemisimple_inr_iff`.

## Main definitions

* `TauCeti.Langlands.LGroup.IsSemisimple`: semisimple elements of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.isSemisimple_iff_twistedNorm`: the criterion by twisted norms.
* `TauCeti.Langlands.LGroup.isSemisimplePoint_toFiniteForm_iff`: semisimplicity can be tested in any
  finite form in which the image of `w` has order nonzero in `K`.
* `TauCeti.Langlands.LGroup.isSemisimple_conj_iff`: invariance under conjugation.
* `TauCeti.Langlands.LGroup.isSemisimple_iff_of_pointsAction_eq_self`: if `w` fixes `g` and acts on
  `G` with order nonzero in `K`, then `(g, w)` is semisimple exactly when `g` is.
* `TauCeti.Langlands.LGroup.isSemisimple_inr_iff`: the element `(1, w)` is semisimple exactly when
  the order of the automorphism by which `w` acts is nonzero in `K`.
* `MonoidHom.forall_isSemisimple_lGroup_iff_of_finite_image_ker`: in characteristic zero, for a
  homomorphism to the L-group that takes finitely many `G(K)`-coordinates on the elements of degree
  zero, semisimplicity of all values can be tested at one element of nonzero degree.
* `TauCeti.Langlands.LGroup.forall_isSemisimple_iff`: if the order of `σ(W)` is nonzero in `K`, then
  every element of the L-group is semisimple exactly when every point of `G` is, for example if `G`
  is a torus.
* `TauCeti.Langlands.LGroup.IsSemisimple.map` and
  `TauCeti.Langlands.LGroup.isSemisimple_map_iff_of_surjective`: homomorphisms of L-groups preserve
  semisimple elements, and closed immersions detect them.
* `TauCeti.Langlands.LGroup.isSemisimple_map_id_left_iff`: over a perfect field of any
  characteristic, restriction along a homomorphism `W → W'` preserves and detects semisimple
  elements.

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
theorem isSemisimple_iff_semisimplePart_eq_self [PerfectField K] (x : LGroup σ K) :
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

/-- The element `(1, w)` of the L-group is semisimple exactly when the order of the automorphism by
which `w` acts on `G` is nonzero in `K`. -/
theorem isSemisimple_inr_iff (w : W) :
    IsSemisimple (inr w : LGroup σ K) ↔ (orderOf (σ w) : K) ≠ 0 := by
  have ho : orderOf (toFiniteForm σ.subtype_comp_rangeRestrict (inr w : LGroup σ K)) =
      orderOf (σ w) := by
    rw [toFiniteForm_inr, orderOf_injective _ (ConstantGroup.semidirectPoint_injective _),
      orderOf_injective _ inr_injective, ← Subgroup.orderOf_coe, MonoidHom.coe_rangeRestrict]
  rw [isSemisimple_def, ← ho]
  refine ⟨fun hs ↦ hs.natCast_orderOf_ne_zero ?_, fun hn ↦
    isSemisimplePoint_of_pow_eq_one hn (pow_orderOf_eq_one _)⟩
  rw [← orderOf_pos_iff, ho, ← MonoidHom.coe_rangeRestrict, Subgroup.orderOf_coe]
  exact orderOf_pos _

/-- If the order of `σ(W)` is nonzero in `K`, then the elements `(1, w)` of the L-group are
semisimple. -/
@[simp]
theorem isSemisimple_inr [NeZero (Nat.card σ.range : K)] (w : W) :
    IsSemisimple (inr w : LGroup σ K) :=
  (isSemisimple_inr_iff w).mpr (σ.range.natCast_orderOf_ne_zero ⟨w, rfl⟩ (NeZero.ne _))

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

/-- If `W'` acts on an affine group with finite image, then so does `W` through a homomorphism
`W → W'`. So semisimple elements are defined in the L-group for `W` whenever they are defined in the
L-group for `W'`. -/
instance finite_range_comp {W' : Type*} [Group W'] (σ' : W' →* Aut H) [Finite σ'.range]
    (f : W →* W') : Finite (σ'.comp f).range :=
  -- `σ'.comp f` is by definition the composite through `σ'.range`.
  MonoidHom.finite_range_comp (σ'.rangeRestrict.comp f) σ'.range.subtype

/-- **Semisimplicity is insensitive to the group that acts.** Let `W` act on `G` through a
homomorphism `f : W →* W'`, let the action of `W'` have finite image, and let `K` be a perfect field
of any characteristic. Then an element `(g, w)` of the L-group for `W` is semisimple exactly when
`(g, f w)` is semisimple in the L-group for `W'`. -/
@[simp]
theorem isSemisimple_map_id_left_iff [PerfectField K] {W' : Type*} [Group W'] {f : W →* W'}
    {σ' : W' →* Aut H} [Finite σ'.range] (x : LGroup (σ'.comp f) K) :
    IsSemisimple (map (𝟙 H) f (σ' := σ') (fun _ ↦ by simp) K x) ↔ IsSemisimple x := by
  have hle : (σ'.comp f).range ≤ σ'.range :=
    (MonoidHom.range_comp σ' f).trans_le (Subgroup.map_le_range _ _)
  let j : (σ'.comp f).range →* σ'.range := Subgroup.inclusion hle
  -- `σ'.range.subtype.comp j` is by definition the inclusion of the range of `σ'.comp f`.
  have h : toFiniteForm σ'.subtype_comp_rangeRestrict (map (𝟙 H) f (fun _ ↦ by simp) K x) =
      BialgHom.mapDomain (ConstantGroup.restrictActing σ'.range.subtype j).hom
        (toFiniteForm (σ'.comp f).subtype_comp_rangeRestrict x) := by
    rw [toFiniteForm_apply, toFiniteForm_apply]
    refine Eq.trans (congrArg _ (SemidirectProduct.ext ?_ ?_))
      (ConstantGroup.mapDomain_restrictActing_semidirectPoint σ'.range.subtype j _ _).symm
    · simp
    · exact Subtype.ext (by simp [j])
  have hj := ConstantGroup.restrictActing_surjective σ'.range.subtype (j := j)
    (Subgroup.inclusion_injective hle)
  rw [isSemisimple_def, h, BialgHom.mapDomain_apply]
  exact (isSemisimplePoint_mapDomain_iff_of_surjective (K := K) _ hj _).trans
    (isSemisimple_def x).symm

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

end FiniteForm

variable {σ : W →* Aut H} [Finite σ.range]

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

/-- If the order of `σ(W)` is nonzero in `K`, then every element of the L-group is semisimple
exactly when every point of `G` is semisimple. -/
theorem forall_isSemisimple_iff [NeZero (Nat.card σ.range : K)] :
    (∀ x : LGroup σ K, IsSemisimple x) ↔ ∀ g : WithConv (H →ₐ[k] K), IsSemisimplePoint g :=
  ⟨fun h g ↦ (isSemisimple_inl_iff g).mp (h _), fun h x ↦
    (isSemisimple_iff_twistedNorm (σ.range.natCast_orderOf_ne_zero ⟨x.right, rfl⟩ (NeZero.ne _))
      (pow_orderOf_eq_one _)).mpr (h _)⟩

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  [Finite σ'.range] {φ : H' ⟶ H} {f : W →* W'}
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

/- The criterion for the image of `x` under a homomorphism of L-groups: the homomorphism takes the
twisted norm of `x.left` to that of its image. -/
omit [Finite σ.range] in
private theorem isSemisimple_map_iff_twistedNorm {n : ℕ} (hn : (n : K) ≠ 0) {x : LGroup σ K}
    (hx : σ' (f x.right) ^ n = 1) :
    IsSemisimple (map φ f h K x) ↔ IsSemisimplePoint (BialgHom.mapDomain φ.hom
      ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left)) := by
  rw [isSemisimple_iff_twistedNorm hn (by rwa [map_right]), map_left, map_right,
    MonoidHom.map_twistedNorm _ fun g ↦ ?_]
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, mapDomain_pointsAction φ (h x.right)]

/-- **Homomorphisms of L-groups preserve semisimple elements.** This applies to the homomorphism
induced by an equivariant homomorphism of affine groups and to restriction along a homomorphism
`f : W →* W'`. The orders of the automorphisms by which `w` acts on `G` and `f w` acts on `G'` are
assumed to be nonzero in `K`, which is automatic in characteristic zero. -/
theorem IsSemisimple.map {x : LGroup σ K} (hx : IsSemisimple x)
    (hσ : (orderOf (σ x.right) : K) ≠ 0) (hσ' : (orderOf (σ' (f x.right)) : K) ≠ 0) :
    IsSemisimple (map φ f h K x) := by
  -- For the product `n` of the two orders, `w ^ n` acts trivially on both groups.
  have hn : ((orderOf (σ x.right) * orderOf (σ' (f x.right)) : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hσ hσ'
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
  have hσ : σ x.right ^ orderOf (σ' (f x.right)) = 1 := by
    have : Epi φ := ConcreteCategory.epi_of_surjective φ hφ
    rw [← map_pow]
    exact map_eq_one_of_epi φ (h _) (by rw [map_pow, map_pow, hw])
  rw [isSemisimple_map_iff_twistedNorm h hσ' hw, BialgHom.mapDomain_apply,
    isSemisimplePoint_mapDomain_iff_of_surjective _ hφ, isSemisimple_iff_twistedNorm hσ' hσ]

end Map

end TauCeti.Langlands.LGroup
