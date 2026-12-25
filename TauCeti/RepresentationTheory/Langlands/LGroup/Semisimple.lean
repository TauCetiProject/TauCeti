/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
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
`p` if `w` is not trivial in `Q`, and is not semisimple. So the results assume that the order of the
finite group is nonzero in `K`, which holds automatically in characteristic zero.

## Main definitions

* `TauCeti.Langlands.LGroup.IsSemisimple`: semisimple elements of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.isSemisimple_iff_twistedNorm`: the criterion by twisted norms.
* `TauCeti.Langlands.LGroup.isSemisimplePoint_toFiniteForm_iff`: semisimplicity can be tested in any
  finite form.
* `TauCeti.Langlands.LGroup.isSemisimple_conj_iff`: invariance under conjugation.
* `TauCeti.Langlands.LGroup.isSemisimple_iff_of_pointsAction_eq_self`: if `w` fixes `g`, then
  `(g, w)` is semisimple exactly when `g` is.
* `TauCeti.Langlands.LGroup.isSemisimple_inr_iff`: the element `(1, w)` is semisimple exactly when
  the order of the automorphism by which `w` acts is nonzero in `K`.
* `TauCeti.Langlands.LGroup.forall_isSemisimple_iff`: if the order of `σ(W)` is nonzero in `K`, then
  every element of the L-group is semisimple exactly when every point of `G` is, for example if `G`
  is a torus.
* `TauCeti.Langlands.LGroup.IsSemisimple.map` and
  `TauCeti.Langlands.LGroup.isSemisimple_map_iff_of_surjective`: homomorphisms of L-groups preserve
  semisimple elements, and closed immersions detect them.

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
  isSemisimplePoint_iff_semisimplePart_eq_self _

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
  exact IsSemisimplePoint.pow hx n

/-- Integer powers of a semisimple element are semisimple. -/
theorem IsSemisimple.zpow {x : LGroup σ K} (hx : IsSemisimple x) (n : ℤ) :
    IsSemisimple (x ^ n) := by
  rw [isSemisimple_def, map_zpow]
  exact IsSemisimplePoint.zpow hx n

/-- The product of two commuting semisimple elements is semisimple. -/
theorem IsSemisimple.mul_of_commute [PerfectField K] {x y : LGroup σ K} (hx : IsSemisimple x)
    (hy : IsSemisimple y) (hxy : Commute x y) : IsSemisimple (x * y) := by
  rw [isSemisimple_def, map_mul]
  exact IsSemisimplePoint.mul_of_commute hx hy (hxy.map _)

/-- A power `x ^ n` with `n` nonzero in `K` is semisimple exactly when `x` is. -/
theorem isSemisimple_pow_iff {n : ℕ} (hn : (n : K) ≠ 0) (x : LGroup σ K) :
    IsSemisimple (x ^ n) ↔ IsSemisimple x := by
  simp only [isSemisimple_def, map_pow, isSemisimplePoint_pow_iff hn]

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
  (isSemisimple_inr_iff w).mpr <| ne_zero_of_dvd_ne_zero (NeZero.ne _) <|
    Nat.cast_dvd_cast (σ.range.orderOf_dvd_natCard ⟨w, rfl⟩)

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
      (ConstantGroup.coordinateInl_surjective ρ)]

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
  isSemisimplePoint_toFiniteForm_iff_twistedNorm _ hn (Subtype.ext hx)

/-- **Semisimplicity does not depend on the finite form.** If the action of `W` factors through a
finite group `Q` whose order is nonzero in `K`, then an element of the L-group is semisimple exactly
when its image in the finite form `G ⋊ Q` is. -/
theorem isSemisimplePoint_toFiniteForm_iff {Q : Type u} [Group Q] [Finite Q]
    [NeZero (Nat.card Q : K)] {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ)
    (x : LGroup σ K) : IsSemisimplePoint (toFiniteForm h x) ↔ IsSemisimple x := by
  have hx : η x.right ^ Nat.card Q = 1 := pow_card_eq_one'
  have hσ : σ x.right ^ Nat.card Q = 1 := by
    rw [← map_pow, ← DFunLike.congr_fun h, MonoidHom.comp_apply, map_pow, hx, map_one]
  rw [isSemisimplePoint_toFiniteForm_iff_twistedNorm h (NeZero.ne _) hx,
    isSemisimple_iff_twistedNorm (NeZero.ne _) hσ]

/-- If `w` acts trivially on `G`, then `(g, w)` is semisimple exactly when `g` is. This covers every
element of the L-group if the whole action is trivial. -/
theorem isSemisimple_iff_of_map_right_eq_one {x : LGroup σ K} (hx : σ x.right = 1) :
    IsSemisimple x ↔ IsSemisimplePoint x.left := by
  rw [isSemisimple_iff_twistedNorm (n := 1) (by simp) (by rw [hx, pow_one])]
  simp

/-- A point of `G` is semisimple in the L-group exactly when it is semisimple in `G`. -/
@[simp]
theorem isSemisimple_inl_iff (g : WithConv (H →ₐ[k] K)) :
    IsSemisimple (inl g : LGroup σ K) ↔ IsSemisimplePoint g :=
  isSemisimple_iff_of_map_right_eq_one (by simp)

/-- If `w` fixes the point `g`, then `(g, w)` is semisimple exactly when `g` is, provided that the
order of `σ(W)` is nonzero in `K`. -/
theorem isSemisimple_iff_of_pointsAction_eq_self [NeZero (Nat.card σ.range : K)] {x : LGroup σ K}
    (hx : pointsAction σ K x.right x.left = x.left) :
    IsSemisimple x ↔ IsSemisimplePoint x.left := by
  have hn := NeZero.ne (Nat.card σ.range : K)
  have hpow : (pointsAction σ K x.right).toMonoidHom.twistedNorm (Nat.card σ.range) x.left =
      x.left ^ Nat.card σ.range := by
    simpa using MonoidHom.twistedNorm_mul_eq_pow (pointsAction σ K x.right).toMonoidHom (m := 1)
      hx (Nat.card σ.range)
  rw [isSemisimple_iff_twistedNorm hn (orderOf_dvd_iff_pow_eq_one.mp
    (σ.range.orderOf_dvd_natCard ⟨_, rfl⟩)), hpow, isSemisimplePoint_pow_iff hn]

/-- If the order of `σ(W)` is nonzero in `K`, then every element of the L-group is semisimple
exactly when every point of `G` is semisimple. -/
theorem forall_isSemisimple_iff [NeZero (Nat.card σ.range : K)] :
    (∀ x : LGroup σ K, IsSemisimple x) ↔ ∀ g : WithConv (H →ₐ[k] K), IsSemisimplePoint g :=
  ⟨fun h g ↦ (isSemisimple_inl_iff g).mp (h _), fun h _ ↦ (isSemisimple_iff_twistedNorm
    (NeZero.ne _) (orderOf_dvd_iff_pow_eq_one.mp (σ.range.orderOf_dvd_natCard ⟨_, rfl⟩))).mpr
      (h _)⟩

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  [Finite σ'.range] [NeZero (Nat.card σ'.range : K)] {φ : H' ⟶ H} {f : W →* W'}
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

/- The criterion for the image of `x` under a homomorphism of L-groups: the homomorphism takes the
twisted norm of `x.left` to that of its image. -/
omit [Finite σ.range] [NeZero (Nat.card σ'.range : K)] in
private theorem isSemisimple_map_iff_twistedNorm {n : ℕ} (hn : (n : K) ≠ 0) {x : LGroup σ K}
    (hx : σ' (f x.right) ^ n = 1) :
    IsSemisimple (map φ f h K x) ↔ IsSemisimplePoint (BialgHom.mapDomain φ.hom
      ((pointsAction σ K x.right).toMonoidHom.twistedNorm n x.left)) := by
  rw [isSemisimple_iff_twistedNorm hn (by rwa [map_right]), map_left, map_right,
    MonoidHom.map_twistedNorm _ fun g ↦ ?_]
  exact mapDomain_pointsAction φ (h x.right) g

/-- **Homomorphisms of L-groups preserve semisimple elements.** This applies to the homomorphism
induced by an equivariant homomorphism of affine groups and to restriction along a homomorphism
`W →* W'`. The orders of `σ(W)` and `σ'(W')` are assumed to be nonzero in `K`, which is automatic in
characteristic zero. -/
theorem IsSemisimple.map [NeZero (Nat.card σ.range : K)] {x : LGroup σ K} (hx : IsSemisimple x) :
    IsSemisimple (map φ f h K x) := by
  -- The two orders are nonzero in `K`, and `w ^ n` acts trivially on both groups for their product.
  have hn : ((Nat.card σ.range * Nat.card σ'.range : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  rw [isSemisimple_map_iff_twistedNorm h hn (by
    rw [mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp
      (σ'.range.orderOf_dvd_natCard ⟨_, rfl⟩), one_pow])]
  exact ((isSemisimple_iff_twistedNorm hn (by
    rw [pow_mul, orderOf_dvd_iff_pow_eq_one.mp
      (σ.range.orderOf_dvd_natCard ⟨_, rfl⟩), one_pow])).mp hx).mapDomain _

/-- **Closed immersions detect semisimple elements.** If `G` is a closed subgroup of `G'`, stable
under `W`, and the order of `σ'(W')` is nonzero in `K`, then an element of the L-group of `G` is
semisimple exactly when its image in the L-group of `G'` is. -/
theorem isSemisimple_map_iff_of_surjective (hφ : Function.Surjective φ.hom) (x : LGroup σ K) :
    IsSemisimple (LGroup.map φ f h K x) ↔ IsSemisimple x := by
  have hw : σ' (f x.right) ^ Nat.card σ'.range = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (σ'.range.orderOf_dvd_natCard ⟨_, rfl⟩)
  -- A power of `w` that acts trivially on `G'` acts trivially on its closed subgroup `G`.
  have hσ : σ x.right ^ Nat.card σ'.range = 1 := by
    have h' := h (x.right ^ Nat.card σ'.range)
    rw [map_pow, map_pow, hw, map_pow, Aut.one_asIso, Iso.refl_hom, Category.id_comp] at h'
    have : Epi φ := ConcreteCategory.epi_of_surjective φ hφ
    refine Aut.ext (Iso.ext ((cancel_epi φ).mp ?_))
    rw [← h', Aut.one_asIso, Iso.refl_hom, Category.comp_id]
  rw [isSemisimple_map_iff_twistedNorm h (NeZero.ne _) hw, BialgHom.mapDomain_apply,
    isSemisimplePoint_mapDomain_iff_of_surjective _ hφ,
    isSemisimple_iff_twistedNorm (NeZero.ne _) hσ]

end Map

end TauCeti.Langlands.LGroup
