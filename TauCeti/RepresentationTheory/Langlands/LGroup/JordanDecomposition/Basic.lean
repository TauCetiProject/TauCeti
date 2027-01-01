/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.SemidirectProduct

/-!
# The Jordan decomposition in the L-group

Let a group `W` act on an affine group `G` over a field through a homomorphism `σ : W →* Aut H` with
finite range, and let `K` be a perfect field of coefficients. This file shows that an element
`x = (g, w)` of the L-group `G(K) ⋊ W` has a unique factorization `x = s * u = u * s` in which `s`
is semisimple, in the sense of `TauCeti.Langlands.LGroup.IsSemisimple`, and `u` is a unipotent point
of `G`. So `s` has the same component `w` as `x`. The condition for this is that the order of the
automorphism by which `w` acts on `G` is nonzero in `K`. It always holds in characteristic zero, and
it is necessary, since a semisimple element over `w` exists only under this condition.

The L-group is not an algebraic group, but the image of `x` in a finite form `G ⋊ Q` is a point of
an affine group and has a Jordan decomposition there. The component in the finite group `Q` of its
unipotent part is unipotent and of order nonzero in `K`, so it is trivial. Hence the unipotent part
is a point of `G`. Uniqueness shows that it does not depend on `Q`.

For an `ℓ`-adic parameter that is unramified at a place, `x` can be the image of a Frobenius
element. Then the class of `s` is the semisimple class of the parameter at this place. It is the
class that is compared with the Satake parameter of a spherical representation.

If the order of the automorphism given by `w` is zero in `K`, then there is no such factorization,
and we put `u = 1` and `s = x`. With this convention many of the identities hold for all `x`.

## Main definitions

* `TauCeti.Langlands.LGroup.unipotentPart`: the unipotent part of an element of the L-group, a point
  of `G`.
* `TauCeti.Langlands.LGroup.semisimplePart`: the semisimple part, an element of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.existsUnique_isSemisimple_isUnipotentPoint`: **existence and uniqueness
  of the factorization**.
* `TauCeti.Langlands.LGroup.semisimplePart_mul_inl_unipotentPart`,
  `TauCeti.Langlands.LGroup.commute_semisimplePart_inl_unipotentPart`,
  `TauCeti.Langlands.LGroup.isSemisimple_semisimplePart_iff` and
  `TauCeti.Langlands.LGroup.isUnipotentPoint_unipotentPart`: the characteristic properties.
* `TauCeti.Langlands.LGroup.toFiniteForm_semisimplePart` and
  `TauCeti.Langlands.LGroup.toFiniteForm_inl_unipotentPart`: **independence of the finite form**. In
  every finite form in which the image of `w` has order nonzero in `K`, the factorization goes to
  the Jordan decomposition of the algebraic group `G ⋊ Q`.
* `TauCeti.Langlands.LGroup.semisimplePart_conj`, `TauCeti.Langlands.LGroup.semisimplePart_map`,
  `TauCeti.Langlands.LGroup.semisimplePart_mapValue` and
  `TauCeti.Langlands.LGroup.semisimplePart_baseChange`, with the analogous statements for unipotent
  parts: compatibility with conjugation, with homomorphisms of L-groups, and with a change of the
  coefficient field. For homomorphisms of L-groups the components in both groups are assumed to act
  with orders nonzero in `K`, which is automatic in characteristic zero. The homomorphism of
  coefficient fields need not be continuous for any topologies, so this applies to isomorphisms
  between `ℂ` and an algebraic closure of `ℚ_ℓ`.
* `TauCeti.Langlands.LGroup.semisimplePart_of_pointsAction_eq_self` and
  `TauCeti.Langlands.LGroup.unipotentPart_of_pointsAction_eq_self`: if `w` fixes `g` and acts on `G`
  with order nonzero in `K`, then the decomposition of `(g, w)` is given by the Jordan decomposition
  of the point `g`.

## References

* A. Borel, *Automorphic L-functions*, §8.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u u' v

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H} [Finite σ.range] {K : Type u} [Field K] [Algebra k K]

/-! ### Existence and uniqueness -/

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} {σ : W →* Aut H}

/-- In a finite form `G ⋊ Q`, the unipotent part of the image of `(g, w)` comes from a point of the
normal factor `G`, if the order of the image of `w` in `Q` is nonzero in `K`. -/
private theorem exists_toFiniteForm_inl_eq_unipotentPart [PerfectField K] (h : ρ.comp η = σ)
    {x : LGroup σ K} (hn : (orderOf (η x.right) : K) ≠ 0) :
    ∃ u : WithConv (H →ₐ[k] K),
      toFiniteForm h (inl u : LGroup σ K) = Point.unipotentPart k _ K (toFiniteForm h x) := by
  let A := ConstantGroup.action ρ
  -- The component in `Q` has finite order, nonzero in `K`. So it is semisimple.
  have hs : IsSemisimplePoint (BialgHom.mapDomain A.coordinateRightHom.hom (toFiniteForm h x)) := by
    refine isSemisimplePoint_of_pow_eq_one hn ?_
    rw [← map_pow, ← map_pow, toFiniteForm_of_map_right_eq_one h (by
      rw [pow_right, map_pow, pow_orderOf_eq_one])]
    exact BialgHom.mapDomain_mapDomain_eq_one A.coordinateInl_coordinateRightHom _
  -- Hence the component of the unipotent part in `Q` is trivial.
  rw [isSemisimplePoint_iff_unipotentPart_eq_one, Point.unipotentPart_mapDomain] at hs
  refine ⟨_, (toFiniteForm_inl h _).trans <| (ConstantGroup.semidirectPoint_inl ρ _).symm.trans <|
    ConstantGroup.semidirectPoint_mk_left_of_right_eq_const ρ (γ := 1) ?_⟩
  rw [ConstantGroup.semidirectPointsEquivLocallyConstant_right, hs, map_one]
  exact (map_one LocallyConstant.constMonoidHom).symm

/-- A commuting factorization into a semisimple element and a unipotent point of `G` goes to the
Jordan decomposition in every finite form in which the image of `w` has order nonzero in `K`. -/
private theorem toFiniteForm_eq_of_commute [PerfectField K] [Finite σ.range] (h : ρ.comp η = σ)
    {s : LGroup σ K} {u : WithConv (H →ₐ[k] K)} (hn : (orderOf (η s.right) : K) ≠ 0)
    (hs : IsSemisimple s) (hu : IsUnipotentPoint u) (hsu : Commute s (inl u)) :
    toFiniteForm h s = Point.semisimplePart k _ K (toFiniteForm h (s * inl u)) ∧
      toFiniteForm h (inl u) = Point.unipotentPart k _ K (toFiniteForm h (s * inl u)) :=
  Point.isSemisimple_isUnipotent_unique k _ K _ _ _ (hsu.map _) (map_mul ..).symm
    ((isSemisimplePoint_def _).mp <| (isSemisimplePoint_toFiniteForm_iff h hn).mpr hs)
    ((isUnipotentPoint_toFiniteForm_inl_iff h).mpr hu)

end FiniteForm

/-- The factorization exists if the order of the automorphism by which `w` acts on `G` is nonzero
in `K`. -/
private theorem exists_isUnipotentPoint_commute_isSemisimple [PerfectField K] {x : LGroup σ K}
    (hn : (orderOf (σ x.right) : K) ≠ 0) :
    ∃ u : WithConv (H →ₐ[k] K),
      IsUnipotentPoint u ∧ Commute x (inl u) ∧ IsSemisimple (x * (inl u)⁻¹) := by
  have h := σ.subtype_comp_rangeRestrict
  obtain ⟨u, hu⟩ := exists_toFiniteForm_inl_eq_unipotentPart h (x := x)
    (by rwa [← Subgroup.orderOf_coe, MonoidHom.coe_rangeRestrict])
  have hm := Point.semisimplePart_mul_unipotentPart k _ K (toFiniteForm h x)
  have hc : Commute (toFiniteForm h x) (Point.unipotentPart k _ K (toFiniteForm h x)) := by
    nth_rw 1 [← hm]
    exact (Point.commute_semisimplePart_unipotentPart k _ K _).mul_left (.refl _)
  refine ⟨u, (isUnipotentPoint_toFiniteForm_inl_iff h).mp ?_, ?_, ?_⟩
  · rw [hu]
    exact Point.isUnipotentPoint_unipotentPart k _ K _
  · -- The commutator of `x` and `u` is a point of `G` that is trivial in the finite form.
    have hr : (x * inl u * x⁻¹).right = 1 := by simp
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← inl_left_of_right_eq_one hr]
    refine congrArg _ (toFiniteForm_inl_injective h ?_)
    simp only [inl_left_of_right_eq_one hr]
    rw [map_mul, map_mul, map_inv, hu, hc.eq, mul_inv_cancel_right]
  · rw [isSemisimple_def, map_mul, map_inv, hu, mul_inv_eq_of_eq_mul hm.symm]
    exact isSemisimplePoint_semisimplePart _

open Classical in
/-- **The unipotent part** of an element `x = (g, w)` of the L-group `G(K) ⋊ W`. It is the unique
unipotent point `u` of `G` that commutes with `x` and for which `x * u⁻¹` is semisimple, if `K` is
perfect and such a point exists. If there is no such point, then it is `1` by convention. For
perfect `K` this happens exactly when the order of the automorphism by which `w` acts on `G` is zero
in `K`. -/
def unipotentPart (x : LGroup σ K) : WithConv (H →ₐ[k] K) :=
  if h : ∃ u : WithConv (H →ₐ[k] K),
    IsUnipotentPoint u ∧ Commute x (inl u) ∧ IsSemisimple (x * (inl u)⁻¹) then h.choose else 1

/-- **The semisimple part** of an element `x = (g, w)` of the L-group `G(K) ⋊ W`. It is the unique
semisimple element `s` with `x = s * u = u * s` for a unipotent point `u` of `G`, if `K` is perfect
and such a factorization exists. If there is none, then it is `x` by convention. For perfect `K`
this happens exactly when the order of the automorphism by which `w` acts on `G` is zero in `K`. -/
def semisimplePart (x : LGroup σ K) : LGroup σ K :=
  x * (inl (unipotentPart x))⁻¹

/-- The semisimple part is obtained by dividing by the unipotent part. -/
theorem semisimplePart_def (x : LGroup σ K) :
    semisimplePart x = x * (inl (unipotentPart x))⁻¹ :=
  (rfl)

/-- **The factorization** of an element into its semisimple and its unipotent part. -/
@[simp]
theorem semisimplePart_mul_inl_unipotentPart (x : LGroup σ K) :
    semisimplePart x * inl (unipotentPart x) = x :=
  inv_mul_cancel_right ..

/-- The semisimple part has the same component in `W`. -/
@[simp]
theorem semisimplePart_right (x : LGroup σ K) : (semisimplePart x).right = x.right := by
  simp [semisimplePart_def]

/-- The unipotent part is a unipotent point of `G`. -/
@[simp]
theorem isUnipotentPoint_unipotentPart (x : LGroup σ K) : IsUnipotentPoint (unipotentPart x) := by
  rw [unipotentPart]
  split_ifs with h
  exacts [h.choose_spec.1, isUnipotentPoint_one]

/-- An element commutes with its unipotent part. -/
theorem commute_inl_unipotentPart (x : LGroup σ K) : Commute x (inl (unipotentPart x)) := by
  rw [unipotentPart]
  split_ifs with h
  exacts [h.choose_spec.2.1, by simp]

/-- The semisimple and the unipotent part commute. -/
theorem commute_semisimplePart_inl_unipotentPart (x : LGroup σ K) :
    Commute (semisimplePart x) (inl (unipotentPart x)) :=
  (commute_inl_unipotentPart x).mul_left (Commute.refl _).inv_left

/-- The factorization of an element into its unipotent and its semisimple part. -/
@[simp]
theorem inl_unipotentPart_mul_semisimplePart (x : LGroup σ K) :
    inl (unipotentPart x) * semisimplePart x = x := by
  rw [← (commute_semisimplePart_inl_unipotentPart x).eq, semisimplePart_mul_inl_unipotentPart]

/-- If the order of the automorphism by which `w` acts on `G` is zero in `K`, then the unipotent
part of `(g, w)` is `1` by convention. -/
theorem unipotentPart_eq_one_of_natCast_orderOf_eq_zero {x : LGroup σ K}
    (hx : (orderOf (σ x.right) : K) = 0) : unipotentPart x = 1 :=
  dite_eq_right fun ⟨u, _, _, hu⟩ ↦ hu.natCast_orderOf_apply_right_ne_zero (by simpa using hx)

/-- If the order of the automorphism by which `w` acts on `G` is zero in `K`, then `(g, w)` is its
own semisimple part by convention. -/
theorem semisimplePart_eq_self_of_natCast_orderOf_eq_zero {x : LGroup σ K}
    (hx : (orderOf (σ x.right) : K) = 0) : semisimplePart x = x := by
  rw [semisimplePart_def, unipotentPart_eq_one_of_natCast_orderOf_eq_zero hx, map_one, inv_one,
    mul_one]

section PerfectField

variable [PerfectField K]

/-- **The semisimple part is semisimple** exactly when the order of the automorphism by which the
component in `W` acts on `G` is nonzero in `K`. -/
theorem isSemisimple_semisimplePart_iff {x : LGroup σ K} :
    IsSemisimple (semisimplePart x) ↔ (orderOf (σ x.right) : K) ≠ 0 := by
  refine ⟨fun h ↦ by simpa using h.natCast_orderOf_apply_right_ne_zero, fun hn ↦ ?_⟩
  have h := exists_isUnipotentPoint_commute_isSemisimple hn
  rw [semisimplePart, unipotentPart, dite_eq_left h]
  exact h.choose_spec.2.2

/-- If the order of `σ(W)` is nonzero in `K`, for example in characteristic zero, then every
semisimple part is semisimple. -/
@[simp]
theorem isSemisimple_semisimplePart [NeZero (Nat.card σ.range : K)] (x : LGroup σ K) :
    IsSemisimple (semisimplePart x) :=
  isSemisimple_semisimplePart_iff.mpr <|
    σ.range.natCast_orderOf_ne_zero ⟨x.right, rfl⟩ (NeZero.ne _)

/-- **Uniqueness of the factorization**, for the unipotent part. -/
theorem unipotentPart_mul_inl {s : LGroup σ K} {u : WithConv (H →ₐ[k] K)} (hs : IsSemisimple s)
    (hu : IsUnipotentPoint u) (hsu : Commute s (inl u)) : unipotentPart (s * inl u) = u := by
  have h := σ.subtype_comp_rangeRestrict
  have hn := hs.natCast_orderOf_apply_right_ne_zero
  have hn' : (orderOf (σ.rangeRestrict s.right) : K) ≠ 0 := by
    rwa [← Subgroup.orderOf_coe, MonoidHom.coe_rangeRestrict]
  have h₁ := toFiniteForm_eq_of_commute h hn' hs hu hsu
  have h₂ := toFiniteForm_eq_of_commute h (s := semisimplePart (s * inl u)) (by simpa using hn')
    (isSemisimple_semisimplePart_iff.mpr (by simpa using hn)) (isUnipotentPoint_unipotentPart _)
    (commute_semisimplePart_inl_unipotentPart _)
  rw [semisimplePart_mul_inl_unipotentPart] at h₂
  exact toFiniteForm_inl_injective h (h₂.2.trans h₁.2.symm)

/-- **Uniqueness of the factorization**, for the semisimple part. -/
theorem semisimplePart_mul_inl {s : LGroup σ K} {u : WithConv (H →ₐ[k] K)} (hs : IsSemisimple s)
    (hu : IsUnipotentPoint u) (hsu : Commute s (inl u)) : semisimplePart (s * inl u) = s := by
  rw [semisimplePart_def, unipotentPart_mul_inl hs hu hsu, mul_inv_cancel_right]

/-- **The Jordan decomposition in the L-group.** Let `x = (g, w)` be an element of `G(K) ⋊ W` such
that the order of the automorphism by which `w` acts on `G` is nonzero in `K`, for example in
characteristic zero. Then `x` has a unique factorization `x = s * u` with a semisimple element `s`
and a unipotent point `u` of `G` that commute. -/
theorem existsUnique_isSemisimple_isUnipotentPoint {x : LGroup σ K}
    (hn : (orderOf (σ x.right) : K) ≠ 0) :
    ∃! p : LGroup σ K × WithConv (H →ₐ[k] K),
      IsSemisimple p.1 ∧ IsUnipotentPoint p.2 ∧ Commute p.1 (inl p.2) ∧ p.1 * inl p.2 = x := by
  refine ⟨(semisimplePart x, unipotentPart x), ⟨isSemisimple_semisimplePart_iff.mpr hn, ?_⟩, ?_⟩
  · simp [commute_semisimplePart_inl_unipotentPart]
  · rintro ⟨s, u⟩ ⟨hs, hu, hsu, rfl⟩
    rw [semisimplePart_mul_inl hs hu hsu, unipotentPart_mul_inl hs hu hsu]

/-- The unipotent part is trivial exactly when the element is semisimple, if the order of the
automorphism by which its component in `W` acts on `G` is nonzero in `K`. -/
theorem unipotentPart_eq_one_iff {x : LGroup σ K} (hn : (orderOf (σ x.right) : K) ≠ 0) :
    unipotentPart x = 1 ↔ IsSemisimple x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using unipotentPart_mul_inl h isUnipotentPoint_one (by simp)⟩
  simpa [semisimplePart_def, h] using isSemisimple_semisimplePart_iff.mpr hn

/-- A semisimple element has trivial unipotent part. -/
@[simp]
theorem IsSemisimple.unipotentPart_eq_one {x : LGroup σ K} (hx : IsSemisimple x) :
    unipotentPart x = 1 :=
  (unipotentPart_eq_one_iff hx.natCast_orderOf_apply_right_ne_zero).mpr hx

/-- A semisimple element is its own semisimple part. -/
@[simp]
theorem IsSemisimple.semisimplePart_eq_self {x : LGroup σ K} (hx : IsSemisimple x) :
    semisimplePart x = x := by
  rw [semisimplePart_def, hx.unipotentPart_eq_one, map_one, inv_one, mul_one]

/-- An element is its own semisimple part exactly when it is semisimple, if the order of the
automorphism by which its component in `W` acts on `G` is nonzero in `K`. -/
theorem semisimplePart_eq_self_iff {x : LGroup σ K} (hn : (orderOf (σ x.right) : K) ≠ 0) :
    semisimplePart x = x ↔ IsSemisimple x :=
  ⟨fun h ↦ h ▸ isSemisimple_semisimplePart_iff.mpr hn, fun h ↦ h.semisimplePart_eq_self⟩

/-- The semisimple part has trivial unipotent part. -/
@[simp]
theorem unipotentPart_semisimplePart (x : LGroup σ K) : unipotentPart (semisimplePart x) = 1 := by
  by_cases hn : (orderOf (σ x.right) : K) = 0
  · exact unipotentPart_eq_one_of_natCast_orderOf_eq_zero (by simpa using hn)
  · exact (isSemisimple_semisimplePart_iff.mpr hn).unipotentPart_eq_one

/-- Taking the semisimple part is idempotent. -/
@[simp]
theorem semisimplePart_semisimplePart (x : LGroup σ K) :
    semisimplePart (semisimplePart x) = semisimplePart x := by
  rw [semisimplePart_def, unipotentPart_semisimplePart, map_one, inv_one, mul_one]

/-- The elements `(1, w)` of the L-group have trivial unipotent part. This needs no assumption on
the order of the automorphism by which `w` acts. -/
@[simp]
theorem unipotentPart_inr (w : W) : unipotentPart (inr w : LGroup σ K) = 1 := by
  by_cases hn : (orderOf (σ w) : K) = 0
  · exact unipotentPart_eq_one_of_natCast_orderOf_eq_zero (by simpa using hn)
  · exact ((isSemisimple_inr_iff w).mpr hn).unipotentPart_eq_one

/-- The elements `(1, w)` of the L-group are their own semisimple parts. This needs no assumption on
the order of the automorphism by which `w` acts. -/
@[simp]
theorem semisimplePart_inr (w : W) : semisimplePart (inr w : LGroup σ K) = inr w := by
  rw [semisimplePart_def, unipotentPart_inr, map_one, inv_one, mul_one]

/-! ### Elements that fix a point, and finite forms -/

/-- If `w` fixes `g`, then the Jordan decomposition of the point `g` gives a factorization of
`(g, w)` as in the definition of the semisimple and the unipotent part. -/
private theorem semisimplePart_unipotentPart_of_pointsAction_eq_self {x : LGroup σ K}
    (hn : (orderOf (σ x.right) : K) ≠ 0) (hx : pointsAction σ K x.right x.left = x.left) :
    semisimplePart x = ⟨Point.semisimplePart k H K x.left, x.right⟩ ∧
      unipotentPart x = Point.unipotentPart k H K x.left := by
  let s : LGroup σ K := ⟨Point.semisimplePart k H K x.left, x.right⟩
  let u := Point.unipotentPart k H K x.left
  -- By naturality of the Jordan decomposition, `w` also fixes the two parts of `g`.
  rw [pointsAction_apply] at hx
  have hws : pointsAction σ K x.right s.left = s.left := by
    rw [pointsAction_apply, ← Point.semisimplePart_mapDomain, hx]
  have hwu : pointsAction σ K x.right u = u := by
    rw [pointsAction_apply, ← Point.unipotentPart_mapDomain, hx]
  have hc := Point.commute_semisimplePart_unipotentPart k H K x.left
  have hs : IsSemisimple s :=
    (isSemisimple_iff_of_pointsAction_eq_self (x := s) hn hws).mpr
      (isSemisimplePoint_semisimplePart _)
  have hu : IsUnipotentPoint u := Point.isUnipotentPoint_unipotentPart k H K _
  have hsu : Commute s (inl u) :=
    SemidirectProduct.ext (by simpa only [s, mul_left, left_inl, right_inl, map_one,
      MulAut.one_apply, hwu] using hc.eq) (by simp [s])
  have hx' : s * inl u = x := SemidirectProduct.ext (by simp [s, hwu, u]) (by simp [s])
  rw [← hx']
  exact ⟨by rw [semisimplePart_mul_inl hs hu hsu, hx'], by
    rw [unipotentPart_mul_inl hs hu hsu, hx']⟩

/-- **The unipotent part over a fixed point.** If `w` fixes the point `g`, then the unipotent part
of `(g, w)` is that of `g`, provided that the order of the automorphism by which `w` acts on `G` is
nonzero in `K`. -/
theorem unipotentPart_of_pointsAction_eq_self {x : LGroup σ K}
    (hn : (orderOf (σ x.right) : K) ≠ 0) (hx : pointsAction σ K x.right x.left = x.left) :
    unipotentPart x = Point.unipotentPart k H K x.left :=
  (semisimplePart_unipotentPart_of_pointsAction_eq_self hn hx).2

/-- **The semisimple part over a fixed point.** If `w` fixes the point `g`, then the semisimple part
of `(g, w)` is `(s, w)` for the semisimple part `s` of `g`, provided that the order of the
automorphism by which `w` acts on `G` is nonzero in `K`. -/
theorem semisimplePart_of_pointsAction_eq_self {x : LGroup σ K}
    (hn : (orderOf (σ x.right) : K) ≠ 0) (hx : pointsAction σ K x.right x.left = x.left) :
    semisimplePart x = ⟨Point.semisimplePart k H K x.left, x.right⟩ :=
  (semisimplePart_unipotentPart_of_pointsAction_eq_self hn hx).1

/-- If `w` acts trivially on `G`, then the unipotent part of `(g, w)` is that of the point `g`. -/
theorem unipotentPart_of_map_right_eq_one {x : LGroup σ K} (hx : σ x.right = 1) :
    unipotentPart x = Point.unipotentPart k H K x.left :=
  unipotentPart_of_pointsAction_eq_self (by simp [hx]) (by simp [pointsAction_apply, hx])

/-- If `w` acts trivially on `G`, then the semisimple part of `(g, w)` is `(s, w)` for the
semisimple part `s` of the point `g`. -/
theorem semisimplePart_of_map_right_eq_one {x : LGroup σ K} (hx : σ x.right = 1) :
    semisimplePart x = ⟨Point.semisimplePart k H K x.left, x.right⟩ :=
  semisimplePart_of_pointsAction_eq_self (by simp [hx]) (by simp [pointsAction_apply, hx])

/-- The unipotent part of a point of `G` in the L-group is its unipotent part in `G`. -/
@[simp]
theorem unipotentPart_inl (g : WithConv (H →ₐ[k] K)) :
    unipotentPart (inl g : LGroup σ K) = Point.unipotentPart k H K g := by
  rw [unipotentPart_of_map_right_eq_one (by simp), left_inl]

/-- The semisimple part of a point of `G` in the L-group is its semisimple part in `G`. -/
@[simp]
theorem semisimplePart_inl (g : WithConv (H →ₐ[k] K)) :
    semisimplePart (inl g : LGroup σ K) = inl (Point.semisimplePart k H K g) := by
  rw [semisimplePart_of_map_right_eq_one (by simp), left_inl, right_inl, mk_eq_inl_mul_inr,
    map_one, mul_one]

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ)
  {x : LGroup σ K} (hn : (orderOf (η x.right) : K) ≠ 0)

include hn

/-- The factorization goes to the Jordan decomposition in the finite form. -/
private theorem toFiniteForm_semisimplePart_unipotentPart :
    toFiniteForm h (semisimplePart x) = Point.semisimplePart k _ K (toFiniteForm h x) ∧
      toFiniteForm h (inl (unipotentPart x)) = Point.unipotentPart k _ K (toFiniteForm h x) := by
  -- The order of the automorphism by which `w` acts divides that of the image of `w` in `Q`.
  have hσ : (orderOf (σ x.right) : K) ≠ 0 := ne_zero_of_dvd_ne_zero hn <| Nat.cast_dvd_cast <|
    DFunLike.congr_fun h x.right ▸ orderOf_map_dvd ρ (η x.right)
  simpa using toFiniteForm_eq_of_commute h (by simpa using hn)
    (isSemisimple_semisimplePart_iff.mpr hσ) (isUnipotentPoint_unipotentPart x)
    (commute_semisimplePart_inl_unipotentPart x)

/-- **The semisimple part in a finite form.** Let the action of `W` factor through a finite group
`Q`, and let the order of the image of `w` in `Q` be nonzero in `K`, for example in characteristic
zero. Then the semisimple part of `(g, w)` goes to the semisimple part of its image in the affine
group `G ⋊ Q`. So it does not depend on `Q`. -/
theorem toFiniteForm_semisimplePart :
    toFiniteForm h (semisimplePart x) = Point.semisimplePart k _ K (toFiniteForm h x) :=
  (toFiniteForm_semisimplePart_unipotentPart h hn).1

/-- **The unipotent part in a finite form.** Under the assumptions of
`TauCeti.Langlands.LGroup.toFiniteForm_semisimplePart`, the unipotent part of `(g, w)` goes to the
unipotent part of its image in the affine group `G ⋊ Q`. -/
theorem toFiniteForm_inl_unipotentPart :
    toFiniteForm h (inl (unipotentPart x)) = Point.unipotentPart k _ K (toFiniteForm h x) :=
  (toFiniteForm_semisimplePart_unipotentPart h hn).2

end FiniteForm

/-! ### Compatibility with homomorphisms -/

section Hom

variable {k' : Type u'} [Field k'] {H' : _root_.CommHopfAlgCat.{u'} k'} {W' : Type*} [Group W']
  {σ' : W' →* Aut H'} [Finite σ'.range] {K' : Type u'} [Field K'] [Algebra k' K']
  [PerfectField K'] {F : LGroup σ K →* LGroup σ' K'} {x : LGroup σ K} {u : WithConv (H' →ₐ[k'] K')}

omit [PerfectField K] in
/-- **Homomorphisms and unipotent parts.** Let `F` be a homomorphism between L-groups, possibly with
different coefficients. If `F` maps the semisimple part of `x` to a semisimple element and the
unipotent part of `x` to a unipotent point `u`, then `u` is the unipotent part of `F x`. -/
theorem unipotentPart_apply_of_isSemisimple (hs : IsSemisimple (F (semisimplePart x)))
    (hu : IsUnipotentPoint u) (hF : F (inl (unipotentPart x)) = inl u) :
    unipotentPart (F x) = u := by
  have h := unipotentPart_mul_inl hs hu (hF ▸ (commute_semisimplePart_inl_unipotentPart x).map F)
  rwa [← hF, ← map_mul, semisimplePart_mul_inl_unipotentPart] at h

omit [PerfectField K] in
/-- **Homomorphisms and semisimple parts.** Let `F` be a homomorphism between L-groups, possibly
with different coefficients. If `F` maps the semisimple part of `x` to a semisimple element and the
unipotent part of `x` to a unipotent point, then it maps the semisimple part of `x` to that of
`F x`. -/
theorem semisimplePart_apply_of_isSemisimple (hs : IsSemisimple (F (semisimplePart x)))
    (hu : IsUnipotentPoint u) (hF : F (inl (unipotentPart x)) = inl u) :
    semisimplePart (F x) = F (semisimplePart x) := by
  rw [semisimplePart_def, unipotentPart_apply_of_isSemisimple hs hu hF, ← hF, semisimplePart_def,
    map_mul, map_inv]

end Hom

/-- **Conjugation commutes with taking unipotent parts.** This needs no assumption on
the order of the automorphism by which the component in `W` acts. -/
theorem inl_unipotentPart_conj (x y : LGroup σ K) :
    inl (unipotentPart (y * x * y⁻¹)) = y * inl (unipotentPart x) * y⁻¹ := by
  by_cases hn : (orderOf (σ x.right) : K) = 0
  · rw [unipotentPart_eq_one_of_natCast_orderOf_eq_zero hn,
      unipotentPart_eq_one_of_natCast_orderOf_eq_zero]
    · simp
    · rwa [mul_right, mul_right, inv_right, map_mul, map_mul, map_inv, ← MulAut.conj_apply,
        (MulAut.conj (σ y.right)).orderOf_eq]
  have hr : (y * inl (unipotentPart x) * y⁻¹).right = 1 := by simp
  have hF : MulAut.conj y (inl (unipotentPart x)) = inl (y * inl (unipotentPart x) * y⁻¹).left := by
    rw [inl_left_of_right_eq_one hr, MulAut.conj_apply]
  rw [← inl_left_of_right_eq_one hr, ← MulAut.conj_apply y x]
  refine congrArg _ (unipotentPart_apply_of_isSemisimple (F := (MulAut.conj y).toMonoidHom)
    (by simpa using isSemisimple_semisimplePart_iff.mpr hn) ?_ hF)
  rw [← isUnipotentPoint_toFiniteForm_inl_iff σ.subtype_comp_rangeRestrict, ← hF, MulAut.conj_apply,
    map_mul, map_mul, map_inv, isUnipotentPoint_conj_iff, isUnipotentPoint_toFiniteForm_inl_iff]
  exact isUnipotentPoint_unipotentPart x

/-- **Conjugation commutes with taking semisimple parts.** -/
@[simp]
theorem semisimplePart_conj (x y : LGroup σ K) :
    semisimplePart (y * x * y⁻¹) = y * semisimplePart x * y⁻¹ := by
  rw [semisimplePart_def, inl_unipotentPart_conj, semisimplePart_def]
  group

/-- The unipotent part of a conjugate by a point `g` of `G` is the conjugate by `g`. -/
@[simp]
theorem unipotentPart_conj_inl (x : LGroup σ K) (g : WithConv (H →ₐ[k] K)) :
    unipotentPart (inl g * x * (inl g)⁻¹) = g * unipotentPart x * g⁻¹ :=
  inl_injective <| by rw [inl_unipotentPart_conj, map_mul, map_mul, map_inv]

/-- The unipotent part of the inverse is the inverse of the unipotent part. -/
@[simp]
theorem unipotentPart_inv (x : LGroup σ K) : unipotentPart x⁻¹ = (unipotentPart x)⁻¹ := by
  by_cases hn : (orderOf (σ x.right) : K) = 0
  · rw [unipotentPart_eq_one_of_natCast_orderOf_eq_zero hn,
      unipotentPart_eq_one_of_natCast_orderOf_eq_zero (by simpa using hn), inv_one]
  have h := unipotentPart_mul_inl (s := (semisimplePart x)⁻¹) (u := (unipotentPart x)⁻¹)
    (by simpa using isSemisimple_semisimplePart_iff.mpr hn) (isUnipotentPoint_unipotentPart x).inv
    (by simpa using (commute_semisimplePart_inl_unipotentPart x).inv_inv)
  rwa [map_inv, ← mul_inv_rev, inl_unipotentPart_mul_semisimplePart] at h

/-- The semisimple part of the inverse is the inverse of the semisimple part. -/
@[simp]
theorem semisimplePart_inv (x : LGroup σ K) : semisimplePart x⁻¹ = (semisimplePart x)⁻¹ := by
  rw [semisimplePart_def, unipotentPart_inv, map_inv, inv_inv,
    (commute_inl_unipotentPart x).inv_left.eq, semisimplePart_def, mul_inv_rev, inv_inv]

section Pow

variable {x : LGroup σ K} (hn : (orderOf (σ x.right) : K) ≠ 0) (n : ℕ)

include hn

/-- The factorization of a power, if the component in `W` acts on `G` with order nonzero in `K`. -/
private theorem semisimplePart_unipotentPart_pow :
    semisimplePart (x ^ n) = semisimplePart x ^ n ∧
      unipotentPart (x ^ n) = unipotentPart x ^ n := by
  have hs := (isSemisimple_semisimplePart_iff.mpr hn).pow n
  have hu := (isUnipotentPoint_unipotentPart x).pow n
  have hc := (commute_semisimplePart_inl_unipotentPart x).pow_pow n n
  have hx : semisimplePart x ^ n * inl (unipotentPart x ^ n) = x ^ n := by
    rw [map_pow, ← (commute_semisimplePart_inl_unipotentPart x).mul_pow,
      semisimplePart_mul_inl_unipotentPart]
  rw [← map_pow] at hc
  rw [← hx]
  exact ⟨semisimplePart_mul_inl hs hu hc, unipotentPart_mul_inl hs hu hc⟩

/-- The semisimple part of a power of `(g, w)` is the power of the semisimple part, if `w` acts on
`G` with order nonzero in `K`, for example in characteristic zero. -/
theorem semisimplePart_pow : semisimplePart (x ^ n) = semisimplePart x ^ n :=
  (semisimplePart_unipotentPart_pow hn n).1

/-- The unipotent part of a power of `(g, w)` is the power of the unipotent part, if `w` acts on `G`
with order nonzero in `K`, for example in characteristic zero. -/
theorem unipotentPart_pow : unipotentPart (x ^ n) = unipotentPart x ^ n :=
  (semisimplePart_unipotentPart_pow hn n).2

end Pow

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  [Finite σ'.range] {φ : H' ⟶ H} {f : W →* W'}
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom) {x : LGroup σ K}

/-- **Homomorphisms of L-groups preserve unipotent parts**, if the components in `W` and `W'` act on
`G` and `G'` with orders nonzero in `K`. This is automatic in characteristic zero. -/
theorem unipotentPart_map (hσ : (orderOf (σ x.right) : K) ≠ 0)
    (hσ' : (orderOf (σ' (f x.right)) : K) ≠ 0) :
    unipotentPart (map φ f h K x) = BialgHom.mapDomain φ.hom (unipotentPart x) :=
  unipotentPart_apply_of_isSemisimple
    ((isSemisimple_semisimplePart_iff.mpr hσ).map h (by simpa using hσ'))
    ((isUnipotentPoint_unipotentPart x).mapDomain _) (map_inl ..)

/-- **Homomorphisms of L-groups preserve semisimple parts**, if the components in `W` and `W'` act
on `G` and `G'` with orders nonzero in `K`. This is automatic in characteristic zero. -/
theorem semisimplePart_map (hσ : (orderOf (σ x.right) : K) ≠ 0)
    (hσ' : (orderOf (σ' (f x.right)) : K) ≠ 0) :
    semisimplePart (map φ f h K x) = map φ f h K (semisimplePart x) :=
  semisimplePart_apply_of_isSemisimple
    ((isSemisimple_semisimplePart_iff.mpr hσ).map h (by simpa using hσ'))
    ((isUnipotentPoint_unipotentPart x).mapDomain _) (map_inl ..)

end Map

section MapIdLeft

variable {W' : Type*} [Group W'] {f : W →* W'} {σ' : W' →* Aut H} [Finite σ'.range]

/-- The unipotent part does not change under restriction of the action along `W → W'`, for example
under passage to a quotient of `W` through which the action factors. -/
@[simp]
theorem unipotentPart_map_id_left (x : LGroup (σ'.comp f) K) :
    unipotentPart (map (𝟙 H) f (σ' := σ') (fun _ ↦ by simp) K x) = unipotentPart x := by
  by_cases hn : (orderOf (σ' (f x.right)) : K) = 0
  · rw [unipotentPart_eq_one_of_natCast_orderOf_eq_zero (by simpa using hn),
      unipotentPart_eq_one_of_natCast_orderOf_eq_zero (by simpa using hn)]
  · rw [unipotentPart_map _ (by simpa using hn) hn]
    simp

/-- The semisimple part is compatible with restriction of the action along `W → W'`, for example
with passage to a quotient of `W` through which the action factors. -/
@[simp]
theorem semisimplePart_map_id_left (x : LGroup (σ'.comp f) K) :
    semisimplePart (map (𝟙 H) f (σ' := σ') (fun _ ↦ by simp) K x) =
      map (𝟙 H) f (σ' := σ') (fun _ ↦ by simp) K (semisimplePart x) := by
  simp [semisimplePart_def]

end MapIdLeft

section MapValue

variable {L : Type u} [Field L] [Algebra k L] [PerfectField L] (f : K →ₐ[k] L) (x : LGroup σ K)

/-- **Change of coefficients commutes with taking unipotent parts.** -/
@[simp]
theorem unipotentPart_mapValue :
    unipotentPart (mapValue σ f x) = AlgHom.mapValue f (unipotentPart x) := by
  by_cases hn : (orderOf (σ x.right) : K) = 0
  · rw [unipotentPart_eq_one_of_natCast_orderOf_eq_zero hn,
      unipotentPart_eq_one_of_natCast_orderOf_eq_zero, map_one]
    rw [mapValue_right, ← map_natCast f, hn, map_zero]
  · exact unipotentPart_apply_of_isSemisimple
      ((isSemisimple_semisimplePart_iff.mpr hn).mapValue f)
      ((isUnipotentPoint_unipotentPart x).mapValue f) (mapValue_inl ..)

/-- **Change of coefficients commutes with taking semisimple parts.** -/
@[simp]
theorem semisimplePart_mapValue :
    semisimplePart (mapValue σ f x) = mapValue σ f (semisimplePart x) := by
  simp [semisimplePart_def]

end MapValue

end PerfectField

section BaseChange

variable [PerfectField K] [Algebra.FiniteType k H]

/-- The unipotent part does not depend on whether an element is considered in the L-group of `G` or
of the base change of `G` to `K`. -/
@[simp]
theorem unipotentPart_baseChangeMulEquiv (x : LGroup σ K) :
    unipotentPart (baseChangeMulEquiv σ K K x) =
      AlgHom.baseChangePointsMulEquiv (K := K) (unipotentPart x) := by
  by_cases hn : (orderOf (σ x.right) : K) = 0
  · rw [unipotentPart_eq_one_of_natCast_orderOf_eq_zero hn,
      unipotentPart_eq_one_of_natCast_orderOf_eq_zero, map_one]
    rwa [baseChangeMulEquiv_right, orderOf_baseChangeAction (algebraMap k K).injective]
  · exact unipotentPart_apply_of_isSemisimple (F := (baseChangeMulEquiv σ K K).toMonoidHom)
      (isSemisimple_baseChangeMulEquiv_iff.mpr (isSemisimple_semisimplePart_iff.mpr hn))
      (isUnipotentPoint_unipotentPart x).baseChangePointsMulEquiv (baseChangeMulEquiv_inl ..)

/-- The semisimple part does not depend on whether an element is considered in the L-group of `G` or
of the base change of `G` to `K`. -/
@[simp]
theorem semisimplePart_baseChangeMulEquiv (x : LGroup σ K) :
    semisimplePart (baseChangeMulEquiv σ K K x) = baseChangeMulEquiv σ K K (semisimplePart x) := by
  simp [semisimplePart_def]

variable [PerfectField k]

/-- **Base change commutes with taking unipotent parts.** -/
@[simp]
theorem unipotentPart_baseChange (x : LGroup σ k) :
    unipotentPart (baseChange σ K x) = AlgHom.pointsBaseChange K (unipotentPart x) := by
  rw [baseChange_apply, unipotentPart_baseChangeMulEquiv, unipotentPart_mapValue,
    AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- **Base change commutes with taking semisimple parts**, if `G` is of finite type and the fields
`k` and `K` are perfect. The homomorphism `k → K` can be an isomorphism that is not continuous, for
example from an algebraic closure of `ℚ_ℓ` to `ℂ`. -/
@[simp]
theorem semisimplePart_baseChange (x : LGroup σ k) :
    semisimplePart (baseChange σ K x) = baseChange σ K (semisimplePart x) := by
  rw [baseChange_apply, semisimplePart_baseChangeMulEquiv, semisimplePart_mapValue,
    baseChange_apply]

end BaseChange

end TauCeti.Langlands.LGroup
