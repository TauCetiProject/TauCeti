/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.GroupTheory.GroupAction.FixedPoints
import Mathlib.LinearAlgebra.FixedSubmodule
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.RingTheory.Idempotents.Combination
import TauCeti.RingTheory.Idempotents.Module

/-!
# Fixed points of semilinear actions that permute the components

Let a group `G` act on a semiring `S` and transitively on a finite set `X`, and let `e x`, `x ∈ X`,
be complete orthogonal idempotents of `S` with `g • e x = e (g • x)`. Let `M` be an `S`-module with
a semilinear action of `G`. So `M` is the direct sum of the components `e x • M`, which `G`
permutes. If the `e x` are central, for example if `S` is commutative, then `S` is a product of
semirings that `G` permutes.

This file proves that the elements of `M` fixed by `G` are the elements of one component `e x • M`
fixed by the stabilizer of `x`: the isomorphism multiplies by `e x`, and its inverse sends `m` to
the sum of the translates of `m`, one in each component. It is linear over all scalars that commute
with `G` and `S`.

This is Shapiro's lemma in degree zero for `M`, which is induced from the action of the stabilizer
on `e x • M`. Examples are the algebra `L ⊗[K] K_v = ∏ L_w` of a Galois extension `L / K` of number
fields, where the stabilizer of `w` is its decomposition group, and the cyclotomic component ring in
the theory of `(φ, Γ)`-modules, where the stabilizer is the group `Γ_K` of one component.

## Main declarations

* `TauCeti.componentFixedPoints`: the elements fixed by `e x` and by the stabilizer of `x`. For an
  idempotent `e x` these are the elements of `e x • M` fixed by the stabilizer of `x`.
* `TauCeti.fixedPointsEquivComponentFixedPoints`: the isomorphism from the fixed points of `M`.
* `TauCeti.coe_fixedPointsEquivComponentFixedPoints_symm_apply`: the inverse as a sum of translates.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 9.5.3.
-/

public section

open MulAction

namespace TauCeti

section ComponentFixedPoints

variable {R G S M X : Type*} [Semiring R] [Group G] [MulAction G X] [AddCommMonoid M] [Module R M]
  [DistribSMul S M] [DistribMulAction G M] [SMulCommClass G R M] [SMulCommClass S R M]

variable (R G M) in
/-- The elements `m` with `e x • m = m` that are fixed by the stabilizer of `x`. If `e x` is an
idempotent of a semiring that acts on `M`, then the condition `e x • m = m` says that `m` is in the
component `e x • M`. -/
def componentFixedPoints (e : X → S) (x : X) : Submodule R M :=
  ((DistribSMul.toLinearMap R M (e x)).fixedSubmodule ⊓
    ⨅ g ∈ stabilizer G x, (DistribSMul.toLinearMap R M g).fixedSubmodule).copy
    {m | e x • m = m ∧ ∀ g ∈ stabilizer G x, g • m = m} (by ext; simp)

@[simp]
theorem mem_componentFixedPoints {e : X → S} {x : X} {m : M} :
    m ∈ componentFixedPoints R G M e x ↔ e x • m = m ∧ ∀ g ∈ stabilizer G x, g • m = m := Iff.rfl

end ComponentFixedPoints

/-- Let `g • e x = e (g • x)`. If `e x` fixes `m`, then `e (g • x)` fixes the translate `g • m`. For
idempotents this says that `g` maps the component `e x • M` to the component `e (g • x) • M`. -/
theorem smul_smul_eq_of_smul_eq {G S M X : Type*} [SMul G X] [SMul G S] [SMul G M] [SMul S M]
    [SMulDistribClass G S M] {e : X → S} (hG : ∀ (g : G) x, g • e x = e (g • x)) {x : X} {m : M}
    (hm : e x • m = m) (g : G) : e (g • x) • g • m = g • m := by
  rw [← hG, ← smul_distrib_smul, hm]

variable {R G S M X : Type*} [Semiring R] [Group G] [MulAction G X] [Semiring S] [AddCommMonoid M]
  [Module R M] [Module S M] [DistribMulAction G M] [SMulCommClass G R M] [SMulCommClass S R M]
  [SMul G S] [SMulDistribClass G S M] {e : X → S} (hG : ∀ (g : G) x, g • e x = e (g • x))

variable [IsPretransitive G X] [Fintype X] (he : CompleteOrthogonalIdempotents e)

include hG he in
/-- The relative trace of an element of one component has this element as its component. -/
private theorem smul_sum_out_smul_eq {x : X} [Fintype (G ⧸ stabilizer G x)] {m : M}
    (hm : m ∈ componentFixedPoints R G M e x) :
    e x • ∑ q : G ⧸ stabilizer G x, q.out • m = m := by
  have hq (q : G ⧸ stabilizer G x) :
      e (quotientStabilizerEquiv G x q) • q.out • m = q.out • m := by
    rw [← quotient_out_smul_eq_quotientStabilizerEquiv]
    exact smul_smul_eq_of_smul_eq hG hm.1 q.out
  obtain ⟨q₀, hq₀⟩ := (quotientStabilizerEquiv G x).surjective x
  have hout := (quotient_out_smul_eq_quotientStabilizerEquiv G x q₀).trans hq₀
  have h := ((OrthogonalIdempotents.equiv (quotientStabilizerEquiv G x)).2
    he.toOrthogonalIdempotents).smul_sum_smul
    (fun q ↦ q.out • m) q₀
  simpa only [Function.comp_apply, hq, hq₀, hm.2 _ (mem_stabilizer_iff.2 hout), hm.1] using h

omit [Semiring R] [Module R M] [SMulCommClass G R M] [SMulCommClass S R M] in
include hG he in
/-- A fixed point is the relative trace of each of its components. -/
private theorem sum_out_smul_smul_eq (x : X) [Fintype (G ⧸ stabilizer G x)] {m : M}
    (hm : ∀ g : G, g • m = m) : ∑ q : G ⧸ stabilizer G x, q.out • e x • m = m := by
  have hq (q : G ⧸ stabilizer G x) :
      q.out • e x • m = e (quotientStabilizerEquiv G x q) • m := by
    rw [smul_distrib_smul, hG, hm, quotient_out_smul_eq_quotientStabilizerEquiv]
  rw [Finset.sum_congr rfl fun q _ ↦ hq q,
    (quotientStabilizerEquiv G x).sum_comp fun y ↦ e y • m,
    sum_smul_eq_self_of_sum_eq_one he.complete]

variable (R) in
/-- **Fixed points and one component.** Let `G` act transitively on the index set `X` of the
complete orthogonal idempotents `e x` of `S`, compatibly with its action on `S`. Multiplication by
`e x` is an isomorphism from the fixed points of a semilinear action of `G` on `M` to the elements
of `e x • M` that are fixed by the stabilizer of `x`. -/
noncomputable def fixedPointsEquivComponentFixedPoints (x : X) :
    FixedPoints.addSubmonoid G M ≃ₗ[R] componentFixedPoints R G M e x :=
  letI : Fintype (G ⧸ stabilizer G x) := Fintype.ofEquiv X (quotientStabilizerEquiv G x).symm
  { toFun m := ⟨e x • m.val, by rw [← mul_smul, (he.idem x).eq], fun g hg ↦ by
      rw [smul_distrib_smul, hG, mem_stabilizer_iff.1 hg, m.property g]⟩
    invFun m := ⟨∑ q : G ⧸ stabilizer G x, q.out • m.val, Subgroup.smul_sum_out_smul m.property.2⟩
    left_inv m := Subtype.ext (sum_out_smul_smul_eq hG he x m.property)
    right_inv m := Subtype.ext (smul_sum_out_smul_eq hG he m.property)
    map_add' _ _ := Subtype.ext (smul_add _ _ _)
    map_smul' _ _ := Subtype.ext (smul_comm _ _ _) }

@[simp]
theorem coe_fixedPointsEquivComponentFixedPoints_apply (x : X) (m : FixedPoints.addSubmonoid G M) :
    (fixedPointsEquivComponentFixedPoints R hG he x m : M) = e x • (m : M) := (rfl)

/-- The component in `x` of the fixed point that belongs to `m` is `m`. -/
@[simp]
theorem smul_coe_fixedPointsEquivComponentFixedPoints_symm_self (x : X)
    (m : componentFixedPoints R G M e x) :
    e x • ((fixedPointsEquivComponentFixedPoints R hG he x).symm m : M) = m := by
  rw [← coe_fixedPointsEquivComponentFixedPoints_apply (R := R) hG he, LinearEquiv.apply_symm_apply]

/-- The component in `g • x` of the fixed point that belongs to `m` is the translate of `m` by
`g`. -/
@[simp]
theorem smul_coe_fixedPointsEquivComponentFixedPoints_symm (x : X)
    (m : componentFixedPoints R G M e x) (g : G) :
    e (g • x) • ((fixedPointsEquivComponentFixedPoints R hG he x).symm m : M) = g • (m : M) := by
  have hfix := ((fixedPointsEquivComponentFixedPoints R hG he x).symm m).property g
  conv_rhs => rw [← smul_coe_fixedPointsEquivComponentFixedPoints_symm_self hG he x m,
    smul_distrib_smul, hG, hfix]

/-- The fixed point that belongs to `m` is the sum of the translates of `m`, one in each
component. -/
theorem coe_fixedPointsEquivComponentFixedPoints_symm_apply (x : X)
    (m : componentFixedPoints R G M e x) (g : X → G) (hg : ∀ y, g y • x = y) :
    ((fixedPointsEquivComponentFixedPoints R hG he x).symm m : M) = ∑ y, g y • (m : M) := by
  rw [← sum_smul_eq_self_of_sum_eq_one he.complete
    ((fixedPointsEquivComponentFixedPoints R hG he x).symm m : M)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← smul_coe_fixedPointsEquivComponentFixedPoints_symm hG he x m (g y), hg]

omit [Semiring R] [Module R M] [SMulCommClass G R M] [SMulCommClass S R M] in
include hG he in
/-- A fixed point is zero if one of its components is zero. -/
theorem eq_zero_of_forall_smul_eq_of_smul_eq_zero {m : M} (hm : ∀ g : G, g • m = m) {x : X}
    (h : e x • m = 0) : m = 0 := by
  have h₀ : (⟨m, hm⟩ : FixedPoints.addSubmonoid G M) = 0 :=
    (fixedPointsEquivComponentFixedPoints ℕ hG he x).map_eq_zero_iff.1 <| Subtype.ext <|
      (coe_fixedPointsEquivComponentFixedPoints_apply hG he x ⟨m, hm⟩).trans h
  exact congrArg Subtype.val h₀

end TauCeti
