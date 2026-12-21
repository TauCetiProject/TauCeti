/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.IntSubring
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.IntSubring
import TauCeti.RingTheory.Dagger.Regular
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Dagger algebras of Monsky–Washnitzer type

Let `K` be a complete nontrivially normed ultrametric field with unit ball `K°`, maximal ideal
`𝔪 ⊆ K°` and residue field `k = K° ⧸ 𝔪`, and let `A` be a `K`-dagger algebra with integral subring
`A^int = {a | |a|sup ≤ 1}`, a `K°`-algebra. The *special fibre* of `A` is the `k`-algebra

```text
A^int ⧸ 𝔪 A^int  =  k ⊗[K°] A^int;
```

for a discretely valued `K` with uniformiser `π` it is `A^int ⧸ π A^int`. The dagger algebra `A` is
*of Monsky–Washnitzer type* (MW-type) if `A` is a regular ring and its special fibre is a smooth
`k`-algebra. For such `A` the de Rham cohomology of `A` is the Monsky–Washnitzer cohomology of the
smooth affine `k`-variety given by the special fibre. Regularity is part of the definition,
following the errata to Kedlaya's definition: it does not follow from smoothness of the special
fibre. In `K⟨X⟩† ⧸ (X ^ 2)` the nilpotent `X` is divisible in the integral subring by every scalar
of norm less than one, so it vanishes in the special fibre, which is therefore `k`; but
`K⟨X⟩† ⧸ (X ^ 2)` is not reduced, hence not regular.

The basic example is the Monsky–Washnitzer algebra `W = K⟨X₁, …, Xₙ⟩†` itself. Its integral
subring is the integral Monsky–Washnitzer algebra `K°⟨X⟩†`, and reducing modulo `𝔪` sends an
overconvergent series with integral coefficients to a polynomial, since all but finitely many of
its coefficients lie in `𝔪`. So the special fibre of `W` is the polynomial ring `k[X₁, …, Xₙ]`.

The *reduction* of `A` in Kedlaya's sense is `A^int ⧸ {a | |a|sup < 1}`, the quotient by the open
unit ball ideal. Always `𝔪 A^int ⊆ {|·|sup < 1}`, and the two ideals agree exactly when the
special fibre is reduced: if `|a|sup < 1` then `|a ^ n|sup ≤ |ϖ|` for a nonzero scalar `ϖ` of norm
`< 1` and some `n`, so `a ^ n ∈ ϖ A^int ⊆ 𝔪 A^int`. A smooth algebra over a field is reduced, so for
`A` of MW-type the special fibre is the reduction. Without MW-type they can differ: if `K` is
discretely valued with uniformiser `π` and `t ^ 2 = π` in `A`, as in `K(√π)⟨X⟩†`, then
`|t|sup = |π| ^ (1 / 2) < 1` but `t ∉ π A^int`.

## Main definitions

* `TauCeti.Dagger.specialFiber K A`: the special fibre `A^int ⧸ 𝔪 A^int` of a dagger algebra.
* `TauCeti.Dagger.IsMWType K A`: `A` is regular and its special fibre is smooth over `k`.
* `AlgEquiv.mapSpecialFiber`: the isomorphism of special fibres induced by an isomorphism of
  dagger algebras.
* `TauCeti.Dagger.washnitzerAlgebra.specialFiberAlgEquiv`: the special fibre of `K⟨X⟩†` is
  `k[X]`.

## Main results

* `TauCeti.Dagger.map_maximalIdeal_le_intUnitBallIdeal`: elements of `𝔪 A^int` have supremum
  seminorm less than one.
* `TauCeti.Dagger.isReduced_specialFiber_iff`: the special fibre is reduced iff `𝔪 A^int` is the
  open unit ball ideal `{a ∈ A^int | |a|sup < 1}`; then
  `TauCeti.Dagger.specialFiberAlgEquivOfIsReduced` identifies the special fibre with the reduction
  `A^int ⧸ {|·|sup < 1}`.
* `TauCeti.Dagger.IsMWType.isReduced_specialFiber`, `TauCeti.Dagger.IsMWType.map_maximalIdeal_eq`:
  for `A` of MW-type the special fibre is reduced, so it is the reduction `A^int ⧸ {|·|sup < 1}`.
* `TauCeti.Dagger.map_maximalIdeal_ne_intUnitBallIdeal_of_norm_lt_supSeminorm`,
  `TauCeti.Dagger.not_isMWType_of_norm_lt_supSeminorm`: over a discretely valued `K` with
  uniformiser `π`, a dagger algebra with an element `t` such that `|π| < |t|sup < 1` has
  non-reduced special fibre, so it is not of MW-type.
* `TauCeti.Dagger.map_maximalIdeal_ne_intUnitBallIdeal_of_pow_eq`,
  `TauCeti.Dagger.not_isMWType_of_pow_eq`: the special case of an `n`-th root (`n ≥ 2`) of `π` in a
  nonzero dagger algebra; for instance `K⟨X⟩†[Y] ⧸ (Y ^ n - π)`
  (`TauCeti.Dagger.not_isMWType_of_algEquiv_adjoinRoot_X_pow_sub_C`).
* `TauCeti.Dagger.algebraMap_specialFiber_bijective`: if every element of a nonzero dagger algebra
  is a scalar plus a nilpotent, its special fibre is `k`.
* `TauCeti.Dagger.IsMWType.isReduced`: dagger algebras of MW-type are reduced.
* `TauCeti.Dagger.IsMWType.of_algEquiv`, `AlgEquiv.isMWType_iff`: being of MW-type is invariant
  under isomorphisms of dagger algebras.
* `TauCeti.Dagger.washnitzerAlgebra.isMWType`: `K⟨X₁, …, Xₙ⟩†` is of MW-type, and
  `TauCeti.Dagger.isMWType_self`: so is `K`.
* `TauCeti.Dagger.smooth_specialFiber_of_algEquiv_quotient_X_sq` and
  `TauCeti.Dagger.not_isMWType_of_algEquiv_quotient_X_sq`: `K⟨X⟩† ⧸ (X ^ 2)` has smooth special
  fibre but is not of MW-type.

## References

* K. Kedlaya, *Finiteness of rigid cohomology with coefficients*, Duke Math. J. 134 (2006),
  §3.2, Definition 3.2.1, with the regularity condition of its errata.
* E. Grosse-Klönne, *Finiteness of de Rham cohomology in rigid analysis*, Duke Math. J. 113
  (2002), Introduction.
* M. van der Put, *The cohomology of Monsky and Washnitzer*, Mém. Soc. Math. France 23 (1986),
  §2.
-/

public section

namespace TauCeti.Dagger

open _root_.IsLocalRing

section Defs

variable (K : Type*) [NormedField K] [IsUltrametricDist K]
  (A : Type*) [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

/-- The **special fibre** `A^int ⧸ 𝔪 A^int` of a dagger algebra `A`, the quotient of its integral
subalgebra `A^int` by the maximal ideal `𝔪` of the unit ball `K°` of `K`. It is an algebra over
the residue field `K° ⧸ 𝔪` of `K°`, the base change of `A^int` to the residue field. For a
uniformiser `π` of a discretely valued `K` it is `A^int ⧸ π A^int`. -/
abbrev specialFiber : Type _ :=
  intSubalgebra K A ⧸ (maximalIdeal (Subring.unitClosedBall K)).map
    (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A))

/-- A dagger algebra `A` is **of Monsky–Washnitzer type** if it is a regular ring and its special
fibre `A^int ⧸ 𝔪 A^int` is a smooth algebra over the residue field `K° ⧸ 𝔪` of the unit ball `K°`.
Regularity is not implied by smoothness of the special fibre
(`smooth_specialFiber_of_algEquiv_quotient_X_sq`, `not_isMWType_of_algEquiv_quotient_X_sq`). -/
structure IsMWType : Prop where
  /-- A dagger algebra of MW-type is a regular ring. -/
  isRegularRing : IsRegularRing A
  /-- The special fibre of a dagger algebra of MW-type is smooth over the residue field. -/
  smooth : Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
    (specialFiber K A)

end Defs

end TauCeti.Dagger

namespace AlgEquiv

open TauCeti TauCeti.Dagger _root_.IsLocalRing

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

/-- The isomorphism of special fibres `A^int ⧸ 𝔪 A^int ≃ B^int ⧸ 𝔪 B^int` induced by an isomorphism
of dagger algebras `A ≃ B`. -/
noncomputable def mapSpecialFiber (e : A ≃ₐ[K] B) :
    specialFiber K A ≃ₐ[Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K)]
      specialFiber K B :=
  AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective <|
    Ideal.quotientEquivAlg _ _ e.mapIntSubalgebra <| by
      rw [Ideal.map_map]
      exact congrArg (Ideal.map · _) (RingHom.ext fun c ↦ (AlgEquiv.commutes _ c).symm)

/-- The isomorphism of special fibres induced by `e : A ≃ B` sends the class of `a ∈ A^int` to the
class of `e a`. -/
@[simp]
theorem mapSpecialFiber_mk (e : A ≃ₐ[K] B) (a : intSubalgebra K A) :
    e.mapSpecialFiber (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e.mapIntSubalgebra a) :=
  (rfl)

end AlgEquiv

namespace TauCeti.Dagger

open _root_.IsLocalRing

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

namespace IsMWType

omit [CompleteSpace K] in
/-- **Dagger algebras of MW-type are reduced**, being regular rings. -/
theorem isReduced (h : IsMWType K A) : IsReduced A :=
  have := h.isRegularRing
  inferInstance

/-- Being of MW-type is transported along isomorphisms of dagger algebras. -/
theorem of_algEquiv (h : IsMWType K A) (e : A ≃ₐ[K] B) : IsMWType K B where
  isRegularRing :=
    have := h.isRegularRing
    .of_ringEquiv e.toRingEquiv
  smooth :=
    have := h.smooth
    .of_equiv (A := specialFiber K A) e.mapSpecialFiber

end IsMWType

/-- Isomorphic dagger algebras are simultaneously of MW-type. -/
theorem _root_.AlgEquiv.isMWType_iff (e : A ≃ₐ[K] B) : IsMWType K A ↔ IsMWType K B :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

/-- **`𝔪 A^int` lies in the open unit ball ideal of `A^int`**, for the maximal ideal `𝔪` of the
unit ball `K°`: a scalar of norm `< 1` times an element of `A^int` has supremum seminorm `< 1`.
The reverse inclusion holds exactly when the special fibre is reduced
(`isReduced_specialFiber_iff`). -/
theorem map_maximalIdeal_le_intUnitBallIdeal :
    (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A)) ≤ intUnitBallIdeal K A := by
  intro a ha
  have ha' : a ∈ maximalIdeal (Subring.unitClosedBall K) •
      (⊤ : Submodule (Subring.unitClosedBall K) (intSubalgebra K A)) := by
    rwa [Ideal.smul_top_eq_map]
  refine Submodule.smul_induction_on ha' (fun c hc b _ ↦ ?_) (fun _ _ ↦ add_mem)
  rw [maximalIdeal_unitClosedBall, mem_unitBallIdeal] at hc
  have hb : supSeminorm K (b : A) ≤ 1 :=
    mem_intSubring_iff_supSeminorm_le_one.1 (mem_intSubalgebra.1 b.property)
  rw [mem_intUnitBallIdeal, Subalgebra.coe_smul, Subring.smul_def, supSeminorm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt hc

/-- **Elements of `A^int` bounded by a small scalar lie in `𝔪 A^int`.** An element `a` of `A^int`
with `|a|sup ≤ ‖c‖` for some nonzero scalar `c` with `‖c‖ < 1` lies in `𝔪 A^int`. -/
theorem mem_map_maximalIdeal_of_supSeminorm_le {a : intSubalgebra K A} {c : K} (hc0 : c ≠ 0)
    (hc1 : ‖c‖ < 1) (ha : supSeminorm K (a : A) ≤ ‖c‖) :
    a ∈ (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A)) := by
  let c₀ : Subring.unitClosedBall K := ⟨c, Subring.mem_unitClosedBall.2 hc1.le⟩
  have hc₀ : c₀ ∈ maximalIdeal (Subring.unitClosedBall K) := by
    rw [maximalIdeal_unitClosedBall, mem_unitBallIdeal]
    exact hc1
  have hb : c⁻¹ • (a : A) ∈ intSubalgebra K A := by
    rw [mem_intSubalgebra, mem_intSubring_iff_supSeminorm_le_one, supSeminorm_smul, norm_inv]
    exact inv_mul_le_one_of_le₀ ha (norm_nonneg c)
  have ha' : a = algebraMap _ _ c₀ * ⟨c⁻¹ • (a : A), hb⟩ := by
    ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← Algebra.smul_def, Subring.smul_def,
      smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [ha']
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc₀)

/-- **A dagger algebra whose elements are scalars up to nilpotents has the residue field as special
fibre.** If `A` is nonzero and every element of `A` is a scalar plus a nilpotent, then the
structure map `K° ⧸ 𝔪 → A^int ⧸ 𝔪 A^int` is bijective: an element of `A^int` is an integral scalar
plus a nilpotent, and nilpotents are divisible in `A^int` by every nonzero scalar. -/
theorem algebraMap_specialFiber_bijective [Nontrivial A]
    (h : ∀ a : A, ∃ c : K, IsNilpotent (a - algebraMap K A c)) :
    Function.Bijective (algebraMap (Subring.unitClosedBall K ⧸
      maximalIdeal (Subring.unitClosedBall K)) (specialFiber K A)) := by
  let := Ideal.Quotient.field (maximalIdeal (Subring.unitClosedBall K))
  have : Nontrivial (specialFiber K A) := Ideal.Quotient.nontrivial_iff.2 fun h1 ↦ by
    simpa using map_maximalIdeal_le_intUnitBallIdeal (Ideal.eq_top_iff_one _ |>.1 h1)
  refine ⟨RingHom.injective _, fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := h b
  -- The scalar `c` is integral: `|c| = |b - (b - c)|sup ≤ max |b|sup 0 ≤ 1`.
  have hc1 : ‖c‖ ≤ 1 := by
    rw [← supSeminorm_algebraMap (A := A), ← sub_sub_cancel (b : A) (algebraMap K A c),
      sub_eq_add_neg]
    refine (IsDaggerAlgebra.supSeminorm_add_le _ _).trans (max_le ?_ ?_)
    · exact mem_intSubring_iff_supSeminorm_le_one.1 (mem_intSubalgebra.1 b.property)
    · rw [supSeminorm_neg, IsDaggerAlgebra.supSeminorm_eq_zero_iff.2 hc]
      exact zero_le_one
  let c₀ : Subring.unitClosedBall K := ⟨c, Subring.mem_unitClosedBall.2 hc1⟩
  refine ⟨Ideal.Quotient.mk _ c₀, ?_⟩
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient, eq_comm, Ideal.Quotient.eq]
  -- The nilpotent `b - c` has supremum seminorm `0`, so it is divisible by every small scalar.
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  have hc₀ : algebraMap (Subring.unitClosedBall K) A c₀ = algebraMap K A c :=
    IsScalarTower.algebraMap_apply _ K A c₀
  refine mem_map_maximalIdeal_of_supSeminorm_le (norm_pos_iff.1 hϖ0) hϖ1 ?_
  rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, hc₀,
    IsDaggerAlgebra.supSeminorm_eq_zero_iff.2 hc]
  exact hϖ0.le

/-- **The special fibre is reduced exactly when `𝔪 A^int` is the open unit ball ideal**
`{a ∈ A^int | |a|sup < 1}`. Then the special fibre `A^int ⧸ 𝔪 A^int` is the reduction
`A^int ⧸ {|·|sup < 1}` (`specialFiberAlgEquivOfIsReduced`). -/
theorem isReduced_specialFiber_iff :
    IsReduced (specialFiber K A) ↔ (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A)) = intUnitBallIdeal K A := by
  refine ⟨fun h ↦ le_antisymm map_maximalIdeal_le_intUnitBallIdeal fun a ha ↦ ?_,
    fun h ↦ (Ideal.isRadical_iff_quotient_reduced _).1 (h ▸ isRadical_intUnitBallIdeal K A)⟩
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hϖ0 (mem_intUnitBallIdeal.1 ha)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact (hn.trans hϖ1).false
  refine (Ideal.isRadical_iff_quotient_reduced _).2 h ⟨n, ?_⟩
  refine mem_map_maximalIdeal_of_supSeminorm_le (norm_pos_iff.1 hϖ0) hϖ1 ?_
  rw [SubmonoidClass.coe_pow, supSeminorm_pow _ hn0]
  exact hn.le

variable (K A) in
/-- **For reduced special fibre, the special fibre is the reduction**: the identity of `A^int`
induces `A^int ⧸ 𝔪 A^int ≃ A^int ⧸ {|·|sup < 1}` (`isReduced_specialFiber_iff`). -/
noncomputable def specialFiberAlgEquivOfIsReduced (h : IsReduced (specialFiber K A)) :
    specialFiber K A ≃ₐ[Subring.unitClosedBall K] intSubalgebra K A ⧸ intUnitBallIdeal K A :=
  Ideal.quotientEquivAlgOfEq _ (isReduced_specialFiber_iff.1 h)

/-- The isomorphism `specialFiberAlgEquivOfIsReduced` sends the class of `a ∈ A^int` modulo
`𝔪 A^int` to its class modulo the open unit ball ideal. -/
@[simp]
theorem specialFiberAlgEquivOfIsReduced_mk (h : IsReduced (specialFiber K A))
    (a : intSubalgebra K A) :
    specialFiberAlgEquivOfIsReduced K A h (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a :=
  Ideal.quotientEquivAlgOfEq_mk _ _ _

namespace IsMWType

omit [CompleteSpace K] in
/-- **The special fibre of a dagger algebra of MW-type is reduced**, being smooth over the residue
field. -/
theorem isReduced_specialFiber (h : IsMWType K A) : IsReduced (specialFiber K A) :=
  let := Ideal.Quotient.field (maximalIdeal (Subring.unitClosedBall K))
  have := h.smooth
  isReduced_of_smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
    (specialFiber K A)

/-- **For `A` of MW-type, `𝔪 A^int = {a ∈ A^int | |a|sup < 1}`**: an element of `A^int` lies in
`𝔪 A^int` iff its supremum seminorm is less than one. So the special fibre `A^int ⧸ 𝔪 A^int` of `A`
is its reduction `A^int ⧸ {|·|sup < 1}` (`specialFiberAlgEquivOfIsReduced`). -/
theorem map_maximalIdeal_eq (h : IsMWType K A) :
    (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A)) = intUnitBallIdeal K A :=
  isReduced_specialFiber_iff.1 h.isReduced_specialFiber

end IsMWType

/-- **An element of supremum seminorm strictly between `|π|` and `1` makes `𝔪 A^int` smaller than
the open unit ball ideal.** Let `π` generate the maximal ideal `𝔪` of `K°`, so that `K` is
discretely valued with uniformiser `π`, and let `|π| < |t|sup < 1`. Then `t` lies in the open unit
ball ideal but `t ∉ π A^int = 𝔪 A^int`, since every element of `π A^int` has supremum seminorm at
most `|π|`. So the special fibre of `A` is not reduced (`isReduced_specialFiber_iff`). -/
theorem map_maximalIdeal_ne_intUnitBallIdeal_of_norm_lt_supSeminorm {π : Subring.unitClosedBall K}
    (hπ : maximalIdeal (Subring.unitClosedBall K) = Ideal.span {π}) {t : A}
    (h1 : ‖(π : K)‖ < supSeminorm K t) (h2 : supSeminorm K t < 1) :
    (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A)) ≠ intUnitBallIdeal K A := by
  have hπA : algebraMap (Subring.unitClosedBall K) A π = algebraMap K A π :=
    IsScalarTower.algebraMap_apply _ K A π
  let t₀ : intSubalgebra K A :=
    ⟨t, mem_intSubalgebra.2 (mem_intSubring_iff_supSeminorm_le_one.2 h2.le)⟩
  intro h
  have ht₀ : t₀ ∈ (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A)) :=
    h ▸ mem_intUnitBallIdeal.2 h2
  rw [hπ, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at ht₀
  obtain ⟨b, hb⟩ := ht₀
  -- From `t = b π` with `|b|sup ≤ 1`: `|t|sup ≤ |π|`.
  have hbt : (b : A) * algebraMap K A π = t := by
    simpa [t₀, hπA] using congrArg Subtype.val hb
  refine h1.not_ge ?_
  rw [← hbt, mul_comm, ← Algebra.smul_def, supSeminorm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (mem_intSubring_iff_supSeminorm_le_one.1 (mem_intSubalgebra.1 b.property))

/-- **A dagger algebra with an element of supremum seminorm strictly between `|π|` and `1` is not of
MW-type**, for a generator `π` of the maximal ideal of `K°`: its special fibre is not reduced
(`map_maximalIdeal_ne_intUnitBallIdeal_of_norm_lt_supSeminorm`). -/
theorem not_isMWType_of_norm_lt_supSeminorm {π : Subring.unitClosedBall K}
    (hπ : maximalIdeal (Subring.unitClosedBall K) = Ideal.span {π}) {t : A}
    (h1 : ‖(π : K)‖ < supSeminorm K t) (h2 : supSeminorm K t < 1) : ¬ IsMWType K A :=
  fun h ↦ map_maximalIdeal_ne_intUnitBallIdeal_of_norm_lt_supSeminorm hπ h1 h2 h.map_maximalIdeal_eq

/-- **A root of a uniformiser makes `𝔪 A^int` smaller than the open unit ball ideal.** Let `π`
generate the maximal ideal `𝔪` of `K°` and let `t ^ n = π` in a nonzero dagger algebra `A` for
some `n ≥ 2`. Then `|π| < |t|sup = |π| ^ (1 / n) < 1`
(`map_maximalIdeal_ne_intUnitBallIdeal_of_norm_lt_supSeminorm`). -/
theorem map_maximalIdeal_ne_intUnitBallIdeal_of_pow_eq [Nontrivial A] {π : Subring.unitClosedBall K}
    (hπ : maximalIdeal (Subring.unitClosedBall K) = Ideal.span {π}) {n : ℕ} (hn : 2 ≤ n) {t : A}
    (ht : t ^ n = algebraMap (Subring.unitClosedBall K) A π) :
    (maximalIdeal (Subring.unitClosedBall K)).map
      (algebraMap (Subring.unitClosedBall K) (intSubalgebra K A)) ≠ intUnitBallIdeal K A := by
  have hπA : algebraMap (Subring.unitClosedBall K) A π = algebraMap K A π :=
    IsScalarTower.algebraMap_apply _ K A π
  -- `0 < ‖π‖ < 1`, since `π` generates the nonzero maximal ideal of `K°`.
  have hπ1 : ‖(π : K)‖ < 1 := by
    rw [← mem_unitBallIdeal, ← maximalIdeal_unitClosedBall, hπ]
    exact Ideal.mem_span_singleton_self π
  have hπ0 : 0 < ‖(π : K)‖ := by
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
    have hϖ : (⟨ϖ, Subring.mem_unitClosedBall.2 hϖ1.le⟩ : Subring.unitClosedBall K) ∈
        Ideal.span {π} := by
      rw [← hπ, maximalIdeal_unitClosedBall, mem_unitBallIdeal]
      exact hϖ1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hϖ
    refine norm_pos_iff.2 fun h0 ↦ (norm_pos_iff.1 hϖ0) ?_
    simpa [h0] using congrArg Subtype.val hc.symm
  -- `|t|sup ^ n = |π|`, so `0 < |t|sup < 1`.
  have hs : supSeminorm K t ^ n = ‖(π : K)‖ := by
    rw [← supSeminorm_pow _ (by omega), ht, hπA, supSeminorm_algebraMap]
  have hn0 : n ≠ 0 := by omega
  have hs1 : supSeminorm K t < 1 :=
    (pow_lt_one_iff_of_nonneg (supSeminorm_nonneg _) hn0).1 (hs ▸ hπ1)
  have hs0 : 0 < supSeminorm K t :=
    (supSeminorm_nonneg _).lt_of_ne fun h ↦ hπ0.ne (by rw [← hs, ← h, zero_pow hn0])
  refine map_maximalIdeal_ne_intUnitBallIdeal_of_norm_lt_supSeminorm hπ ?_ hs1
  rw [← hs]
  exact pow_lt_self_of_lt_one₀ hs0 hs1 (by omega)

/-- **A dagger algebra containing a root of a uniformiser is not of MW-type.** If `π` generates the
maximal ideal of `K°` and `t ^ n = π` in a nonzero dagger algebra `A` for some `n ≥ 2`, then the
special fibre of `A` is not reduced (`map_maximalIdeal_ne_intUnitBallIdeal_of_pow_eq`), so `A` is
not of MW-type, even when `A` is regular. -/
theorem not_isMWType_of_pow_eq [Nontrivial A] {π : Subring.unitClosedBall K}
    (hπ : maximalIdeal (Subring.unitClosedBall K) = Ideal.span {π}) {n : ℕ} (hn : 2 ≤ n) {t : A}
    (ht : t ^ n = algebraMap (Subring.unitClosedBall K) A π) : ¬ IsMWType K A :=
  fun h ↦ map_maximalIdeal_ne_intUnitBallIdeal_of_pow_eq hπ hn ht h.map_maximalIdeal_eq

namespace washnitzerAlgebra

variable (σ : Type*) [Finite σ]

variable (K) in
/-- **The special fibre of the Monsky–Washnitzer algebra is a polynomial ring**:
`K⟨X⟩†^int ⧸ 𝔪 ≃ k[X]` for the residue field `k = K° ⧸ 𝔪`. The integral subring of `K⟨X⟩†` is
`K°⟨X⟩†` (`TauCeti.Dagger.intWashnitzerAlgebra.algEquivIntSubalgebra`), and `K°⟨X⟩†` reduces
modulo `𝔪` to the polynomial ring over `k`
(`TauCeti.Dagger.intWashnitzerAlgebra.quotientMapEquivMvPolynomial`). -/
noncomputable def specialFiberAlgEquiv :
    specialFiber K (washnitzerAlgebra σ K) ≃ₐ[Subring.unitClosedBall K ⧸
      maximalIdeal (Subring.unitClosedBall K)]
      MvPolynomial σ (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K)) :=
  let e : specialFiber K (washnitzerAlgebra σ K) ≃ₐ[Subring.unitClosedBall K]
      intWashnitzerAlgebra σ K ⧸ (maximalIdeal (Subring.unitClosedBall K)).map
        (algebraMap (Subring.unitClosedBall K) (intWashnitzerAlgebra σ K)) :=
    Ideal.quotientEquivAlg _ _ (intWashnitzerAlgebra.algEquivIntSubalgebra (K := K) σ).symm <| by
      rw [Ideal.map_map]
      exact congrArg (Ideal.map · _) (RingHom.ext fun c ↦ by simp)
  AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective <|
    e.trans <| intWashnitzerAlgebra.quotientMapEquivMvPolynomial <| by
      -- `𝔪` contains the scalars of norm in `(0, 1)`.
      obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
      refine (Submodule.ne_bot_iff _).2 ⟨⟨x, Subring.mem_unitClosedBall.2 hx1.le⟩, ?_, ?_⟩
      · rw [maximalIdeal_unitClosedBall, mem_unitBallIdeal]
        exact hx1
      · exact fun h ↦ hx0.ne' (by simpa using congrArg Subtype.val h)

/-- On the special fibre of `K⟨X⟩†`, the class of an integral polynomial is its reduction modulo
the maximal ideal of `K°`. -/
@[simp]
theorem specialFiberAlgEquiv_mk (p : MvPolynomial σ (Subring.unitClosedBall K)) :
    specialFiberAlgEquiv K σ (Ideal.Quotient.mk _
      (intWashnitzerAlgebra.algEquivIntSubalgebra σ (intWashnitzerAlgebra.ofMvPolynomial σ K p))) =
        p.map (Ideal.Quotient.mk _) := by
  simp [specialFiberAlgEquiv, Ideal.quotientEquivAlg_mk]

/-- **The Monsky–Washnitzer algebra `K⟨X₁, …, Xₙ⟩†` is of MW-type**, with special fibre
`k[X₁, …, Xₙ]`. -/
theorem isMWType : IsMWType K (washnitzerAlgebra σ K) where
  isRegularRing := inferInstance
  smooth :=
    have : Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
        (MvPolynomial σ (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))) :=
      {}
    .of_equiv (A := MvPolynomial σ (Subring.unitClosedBall K ⧸
      maximalIdeal (Subring.unitClosedBall K))) (specialFiberAlgEquiv K σ).symm

end washnitzerAlgebra

variable (K) in
/-- **The field `K` is of MW-type**, as the Monsky–Washnitzer algebra in no variables. -/
theorem isMWType_self : IsMWType K K :=
  (washnitzerAlgebra.isMWType (Fin 0)).of_algEquiv (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K)

omit [CompleteSpace K] in
/-- Every element of `K⟨X⟩† ⧸ (X ^ 2)` is a scalar plus a nilpotent: `f - f(0)` is divisible by
`X` in `K⟨X⟩†`, since dividing a restricted series by a variable keeps it restricted. -/
private theorem exists_isNilpotent_sub_algebraMap_quotient_X_sq
    (a : washnitzerAlgebra (Fin 1) K ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}) :
    ∃ c : K, IsNilpotent (a - algebraMap K _ c) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  set c := MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 1) K)
  -- `f - c = X * g` for a power series `g`, which is again overconvergent.
  obtain ⟨g, hg⟩ : MvPowerSeries.X 0 ∣ (f : MvPowerSeries (Fin 1) K) - MvPowerSeries.C c := by
    refine MvPowerSeries.X_dvd_iff.2 fun m hm ↦ ?_
    obtain rfl : m = 0 := Finsupp.ext fun i ↦ by simpa [Subsingleton.elim i 0] using hm
    simp [c]
  obtain ⟨ρ, hρ, hfg⟩ := mem_washnitzerAlgebra.1
    (sub_mem f.property (C_mem_washnitzerAlgebra c) :
      (f : MvPowerSeries (Fin 1) K) - MvPowerSeries.C c ∈ washnitzerAlgebra (Fin 1) K)
  have hgW : g ∈ washnitzerAlgebra (Fin 1) K :=
    mem_washnitzerAlgebra.2
      ⟨ρ, hρ, (MvPowerSeries.isRestricted_X_mul_iff (by positivity)).1 (hg ▸ hfg)⟩
  refine ⟨c, 2, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  refine ⟨⟨g, hgW⟩ ^ 2, Subtype.ext ?_⟩
  simp [MvPowerSeries.algebraMap_apply, hg, mul_pow]

omit [CompleteSpace K] in
/-- The class of `X` in `K⟨X⟩† ⧸ (X ^ 2)` is nonzero: `X ^ 2` does not divide `X` even among power
series. -/
private theorem mk_X_ne_zero_quotient_X_sq :
    Ideal.Quotient.mk (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2})
      (washnitzerAlgebra.X (Fin 1) K 0) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨f, hf⟩
  have hdvd : (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) K) ^ 2 ∣ MvPowerSeries.X 0 :=
    ⟨f, by simpa using congrArg Subtype.val hf⟩
  simpa using MvPowerSeries.X_pow_dvd_iff.1 hdvd (Finsupp.single 0 1) (by simp)

/-- **The special fibre of `K⟨X⟩† ⧸ (X ^ 2)` is smooth**: it is the residue field, since the
nilpotent `X` is divisible in the integral subring by every scalar of norm less than one and so
vanishes in the special fibre. Nevertheless `K⟨X⟩† ⧸ (X ^ 2)` is not of MW-type
(`not_isMWType_of_algEquiv_quotient_X_sq`), so the regularity condition in `IsMWType` is not
implied by smoothness of the special fibre. Stated for any dagger algebra `A` isomorphic to
`K⟨X⟩† ⧸ (X ^ 2)`. -/
theorem smooth_specialFiber_of_algEquiv_quotient_X_sq
    (e : A ≃ₐ[K] washnitzerAlgebra (Fin 1) K ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}) :
    Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
      (specialFiber K A) := by
  have : Nontrivial A := ⟨⟨_, 0, (map_ne_zero_iff _ e.symm.injective).2 mk_X_ne_zero_quotient_X_sq⟩⟩
  have : Algebra.Smooth (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K))
      (Subring.unitClosedBall K ⧸ maximalIdeal (Subring.unitClosedBall K)) := {}
  refine .of_equiv (AlgEquiv.ofBijective (Algebra.ofId _ _) (algebraMap_specialFiber_bijective
    fun a ↦ ?_))
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_algebraMap_quotient_X_sq (e a)
  exact ⟨c, by simpa using hc.map e.symm⟩

omit [CompleteSpace K] in
/-- **`K⟨X⟩† ⧸ (X ^ 2)` is not of MW-type**: it is not reduced, since the class of `X` is a nonzero
nilpotent. Its special fibre is smooth (`smooth_specialFiber_of_algEquiv_quotient_X_sq`). Stated
for any dagger algebra `A` isomorphic to `K⟨X⟩† ⧸ (X ^ 2)`. -/
theorem not_isMWType_of_algEquiv_quotient_X_sq
    (e : A ≃ₐ[K] washnitzerAlgebra (Fin 1) K ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}) :
    ¬ IsMWType K A := by
  intro h
  have := h.isReduced
  have hX : IsNilpotent (Ideal.Quotient.mk (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2})
      (washnitzerAlgebra.X (Fin 1) K 0)) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hnil := hX.map e.symm
  exact mk_X_ne_zero_quotient_X_sq ((map_eq_zero_iff _ e.symm.injective).1 hnil.eq_zero)

/-- **`K⟨X⟩†[Y] ⧸ (Y ^ n - π)` is not of MW-type** for a generator `π` of the maximal ideal of `K°`
and `n ≥ 2`: the class of `Y` is an `n`-th root of `π` (`not_isMWType_of_pow_eq`), so the special
fibre is not reduced. This dagger algebra (`TauCeti.Dagger.IsDaggerAlgebra.adjoinRoot`) is
`K(π ^ (1 / n))⟨X⟩†`, finite over `K⟨X⟩†`; for one variable and `n = 2` it is `K(√π)⟨X⟩†`. Stated
for any dagger algebra `A` isomorphic to `K⟨X⟩†[Y] ⧸ (Y ^ n - π)`. -/
theorem not_isMWType_of_algEquiv_adjoinRoot_X_pow_sub_C {σ : Type*} {π : Subring.unitClosedBall K}
    (hπ : maximalIdeal (Subring.unitClosedBall K) = Ideal.span {π}) {n : ℕ} (hn : 2 ≤ n)
    (e : A ≃ₐ[K] AdjoinRoot (Polynomial.X ^ n -
      Polynomial.C (algebraMap K (washnitzerAlgebra σ K) π))) :
    ¬ IsMWType K A := by
  have hm := Polynomial.monic_X_pow_sub_C
    (algebraMap K (washnitzerAlgebra σ K) π) (n := n) (by omega)
  have : Nontrivial (AdjoinRoot (Polynomial.X ^ n -
      Polynomial.C (algebraMap K (washnitzerAlgebra σ K) π))) :=
    (AdjoinRoot.nontrivial_iff_of_monic hm).2 (by
      rw [Polynomial.degree_X_pow_sub_C (by omega)]
      exact_mod_cast (by omega : 0 < n))
  have : Nontrivial A := e.symm.injective.nontrivial
  refine not_isMWType_of_pow_eq hπ hn (t := e.symm (AdjoinRoot.root _)) ?_
  have hroot := AdjoinRoot.eval₂_root (Polynomial.X ^ n -
    Polynomial.C (algebraMap K (washnitzerAlgebra σ K) π))
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hroot
  rw [← AdjoinRoot.algebraMap_eq] at hroot
  rw [← map_pow, hroot, IsScalarTower.algebraMap_apply _ K A π, ← e.symm.commutes]
  exact congrArg e.symm (IsScalarTower.algebraMap_apply K (washnitzerAlgebra σ K) _ _).symm

end TauCeti.Dagger
