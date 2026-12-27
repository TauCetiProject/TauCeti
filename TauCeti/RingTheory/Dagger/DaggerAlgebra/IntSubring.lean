/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Map
public import TauCeti.Topology.Algebra.Nonarchimedean.Quotient

import TauCeti.RingTheory.Affinoid.PowerBounded

/-!
# The integral subring of a dagger algebra

Let `K` be a complete nontrivially normed ultrametric field and `A` a `K`-dagger algebra, with
completion map `τ : A → Â` into its affinoid completion `Â = T_n ⧸ I T_n`. The *integral subring*

```text
A^int = τ⁻¹(Â°) = {a ∈ A | |a|sup ≤ 1}
```

is the preimage of the power-bounded subring `Â°` of `Â`. Since `τ` preserves the supremum seminorm
(`TauCeti.Dagger.supSeminorm_toCompletion`) and the power-bounded elements of an affinoid algebra
are those of supremum seminorm at most one, it is also the unit ball of the supremum seminorm of
`A`. It is the integral model of `A` from which the reduction of a dagger algebra of
Monsky–Washnitzer type is formed, and it plays for `A` the role that `Â°` plays for `Â`.

Because a morphism of dagger algebras contracts the supremum seminorm, every `K`-algebra
homomorphism `A → B` maps `A^int` into `B^int`, with no continuity hypothesis. For the
Monsky–Washnitzer algebra `W = K⟨X⟩†` itself, the supremum seminorm is the Gauss norm, so `W^int` is
the Gauss unit ball of `W`, which is also the ring of power-bounded elements of `W`. Elements of
supremum seminorm `< 1` lie in the Jacobson radical of `A^int`: if `|a|sup < 1` then `1 - a` is a
unit of `A` whose inverse again has supremum seminorm at most one.

## Main definitions

* `TauCeti.Dagger.intSubring K A`: the integral subring `A^int = τ⁻¹(Â°)` of a dagger algebra.
* `TauCeti.Dagger.intSubalgebra K A`: the same ring as a subalgebra over the unit ball `K°` of `K`.
* `TauCeti.Dagger.intUnitBallIdeal K A`: the open unit ball ideal `{a ∈ A^int | |a|sup < 1}`,
  which is radical (`TauCeti.Dagger.isRadical_intUnitBallIdeal`); the quotient by it is the
  reduction of `A`.
* `AlgEquiv.mapIntSubalgebra`: the isomorphism of integral subalgebras induced by an isomorphism
  of dagger algebras.

## Main results

* `TauCeti.Dagger.mem_intSubring_iff_supSeminorm_le_one`, `TauCeti.Dagger.coe_intSubring`:
  `A^int = {a | |a|sup ≤ 1}`, and `TauCeti.Dagger.intSubring_eq_comap`,
  `TauCeti.Dagger.mem_intSubring_iff_isPowerBounded_toCompletion`: `A^int = τ⁻¹(Â°)`.
* `TauCeti.Dagger.algebraMap_mem_intSubring`, `TauCeti.Dagger.algebraMap_mem_intSubring_iff`: a
  scalar lies in `A^int` iff it lies in `K°` (the converse for `A ≠ 0`), and
  `TauCeti.Dagger.mem_intSubring_of_isNilpotent`: nilpotents lie in `A^int`. The forward inclusion
  and the nilpotent case need no completeness of `K`.
* `AlgHom.map_mem_intSubring`, `AlgEquiv.map_intSubring`: functoriality of `A^int` along
  arbitrary morphisms of dagger algebras.
* `TauCeti.Dagger.washnitzerAlgebra.mem_intSubring_iff_norm_le_one`: `W^int` is the Gauss unit
  ball.
* `TauCeti.Dagger.intSubring.isUnit_one_sub_of_supSeminorm_lt_one`,
  `TauCeti.Dagger.intSubring.mem_jacobson_of_supSeminorm_lt_one`: elements of supremum seminorm
  `< 1` lie in the Jacobson radical of `A^int`.

That `A^int` is also the ring of power-bounded elements of `A` for every topology induced from
`Â` is `TauCeti.Dagger.intSubring_eq_powerBoundedSubring_of_isInducing`, specialised to the
canonical residue norm (`TauCeti.Dagger.intSubring_eq_powerBoundedSubring`) and to the Gauss norm
of `W` (`TauCeti.Dagger.washnitzerAlgebra.intSubring_eq_powerBoundedSubring`), proved alongside
the other topological statements in `TauCeti.RingTheory.Dagger.DaggerAlgebra.Continuity`. The
identification of `W^int` with the integral Monsky–Washnitzer algebra `K°⟨X⟩†` is in
`TauCeti.RingTheory.Dagger.IntegralWashnitzer.IntSubring`.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §1.2.
* K. Kedlaya, *Finiteness of rigid cohomology with coefficients*, Duke Math. J. 134 (2006),
  §3.2.
-/

public section

namespace TauCeti.Dagger

open _root_.MvPowerSeries

section Defs

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {A : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

variable (K A) in
/-- The **integral subring** `A^int = τ⁻¹(Â°)` of a dagger algebra `A`: the preimage under the
completion map `τ : A → Â` of the power-bounded subring of the affinoid completion `Â`.
Equivalently (`mem_intSubring_iff_supSeminorm_le_one`) it is the unit ball `{a | |a|sup ≤ 1}` of
the supremum seminorm. -/
noncomputable def intSubring : Subring A :=
  (Huber.powerBoundedSubring (completion K A)).comap (toCompletion K A : A →+* completion K A)

variable (K A) in
/-- **`A^int = τ⁻¹(Â°)` as subrings**: the integral subring is the preimage of the power-bounded
subring of the affinoid completion under the completion map. The body of `intSubring` is not
exposed, so this is how other modules rewrite the bundled subring. -/
theorem intSubring_eq_comap :
    intSubring K A = (Huber.powerBoundedSubring (completion K A)).comap
      (toCompletion K A : A →+* completion K A) := by
  rw [intSubring]

/-- **`A^int = τ⁻¹(Â°)`**: an element of a dagger algebra lies in the integral subring iff its
image in the affinoid completion `Â` is power-bounded. -/
theorem mem_intSubring_iff_isPowerBounded_toCompletion {a : A} :
    a ∈ intSubring K A ↔ Huber.IsPowerBounded (toCompletion K A a) := by
  rw [intSubring_eq_comap, Subring.mem_comap, Huber.mem_powerBoundedSubring,
    AlgHom.coe_toRingHom]

/-- A scalar of norm at most one lies in the integral subring: its image in the Tate algebra has
Gauss norm at most one, so it is power-bounded there and hence in the quotient `Â`. -/
theorem algebraMap_mem_intSubring {c : K} (hc : ‖c‖ ≤ 1) : algebraMap K A c ∈ intSubring K A := by
  rw [mem_intSubring_iff_isPowerBounded_toCompletion, AlgHom.commutes]
  exact (Huber.IsPowerBounded.of_norm_le_one
    (by rwa [MvPowerSeries.norm_algebraMap_isRestrictedSubring])).quotientMk _

/-- Nilpotent elements of a dagger algebra lie in its integral subring: their images in `Â` are
nilpotent, hence topologically nilpotent and so power-bounded. -/
theorem mem_intSubring_of_isNilpotent {a : A} (ha : IsNilpotent a) : a ∈ intSubring K A :=
  mem_intSubring_iff_isPowerBounded_toCompletion.mpr <|
    Huber.IsPowerBounded.of_isTopologicallyNilpotent (ha.map _).isTopologicallyNilpotent

variable (K A) in
/-- The integral subring `A^int` as a `K°`-subalgebra of `A`, for the unit ball
`K° = Subring.unitClosedBall K`: scalars of norm at most one lie in `A^int`
(`algebraMap_mem_intSubring`). Its fibre over the residue field of `K°` is the special fibre of
`A`. -/
noncomputable def intSubalgebra : Subalgebra (Subring.unitClosedBall K) A where
  __ := (intSubring K A).toSubsemiring
  algebraMap_mem' c := algebraMap_mem_intSubring (Subring.mem_unitClosedBall.1 c.property)

variable (K A) in
/-- The integral subalgebra has the integral subring as underlying subring. -/
@[simp]
theorem intSubalgebra_toSubring : (intSubalgebra K A).toSubring = intSubring K A :=
  (rfl)

/-- Membership in the integral subalgebra is membership in the integral subring. -/
@[simp]
theorem mem_intSubalgebra {a : A} : a ∈ intSubalgebra K A ↔ a ∈ intSubring K A :=
  Iff.rfl

end Defs

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

/-- **The integral subring is the unit ball of the supremum seminorm**: `a ∈ A^int` iff
`|a|sup ≤ 1`. -/
@[simp]
theorem mem_intSubring_iff_supSeminorm_le_one {a : A} :
    a ∈ intSubring K A ↔ supSeminorm K a ≤ 1 := by
  rw [mem_intSubring_iff_isPowerBounded_toCompletion,
    IsAffinoidAlgebra.isPowerBounded_iff_supSeminorm_le_one (K := K) (A := completion K A)
      isAffinoidAlgebra_completion, supSeminorm_toCompletion]

/-- As a set, the integral subring is the unit ball `{a | |a|sup ≤ 1}` of the supremum
seminorm. -/
@[simp]
theorem coe_intSubring : (intSubring K A : Set A) = {a | supSeminorm K a ≤ 1} :=
  Set.ext fun _ ↦ mem_intSubring_iff_supSeminorm_le_one

/-- In a nonzero dagger algebra, a scalar lies in the integral subring iff it has norm at most
one. -/
theorem algebraMap_mem_intSubring_iff [Nontrivial A] {c : K} :
    algebraMap K A c ∈ intSubring K A ↔ ‖c‖ ≤ 1 := by
  rw [mem_intSubring_iff_supSeminorm_le_one, supSeminorm_algebraMap]

/-- **Inverting `1 - a` in the integral subring.** If `|a|sup < 1`, then `1 - a` is a unit of
`A^int`: at every classical point `|1 - a| = 1`, so the inverse of `1 - a` in `A` again has supremum
seminorm at most one. -/
theorem intSubring.isUnit_one_sub_of_supSeminorm_lt_one {a : intSubring K A}
    (ha : supSeminorm K (a : A) < 1) : IsUnit (1 - a) := by
  have hA := isAffinoidAlgebra_completion (K := K) (A := A)
  obtain ⟨u, hu⟩ := IsDaggerAlgebra.isUnit_one_sub_of_supSeminorm_lt_one ha
  -- `τ(u⁻¹) = τ(u)⁻¹` is power-bounded since `|τ(1 - a)(x)| = 1` at every classical point.
  have hinv : ((u⁻¹ : Aˣ) : A) ∈ intSubring K A := by
    rw [mem_intSubring_iff_isPowerBounded_toCompletion, ← Ring.inverse_unit u,
      u.isUnit.map_ringInverse (toCompletion K A)]
    refine ((IsAffinoidAlgebra.isUnit_and_isPowerBounded_inverse_iff (K := K)
      (A := completion K A) hA).mpr fun x ↦ ?_).2
    have hlt : pointNorm K x (-toCompletion K A a) < pointNorm K x 1 := by
      rw [MaximalSpectrum.pointNorm_neg, pointNorm_one]
      exact (hA.pointNorm_le_supSeminorm x _).trans_lt (by rwa [supSeminorm_toCompletion])
    rw [hu, map_sub, map_one, sub_eq_add_neg, IsNonarchimedean.add_eq_left_of_lt
      (MaximalSpectrum.pointNorm_neg x) hlt (hA.pointNorm_add_le x), pointNorm_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [← hu]

/-- **Elements of supremum seminorm `< 1` lie in the Jacobson radical of the integral
subring.** -/
theorem intSubring.mem_jacobson_of_supSeminorm_lt_one {a : intSubring K A}
    (ha : supSeminorm K (a : A) < 1) : a ∈ Ring.jacobson (intSubring K A) := by
  refine Ring.mem_jacobson_iff.mpr fun y ↦ ?_
  have h : supSeminorm K ((-(a * y) : intSubring K A) : A) < 1 := by
    rw [Subring.coe_neg, supSeminorm_neg, Subring.coe_mul]
    refine (IsDaggerAlgebra.supSeminorm_mul_le _ _).trans_lt ?_
    exact (mul_le_of_le_one_right (supSeminorm_nonneg _)
      (mem_intSubring_iff_supSeminorm_le_one.mp y.property)).trans_lt ha
  simpa [add_comm] using intSubring.isUnit_one_sub_of_supSeminorm_lt_one h

variable (K A) in
/-- The **open unit ball ideal** `{a ∈ A^int | |a|sup < 1}` of the integral subalgebra `A^int` of a
dagger algebra `A`. For the residue-norm topology on `A` these are the topologically nilpotent
elements of `A^int`
(`TauCeti.Dagger.IsDaggerAlgebra.isTopologicallyNilpotent_iff_supSeminorm_lt_one`), so the
quotient `A^int ⧸ {|·|sup < 1}` is the reduction `Ã = A° ⧸ A°°` of `A`; it is reduced
(`isRadical_intUnitBallIdeal`). -/
noncomputable def intUnitBallIdeal : Ideal (intSubalgebra K A) where
  carrier := {a | supSeminorm K (a : A) < 1}
  add_mem' {a b} ha hb := by
    simpa using (IsDaggerAlgebra.supSeminorm_add_le (a : A) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simpa using (IsDaggerAlgebra.supSeminorm_mul_le (c : A) a).trans_lt
      ((mul_le_of_le_one_left (supSeminorm_nonneg _) (mem_intSubring_iff_supSeminorm_le_one.1
        (mem_intSubalgebra.1 c.property))).trans_lt ha)

/-- An element of `A^int` lies in the open unit ball ideal iff its supremum seminorm is less
than one. -/
@[simp]
theorem mem_intUnitBallIdeal {a : intSubalgebra K A} :
    a ∈ intUnitBallIdeal K A ↔ supSeminorm K (a : A) < 1 :=
  Iff.rfl

variable (K A) in
/-- **The open unit ball ideal of `A^int` is radical**, since the supremum seminorm is
power-multiplicative: `|a ^ n|sup = |a|sup ^ n`. -/
theorem isRadical_intUnitBallIdeal : (intUnitBallIdeal K A).IsRadical := by
  rintro a ⟨n, hn⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hn
    exact hn ▸ Submodule.mem_top
  · rw [mem_intUnitBallIdeal, SubmonoidClass.coe_pow, supSeminorm_pow _ hn0] at hn
    exact (pow_lt_one_iff_of_nonneg (supSeminorm_nonneg _) hn0).1 hn

/-- The reduction `A^int ⧸ {|·|sup < 1}` of a dagger algebra is reduced. -/
instance : IsReduced (intSubalgebra K A ⧸ intUnitBallIdeal K A) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (isRadical_intUnitBallIdeal K A)

namespace washnitzerAlgebra

variable {σ : Type*} [Finite σ]

/-- **The integral subring of `W = K⟨X⟩†` is its Gauss unit ball**, since on `W` the supremum
seminorm is the Gauss norm. -/
theorem mem_intSubring_iff_norm_le_one {f : washnitzerAlgebra σ K} :
    f ∈ intSubring K (washnitzerAlgebra σ K) ↔ ‖f‖ ≤ 1 := by
  rw [mem_intSubring_iff_supSeminorm_le_one, supSeminorm_eq_norm]

end washnitzerAlgebra

end TauCeti.Dagger

namespace AlgHom

open TauCeti TauCeti.Dagger

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

/-- **Morphisms of dagger algebras preserve integral subrings**: every `K`-algebra homomorphism
`φ : A → B` of dagger algebras maps `A^int` into `B^int`. -/
theorem map_mem_intSubring (φ : A →ₐ[K] B) {a : A} (ha : a ∈ intSubring K A) :
    φ a ∈ intSubring K B := by
  rw [mem_intSubring_iff_supSeminorm_le_one] at ha ⊢
  exact (φ.supSeminorm_map_le_of_isDaggerAlgebra a).trans ha

end AlgHom

namespace AlgEquiv

open TauCeti TauCeti.Dagger

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

/-- An isomorphism of dagger algebras carries the integral subring onto the integral subring. -/
@[simp]
theorem map_intSubring (e : A ≃ₐ[K] B) : (intSubring K A).map (e : A →+* B) = intSubring K B := by
  ext b
  rw [← e.toRingEquiv_toRingHom, Subring.mem_map_equiv, AlgEquiv.toRingEquiv_symm,
    AlgEquiv.coe_toRingEquiv, mem_intSubring_iff_supSeminorm_le_one,
    mem_intSubring_iff_supSeminorm_le_one, e.symm.supSeminorm_eq]

/-- An isomorphism of dagger algebras carries the integral subalgebra onto the integral
subalgebra. -/
@[simp]
theorem map_intSubalgebra (e : A ≃ₐ[K] B) :
    (intSubalgebra K A).map ((e : A →ₐ[K] B).restrictScalars (Subring.unitClosedBall K)) =
      intSubalgebra K B := by
  ext b
  rw [Subalgebra.mem_map, mem_intSubalgebra, ← e.map_intSubring, Subring.mem_map]
  simp

/-- The isomorphism `A^int ≃ B^int` of integral subalgebras induced by an isomorphism of dagger
algebras `A ≃ B`. -/
noncomputable def mapIntSubalgebra (e : A ≃ₐ[K] B) :
    intSubalgebra K A ≃ₐ[Subring.unitClosedBall K] intSubalgebra K B :=
  ((e.restrictScalars (Subring.unitClosedBall K)).subalgebraMap (intSubalgebra K A)).trans
    (Subalgebra.equivOfEq _ _ e.map_intSubalgebra)

/-- The isomorphism of integral subalgebras induced by `e` is `e` on elements. -/
@[simp]
theorem coe_mapIntSubalgebra_apply (e : A ≃ₐ[K] B) (a : intSubalgebra K A) :
    (e.mapIntSubalgebra a : B) = e a :=
  (rfl)

end AlgEquiv
