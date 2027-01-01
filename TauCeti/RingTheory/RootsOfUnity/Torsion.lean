/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.GroupTheory.Exponent
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The group of all roots of unity

Let `M` be a commutative monoid and `μ(M) = CommGroup.torsion Mˣ` the group of its roots of unity.
The elements of `μ(M)` killed by `n` are the `n`-th roots of unity.

Suppose that `μ(M)` is finite, of order `w`. Then `n ∣ w` whenever `M` has a primitive `n`-th root
of unity with `n ≠ 0`. When `M` is a domain, `μ(M)` is the cyclic group `μ_w(M)`
(`Subgroup.eq_rootsOfUnity_natCard`), so `M` has enough `w`-th roots of unity.

If `ζ` generates the finite torsion subgroup of a commutative group `G`, of order `w`, then for
every `n ∣ w` the class of `ζ` modulo `n`-th powers has order `n`: if `ζ ^ k` is an `n`-th power in
`G`, then `n ∣ k`. For `G = Mˣ` this applies to a generator of `μ(M)`.

Nonarchimedean local fields have finitely many roots of unity, and for them `w` is the degree of
the full norm-residue symbol, which these facts make surjective.

In a domain with enough `n`-th roots of unity, the subgroup of `μ(R)` killed by `n` has order `n`,
and a finite subgroup of `μ(R)` contains it exactly when `n` divides the order of the subgroup.

A character `G → Rˣ` with values in a domain `R` has finite order exactly when it takes only
finitely many values, since `R` has finitely many `n`-th roots of unity for each `n ≠ 0`.

## Main results

* `MonoidHom.isOfFinOrder_iff_finite_range`: a character with values in a domain has finite order
  exactly when its image is finite.
* `TauCeti.nsmul_eq_zero_iff_toMul_mem_rootsOfUnity`: in the group of all roots of unity of `M`,
  written additively, the elements killed by `n` are the `n`-th roots of unity.
* `TauCeti.rootsOfUnityEquivTorsionBy`: for `n ≠ 0`, this is an isomorphism of the group of `n`-th
  roots of unity with the `n`-torsion of the group of all roots of unity.
* `IsPrimitiveRoot.dvd_natCard_torsion_units`: if `M` has a primitive `n`-th root of unity with
  `n ≠ 0`, then `n ∣ #μ(M)`.
* `TauCeti.hasEnoughRootsOfUnity_natCard_torsion_units`: a domain with finitely many roots of
  unity has enough `#μ(R)`-th roots of unity.
* `IsPrimitiveRoot.natCast_dvd_of_pow_eq_zpow`: if `ζ` generates the finite torsion subgroup of a
  commutative group, of order `w`, `n ∣ w` and `y ^ n = ζ ^ k`, then `n ∣ k`.
* `TauCeti.torsionBy_addOrderOf_eq_span`: in a domain, the roots of unity killed by the order of `x`
  are the powers of `x`.
* `TauCeti.natCard_torsionBy_torsion_units`: with enough `n`-th roots of unity, `n` roots of unity
  are killed by `n`.
* `TauCeti.torsionBy_le_iff_dvd_natCard`: in a domain with enough `n`-th roots of unity, a finite
  group of roots of unity contains the `n`-th roots of unity exactly when `n` divides its order.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, proof of Theorem 6.2.4.
-/

public section

/-- **A character with values in a domain has finite order exactly when its image is finite.** -/
theorem MonoidHom.isOfFinOrder_iff_finite_range {G R : Type*} [MulOneClass G] [CommRing R]
    [IsDomain R] (f : G →* Rˣ) : IsOfFinOrder f ↔ (Set.range f).Finite := by
  refine ⟨fun h ↦ ?_, .of_finite_range⟩
  obtain ⟨n, hn, h⟩ := f.isOfFinOrder_iff_exists_pow_apply_eq_one.1 h
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (rootsOfUnity n R) := inferInstance
  exact (Set.finite_coe_iff.1 this).subset
    (Set.range_subset_iff.2 fun x ↦ (mem_rootsOfUnity _ _).2 (h x))

namespace IsPrimitiveRoot

/-- If `M` has a primitive `n`-th root of unity with `n ≠ 0`, then `n` divides the number `#μ(M)` of
roots of unity of `M`. -/
theorem dvd_natCard_torsion_units {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) : n ∣ Nat.card (CommGroup.torsion Mˣ) := by
  have hu := hζ.isUnit_unit (NeZero.ne n)
  rw [hu.eq_orderOf]
  exact Subgroup.orderOf_dvd_natCard _ <|
    (CommGroup.mem_torsion _).2 (hu.isOfFinOrder (NeZero.ne n))

variable {G : Type*} [CommGroup G] [Finite (CommGroup.torsion G)]

/-- **A generator of the torsion is not a power.** If `ζ` generates the finite torsion subgroup of a
commutative group `G`, of order `w`, and `n ∣ w`, then `ζ ^ k` is an `n`-th power in `G` only if
`n ∣ k`: the class of `ζ` modulo `n`-th powers has order `n`. -/
theorem natCast_dvd_of_pow_eq_zpow {ζ : G}
    (hζ : IsPrimitiveRoot ζ (Nat.card (CommGroup.torsion G))) {n : ℕ}
    (hn : n ∣ Nat.card (CommGroup.torsion G)) {y : G} {k : ℤ} (h : y ^ n = ζ ^ k) :
    (n : ℤ) ∣ k := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.card_pos.ne' (zero_dvd_iff.1 hn)
  have hfin : IsOfFinOrder ζ := hζ.isOfFinOrder Nat.card_pos.ne'
  -- `ζ` generates the torsion subgroup, which contains `y` as `y ^ n = ζ ^ k` has finite order.
  have hzpowers : Subgroup.zpowers ζ = CommGroup.torsion G :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hfin)
      (by rw [Nat.card_zpowers, ← hζ.eq_orderOf])
  have hy : y ∈ Subgroup.zpowers ζ := by
    rw [hzpowers, CommGroup.mem_torsion]
    exact IsOfFinOrder.of_pow (h ▸ hfin.zpow) hn0
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  rw [← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq, ← hζ.eq_orderOf] at h
  simpa using dvd_add ((Int.natCast_dvd_natCast.2 hn).trans h.dvd) (dvd_mul_left (n : ℤ) j)

/-- A primitive `n`-th root of unity with `n ≠ 0`, as an element of order `n` of the group of all
roots of unity, written additively. -/
theorem exists_addOrderOf_eq {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ} [NeZero n]
    (hζ : IsPrimitiveRoot ζ n) :
    ∃ x : Additive (CommGroup.torsion Mˣ), ((x.toMul : Mˣ) : M) = ζ ∧ addOrderOf x = n := by
  have hu := hζ.isUnit_unit (NeZero.ne n)
  refine ⟨.ofMul ⟨_, (CommGroup.mem_torsion _).2 (hu.isOfFinOrder (NeZero.ne n))⟩, by simp, ?_⟩
  rw [addOrderOf_ofMul_eq_orderOf, Subgroup.orderOf_mk, ← hu.eq_orderOf]

end IsPrimitiveRoot

namespace TauCeti

/-- In the group of all roots of unity of a commutative monoid `M`, written additively, the elements
killed by `n` are the `n`-th roots of unity. -/
theorem nsmul_eq_zero_iff_toMul_mem_rootsOfUnity {M : Type*} [CommMonoid M] {n : ℕ}
    {x : Additive (CommGroup.torsion Mˣ)} :
    n • x = 0 ↔ (x.toMul : Mˣ) ∈ rootsOfUnity n M := by
  rw [mem_rootsOfUnity, ← Subgroup.coe_pow, OneMemClass.coe_eq_one, ← toMul_nsmul, toMul_eq_one]

/-- **The `n`-th roots of unity are the `n`-torsion of the group of all roots of unity**, written
additively, for `n ≠ 0`. -/
def rootsOfUnityEquivTorsionBy (M : Type*) [CommMonoid M] (n : ℕ) [NeZero n] :
    Additive (rootsOfUnity n M) ≃+
      Submodule.torsionBy ℤ (Additive (CommGroup.torsion Mˣ)) n where
  toFun ζ := ⟨.ofMul ⟨ζ.toMul, (CommGroup.mem_torsion _).2 <| isOfFinOrder_iff_pow_eq_one.2
      ⟨n, NeZero.pos n, (mem_rootsOfUnity _ _).1 ζ.toMul.property⟩⟩, by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul, nsmul_eq_zero_iff_toMul_mem_rootsOfUnity]
    exact ζ.toMul.property⟩
  invFun x := .ofMul ⟨(x : Additive (CommGroup.torsion Mˣ)).toMul,
    nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1 <| by
      rw [← natCast_zsmul, Submodule.smul_coe_torsionBy]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The identification of the `n`-th roots of unity with the `n`-torsion of the group of all roots
of unity does not change the underlying unit. -/
@[simp]
theorem coe_toMul_rootsOfUnityEquivTorsionBy {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n]
    (ζ : Additive (rootsOfUnity n M)) :
    (((rootsOfUnityEquivTorsionBy M n ζ : Additive (CommGroup.torsion Mˣ)).toMul :
      CommGroup.torsion Mˣ) : Mˣ) = ζ.toMul :=
  (rfl)

/-- The inverse of `rootsOfUnityEquivTorsionBy` does not change the underlying unit. -/
@[simp]
theorem coe_toMul_rootsOfUnityEquivTorsionBy_symm {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n]
    (x : Submodule.torsionBy ℤ (Additive (CommGroup.torsion Mˣ)) n) :
    (((rootsOfUnityEquivTorsionBy M n).symm x).toMul : Mˣ) =
      (x : Additive (CommGroup.torsion Mˣ)).toMul :=
  (rfl)

/-- In a commutative monoid with enough `n`-th roots of unity, exactly `n` elements of the group of
all roots of unity, written additively, are killed by `n`. -/
theorem natCard_torsionBy_torsion_units (M : Type*) [CommMonoid M] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity M n] :
    Nat.card (Submodule.torsionBy ℤ (Additive (CommGroup.torsion Mˣ)) n) = n :=
  (Nat.card_congr (rootsOfUnityEquivTorsionBy M n).symm.toEquiv).trans <|
    (Nat.card_congr Additive.toMul).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity M n)

/-- A domain with finitely many roots of unity has enough `w`-th roots of unity for their number
`w = #μ(R)`: the finite group `μ(R)` of roots of unity is cyclic. -/
instance hasEnoughRootsOfUnity_natCard_torsion_units (R : Type*) [CommRing R] [IsDomain R]
    [Finite (CommGroup.torsion Rˣ)] : HasEnoughRootsOfUnity R (Nat.card (CommGroup.torsion Rˣ)) :=
  .of_card_le (by rw [← (CommGroup.torsion Rˣ).eq_rootsOfUnity_natCard])

section TorsionBy

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In the group of all roots of unity of a domain, written additively, the elements killed by the
order of `x` are the multiples of `x`. -/
theorem torsionBy_addOrderOf_eq_span (x : Additive (CommGroup.torsion Rˣ)) :
    Submodule.torsionBy ℤ (Additive (CommGroup.torsion Rˣ)) (addOrderOf x) = ℤ ∙ x := by
  have hord : orderOf (x.toMul : Rˣ) = addOrderOf x := by
    rw [Subgroup.orderOf_coe, ← addOrderOf_ofMul_eq_orderOf, ofMul_toMul]
  have : NeZero (addOrderOf x) :=
    ⟨hord ▸ (CommGroup.isOfFinOrder_coe_torsion x.toMul).orderOf_pos.ne'⟩
  have hprim : IsPrimitiveRoot (x.toMul : Rˣ) (addOrderOf x) := hord ▸ .orderOf _
  refine le_antisymm (fun y hy ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · rw [Submodule.mem_torsionBy_iff, natCast_zsmul, nsmul_eq_zero_iff_toMul_mem_rootsOfUnity,
      ← hprim.zpowers_eq] at hy
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hy
    refine Submodule.mem_span_singleton.2 ⟨k, Additive.toMul.injective (Subtype.ext ?_)⟩
    simpa using hk
  · rw [Submodule.mem_torsionBy_iff, natCast_zsmul, addOrderOf_nsmul_eq_zero]

/-- In the group of all roots of unity of a domain, written additively, the number of elements
killed by the order of `x` is that order. -/
theorem natCard_torsionBy_addOrderOf (x : Additive (CommGroup.torsion Rˣ)) :
    Nat.card (Submodule.torsionBy ℤ (Additive (CommGroup.torsion Rˣ)) (addOrderOf x)) =
      addOrderOf x := by
  rw [torsionBy_addOrderOf_eq_span, ← Nat.card_zmultiples]
  exact Nat.card_congr (.subtypeEquivRight fun y ↦ by
    rw [Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff])

/-- **A finite group of roots of unity contains the `n`-th roots of unity exactly when `n` divides
its order**, for a domain with enough `n`-th roots of unity. -/
theorem torsionBy_le_iff_dvd_natCard {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity R n]
    (H : Submodule ℤ (Additive (CommGroup.torsion Rˣ))) [Finite H] :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ H ↔ n ∣ Nat.card H := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← natCard_torsionBy_torsion_units R n]
    exact AddSubgroup.card_dvd_of_le (Submodule.toAddSubgroup_mono h)
  · -- The finite group `H` consists of all roots of unity of order dividing `#H`.
    let H' : Subgroup Rˣ := H.toAddSubgroup.toSubgroup'.map (CommGroup.torsion Rˣ).subtype
    let e : H ≃ H' := (Additive.toMul.subtypeEquiv fun y ↦ by
      rw [AddSubgroup.mem_toSubgroup', ofMul_toMul, Submodule.mem_toAddSubgroup]).trans
      (H.toAddSubgroup.toSubgroup'.equivMapOfInjective _
        (CommGroup.torsion Rˣ).subtype_injective).toEquiv
    have : Finite H' := .of_equiv _ e
    have hx' : (x.toMul : Rˣ) ∈ H' := by
      rw [H'.eq_rootsOfUnity_natCard, ← Nat.card_congr e]
      refine rootsOfUnity_le_of_dvd h (nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1 ?_)
      rwa [Submodule.mem_torsionBy_iff, natCast_zsmul] at hx
    rwa [← Subgroup.coe_subtype, Subgroup.mem_map_iff_mem (CommGroup.torsion Rˣ).subtype_injective,
      AddSubgroup.mem_toSubgroup', ofMul_toMul, Submodule.mem_toAddSubgroup] at hx'

end TorsionBy

end TauCeti
