/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.Algebra.Ring.Units
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The Jacobson radical of a ring, elementwise

`Ring.jacobson R` is the intersection of the maximal left ideals of `R`. This file records the
elementwise description of that ideal over a ring that is not assumed commutative: `x` lies in the
radical exactly when `1 + y * x` is a unit for every `y`, equivalently when `1 + x * y` is a unit
for every `y`. Mathlib proves the statement only over a commutative ring
(`Ring.mem_jacobson_iff`); the content of the noncommutative version is that membership in the
radical only supplies a *left* inverse for `1 + y * x`, so the argument has to promote that left
inverse to a two-sided one.

The two descriptions differ only by the swap `TauCeti.isUnit_one_add_mul_comm`, and that is the
mechanism behind the left-right symmetry of the radical, proved in
`TauCeti/RingTheory/Jacobson/MulOpposite.lean`.

## Main results

* `TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left` and
  `TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right`: the two elementwise descriptions of
  the Jacobson radical of a ring.
* `TauCeti.Ring.isUnit_add_iff_of_mem_jacobson`: adding an element of the radical does not change
  whether an element is a unit.
* `TauCeti.Ring.isUnit_sum_smul_pow_iff_of_mem_jacobson`: a sum of powers of a radical element
  with coefficients on the left is a unit exactly when its constant term is a unit.
* `TauCeti.Ring.isUnit_one_sub_of_mem_jacobson`: `1 - x` is a unit for `x` in the radical.
* `TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson`: if a natural number `n` lies in the
  Jacobson radical, every natural number coprime to `n` is a unit.
* `TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul`: an element all of whose left multiples
  are nilpotent lies in the radical.
* `TauCeti.Ring.isLocalHom_of_ker_le_jacobson`: a surjective ring homomorphism whose kernel lies
  in the Jacobson radical is local.
* `TauCeti.Ring.ker_le_jacobson_of_isLocalHom`: conversely, the kernel of a local ring
  homomorphism lies in the Jacobson radical.
* `TauCeti.Ring.isLocalHom_mk_jacobson`: units lift modulo the Jacobson radical.
* `TauCeti.Ring.comap_jacobson_of_ker_le`: along a surjection whose kernel lies in the radical,
  the radical is the preimage of the radical of the target.
* `TauCeti.Ring.instNontrivialQuotientJacobson`: the quotient of a nontrivial ring by its Jacobson
  radical is nontrivial.
* `Ideal.subsingleton_of_le_jacobson`: a commutative ring is trivial if its quotient by some
  ideal in the Jacobson radical is.
* `Ideal.not_isUnit_quotient_mk_iff_of_mem_jacobson`: an element of the Jacobson radical maps
  to a nonunit in a quotient exactly when the defining ideal is proper.
* `Ideal.isUnit_one_sub_mul_of_le_jacobson`: `1 - r * s` is a unit when `r` or `s` lies in an
  ideal contained in the Jacobson radical.
* `Ring.isRadical_jacobson`: the Jacobson radical of a commutative ring is a radical ideal.

## References

* N. Jacobson, *Structure of Rings*, AMS Colloquium Publications 37 (1956), Chapter I.
-/

public section

namespace TauCeti

namespace Ring

variable {R : Type*} [Ring R]

/-- Membership in the Jacobson radical, unfolded: `x` lies in `Ring.jacobson R` exactly when
`1 + y * x` has a left inverse for every `y`.

This is `Ideal.mem_jacobson_iff` at the zero ideal, rearranged. Only a left inverse is available
at this stage; `TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left` upgrades it to a two-sided
one and is the form to use. -/
private theorem mem_jacobson_iff_forall_exists_mul_one_add_mul_eq_one {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, ∃ z : R, z * (1 + y * x) = 1 := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  refine forall_congr' fun y => exists_congr fun z => ?_
  have h : z * (1 + y * x) = z * y * x + z := by noncomm_ring
  rw [Ideal.mem_bot, sub_eq_zero, h]

/-- The Jacobson radical of a ring is `{x | ∀ y, IsUnit (1 + y * x)}`.

Mathlib's `Ring.mem_jacobson_iff` is this statement over a commutative ring. -/
theorem mem_jacobson_iff_isUnit_one_add_mul_left {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, IsUnit (1 + y * x) := by
  rw [mem_jacobson_iff_forall_exists_mul_one_add_mul_eq_one]
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · -- A left inverse `z` of `1 + y * x` is again of the form `1 + y' * x`, so it has a left
    -- inverse `w` in turn; then `w = w * (z * (1 + y * x)) = 1 + y * x`, which makes `z` a
    -- two-sided inverse of `1 + y * x`.
    obtain ⟨z, hz⟩ := h y
    have hexp : z * (1 + y * x) = z * y * x + z := by noncomm_ring
    have h1 : z * y * x + z = 1 := by rw [← hexp]; exact hz
    have hz' : 1 + -(z * y) * x = z := by
      have key : 1 + -(z * y) * x - z = 1 - (z * y * x + z) := by noncomm_ring
      rwa [h1, sub_self, sub_eq_zero] at key
    obtain ⟨w, hw⟩ := h (-(z * y))
    rw [hz'] at hw
    have hwz : w = 1 + y * x :=
      calc w = w * (z * (1 + y * x)) := by rw [hz, mul_one]
        _ = w * z * (1 + y * x) := by rw [mul_assoc]
        _ = 1 + y * x := by rw [hw, one_mul]
    exact ⟨⟨1 + y * x, z, by rw [← hwz]; exact hw, hz⟩, rfl⟩
  · obtain ⟨u, hu⟩ := h y
    exact ⟨↑u⁻¹, by rw [← hu]; exact u.inv_mul⟩

/-- The right-handed description of the Jacobson radical: it is also `{x | ∀ y, IsUnit (1 + x*y)}`.

This is where the left-right symmetry enters: the two descriptions differ only by the swap
`TauCeti.isUnit_one_add_mul_comm`. -/
theorem mem_jacobson_iff_isUnit_one_add_mul_right {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, IsUnit (1 + x * y) :=
  mem_jacobson_iff_isUnit_one_add_mul_left.trans
    (forall_congr' fun _ => isUnit_one_add_mul_comm)

/-- An element all of whose left multiples are nilpotent lies in the Jacobson radical. In
particular, a left ideal consisting of nilpotent elements lies in the radical. -/
theorem mem_jacobson_of_forall_isNilpotent_mul {x : R} (h : ∀ y : R, IsNilpotent (y * x)) :
    x ∈ Ring.jacobson R :=
  mem_jacobson_iff_isUnit_one_add_mul_left.2 fun y => (h y).isUnit_one_add

/-- Adding an element of the Jacobson radical does not change whether an element is a unit. -/
theorem isUnit_add_iff_of_mem_jacobson {a j : R} (hj : j ∈ Ring.jacobson R) :
    IsUnit (a + j) ↔ IsUnit a := by
  have key {a j : R} (hj : j ∈ Ring.jacobson R) (ha : IsUnit a) : IsUnit (a + j) := by
    obtain ⟨u, rfl⟩ := ha
    have he : (u : R) + j = u * (1 + ↑u⁻¹ * j) := by
      rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    rw [he]
    exact u.isUnit.mul (mem_jacobson_iff_isUnit_one_add_mul_left.1 hj _)
  refine ⟨fun h => ?_, key hj⟩
  simpa using key (neg_mem hj) h

/-- A finite sum of powers of an element of the Jacobson radical with coefficients on
the left is a unit exactly when its constant term is a unit in the ambient ring. -/
theorem isUnit_sum_smul_pow_iff_of_mem_jacobson
    {R A : Type*} [Ring A] [SMul R A] [IsScalarTower R A A]
    {t : A} (ht : t ∈ Ring.jacobson A) (c : ℕ → R) (n : ℕ) :
    IsUnit (∑ i ∈ Finset.range (n + 1), c i • t ^ i) ↔ IsUnit (c 0 • (1 : A)) := by
  rw [Finset.sum_range_succ', add_comm, pow_zero]
  apply isUnit_add_iff_of_mem_jacobson
  refine sum_mem fun i _ ↦ ?_
  rw [pow_succ, ← smul_mul_assoc]
  exact Ideal.mul_mem_left _ _ ht

/-- `1 - x` is a unit for every `x` in the Jacobson radical. -/
theorem isUnit_one_sub_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) : IsUnit (1 - x) := by
  rw [sub_eq_add_neg]
  exact (isUnit_add_iff_of_mem_jacobson (neg_mem hx)).2 isUnit_one

/-- If a natural number `n` lies in the Jacobson radical of a ring `R`, then every natural number
`m` coprime to `n` is a unit in `R`. -/
theorem isUnit_natCast_of_coprime_of_mem_jacobson {n m : ℕ}
    (hn : (n : R) ∈ Ring.jacobson R) (hm : n.Coprime m) : IsUnit (m : R) := by
  have hbez := congrArg (Int.cast : ℤ → R) (Nat.gcd_eq_gcd_ab n m)
  rw [hm.gcd_eq_one] at hbez
  push_cast at hbez
  have hunit : IsUnit ((m : R) * (Nat.gcdB n m : R)) := by
    have hmul : (m : R) * (Nat.gcdB n m : R) = 1 + (n : R) * -(Nat.gcdA n m : R) := by
      rw [mul_neg, eq_add_neg_iff_add_eq, add_comm, ← hbez]
    rw [hmul]
    exact mem_jacobson_iff_isUnit_one_add_mul_right.mp hn _
  exact ((Nat.cast_commute m _).isUnit_mul_iff.mp hunit).left

variable (R) in
/-- The quotient of a nontrivial ring by its Jacobson radical is nontrivial, the radical being
proper by `Ring.jacobson_lt_top`. -/
instance instNontrivialQuotientJacobson [Nontrivial R] :
    Nontrivial (R ⧸ Ring.jacobson R) :=
  Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top R).ne

/-- **Units lift along a surjection whose kernel lies in the Jacobson radical**: such a ring
homomorphism `f : R →+* S` is local. If `f (a * b) = 1` and `f (b * a) = 1`, then `a * b` and
`b * a` differ from `1` by elements of the radical, so they are units and `a` has a right and a left
inverse. Mathlib's `RingHom.isLocalHom_iff_ker_le_jacobson` is the commutative case. -/
theorem isLocalHom_of_ker_le_jacobson {S : Type*} [Ring S] {f : R →+* S}
    (hf : Function.Surjective f) (h : RingHom.ker f ≤ Ring.jacobson R) : IsLocalHom f where
  map_nonunit a ha := by
    obtain ⟨b, hb⟩ := hf ↑ha.unit⁻¹
    have hunit {x : R} (hx : f x = 1) : IsUnit x := by
      have hmem : x - 1 ∈ Ring.jacobson R := h (by simp [RingHom.mem_ker, hx])
      simpa using (isUnit_add_iff_of_mem_jacobson hmem).2 (isUnit_one (M := R))
    obtain ⟨u, hu⟩ := hunit (x := a * b) (by simp [hb])
    obtain ⟨v, hv⟩ := hunit (x := b * a) (by simp [hb])
    have hr : a * (b * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
    have hl : (↑v⁻¹ * b) * a = 1 := by rw [mul_assoc, ← hv, Units.inv_mul]
    exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, hr⟩, ⟨_, hl⟩⟩

/-- The kernel of a local ring homomorphism lies in the Jacobson radical: for `x` in the kernel,
each `1 + y * x` maps to `1`, so it is a unit. Mathlib's `RingHom.ker_le_jacobson_of_isLocalHom`
is the commutative case. -/
theorem ker_le_jacobson_of_isLocalHom {S : Type*} [Ring S] (f : R →+* S) [IsLocalHom f] :
    RingHom.ker f ≤ Ring.jacobson R := fun x hx =>
  mem_jacobson_iff_isUnit_one_add_mul_left.2 fun y =>
    (isUnit_map_iff f _).1 (by simp [(RingHom.mem_ker).1 hx])

variable (R) in
/-- **Units lift modulo the Jacobson radical**: the quotient map `R → R ⧸ J(R)` is a local
homomorphism. -/
instance isLocalHom_mk_jacobson : IsLocalHom (Ideal.Quotient.mk (Ring.jacobson R)) :=
  isLocalHom_of_ker_le_jacobson Ideal.Quotient.mk_surjective (Ideal.mk_ker).le

/-- **The radical is the preimage of the radical along a surjection with radical kernel.** If
`f : R →+* S` is surjective and its kernel lies in the Jacobson radical of `R`, then the Jacobson
radical of `R` is the preimage of that of `S`. Mathlib's `Ring.map_jacobson_of_ker_le` is the
statement for the image. -/
theorem comap_jacobson_of_ker_le {S : Type*} [Ring S] {f : R →+* S}
    (hf : Function.Surjective f) (h : RingHom.ker f ≤ Ring.jacobson R) :
    (Ring.jacobson S).comap f = Ring.jacobson R := by
  have : RingHomSurjective f := ⟨hf⟩
  -- Transfer Mathlib's module-level statement along `f.toSemilinearMap` membership-wise.
  ext x
  rw [Ideal.mem_comap, ← RingHom.coe_toSemilinearMap, ← Submodule.mem_comap,
    Module.comap_jacobson_of_ker_le hf h]

end Ring

end TauCeti

namespace Ideal

/-- An element of the Jacobson radical represents a nonunit modulo a two-sided ideal exactly
when the ideal is proper. -/
theorem not_isUnit_quotient_mk_iff_of_mem_jacobson {R : Type*} [Ring R]
    (I : Ideal R) [I.IsTwoSided] {x : R} (hx : x ∈ Ring.jacobson R) :
    ¬IsUnit (Quotient.mk I x) ↔ I ≠ ⊤ := by
  constructor
  · intro hn hI
    have : Subsingleton (R ⧸ I) := Quotient.subsingleton_iff.mpr hI
    exact hn (isUnit_of_subsingleton _)
  · intro hI hu
    have : Nontrivial (R ⧸ I) := Quotient.nontrivial_iff.mpr hI
    have hx' : Quotient.mk I x ∈ Ring.jacobson (R ⧸ I) :=
      Ring.le_comap_jacobson (Quotient.mk I) hx
    exact (Ring.jacobson_lt_top _).ne (eq_top_of_isUnit_mem _ hx' hu)

/-- If an ideal `I` lies in the Jacobson radical and `r ∈ I` or `s ∈ I`, then `1 - r * s` is a
unit: `r * s` lies in the radical, which is two-sided. -/
theorem isUnit_one_sub_mul_of_le_jacobson {R : Type*} [Ring R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) {r s : R} (h : r ∈ I ∨ s ∈ I) : IsUnit (1 - r * s) := by
  have hrs : r * s ∈ Ring.jacobson R :=
    h.elim (fun hr ↦ mul_mem_right s _ (hI hr)) (fun hs ↦ mul_mem_left _ r (hI hs))
  simpa [sub_eq_add_neg] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hrs (-1)

/-- If `I` lies in the Jacobson radical of `R` and `R ⧸ I` is trivial, then `R` is trivial: the
ideal `I = ⊤` can only lie in the Jacobson radical of the zero ring. -/
theorem subsingleton_of_le_jacobson {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) [Subsingleton (R ⧸ I)] : Subsingleton R := by
  rw [← jacobson_bot] at hI
  have h : (⊥ : Ideal R) = ⊤ :=
    jacobson_eq_top_iff.mp <| top_le_iff.mp <| Quotient.subsingleton_iff.mp ‹_› ▸ hI
  exact subsingleton_of_zero_eq_one (mem_bot.mp (h ▸ Submodule.mem_top : (1 : R) ∈ ⊥)).symm

end Ideal

/-- The Jacobson radical of a commutative ring is a radical ideal: an element with a power in every
maximal ideal lies in every maximal ideal. -/
theorem Ring.isRadical_jacobson (R : Type*) [CommRing R] : (Ring.jacobson R).IsRadical :=
  Ideal.jacobson_bot (R := R) ▸ Ideal.isRadical_jacobson ⊥
