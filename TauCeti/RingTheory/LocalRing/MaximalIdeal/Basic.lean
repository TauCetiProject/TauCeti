/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.RingTheory.Ideal.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Elements in the maximal ideal of a local ring

In a commutative local semiring, every nonunit belongs to the unique maximal ideal
`IsLocalRing.maximalIdeal R`. In particular, any element that fails to divide another lies in the
maximal ideal (`TauCeti.IsLocalRing.mem_maximalIdeal_of_not_dvd`), and every irreducible element
lies in `IsLocalRing.maximalIdeal R` (`Irreducible.mem_maximalIdeal`) and is never a product of two
elements of `IsLocalRing.maximalIdeal R` (`Irreducible.ne_mul_of_mem_maximalIdeal`).

In a commutative local ring, `1 - xⁿ` is a unit for every `x` in the maximal ideal and every
`n ≠ 0` (`TauCeti.IsLocalRing.isUnit_one_sub_pow_of_mem_maximalIdeal`). A homomorphism from a
commutative local ring to a nontrivial semiring sends no element of the maximal ideal to `1`
(`RingHom.map_ne_one_of_mem_maximalIdeal`).

In a commutative local ring, a minimal nonzero ideal is annihilated by the maximal ideal
(`IsAtom.maximalIdeal_mul_eq_bot`).

For a homomorphism `f` of commutative local rings, the maximal ideal of the target is the greatest
ideal whose contraction along `f` is contained in the maximal ideal of the source
(`Ideal.isGreatest_comap_le_maximalIdeal`). For the structure map of a local algebra, the maximal
ideal of the base maps into the maximal ideal (`TauCeti.IsLocalRing.maximalIdeal_le_comap_ofId`).

In a local domain that is not a field, such as a discrete valuation ring, the maximal ideal is
infinite (`TauCeti.IsLocalRing.infinite_maximalIdeal`).
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

/-- The structure map of a local algebra `S` over a local ring `R`, as the algebra homomorphism
`Algebra.ofId R S`, maps the maximal ideal into the maximal ideal. This is the form of
`IsLocalRing.maximalIdeal_comap` which is needed for `AdicCompletion.mapₐ (Algebra.ofId R S)`:
`Ideal.comap (algebraMap R S)` and `Ideal.comap (Algebra.ofId R S)` agree only after unfolding
`Algebra.ofId`. -/
theorem maximalIdeal_le_comap_ofId (R S : Type*) [CommSemiring R] [IsLocalRing R] [CommSemiring S]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] :
    maximalIdeal R ≤ (maximalIdeal S).comap (Algebra.ofId R S) :=
  fun r hr ↦ by simpa [Algebra.ofId_apply] using hr

/-- A commutative square with vertical ring isomorphisms transports the statement that the
image of the source maximal ideal generates the target maximal ideal. -/
theorem _root_.RingHom.map_maximalIdeal_eq_of_comm
    {A B A' B' : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring A'] [CommSemiring B']
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing A'] [IsLocalRing B']
    (f : A' →+* B') (φ : A →+* B) (eL : A' ≃+* A) (eR : B' ≃+* B)
    (hcomm : eR.toRingHom.comp f = φ.comp eL.toRingHom)
    (hmax : (maximalIdeal A).map φ = maximalIdeal B) :
    (maximalIdeal A').map f = maximalIdeal B' := by
  have hL := Ideal.map_comap_eq_self_of_equiv eL (maximalIdeal A)
  have hR := Ideal.map_comap_eq_self_of_equiv eR (maximalIdeal B)
  rw [maximalIdeal_comap] at hL hR
  apply eR.idealComapOrderIso.symm.injective
  simp only [RingEquiv.idealComapOrderIso_symm_apply]
  calc
    ((maximalIdeal A').map f).map eR =
        (maximalIdeal A').map (φ.comp eL.toRingHom) := by
      rw [← RingEquiv.toRingHom_eq_coe, Ideal.map_map, hcomm]
    _ = (maximalIdeal B').map eR := by
      rw [← Ideal.map_map, RingEquiv.toRingHom_eq_coe, hL, hmax, hR]

/-- In a commutative local semiring, any element that fails to divide another lies in the maximal
ideal. -/
theorem mem_maximalIdeal_of_not_dvd {R : Type*} [CommSemiring R] [IsLocalRing R] {f a : R}
    (hfa : ¬ f ∣ a) : f ∈ _root_.IsLocalRing.maximalIdeal R :=
  of_not_not fun h ↦ hfa (_root_.IsLocalRing.notMem_maximalIdeal.mp h).dvd

/-- In a local domain that is not a field, such as a discrete valuation ring, the maximal ideal is
infinite. -/
theorem infinite_maximalIdeal {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (hR : ¬ IsField R) : (_root_.IsLocalRing.maximalIdeal R : Set R).Infinite :=
  -- A finite domain is a field, so `R` is infinite, and its nonzero maximal ideal is infinite.
  have : Infinite R := not_finite_iff_infinite.mp fun _ ↦ hR (Finite.isField_of_domain R)
  Ideal.infinite_of_ne_bot (_root_.IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hR)

/-- In a commutative local ring, `1 - xⁿ` is a unit for every `x` in the maximal ideal and every
`n ≠ 0`. -/
theorem isUnit_one_sub_pow_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ _root_.IsLocalRing.maximalIdeal R) {n : ℕ} (hn : n ≠ 0) : IsUnit (1 - x ^ n) :=
  _root_.IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    ((_root_.IsLocalRing.mem_maximalIdeal _).mp
      (Ideal.pow_mem_of_mem _ hx _ (Nat.pos_of_ne_zero hn)))

/-- A homomorphism from a commutative local ring to a nontrivial semiring sends no element of
the maximal ideal to `1`. -/
theorem _root_.RingHom.map_ne_one_of_mem_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R]
    [Semiring S] [Nontrivial S] (f : R →+* S) {a : R}
    (ha : a ∈ _root_.IsLocalRing.maximalIdeal R) : f a ≠ 1 := fun h ↦
  ((_root_.IsLocalRing.isUnit_one_sub_self_of_mem_nonunits a
    ((_root_.IsLocalRing.mem_maximalIdeal a).mp ha)).map f).ne_zero
    (by rw [sub_eq_add_neg, map_add, map_one, ← h, ← map_add, add_neg_cancel, map_zero])

end TauCeti.IsLocalRing

namespace Irreducible

variable {R : Type*} [CommSemiring R] [IsLocalRing R]

/-- Every irreducible element of a local ring belongs to its maximal ideal. -/
theorem mem_maximalIdeal {c : R} (hc : Irreducible c) : c ∈ IsLocalRing.maximalIdeal R :=
  (IsLocalRing.mem_maximalIdeal c).mpr hc.not_isUnit

/-- An irreducible element of a local ring cannot be written as a product of two elements of the
maximal ideal. -/
theorem ne_mul_of_mem_maximalIdeal {c x y : R} (hc : Irreducible c)
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hy : y ∈ IsLocalRing.maximalIdeal R) :
    c ≠ x * y := fun h ↦
  (hc.isUnit_or_isUnit h).elim ((IsLocalRing.mem_maximalIdeal x).mp hx)
    ((IsLocalRing.mem_maximalIdeal y).mp hy)

end Irreducible

/-- In a commutative local ring, a minimal nonzero ideal `I` is annihilated by the maximal
ideal. -/
theorem IsAtom.maximalIdeal_mul_eq_bot {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}
    (hI : IsAtom I) : IsLocalRing.maximalIdeal R * I = ⊥ := by
  -- Otherwise `𝔪 I = I` by minimality, and a generator `t` of `I` satisfies `t = x t` for some
  -- `x ∈ 𝔪`, forcing `t = 0` as `1 - x` is a unit.
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
  refine (hI.le_iff.mp Ideal.mul_le_right).resolve_right fun h ↦ ht0 ?_
  have htm : t ∈ IsLocalRing.maximalIdeal R * Ideal.span {t} := by
    rwa [hI.span_singleton_eq ht ht0, h]
  obtain ⟨x, hx, hxt⟩ := Ideal.mem_mul_span_singleton.mp htm
  have hunit := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits x hx
  rw [← hunit.mul_right_eq_zero, sub_mul, one_mul, hxt, sub_self]

namespace Ideal

/-- For any homomorphism `f` of local rings, the maximal ideal of the target is the greatest ideal
contracting into the maximal ideal of the source. For instance, if `V` is a field inside a
local domain `W` and `p = 0`, then `p.map f = 0` while the greatest ideal of `W` contracting into
`p` is the maximal ideal of `W`. -/
theorem isGreatest_comap_le_maximalIdeal {V W : Type*} [CommSemiring V] [CommSemiring W]
    (f : V →+* W) [IsLocalRing V] [IsLocalRing W] :
    IsGreatest {J : Ideal W | J.comap f ≤ IsLocalRing.maximalIdeal V}
      (IsLocalRing.maximalIdeal W) :=
  ⟨IsLocalRing.le_maximalIdeal (comap_ne_top f (IsLocalRing.maximalIdeal.isMaximal W).ne_top),
    fun J hJ ↦ IsLocalRing.le_maximalIdeal fun h ↦
    (IsLocalRing.maximalIdeal.isMaximal V).ne_top (top_le_iff.mp (by simpa [h] using hJ))⟩

end Ideal
