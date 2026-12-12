/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Splitting fields contain the roots of unity of central elements

Let `k` be a field in which the order of the finite group `G` is invertible, and suppose that `k`
splits `G`: every simple finite-dimensional representation of `G` over `k` has a one-dimensional
endomorphism space. Then `k[G]` is a product of full matrix algebras over `k`
(`TauCeti.nonempty_splitWedderburnAlgebraPresentation_of_scalarSchur`), and a central element of
`k[G]` acts by a scalar on every matrix factor
(`TauCeti.SplitWedderburnAlgebraPresentation.exists_equiv_apply_eq_scalar`). For a central
element `g` of `G` these scalars are roots of unity of order dividing `orderOf g`, and together they
detect `g`; since the roots of unity of `k` form a cyclic group, one of them is a primitive
`orderOf g`-th root of unity (`TauCeti.exists_isPrimitiveRoot_of_forall_pow_eq_one_dvd`).

So a field that splits `G` contains a primitive `n`-th root of unity for the order `n` of every
central element of `G`, and for a commutative group `G` a primitive root of unity of order the
exponent of `G`. Splitting therefore does not descend to subfields: `𝔽₄(T)` splits `C₃` in
characteristic `2`, while `𝔽₂(T)` does not, since `𝔽₂` is algebraically closed in `𝔽₂(T)`.

## Main results

* `TauCeti.exists_isPrimitiveRoot_orderOf_of_scalarSchur`: a field that splits `G`, with `|G|`
  invertible, contains a primitive `orderOf g`-th root of unity for each central `g`.
* `TauCeti.exists_isPrimitiveRoot_exponent_of_scalarSchur` and
  `TauCeti.hasEnoughRootsOfUnity_exponent_of_scalarSchur`: the commutative case, for the exponent.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G]

open scoped MonoidAlgebra

/-- **Splitting fields contain roots of unity of central elements.** If `|G|` is invertible in
`k` and every simple finite-dimensional representation of `G` over `k` has a one-dimensional
endomorphism space, then for every central element `g` of `G` the field `k` contains a primitive
`orderOf g`-th root of unity. -/
theorem exists_isPrimitiveRoot_orderOf_of_scalarSchur (hG : IsUnit (Nat.card G : k))
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) {g : G}
    (hg : g ∈ Subgroup.center G) : ∃ ζ : k, IsPrimitiveRoot ζ (orderOf g) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ by simp [h] at hG
  obtain ⟨P⟩ := nonempty_splitWedderburnAlgebraPresentation_of_scalarSchur k G hG hk
  obtain ⟨c, hc⟩ := P.exists_equiv_apply_eq_scalar
    (MonoidAlgebra.of_commute fun h ↦ (Subgroup.mem_center_iff.mp hg h).symm)
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  -- The powers of `g` act on the `i`-th factor by the powers of `c i`.
  have hpow (m : ℕ) (i : Fin P.blockCount) :
      P.equiv (MonoidAlgebra.of k G (g ^ m)) i = Matrix.scalar _ (c i ^ m) := by
    simp only [map_pow, Pi.pow_apply, hc i]
  refine exists_isPrimitiveRoot_of_forall_pow_eq_one_dvd c (fun i ↦ ?_) fun m hm ↦ ?_
  · -- `g ^ n = 1` acts trivially, so each `c i ^ orderOf g = 1`.
    have h := hpow (orderOf g) i
    simp only [pow_orderOf_eq_one, map_one, Pi.one_apply] at h
    exact (Matrix.scalar_inj.mp (h.symm.trans (Matrix.scalar _).map_one.symm))
  · -- A common exponent of all `c i` makes `g ^ m` act trivially, so it is a multiple of
    -- `orderOf g`.
    refine orderOf_dvd_of_pow_eq_one (MonoidAlgebra.of_injective (R := k) ?_)
    exact P.equiv.injective (funext fun i ↦ by simp only [hpow m i, hm i, map_one, Pi.one_apply])

section Commutative

variable {G : Type v} [CommGroup G]

/-- **Splitting fields of commutative groups contain the roots of unity of the exponent.** If
`|G|` is invertible in `k` and `k` splits the commutative group `G`, then `k` contains a primitive
root of unity of order the exponent of `G`. -/
theorem exists_isPrimitiveRoot_exponent_of_scalarSchur (hG : IsUnit (Nat.card G : k))
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) :
    ∃ ζ : k, IsPrimitiveRoot ζ (Monoid.exponent G) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ by simp [h] at hG
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.exponent_ne_zero.mp (Monoid.exponent_ne_zero_of_finite (G := G)))
  rw [← hg]
  exact exists_isPrimitiveRoot_orderOf_of_scalarSchur hG hk
    (Subgroup.mem_center_iff.mpr fun h ↦ mul_comm h g)

/-- The commutative case of `TauCeti.exists_isPrimitiveRoot_exponent_of_scalarSchur`, as
`HasEnoughRootsOfUnity`. -/
theorem hasEnoughRootsOfUnity_exponent_of_scalarSchur (hG : IsUnit (Nat.card G : k))
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) :
    HasEnoughRootsOfUnity k (Monoid.exponent G) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ by simp [h] at hG
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact ⟨exists_isPrimitiveRoot_exponent_of_scalarSchur hG hk, rootsOfUnity.isCyclic k _⟩

end Commutative

end TauCeti
