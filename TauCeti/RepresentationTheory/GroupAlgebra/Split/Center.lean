/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.Exponent

/-!
# Splitting fields contain the roots of unity of central elements

Let `k` be a field in which the order of the finite group `G` is invertible, and suppose that `k`
splits `G`: every simple finite-dimensional representation of `G` over `k` has a one-dimensional
endomorphism space. Then `k[G]` is a product of full matrix algebras over `k`
(`TauCeti.nonempty_splitWedderburnAlgebraPresentation_of_scalarSchur`), and a central element of
`k[G]` acts by a scalar on every matrix factor. For a central element `g` of `G` these scalars are
roots of unity of order dividing `orderOf g`, and together they detect `g`; since the roots of
unity of `k` form a cyclic group, one of them is a primitive `orderOf g`-th root of unity.

So a field that splits `G` contains a primitive `n`-th root of unity for the order `n` of every
central element of `G`, and for a commutative group `G` a primitive root of unity of order the
exponent of `G`. Splitting therefore does not descend to subfields: `𝔽₄(T)` splits `C₃` in
characteristic `2`, while `𝔽₂(T)` does not, since `𝔽₂` is algebraically closed in `𝔽₂(T)`.

## Main results

* `TauCeti.SplitWedderburnAlgebraPresentation.exists_equiv_apply_eq_scalar`: a central element of
  an algebra with a split Wedderburn presentation is a scalar on every matrix factor.
* `TauCeti.exists_isPrimitiveRoot_orderOf_of_scalarSchur`: a field that splits `G`, with `|G|`
  invertible, contains a primitive `orderOf g`-th root of unity for each central `g`.
* `TauCeti.exists_isPrimitiveRoot_exponent_of_scalarSchur` and
  `TauCeti.hasEnoughRootsOfUnity_exponent_of_scalarSchur`: the commutative case, for the exponent.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

namespace SplitWedderburnAlgebraPresentation

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- **Central elements act by scalars.** In an algebra with a split Wedderburn presentation
`A ≃ ∏ᵢ Mₙᵢ(K)`, an element commuting with every element of `A` is a scalar matrix in every
factor. -/
theorem exists_equiv_apply_eq_scalar (P : SplitWedderburnAlgebraPresentation K A) {x : A}
    (hx : ∀ y : A, Commute x y) :
    ∃ c : Fin P.blockCount → K, ∀ i, P.equiv x i = Matrix.scalar (Fin (P.degree i)) (c i) := by
  classical
  have h (i : Fin P.blockCount) : P.equiv x i ∈ Set.range (Matrix.scalar (Fin (P.degree i))) := by
    refine Matrix.mem_range_scalar_of_commute_single fun a b _ ↦ ?_
    have hc := congrFun ((hx (P.equiv.symm (Pi.single i (Matrix.single a b 1)))).map
      P.equiv.toAlgHom) i
    have hc' : P.equiv x i * Matrix.single a b 1 = Matrix.single a b 1 * P.equiv x i := by
      simpa [Commute, SemiconjBy] using hc
    exact hc'.symm
  choose c hc using h
  exact ⟨c, fun i ↦ (hc i).symm⟩

end SplitWedderburnAlgebraPresentation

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
  set n := orderOf g
  have hn : 0 < n := orderOf_pos g
  have : NeZero n := ⟨hn.ne'⟩
  -- The powers of `g` act on the `i`-th factor by the powers of `c i`.
  have hpow (m : ℕ) (i : Fin P.blockCount) :
      P.equiv (MonoidAlgebra.of k G (g ^ m)) i = Matrix.scalar _ (c i ^ m) := by
    rw [map_pow, map_pow, Pi.pow_apply, hc i, map_pow]
  have hcn (i : Fin P.blockCount) : c i ^ n = 1 := by
    have h := hpow n i
    rw [pow_orderOf_eq_one, map_one, map_one, Pi.one_apply, ← (Matrix.scalar _).map_one] at h
    exact (Matrix.scalar_inj.mp h).symm
  -- A common exponent of all `c i` is a multiple of `n`.
  have hdvd {m : ℕ} (hm : ∀ i, c i ^ m = 1) : n ∣ m := by
    refine orderOf_dvd_of_pow_eq_one (MonoidAlgebra.of_injective (R := k) ?_)
    refine P.equiv.injective (funext fun i ↦ ?_)
    rw [hpow m i, hm i, map_one, map_one, map_one, Pi.one_apply]
  let u (i : Fin P.blockCount) : rootsOfUnity n k :=
    rootsOfUnity.mkOfPowEq (c i) (hcn i)
  have hE : Monoid.ExponentExists (rootsOfUnity n k) :=
    Monoid.exponent_ne_zero.mp Monoid.exponent_ne_zero_of_finite
  obtain ⟨ζ, hζ⟩ := Monoid.exists_orderOf_eq_exponent hE
  have hexp : Monoid.exponent (rootsOfUnity n k) = n := by
    refine Nat.dvd_antisymm ?_ (hdvd fun i ↦ ?_)
    · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun v ↦ ?_
      exact Subtype.ext (by simpa using (mem_rootsOfUnity n (v : kˣ)).mp v.property)
    · have h := congrArg (fun w : rootsOfUnity n k ↦ ((w : kˣ) : k))
        (Monoid.pow_exponent_eq_one (u i))
      simpa [u] using h
  have hprim : IsPrimitiveRoot ζ n := by
    have h := IsPrimitiveRoot.orderOf ζ
    rwa [hζ, hexp] at h
  exact ⟨((ζ : kˣ) : k), IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.coe_submonoidClass_iff.mpr hprim)⟩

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
theorem hasEnoughRootsOfUnity_exponent_of_scalarSchur [Finite G] (hG : IsUnit (Nat.card G : k))
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) :
    HasEnoughRootsOfUnity k (Monoid.exponent G) where
  prim := exists_isPrimitiveRoot_exponent_of_scalarSchur hG hk
  cyc := rootsOfUnity.isCyclic k _

end Commutative

end TauCeti
