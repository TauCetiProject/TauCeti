/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CocycleTwist
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Weyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice
public import TauCeti.RepresentationTheory.Langlands.Pseudoroot.Basic
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The twisted Weyl action on the dual torus and its pseudoroots

Let `P` be the root datum of a reductive group `G` with maximal torus `T`, with character lattice
`M` and cocharacter lattice `N`, and let `b` be a base. The points `N → kˣ` are those of the dual
torus, whose characters are the cocharacters of `T`. A weight `m : M` is a cocharacter of the dual
torus, and its value at `q : kˣ` is the point `μ ↦ q ^ ⟨m, μ⟩`, which is
`P.flip.cocharacterHom m q`.

Let `Σ = 2ρ : M` be the sum of the positive roots. The weight `w Σ - Σ` is twice an element of `M`,
so the point `c w = ((w Σ - Σ) / 2)(q)` makes sense without a square root of `q`. These points form
a crossed cocycle of the Weyl group, and the affine action of the cocycle is the **twisted Weyl
action** `w ∗ t = c w * w t`. It is the action on the dual torus for which the unnormalized Satake
transform is invariant: on functions, it sends the class of `μ` to
`q ^ ((⟨Σ, w μ⟩ - ⟨Σ, μ⟩) / 2)` times the class of `w μ`.

A square root `r` of `q` gives the pseudoroot `Σ(r)⁻¹`, and a weight `η` with `2 η = Σ` gives the
pseudoroot `η(q)⁻¹`, which does not depend on a choice of square root.

For an unramified group, Frobenius acts on the root datum by an automorphism `σ`. The cocharacters
of the maximal split torus are the sublattice of `N` fixed by `σ`, and the relative Weyl group is
the group of elements of the Weyl group that commute with `σ`. The twisted action and the
pseudoroots restrict to this lattice and this group.

## Main definitions

* `RootPairing.weylTwist`: the cocycle of the twisted Weyl action.
* `RootPairing.fixedWeylTwist`: the cocycle for an unramified group.

The actions of the Weyl group on `N` and of the relative Weyl group on the fixed lattice are
`RootPairing.weylCoweightAction` and `RootPairing.fixedWeylCoweightAction`.

## Main results

* `RootPairing.isPseudoroot_of_sq_eq`: the pseudoroot of a square root of `q`.
* `RootPairing.isPseudoroot_of_two_smul_eq`: the pseudoroot of a half of `Σ`.
* `RootPairing.isPseudoroot_fixedWeylTwist_of_two_mul_eq`: for an unramified group, the pseudoroot
  of a half of `Σ` on the lattice fixed by Frobenius.
* `RootPairing.isPseudoroot_one_of_isEmpty`: without roots, `1` is a pseudoroot.
* `RootPairing.mem_monoidAlgebraInvariants_weylTwist_iff`: the relation between the coefficients of
  an invariant function.
* `RootPairing.weylTwist_ofIdx`, `RootPairing.mem_monoidAlgebraInvariants_weylTwist_iff_ofIdx`: the
  twisted action of the simple reflections, and the invariants in terms of it.
* `RootPairing.mem_monoidAlgebraInvariants_fixedWeylTwist_iff`: the relation between the
  coefficients for an unramified group.
* `TauCeti.IsPseudoroot.fixedWeylTwist`: pseudoroots for `P` restrict to the unramified group.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §§7.2 and 7.4. The printed twist (7.2.1) is the inverse of the one
  used here; for `GL₂` the twist used here fixes `q X₁ + X₂`, the unnormalized Satake transform of
  the double coset of `diag(ϖ, 1)`.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N k : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-! ### The twisted Weyl action -/

section Twist

variable [Finite ι] [CommMonoid k] (b : P.Base) (q : kˣ)

/-- **The cocycle of the twisted Weyl action**: `w` goes to the value at `q` of the weight
`(w Σ - Σ) / 2`, where `Σ` is the sum of the positive roots. The twisted action
`w ∗ t = c w * w t` on the points of the dual torus is its affine action. -/
noncomputable def weylTwist : CrossedCocycle (P.weylCoweightAction.dualAction kˣ) where
  toFun w := P.flip.cocharacterHom (latticeDotAction P b w 0) q
  map_mul' v w := by
    have h : latticeDotAction P b (v * w) 0 =
        latticeDotAction P b v 0 + v • latticeDotAction P b w 0 := by
      rw [latticeDotAction_mul, ← latticeDotAction_add, zero_add]
    simp [h, cocharacterHom_add]

@[simp]
theorem weylTwist_apply (w : P.weylGroup) :
    P.weylTwist b q w = P.flip.cocharacterHom (latticeDotAction P b w 0) q :=
  (rfl)

/-- **The cocycle at a simple reflection** is the value at `q` of the negative of the simple
root. -/
theorem weylTwist_ofIdx {i : ι} (hi : i ∈ b.support) :
    P.weylTwist b q (weylGroup.ofIdx P i) = P.flip.cocharacterHom (-P.root i) q := by
  have := b.isReduced
  rw [weylTwist_apply, latticeDotAction_ofIdx P b hi, map_zero, zero_sub]

/-- The twist is trivial for `q = 1`. -/
@[simp]
theorem weylTwist_one : P.weylTwist b (1 : kˣ) = 1 := by
  ext w : 1
  rw [weylTwist_apply, map_one, CrossedCocycle.one_apply]

/-- The square of the cocycle of the twisted Weyl action is the coboundary of `Σ(q)`. -/
theorem weylTwist_sq (w : P.weylGroup) :
    P.weylTwist b q w ^ 2 =
      P.flip.cocharacterHom (w • twoWeylVector P b - twoWeylVector P b) q := by
  rw [weylTwist_apply, ← _root_.pow_apply, ← cocharacterHom_nsmul, ← two_smul_latticeDotAction_zero,
    ofNat_zsmul]

variable {q}

/-- **A square root `r` of `q` gives a pseudoroot**, the inverse of the value at `r` of the sum of
the positive roots. It is the parameter of the square root of the modulus character. -/
theorem isPseudoroot_of_sq_eq {r : kˣ} (hr : r ^ 2 = q) :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q)
      (P.flip.cocharacterHom (twoWeylVector P b) r)⁻¹ where
  sq_eq := by rw [inv_pow, ← map_pow, hr]
  affineAction_eq w := by
    subst hr
    have h : P.weylTwist b (r ^ 2) w =
        P.flip.cocharacterHom (w • twoWeylVector P b - twoWeylVector P b) r := by
      rw [← weylTwist_sq, weylTwist_apply, weylTwist_apply, map_pow]
    simp [h, cocharacterHom_sub, div_eq_mul_inv]

/-- **A half `η` of the sum of the positive roots gives a pseudoroot**, the inverse of the value of
`η` at `q`, without a square root of `q`. -/
theorem isPseudoroot_of_two_smul_eq {η : M} (hη : (2 : ℤ) • η = twoWeylVector P b) :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q)
      (P.flip.cocharacterHom η q)⁻¹ where
  sq_eq := by rw [inv_pow, ← _root_.pow_apply, ← cocharacterHom_nsmul, ← hη, ofNat_zsmul]
  affineAction_eq w := by
    have h (μ : N) : P.toLinearMap (latticeDotAction P b w 0) μ =
        P.toLinearMap (w • η) μ - P.toLinearMap η μ := by
      have := two_mul_toLinearMap_latticeDotAction_zero P b w μ
      simp only [← hη, smul_comm w (2 : ℤ) η, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
      lia
    ext μ
    simp [h, zpow_sub]

end Twist

/-! ### Tori -/

section Torus

variable [IsEmpty ι] [CommMonoid k] (b : P.Base) (q : kˣ)

/-- Without roots the twist is trivial. -/
@[simp]
theorem weylTwist_of_isEmpty : P.weylTwist b q = 1 := by
  ext w μ
  simp [latticeDotAction_def, Finset.eq_empty_of_isEmpty]

/-- For a torus, which has no roots, `1` is a pseudoroot. -/
theorem isPseudoroot_one_of_isEmpty :
    IsPseudoroot (P.weylTwist b q) (P.flip.cocharacterHom (twoWeylVector P b) q) 1 := by
  simpa using P.isPseudoroot_of_two_smul_eq b (q := q) (η := 0) (by simp)

end Torus

/-! ### Invariant functions -/

/-- The inverse of the value of the cocycle `w ↦ ((w Σ - Σ) / 2)(q)` at `w μ` is
`q ^ ((⟨Σ, w μ⟩ - ⟨Σ, μ⟩) / 2)`. The quotient is exact. -/
theorem inv_weylTwist_apply_weylCoweightAction [Finite ι] [CommMonoid k] (b : P.Base) (q : kˣ)
    (w : P.weylGroup) (μ : Multiplicative N) :
    (P.weylTwist b q w (P.weylCoweightAction w μ))⁻¹ =
      q ^ ((P.toLinearMap (twoWeylVector P b) (P.weylCoweightAction w μ).toAdd -
        P.toLinearMap (twoWeylVector P b) μ.toAdd) / 2) := by
  have h := two_mul_toLinearMap_latticeDotAction_zero P b w (P.weylCoweightAction w μ).toAdd
  have hw : P.toLinearMap (w • twoWeylVector P b) (P.weylCoweightAction w μ).toAdd =
      P.toLinearMap (twoWeylVector P b) μ.toAdd := by
    simpa using toLinearMap_smul_weylGroupFlipEquiv_smul P w (twoWeylVector P b) μ.toAdd
  rw [weylTwist_apply, cocharacterHom_apply, flip_toLinearMap, LinearMap.flip_apply, ← zpow_neg]
  congr 1
  lia

/-- **The coefficients of a function invariant under the twisted Weyl action**: the coefficient at
`w μ` is `q ^ ((⟨Σ, w μ⟩ - ⟨Σ, μ⟩) / 2)` times the coefficient at `μ`. The quotient is exact. -/
theorem mem_monoidAlgebraInvariants_weylTwist_iff [Finite ι] [CommSemiring k] (b : P.Base) (q : kˣ)
    {f : MonoidAlgebra k (Multiplicative N)} :
    f ∈ (P.weylTwist b q).monoidAlgebraInvariants ↔ ∀ w μ,
      f.coeff (P.weylCoweightAction w μ) =
        ↑(q ^ ((P.toLinearMap (twoWeylVector P b) (P.weylCoweightAction w μ).toAdd -
          P.toLinearMap (twoWeylVector P b) μ.toAdd) / 2)) * f.coeff μ := by
  simp only [CrossedCocycle.mem_monoidAlgebraInvariants_iff_coeff,
    inv_weylTwist_apply_weylCoweightAction]

/-- A function is invariant under the twisted Weyl action as soon as the simple reflections
fix it. -/
theorem mem_monoidAlgebraInvariants_weylTwist_iff_ofIdx [Finite ι] [CommSemiring k] (b : P.Base)
    (q : kˣ) {f : MonoidAlgebra k (Multiplicative N)} :
    f ∈ (P.weylTwist b q).monoidAlgebraInvariants ↔
      ∀ i ∈ b.support, (P.weylTwist b q).monoidAlgebraAction (weylGroup.ofIdx P i) f = f := by
  have := b.isReduced
  rw [CrossedCocycle.mem_monoidAlgebraInvariants_iff_of_closure_eq_top
    (weylGroup_eq_closure_simple P b).symm, Set.forall_mem_range, Subtype.forall]

/-! ### Unramified groups -/

section Fixed

variable (σ : P.Aut) [Finite ι] [CommMonoid k] (b : P.Base) (q : kˣ)

/-- **The cocycle of the twisted action of the relative Weyl group** of an unramified group, on the
points of the dual torus with character lattice the cocharacters fixed by Frobenius. It is the
restriction of the cocycle for the absolute root datum. -/
noncomputable def fixedWeylTwist :
    CrossedCocycle ((P.fixedWeylCoweightAction σ).dualAction kˣ) :=
  (P.weylTwist b q).compDual (P.fixedWeylGroup σ).subtype (P.fixedCoweightsSubtype σ)
    (P.fixedCoweightsSubtype_fixedWeylCoweightAction σ)

@[simp]
theorem fixedWeylTwist_apply (w : P.fixedWeylGroup σ)
    (μ : Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :
    P.fixedWeylTwist σ b q w μ = P.weylTwist b q w (.ofAdd (μ.toAdd : N)) := by
  rw [fixedWeylTwist, CrossedCocycle.compDual_apply, MonoidHom.comp_apply]
  simp

/-- The inverse of the value of the cocycle of the unramified group at `w μ`, as for the absolute
root datum (`RootPairing.inv_weylTwist_apply_weylCoweightAction`). -/
theorem inv_fixedWeylTwist_apply_fixedWeylCoweightAction (w : P.fixedWeylGroup σ)
    (μ : Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :
    (P.fixedWeylTwist σ b q w (P.fixedWeylCoweightAction σ w μ))⁻¹ =
      q ^ ((P.toLinearMap (twoWeylVector P b) (P.fixedWeylCoweightAction σ w μ).toAdd -
        P.toLinearMap (twoWeylVector P b) μ.toAdd) / 2) := by
  have hw : .ofAdd ((P.fixedWeylCoweightAction σ w μ).toAdd : N) =
      P.weylCoweightAction w (.ofAdd (μ.toAdd : N)) := by simp
  rw [fixedWeylTwist_apply, hw, inv_weylTwist_apply_weylCoweightAction, ← hw, toAdd_ofAdd,
    toAdd_ofAdd]

/-- **The coefficients of a function invariant under the twisted action of the relative Weyl
group**, for an unramified group: the relation is that for the absolute root datum
(`RootPairing.mem_monoidAlgebraInvariants_weylTwist_iff`), on the lattice fixed by Frobenius. -/
theorem mem_monoidAlgebraInvariants_fixedWeylTwist_iff {k : Type*} [CommSemiring k] (q : kˣ)
    {f : MonoidAlgebra k (Multiplicative (LinearMap.fixedSubmodule σ.coweightMap))} :
    f ∈ (P.fixedWeylTwist σ b q).monoidAlgebraInvariants ↔ ∀ w μ,
      f.coeff (P.fixedWeylCoweightAction σ w μ) =
        ↑(q ^ ((P.toLinearMap (twoWeylVector P b) (P.fixedWeylCoweightAction σ w μ).toAdd -
          P.toLinearMap (twoWeylVector P b) μ.toAdd) / 2)) * f.coeff μ := by
  simp only [CrossedCocycle.mem_monoidAlgebraInvariants_iff_coeff,
    inv_fixedWeylTwist_apply_fixedWeylCoweightAction]

variable {q} in
/-- **A half `η` of the sum of the positive roots on the lattice fixed by Frobenius gives a
pseudoroot** of the unramified group, the inverse of the value of `η` at `q`. The sum of the
positive roots need not have a half in `M`. -/
theorem isPseudoroot_fixedWeylTwist_of_two_mul_eq
    {η : LinearMap.fixedSubmodule σ.coweightMap →+ ℤ}
    (hη : ∀ y, 2 * η y = P.toLinearMap (twoWeylVector P b) y) :
    IsPseudoroot (P.fixedWeylTwist σ b q)
      ((P.flip.cocharacterHom (twoWeylVector P b) q).comp (P.fixedCoweightsSubtype σ))
      ((zpowersHom kˣ q).comp η.toMultiplicative)⁻¹ where
  sq_eq := by
    refine MonoidHom.ext fun μ ↦ ?_
    simp [← hη, two_mul, zpow_add, sq]
  affineAction_eq w := by
    refine MonoidHom.ext fun μ ↦ ?_
    obtain ⟨μ, rfl⟩ := (P.fixedWeylCoweightAction σ w).surjective μ
    have h := P.inv_fixedWeylTwist_apply_fixedWeylCoweightAction σ b q w μ
    rw [← hη, ← hη, ← mul_sub, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_sub,
      inv_eq_iff_eq_inv] at h
    rw [CrossedCocycle.affineAction_apply, _root_.mul_apply, h, MonoidHom.dualAction_apply,
      MulEquiv.symm_apply_apply]
    simp

variable {P σ b q} in
/-- **Pseudoroots restrict to the unramified group**: a pseudoroot for the absolute root datum
restricts to one for the relative Weyl group and the lattice fixed by Frobenius. -/
theorem _root_.TauCeti.IsPseudoroot.fixedWeylTwist {s a : Multiplicative N →* kˣ}
    (h : IsPseudoroot (P.weylTwist b q) s a) :
    IsPseudoroot (P.fixedWeylTwist σ b q) (s.comp (P.fixedCoweightsSubtype σ))
      (a.comp (P.fixedCoweightsSubtype σ)) := by
  rw [RootPairing.fixedWeylTwist]
  exact h.compDual _ _ _

end Fixed

end RootPairing
