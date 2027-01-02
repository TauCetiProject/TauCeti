/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
public import TauCeti.Algebra.MonoidAlgebra.CocycleTwist
public import TauCeti.GroupTheory.CrossedCocycle.DualAction
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Weyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The twisted Weyl action on the dual torus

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

For an unramified group, Frobenius acts on the root datum by an automorphism `σ`. The cocharacters
of the maximal split torus are the sublattice of `N` fixed by `σ`, and the relative Weyl group is
the group of elements of the Weyl group that commute with `σ`. The twisted action restricts to this
lattice and this group.

The points that turn the twisted action into the ordinary one, the pseudoroots, are in
`TauCeti.RepresentationTheory.Langlands.Pseudoroot.RootDatum`.

## Main definitions

* `RootPairing.weylTwist`: the cocycle of the twisted Weyl action.
* `RootPairing.fixedWeylTwist`: the cocycle for an unramified group.

The actions of the Weyl group on `N` and of the relative Weyl group on the fixed lattice are
`RootPairing.weylCoweightAction` and `RootPairing.fixedWeylCoweightAction`.

## Main results

* `RootPairing.exists_coweightCocharacter_twoWeylVector_comp_weylCoweightAction_eq`: the
  displacement `w Σ - Σ` is twice a cocharacter of the dual torus.
* `RootPairing.mem_monoidAlgebraInvariants_weylTwist_iff`: the relation between the coefficients of
  an invariant function.
* `RootPairing.weylTwist_ofIdx`, `RootPairing.mem_monoidAlgebraInvariants_weylTwist_iff_ofIdx`: the
  twisted action of the simple reflections, and the invariants in terms of it.
* `RootPairing.mem_monoidAlgebraInvariants_fixedWeylTwist_iff`: the relation between the
  coefficients for an unramified group.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.2. The printed twist (7.2.1) is the inverse of the one used here;
  for `GL₂` the twist used here fixes `q X₁ + X₂`, the unnormalized Satake transform of the double
  coset of `diag(ϖ, 1)`.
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

end Twist

/-- Without roots the twist is trivial. -/
@[simp]
theorem weylTwist_of_isEmpty [IsEmpty ι] [CommMonoid k] (b : P.Base) (q : kˣ) :
    P.weylTwist b q = 1 := by
  ext w μ
  simp [latticeDotAction_def, Finset.eq_empty_of_isEmpty]

/-! ### Invariant functions -/

/-- The pairing of the sum `Σ` of the positive roots with `w μ` differs from that with `μ` by twice
the pairing of the weight `-(w Σ - Σ) / 2` with `w μ`. -/
theorem toLinearMap_twoWeylVector_weylCoweightAction [Finite ι] (b : P.Base) (w : P.weylGroup)
    (μ : Multiplicative N) :
    P.toLinearMap (twoWeylVector P b) (P.weylCoweightAction w μ).toAdd =
      2 * P.toLinearMap (-latticeDotAction P b w 0) (P.weylCoweightAction w μ).toAdd +
        P.toLinearMap (twoWeylVector P b) μ.toAdd := by
  have h := two_mul_toLinearMap_latticeDotAction_zero P b w (P.weylCoweightAction w μ).toAdd
  have hw : P.toLinearMap (w • twoWeylVector P b) (P.weylCoweightAction w μ).toAdd =
      P.toLinearMap (twoWeylVector P b) μ.toAdd := by
    simpa using toLinearMap_smul_weylGroupFlipEquiv_smul P w (twoWeylVector P b) μ.toAdd
  rw [map_neg, LinearMap.neg_apply]
  lia

/-- **The Weyl displacement of `Σ` is divisible by `2`**: for `w` in the Weyl group there is a
cocharacter `δ` of the dual torus with `⟨Σ, w μ⟩ = 2 δ(μ) + ⟨Σ, μ⟩`, where `Σ` is the sum of the
positive roots. The cocharacters are written multiplicatively. -/
theorem exists_coweightCocharacter_twoWeylVector_comp_weylCoweightAction_eq [Finite ι] (b : P.Base)
    (w : P.weylGroup) :
    ∃ δ : Multiplicative N →* Multiplicative ℤ,
      (P.flip.coweightCocharacter (twoWeylVector P b)).comp (P.weylCoweightAction w).toMonoidHom =
        δ ^ 2 * P.flip.coweightCocharacter (twoWeylVector P b) :=
  ⟨(P.flip.coweightCocharacter (-latticeDotAction P b w 0)).comp
    (P.weylCoweightAction w).toMonoidHom, MonoidHom.ext fun μ ↦ Multiplicative.toAdd.injective <| by
      simpa using P.toLinearMap_twoWeylVector_weylCoweightAction b w μ⟩

/-- The inverse of the value of the cocycle `w ↦ ((w Σ - Σ) / 2)(q)` at `w μ` is
`q ^ ((⟨Σ, w μ⟩ - ⟨Σ, μ⟩) / 2)`. The quotient is exact. -/
theorem inv_weylTwist_apply_weylCoweightAction [Finite ι] [CommMonoid k] (b : P.Base) (q : kˣ)
    (w : P.weylGroup) (μ : Multiplicative N) :
    (P.weylTwist b q w (P.weylCoweightAction w μ))⁻¹ =
      q ^ ((P.toLinearMap (twoWeylVector P b) (P.weylCoweightAction w μ).toAdd -
        P.toLinearMap (twoWeylVector P b) μ.toAdd) / 2) := by
  rw [weylTwist_apply, cocharacterHom_apply, flip_toLinearMap, LinearMap.flip_apply, ← zpow_neg,
    P.toLinearMap_twoWeylVector_weylCoweightAction, add_sub_cancel_right,
    Int.mul_ediv_cancel_left _ two_ne_zero, map_neg, LinearMap.neg_apply]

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

/-- The defining equation of `RootPairing.fixedWeylTwist`. -/
theorem fixedWeylTwist_def : P.fixedWeylTwist σ b q =
    (P.weylTwist b q).compDual (P.fixedWeylGroup σ).subtype (P.fixedCoweightsSubtype σ)
      (P.fixedCoweightsSubtype_fixedWeylCoweightAction σ) :=
  (rfl)

@[simp]
theorem fixedWeylTwist_apply (w : P.fixedWeylGroup σ)
    (μ : Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :
    P.fixedWeylTwist σ b q w μ = P.weylTwist b q w (.ofAdd (μ.toAdd : N)) := by
  rw [fixedWeylTwist_def, CrossedCocycle.compDual_apply, MonoidHom.comp_apply]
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

end Fixed

end RootPairing
