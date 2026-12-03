/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.Topology.Connected.PathConnected

/-!
# The monoid of path components of a topological monoid

For a topological monoid `M`, the path components `ZerothHomotopy M` form a monoid: if `γ` joins
`a` to `a'` and `δ` joins `b` to `b'`, then `t ↦ γ t * δ t` joins `a * b` to `a' * b'` (Mathlib's
`Joined.mul`), so multiplication descends to path components. For a group with continuous
multiplication the path components form a group, and no continuity of inversion is needed. Being
joined by a path is therefore a multiplicative congruence `ZerothHomotopy.pathCon`, and all the
algebraic structure is that of the quotient `Con.Quotient`. The quotient map `ZerothHomotopy.mk` is
then the monoid homomorphism `ZerothHomotopy.mkMonoidHom`.

The monoid structure is needed for topological monoids which are not groups, such as the
Fredholm operators on a Banach space under composition, whose path components form a group only
a posteriori. For a topological group `G` the same group is Mathlib's quotient
`G ⧸ Subgroup.pathComponentOne G`, by `QuotientGroup.mk_eq_mk_iff_joined_pathComponentOne`.

## Main definitions

* `ZerothHomotopy.pathCon`: being joined by a path, as a congruence relation on a topological
  magma.
* `ZerothHomotopy.instMonoid`, `ZerothHomotopy.instCommMonoid`, `ZerothHomotopy.instGroup`,
  `ZerothHomotopy.instCommGroup`: the monoid and group structures on path components, with additive
  versions.
* `ZerothHomotopy.mkMonoidHom`: the quotient map as a monoid homomorphism.
* `ZerothHomotopy.liftMonoidHom`: a monoid homomorphism constant along paths, descended to path
  components.
-/

public section

namespace ZerothHomotopy

variable {M : Type*} [TopologicalSpace M]

section Mul

variable [Mul M] [ContinuousMul M]

variable (M) in
/-- Being joined by a path is a congruence relation on a topological magma: if `γ` joins `a` to
`a'` and `δ` joins `b` to `b'`, then `t ↦ γ t * δ t` joins `a * b` to `a' * b'`. Its underlying
setoid is `pathSetoid M`, so its quotient is `ZerothHomotopy M`. -/
@[expose, to_additive pathAddCon /-- Being joined by a path is an additive congruence relation on a
topological additive magma. Its underlying setoid is `pathSetoid M`, so its quotient is
`ZerothHomotopy M`. -/]
def pathCon : Con M where
  toSetoid := pathSetoid M
  mul' := Joined.mul

@[to_additive (attr := simp) pathAddCon_apply]
theorem pathCon_apply (a b : M) : pathCon M a b ↔ Joined a b :=
  Iff.rfl

/-- Multiplication of path components of a topological magma, pointwise multiplication of paths
joining the representatives. -/
@[to_additive /-- Addition of path components of a topological additive magma, pointwise addition
of paths joining the representatives. -/]
instance instMul : Mul (ZerothHomotopy M) :=
  inferInstanceAs (Mul (pathCon M).Quotient)

@[to_additive (attr := simp)]
theorem mk_mul (a b : M) : mk (a * b) = mk a * mk b :=
  (rfl)

end Mul

/-- The path component of `1`. -/
@[to_additive /-- The path component of `0`. -/]
instance instOne [One M] : One (ZerothHomotopy M) where
  one := mk 1

@[to_additive (attr := simp)]
theorem mk_one [One M] : mk (1 : M) = 1 :=
  (rfl)

/-- The path components of a topological unital magma form a unital magma. -/
@[to_additive /-- The path components of a topological additive unital magma form an additive
unital magma. -/]
instance instMulOneClass [MulOneClass M] [ContinuousMul M] : MulOneClass (ZerothHomotopy M) :=
  inferInstanceAs (MulOneClass (pathCon M).Quotient)

/-- The path components of a topological monoid form a monoid. -/
@[to_additive /-- The path components of a topological additive monoid form an additive
monoid. -/]
instance instMonoid [Monoid M] [ContinuousMul M] : Monoid (ZerothHomotopy M) :=
  inferInstanceAs (Monoid (pathCon M).Quotient)

/-- The path components of a commutative topological monoid form a commutative monoid. -/
@[to_additive /-- The path components of a commutative topological additive monoid form a
commutative additive monoid. -/]
instance instCommMonoid [CommMonoid M] [ContinuousMul M] : CommMonoid (ZerothHomotopy M) :=
  inferInstanceAs (CommMonoid (pathCon M).Quotient)

variable (M) in
/-- The quotient map from a topological unital magma (for instance a monoid) to its path
components, as a monoid homomorphism. -/
@[to_additive /-- The quotient map from a topological additive unital magma (for instance an
additive monoid) to its path components, as an additive monoid homomorphism. -/]
def mkMonoidHom [MulOneClass M] [ContinuousMul M] : M →* ZerothHomotopy M :=
  (pathCon M).mk'

@[to_additive (attr := simp)]
theorem mkMonoidHom_apply [MulOneClass M] [ContinuousMul M] (a : M) : mkMonoidHom M a = mk a :=
  (rfl)

@[to_additive]
theorem mkMonoidHom_surjective [MulOneClass M] [ContinuousMul M] :
    Function.Surjective (mkMonoidHom M) :=
  mk_surjective

@[to_additive (attr := simp)]
theorem mk_pow [Monoid M] [ContinuousMul M] (a : M) (n : ℕ) : mk (a ^ n) = mk a ^ n :=
  map_pow (mkMonoidHom M) a n

section Lift

variable [MulOneClass M] [ContinuousMul M] {N : Type*} [MulOneClass N]

/-- A monoid homomorphism which is constant along paths descends to the path components of its
source, a topological unital magma. -/
@[to_additive /-- An additive monoid homomorphism which is constant along paths descends to the
path components of its source, a topological additive unital magma. -/]
def liftMonoidHom (f : M →* N) (hf : ∀ ⦃x y : M⦄, Path x y → f x = f y) :
    ZerothHomotopy M →* N :=
  (pathCon M).lift f fun _ _ h => hf h.somePath

@[to_additive (attr := simp)]
theorem liftMonoidHom_mk (f : M →* N) (hf : ∀ ⦃x y : M⦄, Path x y → f x = f y) (a : M) :
    liftMonoidHom f hf (mk a) = f a :=
  (rfl)

@[to_additive (attr := simp)]
theorem liftMonoidHom_comp_mkMonoidHom (f : M →* N) (hf : ∀ ⦃x y : M⦄, Path x y → f x = f y) :
    (liftMonoidHom f hf).comp (mkMonoidHom M) = f :=
  MonoidHom.ext fun _ => (rfl)

end Lift

section Group

variable [Group M] [ContinuousMul M]

/-- Inversion of path components of a topological group, pointwise inversion of the
representatives. Continuity of multiplication suffices (`Con.inv`). -/
@[to_additive /-- Negation of path components of a topological additive group, pointwise negation
of the representatives. Continuity of addition suffices (`AddCon.neg`). -/]
instance instInv : Inv (ZerothHomotopy M) :=
  inferInstanceAs (Inv (pathCon M).Quotient)

@[to_additive (attr := simp)]
theorem mk_inv (a : M) : mk a⁻¹ = (mk a)⁻¹ :=
  (rfl)

/-- The path components of a topological group form a group. -/
@[to_additive /-- The path components of a topological additive group form an additive group. -/]
instance instGroup : Group (ZerothHomotopy M) :=
  inferInstanceAs (Group (pathCon M).Quotient)

@[to_additive (attr := simp)]
theorem mk_div (a b : M) : mk (a / b) = mk a / mk b :=
  map_div (mkMonoidHom M) a b

@[to_additive (attr := simp)]
theorem mk_zpow (a : M) (n : ℤ) : mk (a ^ n) = mk a ^ n :=
  map_zpow (mkMonoidHom M) a n

end Group

/-- The path components of a commutative topological group form a commutative group. -/
@[to_additive /-- The path components of a commutative topological additive group form a
commutative additive group. -/]
instance instCommGroup [CommGroup M] [ContinuousMul M] : CommGroup (ZerothHomotopy M) :=
  inferInstanceAs (CommGroup (pathCon M).Quotient)

end ZerothHomotopy
