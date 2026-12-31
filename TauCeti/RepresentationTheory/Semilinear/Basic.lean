/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# Operators of a representation as semilinear maps

Let `ρ` be a `k`-linear representation of a monoid `G` on `V`, and let `V` also be a module over a
semiring `R`. If the operator `ρ g` satisfies `ρ g (a • v) = σ a • ρ g v` for a ring endomorphism
`σ` of `R`, it is a `σ`-semilinear map of `R`-modules. This file bundles it as such, so that the
API of semilinear maps applies to it. The main case is a semilinear representation of a Galois
group `Gal(L/k)` on an `L`-vector space, where `σ` is `g` itself.

For an action given by instances (`DistribMulAction G V` with `SMulDistribClass G R V`) instead of
a `Representation`, the corresponding map is `TauCeti.DistribMulAction.toSemilinearMap`.

## Main definitions

* `Representation.toSemilinearMap`: the operator `ρ g` as a `σ`-semilinear map.

## Main results

* `Representation.toSemilinearMap_one`, `Representation.toSemilinearMap_mul`: the semilinear maps
  of `1` and of a product.
-/

public section

namespace Representation

variable {k G R V : Type*} [Semiring k] [Monoid G] [Semiring R] [AddCommMonoid V] [Module k V]
  [Module R V] (ρ : Representation k G V)

/-- The operator `ρ g`, as a map of `R`-modules semilinear along a ring endomorphism `σ` of `R`
with `ρ g (a • v) = σ a • ρ g v`. -/
def toSemilinearMap (g : G) {σ : R →+* R} (h : ∀ (a : R) (v : V), ρ g (a • v) = σ a • ρ g v) :
    V →ₛₗ[σ] V :=
  { ρ g with map_smul' := h }

/-- `ρ.toSemilinearMap g h` has the values of `ρ g`. -/
theorem toSemilinearMap_apply (g : G) {σ : R →+* R}
    (h : ∀ (a : R) (v : V), ρ g (a • v) = σ a • ρ g v) (v : V) :
    ρ.toSemilinearMap g h v = ρ g v :=
  (rfl)

/-- `ρ.toSemilinearMap g h` and `ρ g` are the same function. -/
@[simp]
theorem coe_toSemilinearMap (g : G) {σ : R →+* R}
    (h : ∀ (a : R) (v : V), ρ g (a • v) = σ a • ρ g v) : ⇑(ρ.toSemilinearMap g h) = ρ g :=
  funext (ρ.toSemilinearMap_apply g h)

/-- The semilinear map of `1` is the identity. -/
@[simp]
theorem toSemilinearMap_one :
    ρ.toSemilinearMap 1 (σ := RingHom.id R) (fun a v ↦ by simp) = LinearMap.id :=
  LinearMap.ext fun v ↦ by simp

/-- The semilinear map of a product is the composite of the semilinear maps of the factors. -/
theorem toSemilinearMap_mul {g g' : G} {σ σ' σ'' : R →+* R} [RingHomCompTriple σ' σ σ'']
    (h : ∀ (a : R) (v : V), ρ g (a • v) = σ a • ρ g v)
    (h' : ∀ (a : R) (v : V), ρ g' (a • v) = σ' a • ρ g' v) :
    ρ.toSemilinearMap (g * g') (σ := σ'')
        (fun a v ↦ by simp [h, h', RingHomCompTriple.comp_apply (σ₁₂ := σ') (σ₂₃ := σ)]) =
      (ρ.toSemilinearMap g h).comp (ρ.toSemilinearMap g' h') :=
  LinearMap.ext fun v ↦ by simp

end Representation
