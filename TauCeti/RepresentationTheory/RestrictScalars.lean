/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants

/-!
# Restricting the scalars of a representation

A representation of a monoid `G` on a `k`-module `V` is also a representation over any semiring
`R` acting on `V` compatibly with `k`, in the sense of `LinearMap.CompatibleSMul V V R k`: every
`k`-linear operator is then `R`-linear. `Representation.restrictScalars` packages this
observation.

The main instance is `R = ℤ` for an additive group `V`, through
`LinearMap.CompatibleSMul.intModule`: `ρ.restrictScalars ℤ` reads `ρ` as a representation on the
underlying abelian group. It is the discrete counterpart of
`ContRepresentation.restrictScalarsInt`. It is what lets a representation that is naturally
linear over a larger ring, such as a quotient `M ⧸ r • M` of a module over the valuation ring of a
local field, be compared with integral representations that carry no such structure, such as the
unit group of a local field. Tate cohomology and the Herbrand quotient of such a comparison are
taken in `Rep ℤ G`.

## Main definitions

* `Representation.restrictScalars`: a representation over `k`, read as a representation over a
  compatible semiring `R` with the same operators.
* `Representation.Equiv.restrictScalars`: the same change of scalars on equivalences.
* `Representation.Equiv.map_symm_map_restrictScalars`,
  `Representation.Equiv.map_map_symm_restrictScalars`: the images of `R`-submodules under an
  equivalence over `k` and under its inverse undo each other.
* `Representation.Equiv.map_trans_restrictScalars`: the images of `R`-submodules under a composite
  of two equivalences over `k`.
* `Representation.restrictScalars_prod`: restriction of scalars commutes with products of
  representations.
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
variable (R : Type*) [Semiring R] [Module R V] [LinearMap.CompatibleSMul V V R k]

/-- A representation on a `k`-module, read as a representation over a semiring `R` whose action
is compatible with that of `k`: each operator is restricted to an `R`-linear map. For `R = ℤ`
this reads `ρ` as a representation on the underlying abelian group. Its operators are those of
`ρ` (`Representation.restrictScalars_apply`). -/
def restrictScalars (ρ : Representation k G V) : Representation R G V where
  toFun g := (ρ g).restrictScalars R
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- The operators of `ρ.restrictScalars R` are those of `ρ`. -/
@[simp]
theorem restrictScalars_apply (ρ : Representation k G V) (g : G) (v : V) :
    ρ.restrictScalars R g v = ρ g v :=
  (rfl)

section Equivalence

variable {W : Type*} [AddCommMonoid W] [Module k W] [Module R W]
  [LinearMap.CompatibleSMul W W R k] [LinearMap.CompatibleSMul V W R k]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- The equivalence between the restrictions of `ρ` and `σ` to `R` induced by the
`k`-linear equivalence `e`. Both the forward and inverse maps are unchanged. -/
def Equiv.restrictScalars (e : ρ.Equiv σ) :
    (ρ.restrictScalars R).Equiv (σ.restrictScalars R) :=
  Equiv.mk (e.toLinearEquiv.restrictScalars R) fun g ↦ LinearMap.ext fun v ↦ by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, Equiv.toLinearEquiv_apply, restrictScalars_apply] using
      e.toIntertwiningMap.isIntertwining _ _ g v

@[simp]
theorem Equiv.restrictScalars_apply (e : ρ.Equiv σ) (v : V) :
    e.restrictScalars R v = e v :=
  (rfl)

@[simp]
theorem Equiv.restrictScalars_symm_apply (e : ρ.Equiv σ) (w : W) :
    (e.restrictScalars R).symm w = e.symm w :=
  (rfl)

@[simp]
theorem Equiv.restrictScalars_toLinearEquiv (e : ρ.Equiv σ) :
    (e.restrictScalars R).toLinearEquiv = e.toLinearEquiv.restrictScalars R :=
  (rfl)

variable {R}

omit [LinearMap.CompatibleSMul V V R k] [LinearMap.CompatibleSMul W W R k] in
/-- The image of an `R`-submodule under an equivalence of representations over `k` is carried back
to it by the inverse. -/
@[simp]
theorem Equiv.map_symm_map_restrictScalars [LinearMap.CompatibleSMul W V R k] (e : ρ.Equiv σ)
    (L : Submodule R V) :
    (L.map (e.toLinearMap.restrictScalars R)).map (e.symm.toLinearMap.restrictScalars R) = L := by
  ext
  simp

omit [LinearMap.CompatibleSMul V V R k] [LinearMap.CompatibleSMul W W R k] in
/-- The image of an `R`-submodule under the inverse of an equivalence of representations over `k`
is carried back to it by the equivalence. -/
@[simp]
theorem Equiv.map_map_symm_restrictScalars [LinearMap.CompatibleSMul W V R k] (e : ρ.Equiv σ)
    (M : Submodule R W) :
    (M.map (e.symm.toLinearMap.restrictScalars R)).map (e.toLinearMap.restrictScalars R) = M := by
  ext
  simp

omit [LinearMap.CompatibleSMul V V R k] [LinearMap.CompatibleSMul W W R k] in
/-- The image of an `R`-submodule under a composite of equivalences of representations over `k`. -/
theorem Equiv.map_trans_restrictScalars {U : Type*} [AddCommMonoid U] [Module k U] [Module R U]
    [LinearMap.CompatibleSMul W U R k] [LinearMap.CompatibleSMul V U R k]
    {τ : Representation k G U} (e : ρ.Equiv σ) (e' : σ.Equiv τ) (L : Submodule R V) :
    L.map ((e.trans e').toLinearMap.restrictScalars R) =
      (L.map (e.toLinearMap.restrictScalars R)).map (e'.toLinearMap.restrictScalars R) := by
  rw [← Submodule.map_comp, ← LinearMap.restrictScalars_comp, ← Equiv.toLinearMap_trans]

end Equivalence

variable {W : Type*} [AddCommMonoid W] [Module k W] [Module R W]
  [LinearMap.CompatibleSMul W W R k] [LinearMap.CompatibleSMul (V × W) (V × W) R k]

/-- Restricting scalars preserves the submodule of invariant vectors. -/
@[simp] theorem invariants_restrictScalars {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (R : Type*) [CommRing R] [Module R V]
    [SMul R k] [IsScalarTower R k V]
    (ρ : Representation k G V) :
    (ρ.restrictScalars R).invariants = ρ.invariants.restrictScalars R := by
  ext; simp

/-- Restriction of scalars commutes with products of representations: restricting the
product is the product of the restrictions. The product carrier carries the compatibility
hypothesis `LinearMap.CompatibleSMul (V × W) (V × W) R k` explicitly, since Mathlib has
no product instance for `LinearMap.CompatibleSMul` (only the pi-type instance
`LinearMap.CompatibleSMul.pi`). -/
@[simp]
theorem restrictScalars_prod (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.prod σ).restrictScalars R = (ρ.restrictScalars R).prod (σ.restrictScalars R) := by
  ext g v <;> simp [Representation.restrictScalars_apply]

end Representation
