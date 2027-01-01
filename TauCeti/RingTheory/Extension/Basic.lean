/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Basic

/-!
# Homomorphisms of presentations and their kernels

Let `P → S` be a presentation of an `R`-algebra `S` and `Q → S'` a presentation of an
`R'`-algebra `S'`, with algebra structures of `R'` over `R` and of `S'` over `S`. A homomorphism of
presentations `f : P → Q` is compatible with the maps to `S` and `S'`, so it sends the kernel of
`P → S` into the kernel of `Q → S'`.

## Main results

* `Algebra.Extension.Hom.ker_le_comap_ker`: a homomorphism of presentations sends kernel into
  kernel.
* `Algebra.Extension.Hom.isScalarTower`: if there is a homomorphism of presentations over `S → S'`,
  then `S → S'` is a map of `R`-algebras.
-/

public section

namespace Algebra.Extension

universe w w' u v u' v'

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {P : Extension.{w} R S}
  {R' : Type u'} {S' : Type v'} [CommRing R'] [CommRing S'] [Algebra R' S']
  {Q : Extension.{w'} R' S'} [Algebra R R'] [Algebra S S']

/-- A homomorphism of presentations sends the kernel of the first into the kernel of the
second. -/
theorem Hom.ker_le_comap_ker (f : P.Hom Q) : P.ker ≤ Q.ker.comap f.toRingHom := fun x hx ↦ by
  simp [RingHom.mem_ker, RingHom.mem_ker.1 hx]

/-- A homomorphism of presentations over `S → S'` can only exist if `S → S'` is compatible with the
maps from `R`. -/
theorem Hom.isScalarTower [Algebra R S'] [IsScalarTower R R' S'] (f : P.Hom Q) :
    IsScalarTower R S S' :=
  .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R P.Ring S, ← f.algebraMap_toRingHom, f.toRingHom_algebraMap,
      ← IsScalarTower.algebraMap_apply R' Q.Ring S', ← IsScalarTower.algebraMap_apply R R' S']

end Algebra.Extension
