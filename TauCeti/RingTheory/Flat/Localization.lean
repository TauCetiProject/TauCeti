/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flatness over the base ring of localizations and of modules over flat algebras

Mathlib's `Module.Flat.of_isLocalizedModule` shows that a localization `M'` of a flat `S`-module
`M` at a submonoid `T` is flat over the localized ring. This file records that `M'` is flat over
`S` itself, which follows since the localized ring is flat over `S`. It also records the
transitivity of flatness for a free module over a ring `A` on which `S` acts through a flat ring
map `S →+* A`, stated without an `Algebra S A` instance.

## Main statements

* `IsLocalizedModule.flat`: a localization of a flat module is flat over the base ring.
* `Module.Flat.of_free_of_smul_eq`: a free `A`-module is flat over `S` when `S` acts on it through
  a flat ring map `S →+* A`.
-/

public section

namespace IsLocalizedModule

/-- A localization of a flat module is flat over the same ring. -/
theorem flat {S M M' : Type*} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S M'] [Module.Flat S M] (T : Submonoid S) (f : M →ₗ[S] M') [IsLocalizedModule T f] :
    Module.Flat S M' :=
  have : Module.Flat S (LocalizedModule T M) := .trans S (Localization T) _
  .of_linearEquiv (IsLocalizedModule.iso T f).symm

end IsLocalizedModule

/-- Let `S` act on a free `A`-module `M` through a flat ring homomorphism `g : S →+* A`. Then `M` is
flat over `S`. -/
theorem Module.Flat.of_free_of_smul_eq {S A M : Type*} [CommRing S] [CommRing A] (g : S →+* A)
    (hg : g.Flat) [AddCommGroup M] [Module A M] [mS : Module S M] [Module.Free A M]
    (hM : ∀ (r : S) (x : M), r • x = g r • x) : Module.Flat S M := by
  let : Algebra S A := g.toAlgebra
  have : Module.Flat S A := hg
  have : IsScalarTower S A M := .of_algebraMap_smul fun r x ↦ (hM r x).symm
  exact .trans S A M
