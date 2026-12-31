/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Unramified.Finite

/-!
# Torsion-freeness along unramified base extensions

Let `S` be an `R`-algebra that embeds in an `S`-algebra which is flat over `R`, for instance an
algebra on which `f` is a nonzerodivisor and with `S[1/f]` étale over `R`. Then `S` is torsion free
over `R`. This file shows that the same holds after replacing `R` by an unramified algebra `R'`
essentially of finite type and `S` by a flat `S`-algebra `S'` over `R'`, for instance the local ring
of `R` at a prime `p` and the local ring of `S` at a prime over `p`. Torsion freeness by itself does
not localize over a base with zero divisors, since a nonzerodivisor of a localization of `R` need
not come from one of `R`.

## Main results

* `Module.IsTorsionFree.of_flat_of_formallyUnramified`: if an `R`-algebra `S` embeds in an
  `S`-algebra that is flat over `R`, then every flat `S`-algebra that is an algebra over a formally
  unramified, essentially finite type `R`-algebra `R'` is torsion free over `R'`.
-/

public section

open scoped TensorProduct

/-- Let `S` be an `R`-algebra that embeds in an `S`-algebra `B` which is flat over `R`, for instance
in an étale localization of `S`. Let `R'` be a formally unramified `R`-algebra essentially of finite
type and `S'` a flat `S`-algebra which is an algebra over `R'`, for instance the localizations of
`R` and `S` at a submonoid of `R`, or the local rings `R_p` and `S_q` for a prime `q` over `p`. Then
`S'` is torsion free over `R'`: it embeds in `S' ⊗[S] B`, which is flat over `R`, hence over
`R'`. -/
theorem Module.IsTorsionFree.of_flat_of_formallyUnramified {R S B : Type*} [CommRing R]
    [CommRing S] [CommRing B] [Algebra R S] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    [Module.Flat R B] (hB : Function.Injective (algebraMap S B)) (R' S' : Type*) [CommRing R']
    [Algebra R R'] [Algebra.EssFiniteType R R'] [Algebra.FormallyUnramified R R'] [CommRing S']
    [Algebra S S'] [Module.Flat S S'] [Algebra R' S'] [Algebra R S'] [IsScalarTower R S S']
    [IsScalarTower R R' S'] : Module.IsTorsionFree R' S' := by
  -- `S' ⊗[S] B` is flat over `B`, hence over `R`, hence over the unramified `R`-algebra `R'`.
  have : Module.Flat R (B ⊗[S] S') := .trans R B _
  have : Module.Flat R (S' ⊗[S] B) :=
    .of_linearEquiv ((Algebra.TensorProduct.comm S S' B).toLinearEquiv.restrictScalars R)
  have : Module.Flat R' (S' ⊗[S] B) :=
    Algebra.FormallyUnramified.flat_of_restrictScalars R R' _
  let g : S' →ₐ[R'] S' ⊗[S] B := Algebra.TensorProduct.includeLeft
  exact Function.Injective.moduleIsTorsionFree g
    (Algebra.TensorProduct.includeLeft_injective hB) (map_smul g)
