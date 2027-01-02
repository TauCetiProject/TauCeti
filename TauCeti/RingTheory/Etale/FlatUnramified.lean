/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Unramified.LocalStructure

/-!
# Formal étaleness of flat unramified algebras

An essentially finite type, flat, formally unramified algebra `S` over any ring `R` is formally
étale (`Algebra.FormallyEtale.of_flat_of_formallyUnramified`), without any finite presentation
hypothesis. In particular, applied to a local ring `S_q` essentially of finite type over `R`, this
gives étaleness at `q` from flatness of `S_q` and unramifiedness at `q`, without flatness of all of
`S`.

Now let `R` be a noetherian ring and `S` a flat, formally unramified `R`-algebra of finite type.
Then `S` is finitely presented over `R`, since `R` is noetherian, and hence étale over `R` by
Mathlib's `Algebra.Etale.of_formallyUnramified_of_flat`.

This last result is a theorem rather than an instance: `Algebra.Etale` already implies flatness and
formal unramifiedness through Mathlib instances, so an instance would create a cycle. A typical
application is a finite, torsion-free, formally unramified algebra `S` over a Dedekind domain `R`,
for instance a finite unramified extension of discrete valuation rings, where flatness comes from
Mathlib's instance that torsion-free modules over a Dedekind domain are flat. The existing instance
`TauCeti.AlgebraicGeometry.etale_specAlgebraMap` then makes `Spec S ⟶ Spec R` étale, hence smooth,
so the smooth base change of Néron models `TauCeti.AlgebraicGeometry.Neron.NeronModel.baseChange`
applies along it. Unramified extensions of discrete valuation rings that are not of finite type,
such as the completion or the strict henselization, are not covered.

## Main results

* `Algebra.FormallyEtale.of_flat_of_formallyUnramified`: an essentially finite type, flat, formally
  unramified algebra is formally étale.
* `TauCeti.Algebra.Etale.of_formallyUnramified_of_flat_of_isNoetherianRing`: a flat, formally
  unramified algebra of finite type over a noetherian ring is étale.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique IV*, Quatrième partie,
  Publ. Math. IHÉS 32 (1967), Théorème 17.6.1: a morphism locally of finite presentation is étale
  if and only if it is flat and unramified.
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 2(c), for the application to Néron
  models along unramified base change.
-/

public section

open Algebra in
/-- An essentially finite type, flat, formally unramified `R`-algebra is formally étale over `R`.
In particular, applying this to `S_q` shows that an `R`-algebra `S` is étale over `R` at a prime `q`
whenever `S_q` is essentially of finite type and flat over `R` and `S` is unramified over `R` at
`q`. -/
theorem Algebra.FormallyEtale.of_flat_of_formallyUnramified {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [EssFiniteType R S] [Module.Flat R S] [FormallyUnramified R S] :
    FormallyEtale R S := by
  refine etaleLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun ⟨q, _⟩ ↦ ?_)
  let T := Localization.AtPrime q
  have : Module.Flat R T := .trans R S T
  have : FormallyUnramified R T := .comp R S T
  obtain ⟨P, Q, _, θ, hsurj⟩ :=
    FormallyUnramified.exists_standardEtale_localization_surjective R T
  let D := Localization.AtPrime Q
  algebraize [θ.toRingHom]
  have hθ : ⇑(algebraMap D T) = θ := funext θ.algebraMap_toAlgebra_apply
  have : IsScalarTower R D T := .of_algebraMap_eq fun r ↦ by rw [hθ, θ.commutes]
  have : Module.Flat D T := FormallyUnramified.flat_of_restrictScalars R D T
  have : IsLocalHom (algebraMap D T) := .of_surjective _ (by rwa [hθ])
  have : Module.FaithfullyFlat D T := .of_flat_of_isLocalHom
  have hinj : Function.Injective θ := by
    rw [← hθ]
    exact FaithfulSMul.algebraMap_injective D T
  exact FormallyEtale.of_equiv (AlgEquiv.ofBijective θ ⟨hinj, hsurj⟩)

namespace TauCeti.Algebra.Etale

/-- A flat, formally unramified algebra of finite type over a noetherian ring is étale. -/
theorem of_formallyUnramified_of_flat_of_isNoetherianRing {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [Algebra.FiniteType R S] [Module.Flat R S]
    [Algebra.FormallyUnramified R S] : Algebra.Etale R S :=
  have : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  Algebra.Etale.of_formallyUnramified_of_flat

end TauCeti.Algebra.Etale
