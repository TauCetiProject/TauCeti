/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Completion

import TauCeti.RingTheory.Affinoid.MaximalSpectrum
import TauCeti.RingTheory.Dagger.DaggerAlgebra.FaithfullyFlat

/-!
# Classical points of dagger algebras are functorial

Let `K` be a complete nontrivially normed ultrametric field. The classical points of a `K`-dagger
algebra `B` are its maximal ideals, `Sp B = MaximalSpectrum B`. Every `K`-algebra map `f : A → B`
into a dagger algebra contracts maximal ideals to maximal ideals, with no hypothesis on `A`
(`Ideal.comap_isMaximal_of_isDaggerAlgebra`): a maximal ideal `m` of `B` is the contraction of the
maximal ideal `m B̂` of the affinoid completion `B̂`, and maps into affinoid algebras contract
maximal ideals to maximal ideals. This gives the map of classical points
`AlgHom.daggerMaximalSpectrumComap f : Sp B → Sp A`, through which affinoid subdomains of dagger
algebras are defined.

## Main definitions

* `AlgHom.daggerMaximalSpectrumComap f`: the map `Sp B → Sp A` of classical points induced by a
  `K`-algebra map `f : A → B` into a dagger algebra.

## Main results

* `Ideal.comap_isMaximal_of_isDaggerAlgebra`: a `K`-algebra map into a dagger algebra contracts
  maximal ideals to maximal ideals.
* `AlgHom.daggerMaximalSpectrumComap_id`, `AlgHom.daggerMaximalSpectrumComap_comp`: functoriality.
-/

public section

open TauCeti.Dagger

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]
  [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]

/-- A `K`-algebra map into a dagger algebra contracts a maximal ideal to a maximal ideal. The
source need not be a dagger algebra. -/
theorem Ideal.comap_isMaximal_of_isDaggerAlgebra (f : A →ₐ[K] B) (m : Ideal B) [m.IsMaximal] :
    (m.comap f).IsMaximal := by
  -- `m` is the contraction of the maximal ideal `m B̂` of the affinoid completion `B̂`.
  have := isMaximal_map_toCompletion (K := K) m
  have := isAffinoidAlgebra_completion.comap_isMaximal ((toCompletion K B).comp f)
    (m.map (toCompletion K B))
  rwa [← Ideal.comap_comapₐ, comap_map_toCompletion] at this

namespace AlgHom

/-- The map of classical points `Sp B → Sp A` induced by a `K`-algebra map `f : A → B` into a
dagger algebra: a maximal ideal of `B` is sent to its contraction along `f`. -/
def daggerMaximalSpectrumComap (f : A →ₐ[K] B) : MaximalSpectrum B → MaximalSpectrum A :=
  fun y ↦ ⟨y.asIdeal.comap f, Ideal.comap_isMaximal_of_isDaggerAlgebra f y.asIdeal⟩

@[simp]
theorem daggerMaximalSpectrumComap_asIdeal (f : A →ₐ[K] B) (y : MaximalSpectrum B) :
    (f.daggerMaximalSpectrumComap y).asIdeal = y.asIdeal.comap f :=
  (rfl)

@[simp]
theorem daggerMaximalSpectrumComap_id :
    (AlgHom.id K B).daggerMaximalSpectrumComap = id :=
  funext fun y ↦ MaximalSpectrum.ext (Ideal.comap_idₐ (R := K) y.asIdeal)

@[simp]
theorem daggerMaximalSpectrumComap_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    (g.comp f).daggerMaximalSpectrumComap =
      f.daggerMaximalSpectrumComap ∘ g.daggerMaximalSpectrumComap :=
  funext fun _ ↦ MaximalSpectrum.ext (Ideal.comap_comapₐ f g).symm

end AlgHom
