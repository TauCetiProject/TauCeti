/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Reductive.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SphericalCharacter
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence

/-!
# The systems of spherical classes of the constituents of a joint module

Let `G` be an affine group over a number field `F`. An automorphic representation of `G` is an
irreducible admissible subquotient `π` of the joint module of automorphic forms: a
`(𝔤, K)`-module with a commuting action of the finite adelic points `G(𝔸_f)`. If Satake parameters
are given at every finite place `v` (`TauCeti.Langlands.SphericalParametrization`), the action of
`G(𝔸_f)` on `π` has a set `c_v(π)` of spherical classes, with one element if `v` is spherical for
`π` and with none otherwise. The family `v ↦ c_v(π)` is the *spherical system* of `π`.

This file defines the set of spherical systems of all irreducible admissible subquotients of a joint
module. For the module of automorphic forms, this is the set of systems between which Langlands'
principle of functoriality predicts a transfer.

The spherical system is defined without the factorization `π = ⊗ π_v`: a group element at `v` acts
on `π` through the embedding of `G(F_v)` in `G(𝔸_f)`. An irreducible admissible `π` is spherical at
almost all places, if the spherical Hecke algebras are commutative at almost all places.

## Main definitions

* `TauCeti.GKModule.CommutingAction.sphericalSystems`: the set of spherical systems of the
  irreducible admissible subquotients of a joint module.

## Main results

* `TauCeti.GKModule.CommutingAction.mem_sphericalSystems_of_isIrreducibleAdmissibleSubquotientOf`:
  the spherical system of every irreducible admissible subquotient, in any universe, belongs to the
  set.
* `TauCeti.GKModule.CommutingAction.sphericalSystems_conj`: compatibility with the transport of
  Satake parameters to a conjugate.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.eventually_classes_nonempty`: almost all places
  are spherical.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §10.
* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain Representation TauCeti.AdelicPoints
  TauCeti.IntegralModel TauCeti.Langlands
open TauCeti.Langlands.LGroup (LocalClasses)

namespace TauCeti.GKModule.CommutingAction

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type u} [Field F] [Algebra R F]
  [IsFractionRing R F] {H : Type u} [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H]
  {X : _root_.CommHopfAlgCat.{0} ℂ} {W : Type*} [Group W] {σ : W →* Aut X} [Finite σ.range]
  {Wl : HeightOneSpectrum R → Type*} [∀ v, Group (Wl v)] {ι ι' : ∀ v, Wl v →* W}
  {I : ∀ v, Subgroup (Wl v)} [∀ v, (I v).Normal] {Fr : ∀ v, Wl v ⧸ I v}
  {𝔤 K : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Monoid K] {Ad : Representation ℂ K 𝔤}
  [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V]
  [LieModule ℂ 𝔤 V] {M : GKModule Ad V} (A : M.CommutingAction (FiniteAdelicPoints R F H))
  {V' : Type*} [AddCommGroup V'] [Module ℂ V'] [LieRingModule 𝔤 V'] [LieModule ℂ 𝔤 V']
  {N : GKModule Ad V'} {B : N.CommutingAction (FiniteAdelicPoints R F H)}

/-- **The spherical systems of a joint module** `A`: the systems `v ↦ c_v(π)` of spherical classes
of the irreducible admissible subquotients `π` of `A`, for given Satake parameters `s v` at the
finite places. Every subquotient is equivalent to a quotient `U / T` of stable submodules, so these
suffice; see `mem_sphericalSystems_of_isIrreducibleAdmissibleSubquotientOf` for all subquotients. -/
def sphericalSystems (s : ∀ v, SphericalParametrization F H v σ (ι v) (I v) (Fr v)) :
    Set (∀ v, LocalClasses σ (ι v) (I v) ℂ) :=
  {c | ∃ (U : GKSubmodule M) (hU : A.IsStable U) (T : GKSubmodule (M.submodule U))
    (hT : (A.submodule U hU).IsStable T),
      ((A.submodule U hU).quotient T hT).IsIrreducibleAdmissibleSubquotientOf A ∧
        (fun v ↦ (s v).classes ((A.submodule U hU).quotient T hT).ρ) = c}

variable {A} {s s' : ∀ v, SphericalParametrization F H v σ (ι v) (I v) (Fr v)}
  {c : ∀ v, LocalClasses σ (ι v) (I v) ℂ}

/-- The definition of the spherical systems. -/
theorem mem_sphericalSystems_iff : c ∈ A.sphericalSystems s ↔
    ∃ (U : GKSubmodule M) (hU : A.IsStable U) (T : GKSubmodule (M.submodule U))
      (hT : (A.submodule U hU).IsStable T),
        ((A.submodule U hU).quotient T hT).IsIrreducibleAdmissibleSubquotientOf A ∧
          (fun v ↦ (s v).classes ((A.submodule U hU).quotient T hT).ρ) = c :=
  .rfl

/-- **Every irreducible admissible subquotient of `A` has a spherical system in the set.** -/
theorem mem_sphericalSystems_of_isIrreducibleAdmissibleSubquotientOf
    (s : ∀ v, SphericalParametrization F H v σ (ι v) (I v) (Fr v))
    (h : B.IsIrreducibleAdmissibleSubquotientOf A) :
    (fun v ↦ (s v).classes B.ρ) ∈ A.sphericalSystems s := by
  obtain ⟨U, hU, T, hT, he⟩ := h.isSubquotientOf.exists_isEquivalent_quotient
  obtain ⟨e⟩ := he.nonempty_equiv
  exact ⟨U, hU, T, hT, he.isIrreducibleAdmissibleSubquotientOf_iff.2 h,
    funext fun v ↦ (s v).classes_congr e⟩

/-! ### Dependence on the Satake parameters -/

/-- **The spherical systems depend on the Satake parameters at almost all places only**: if `s` and
`s'` agree at almost all places, then every system for `s` agrees at almost all places with a system
for `s'`. -/
theorem exists_mem_sphericalSystems_eventually_eq (hs : ∀ᶠ v in cofinite, s v = s' v)
    (hc : c ∈ A.sphericalSystems s) :
    ∃ c' ∈ A.sphericalSystems s', ∀ᶠ v in cofinite, c v = c' v := by
  obtain ⟨U, hU, T, hT, h, rfl⟩ := hc
  exact ⟨_, ⟨U, hU, T, hT, h, rfl⟩, hs.mono fun v hv ↦ by simp only [hv]⟩

/-- **Transport to conjugates**: the spherical systems for conjugates `ι' v` of the homomorphisms
`ι v` are the transports of those for `ι v`. -/
theorem sphericalSystems_conj {u : HeightOneSpectrum R → W}
    (hι : ∀ v w, ι' v w = u v * ι v w * (u v)⁻¹) :
    A.sphericalSystems (fun v ↦ (s v).conj (hι v)) =
      (fun c v ↦ (c v).conj (hι v)) '' A.sphericalSystems s := by
  ext c
  simp only [Set.mem_image, mem_sphericalSystems_iff, SphericalParametrization.conj_classes]
  constructor
  · rintro ⟨U, hU, T, hT, h, rfl⟩
    exact ⟨_, ⟨U, hU, T, hT, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨U, hU, T, hT, h, rfl⟩, rfl⟩
    exact ⟨U, hU, T, hT, h, rfl⟩

/-! ### Almost all places are spherical -/

/-- **Almost all places are spherical** for an irreducible admissible joint module `B`. Let the
subgroups `K_v` be the integral points of a model of `G` at almost all places, and let them be
hyperspecial with commutative Hecke algebra at almost all places. Let inertia act trivially on the
dual group at almost all places. Then `B` has a spherical class at almost all places.

If `G` is connected reductive and `F` has characteristic zero, the subgroups are hyperspecial by
`TauCeti.IntegralModel.SIntegerModel.eventually_isHyperspecial_level`. -/
theorem IsIrreducible.eventually_classes_nonempty
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers F)] (hB : B.IsIrreducible)
    (hadm : B.IsAdmissible) {S : Set (HeightOneSpectrum R)} (Mo : SIntegerModel R F H S)
    (hS : S.Finite) (hs : ∀ᶠ v in cofinite, (s v).level = Mo.level v)
    (hyp : ∀ᶠ v in cofinite, IsHyperspecial (Mo.level v))
    (hcomm : ∀ᶠ v in cofinite, IsMulCommutative ((Mo.level v).HeckeFunctionAlgebra ℂ))
    (hσ : ∀ᶠ v in cofinite, I v ≤ (σ.comp (ι v)).ker) :
    ∀ᶠ v in cofinite, ∃ h, ((s v).classes B.ρ h).Nonempty := by
  filter_upwards [hs, hyp, hσ,
    hB.eventually_existsUnique_hasSphericalCharacter_level hadm Mo hS hcomm] with v hs hyp hσ hχ
  refine ⟨hσ, SphericalParametrization.classes_nonempty_iff.2 ?_⟩
  rw [hs, ← comp_ρ]
  exact ⟨hyp, hχ.exists⟩

end TauCeti.GKModule.CommutingAction
