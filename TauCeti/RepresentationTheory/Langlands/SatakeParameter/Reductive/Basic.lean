/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Hyperspecial
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.AtPlace

/-!
# The spherical classes of a representation of the finite adelic points

Let `G = Spec H` be a connected reductive group over a number field `F`, and let `v` be a finite
place. Let the Weil group `W` of `F` act on the complex dual group `G^∨` of `G` by `σ`. Let
`ι : W_v → W` be the local Weil map, `I ⊆ W_v` the inertia group and `Fr ∈ W_v ⧸ I` the arithmetic
Frobenius element. Let `π` be a representation of `G(𝔸_f)`, for example the one given by an
automorphic representation of `G`. The place `v` is *spherical* for `π` if a chosen maximal compact
subgroup `K_v` of `G(F_v)` is hyperspecial and the Hecke algebra of `(G(F_v), K_v)` acts on the
space of `K_v`-fixed vectors of `π`, which is not zero, through a character. The *spherical class*
`c_v(π)` is then the Satake parameter of this character. It is a semisimple `G^∨(ℂ)`-conjugacy class
in the coset `G^∨(ℂ) ⋊ Fr` of `G^∨(ℂ) ⋊ (W_v ⧸ I)`.

This file defines the spherical class for given Satake parameters. The data are a structure
`TauCeti.Langlands.SphericalParametrization`. It consists of the subgroup `K_v` and, if `K_v` is
hyperspecial and `I` acts trivially on `G^∨`, of a map from the characters of the Hecke algebra to
the semisimple classes over `Fr`.

## What the data have to satisfy

The structure does not say that the map is the one of Satake. For the classes `c_v(π)` of the
Langlands programme the following has to hold. The statements about functoriality that use a
parametrization have their usual meaning only in this case.

* `G^∨` is the dual group of `G`, and `σ` is the action of `W` through the Galois group on the based
  root datum of `G`, for a fixed pinning of `G^∨`.
* `K_v` is hyperspecial at almost all places `v`. For the integral points of an integral model this
  is `TauCeti.IntegralModel.SIntegerModel.eventually_isHyperspecial_level`.
* The map is given by the normalized Satake isomorphism. So the parameter of the unramified
  constituent of the normalized induction of an unramified character `χ` of a maximal torus is the
  class of `χ`. In particular the map is a bijection onto the semisimple classes over `Fr`.

For `GL_n` the file `TauCeti.RepresentationTheory.Langlands.SatakeParameter.Reductive.GeneralLinear`
constructs the data.

## Main definitions

* `TauCeti.Langlands.SphericalParametrization`: a subgroup of `G(F_v)` with parameters for the
  characters of its Hecke algebra.
* `TauCeti.Langlands.SphericalParametrization.conj`: the transport to a conjugate of `ι`.
* `TauCeti.Langlands.SphericalParametrization.classes`: the set of spherical classes at `v` of a
  representation of `G(𝔸_f)`. It has one element if `v` is spherical, and is empty otherwise.

## Main results

* `TauCeti.Langlands.SphericalParametrization.subsingleton_classes`: there is at most one class.
* `TauCeti.Langlands.SphericalParametrization.classes_nonempty_iff`: there is a class exactly if `v`
  is spherical.
* `TauCeti.Langlands.SphericalParametrization.conj_classes`: compatibility with the transport.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§6, 7 and 10.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §§2 and 4.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain Representation TauCeti.AdelicPoints

namespace TauCeti.Langlands

open LGroup (ConjClass LocalClasses unramifiedAction)
open LGroup.ConjClass (unramifiedConjEquiv)

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type u} [Field F] [Algebra R F]
  [IsFractionRing R F] {H : Type u} [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H]
  {v : HeightOneSpectrum R} {A : _root_.CommHopfAlgCat.{0} ℂ} {W W' : Type*} [Group W] [Group W']

variable (F H v) in
/-- **Parameters for spherical Hecke characters** at the finite place `v`: a subgroup `K_v` of
`G(F_v)` and, if `K_v` is hyperspecial and `I` acts trivially on the dual group through `ι`, a
semisimple conjugacy class over `Fr` for every character of the Hecke algebra of `(G(F_v), K_v)`.

The intended data are a maximal compact subgroup and the normalized Satake parameters. This is not
part of the structure; see the module docstring. -/
structure SphericalParametrization (σ : W →* Aut A) [Finite σ.range] (ι : W' →* W)
    (I : Subgroup W') [I.Normal] (Fr : W' ⧸ I) where
  /-- The subgroup `K_v` of `G(F_v)`. -/
  level : Subgroup (LocalPoints R F H v)
  /-- The parameter of a character of the Hecke algebra of `(G(F_v), K_v)`. -/
  param (hK : IsHyperspecial level) (h : I ≤ (σ.comp ι).ker)
    (χ : level.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) : ConjClass (unramifiedAction σ ι I h) ℂ
  /-- The parameters lie over the Frobenius element. -/
  right_param (hK : IsHyperspecial level) (h : I ≤ (σ.comp ι).ker)
    (χ : level.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) : (param hK h χ).right = Fr
  /-- The parameters are semisimple. -/
  isSemisimple_param (hK : IsHyperspecial level) (h : I ≤ (σ.comp ι).ker)
    (χ : level.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) : (param hK h χ).IsSemisimple

namespace SphericalParametrization

attribute [simp] right_param

variable {σ : W →* Aut A} [Finite σ.range] {ι ι' : W' →* W} {I : Subgroup W'} [I.Normal]
  {Fr : W' ⧸ I} (s : SphericalParametrization F H v σ ι I Fr)

/-! ### Transport of the data -/

/-- **Transport to a conjugate.** If `ι'` is the conjugate of `ι` by `u ∈ W`, then the parameters
for `ι'` are the images of those for `ι` under the action of `u` on the dual group. -/
@[expose, simps level]
def conj {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹) : SphericalParametrization F H v σ ι' I Fr where
  level := s.level
  param hK h' χ :=
    have h := h'.trans (MonoidHom.ker_comp_eq_of_conj hι σ).le
    unramifiedConjEquiv hι h h' ℂ (s.param hK h χ)
  right_param := by simp
  isSemisimple_param hK h' χ :=
    (LGroup.ConjClass.isSemisimple_unramifiedConjEquiv_iff ..).2 (s.isSemisimple_param ..)

theorem conj_param {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹) (hK : IsHyperspecial s.level)
    (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ.comp ι').ker)
    (χ : s.level.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) :
    (s.conj hι).param hK h' χ = unramifiedConjEquiv hι h h' ℂ (s.param hK h χ) :=
  (rfl)

/-! ### The classes of a representation -/

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (π : Representation ℂ (FiniteAdelicPoints R F H) V)
  {π' : Representation ℂ (FiniteAdelicPoints R F H) V'}

/-- **The spherical classes at `v`** of a representation `π` of `G(𝔸_f)`. If `K_v` is hyperspecial
and the Hecke algebra of `(G(F_v), K_v)` acts through a character on the nonzero space of
`K_v`-fixed vectors of `π`, the only element is the parameter `c_v(π)` of this character. Otherwise
the set is empty. -/
def classes : LocalClasses σ ι I ℂ := fun h ↦
  {c | ∃ (hK : IsHyperspecial s.level) (χ : s.level.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ),
    HasSphericalCharacter s.level (π.comp (finiteLocalEmbed R F H v)) χ ∧ s.param hK h χ = c}

variable {s π} {h : I ≤ (σ.comp ι).ker} {c : ConjClass (unramifiedAction σ ι I h) ℂ}

/-- The definition of the set of spherical classes. -/
theorem mem_classes_iff : c ∈ s.classes π h ↔
    ∃ (hK : IsHyperspecial s.level) (χ : s.level.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ),
      HasSphericalCharacter s.level (π.comp (finiteLocalEmbed R F H v)) χ ∧ s.param hK h χ = c :=
  .rfl

/-- **The spherical class**: if the Hecke algebra acts through `χ`, then the class of `π` at `v` is
the parameter of `χ`. -/
theorem classes_eq_singleton (hK : IsHyperspecial s.level)
    {χ : s.level.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
    (hχ : HasSphericalCharacter s.level (π.comp (finiteLocalEmbed R F H v)) χ) :
    s.classes π h = {s.param hK h χ} := by
  have := hχ.nontrivial
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hK, χ, hχ, rfl⟩, ?_⟩
  rintro _ ⟨_, χ', hχ', rfl⟩
  rw [hχ.unique hχ']

variable (s π h) in
/-- **A representation has at most one spherical class at `v`.** -/
theorem subsingleton_classes : (s.classes π h).Subsingleton := by
  rintro c ⟨hK, χ, hχ, hc⟩ c' hc'
  rw [classes_eq_singleton hK hχ] at hc'
  exact hc.symm.trans hc'.symm

/-- There is a spherical class at `v` exactly if `v` is spherical for `π`. -/
theorem classes_nonempty_iff : (s.classes π h).Nonempty ↔ IsHyperspecial s.level ∧
    ∃ χ, HasSphericalCharacter s.level (π.comp (finiteLocalEmbed R F H v)) χ :=
  ⟨fun ⟨_, hK, χ, hχ, _⟩ ↦ ⟨hK, χ, hχ⟩, fun ⟨hK, χ, hχ⟩ ↦ ⟨_, hK, χ, hχ, rfl⟩⟩

/-- The spherical class lies over the Frobenius element. -/
theorem right_eq_of_mem_classes (hc : c ∈ s.classes π h) : c.right = Fr := by
  obtain ⟨hK, χ, -, rfl⟩ := hc
  exact s.right_param ..

/-- The spherical class is semisimple. -/
theorem isSemisimple_of_mem_classes (hc : c ∈ s.classes π h) : c.IsSemisimple := by
  obtain ⟨hK, χ, -, rfl⟩ := hc
  exact s.isSemisimple_param ..

variable (s) in
/-- Isomorphic representations have the same spherical classes. -/
theorem classes_congr (e : π.Equiv π') : s.classes π = s.classes π' := by
  ext h c
  simp only [mem_classes_iff, (e.res (finiteLocalEmbed R F H v)).hasSphericalCharacter_iff]

/-- The spherical classes for a conjugate of `ι` are the transports of those for `ι`. -/
@[simp]
theorem conj_classes {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    (s.conj hι).classes π = (s.classes π).conj hι := by
  ext h' c
  have h := h'.trans (MonoidHom.ker_comp_eq_of_conj hι σ).le
  rw [LocalClasses.conj_apply _ hι h]
  constructor
  · rintro ⟨hK, χ, hχ, rfl⟩
    exact ⟨_, ⟨hK, χ, hχ, rfl⟩, (s.conj_param hι hK h h' χ).symm⟩
  · rintro ⟨_, ⟨hK, χ, hχ, rfl⟩, rfl⟩
    exact ⟨hK, χ, hχ, s.conj_param hι hK h h' χ⟩

end SphericalParametrization

end TauCeti.Langlands
