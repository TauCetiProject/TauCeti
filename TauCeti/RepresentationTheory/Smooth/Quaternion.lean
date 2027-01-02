/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import TauCeti.RepresentationTheory.Smooth.FiniteDimensional
import TauCeti.RingTheory.Polynomial.ScaleRoots
import TauCeti.Topology.Algebra.Field

/-!
# Smooth representations of a quaternion division algebra

Throughout, `D = ℍ[K,a,b,c]` is a central quaternion division algebra over a nondiscrete Hausdorff
topological field `K` with continuous inversion, of any characteristic, such as a nonarchimedean
local field, and `D` has its `K`-module topology. The regular elliptic elements of `Dˣ`, whose
reduced characteristic polynomial is irreducible and separable, are dense, so a smooth
representation of `Dˣ` can be studied through its character `u ↦ tr ρ(u)` at these elements.

Over a nonarchimedean local field, the local Jacquet–Langlands correspondence relates a
representation `ρ` of `Dˣ` to a representation of `GL₂(K)` by an identity `Θ(g) = -tr ρ(u)` at
matching regular elliptic elements `u ∈ Dˣ` and `g ∈ GL₂(K)`. The results below show what such an
identity says about an absolutely irreducible smooth `ρ`, for an arbitrary function `Θ` on `GL₂(K)`:
it determines `ρ` up to equivalence, and it determines the central character of `ρ`. The
coefficients are any field. Over a local field every irreducible smooth representation of `Dˣ` is
finite-dimensional (`Representation.finiteDimensional_of_isIrreducible_of_isSmooth_units`, in
`TauCeti.NumberTheory.LocalField.DivisionAlgebra`), so over algebraically closed coefficients it is
absolutely irreducible (`Representation.IsIrreducible.isAbsolutelyIrreducible`).

## Main results

In the namespace `TauCeti.QuaternionAlgebra`:

* `nonempty_equiv_iff_forall_character_eq`: an absolutely irreducible smooth representation is
  equivalent to an irreducible smooth one exactly when their characters agree at the regular
  elliptic elements.
* `apply_eq_smul_one_iff_forall_character_mul`: a unit `z` acts by the scalar `d` on an absolutely
  irreducible smooth representation `ρ` exactly when `tr ρ(z u) = d * tr ρ(u)` at the regular
  elliptic elements `u`.
* `nonempty_equiv_ofLinearCharacter_normForm_iff`: an irreducible smooth representation is the
  composition of a character `χ` with the reduced norm exactly when its trace is `χ (nrd u)` at the
  regular elliptic elements.
* `nonempty_equiv_of_forall_isMatching`: an absolutely irreducible smooth representation and an
  irreducible smooth one are equivalent if their negated characters match the same function on
  `GL₂(K)` at the regular elliptic elements.
* `apply_eq_smul_one_of_forall_isMatching`: if `ρ` is absolutely irreducible and smooth, and its
  negated character matches a function `Θ` at the regular elliptic elements, where a scalar `z`
  translates `Θ` by a factor `d`, then `z` acts on `ρ` by `d`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §4 and
  §15.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §54 and §56.
-/

public section

open Matrix Representation Topology
open scoped Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [IsOpenUnits K]
  [(𝓝[≠] (0 : K)).NeBot] {a b c : K} [TopologicalSpace ℍ[K,a,b,c]]
  [IsModuleTopology K ℍ[K,a,b,c]] [IsDomain ℍ[K,a,b,c]]

variable [Algebra.IsCentral K ℍ[K,a,b,c]] {k V W : Type*} [Field k]
  [AddCommGroup V] [Module k V] {ρ : Representation k ℍ[K,a,b,c]ˣ V} [ρ.IsSmooth]
  [AddCommGroup W] [Module k W] {σ : Representation k ℍ[K,a,b,c]ˣ W} [σ.IsSmooth]

/-- **Characters at regular elliptic elements separate representations.** An absolutely irreducible
smooth representation of the unit group of a central quaternion division algebra is equivalent to an
irreducible smooth one exactly when their characters agree at the units whose reduced characteristic
polynomial is irreducible and separable. -/
theorem nonempty_equiv_iff_forall_character_eq
    (hρ : ρ.IsAbsolutelyIrreducible) [σ.IsIrreducible] :
    Nonempty (ρ.Equiv σ) ↔ ∀ u : ℍ[K,a,b,c]ˣ, Irreducible (reducedCharpoly a b c u) →
      (reducedCharpoly a b c u).Separable → ρ.character u = σ.character u := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  rw [hρ.nonempty_equiv_iff_forall_mem_character_eq
    (dense_setOf_units_irreducible_and_separable_reducedCharpoly a b c)]
  simp only [Set.mem_ofPred_eq, and_imp]

/-- A unit `z` acts by the scalar `d` on an absolutely irreducible smooth representation of
the unit group of a central quaternion division algebra exactly when
`tr ρ (z * u) = d * tr ρ u` at the regular elliptic units `u`. -/
theorem apply_eq_smul_one_iff_forall_character_mul
    (hρ : ρ.IsAbsolutelyIrreducible) {z : ℍ[K,a,b,c]ˣ} {d : k} :
    ρ z = d • (1 : Module.End k V) ↔
      ∀ u : ℍ[K,a,b,c]ˣ, Irreducible (reducedCharpoly a b c u) →
        (reducedCharpoly a b c u).Separable →
          ρ.character (z * u) = d * ρ.character u := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  rw [hρ.apply_eq_smul_one_iff_forall_mem_character_mul
    (dense_setOf_units_irreducible_and_separable_reducedCharpoly a b c)]
  simp only [Set.mem_ofPred_eq, and_imp]

/-- **Recognising the one-dimensional representations.** An irreducible smooth
representation `ρ`, over any field, is `χ ∘ nrd`, for a character `χ` of `Kˣ`, exactly when
`tr ρ u = χ (nrd u)` at the regular elliptic units `u`; then `χ ∘ nrd` is automatically smooth.
Over a nonarchimedean local field these representations correspond to the twists of the Steinberg
representation, under the local Jacquet–Langlands correspondence. -/
theorem nonempty_equiv_ofLinearCharacter_normForm_iff [ρ.IsIrreducible] {χ : Kˣ →* kˣ} :
    Nonempty (ρ.Equiv (ofLinearCharacter (χ.comp (Units.map (normFormMonoidHom a b c))))) ↔
      ∀ u : ℍ[K,a,b,c]ˣ, Irreducible (reducedCharpoly a b c u) →
        (reducedCharpoly a b c u).Separable →
          ρ.character u = χ (Units.map (normFormMonoidHom a b c) u) := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  have := IsOpenUnits.t2Space K
  rw [IsIrreducible.nonempty_equiv_ofLinearCharacter_iff_forall_mem
    ((isOpen_setOf_irreducible_and_separable_reducedCharpoly a b c).preimage Units.continuous_val)
    (dense_setOf_units_irreducible_and_separable_reducedCharpoly a b c)]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, and_imp, MonoidHom.comp_apply]

section Matching

variable {Θ : GL (Fin 2) K → k}

/-- **The character identity of the local Jacquet–Langlands correspondence determines the
quaternionic side.** Let `Θ` be a function on `GL₂(K)`, such as the character of a representation,
let `ρ` be absolutely irreducible and `σ` irreducible, both smooth. If `Θ g = -tr ρ u` and
`Θ g = -tr σ u` at all matching regular elliptic elements `u` and `g`, then `ρ` and `σ` are
equivalent. -/
theorem nonempty_equiv_of_forall_isMatching (hirr : ρ.IsAbsolutelyIrreducible) [σ.IsIrreducible]
    (hρ : ∀ (u : ℍ[K,a,b,c]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,a,b,c]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → Θ g = -ρ.character u)
    (hσ : ∀ (u : ℍ[K,a,b,c]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,a,b,c]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → Θ g = -σ.character u) :
    Nonempty (ρ.Equiv σ) := by
  refine (nonempty_equiv_iff_forall_character_eq hirr).2 fun u hu hsep ↦ ?_
  have h := isMatching_companionGL u
  rw [← h.charpoly_eq] at hu hsep
  exact neg_injective ((hρ u _ h hu hsep).symm.trans (hσ u _ h hu hsep))

/-- **The character identity of the local Jacquet–Langlands correspondence determines the central
character.** Let `ρ` be absolutely irreducible and smooth, let `Θ` be a function on `GL₂(K)` with
`Θ g = -tr ρ u` at all matching regular elliptic elements `u` and `g`, and let `z ∈ Kˣ`. If
`Θ (z g) = d * Θ g` at the regular elliptic elements `g` that match an element of `Dˣ`, then `z`
acts on `ρ` by the scalar `d`. So `ρ` has the central character of every representation of `GL₂(K)`
whose character is `Θ`. -/
theorem apply_eq_smul_one_of_forall_isMatching (hirr : ρ.IsAbsolutelyIrreducible)
    (hρ : ∀ (u : ℍ[K,a,b,c]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,a,b,c]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → Θ g = -ρ.character u)
    {z : Kˣ} {d : k}
    (hz : ∀ (u : ℍ[K,a,b,c]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,a,b,c]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → Θ (z • g) = d * Θ g) :
    ρ (Units.map (algebraMap K ℍ[K,a,b,c]).toMonoidHom z) = d • (1 : Module.End k V) := by
  refine (apply_eq_smul_one_iff_forall_character_mul hirr).2 fun u hu hsep ↦ ?_
  obtain ⟨g, h⟩ : ∃ g : GL (Fin 2) K, IsMatching (u : ℍ[K,a,b,c]) g.val :=
    ⟨_, isMatching_companionGL u⟩
  -- The scalar multiple `z u` is again regular elliptic, and it matches `z g`.
  have hval : ((Units.map (algebraMap K ℍ[K,a,b,c]).toMonoidHom z * u : ℍ[K,a,b,c]ˣ) :
      ℍ[K,a,b,c]) = (z : K) • (u : ℍ[K,a,b,c]) := by simp [Algebra.smul_def]
  have h' : IsMatching ((Units.map (algebraMap K ℍ[K,a,b,c]).toMonoidHom z * u : ℍ[K,a,b,c]ˣ) :
      ℍ[K,a,b,c]) (z • g).val := by
    rw [hval, Units.val_smul, Units.smul_def]
    exact h.smul (z : K)
  have hu' := hu.scaleRoots z.isUnit
  have hsep' := hsep.scaleRoots z.isUnit
  rw [← reducedCharpoly_smul, ← hval, ← h'.charpoly_eq] at hu' hsep'
  rw [← h.charpoly_eq] at hu hsep
  have key := hz u _ h hu hsep
  rw [hρ u _ h hu hsep, hρ _ _ h' hu' hsep'] at key
  linear_combination -key

end Matching

end TauCeti.QuaternionAlgebra
