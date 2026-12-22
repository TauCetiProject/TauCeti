/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RingTheory.Semisimple.Burnside
import TauCeti.RingTheory.Semisimple.Trace.Basic

/-!
# Independence of absolutely irreducible characters

For pairwise inequivalent absolutely irreducible representations `ρ_1, …, ρ_r` of a monoid `G` over
a field `k`, in Burnside's formulation (`Representation.IsAbsolutelyIrreducible`: the operators
`ρ_i g` span `End_k(V_i)`), the monoid algebra maps onto `∏ i, End_k(V_i)`
(`Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`). No condition on `k`
or its characteristic is needed: absolute irreducibility replaces the algebraic closedness used in
`IsSemisimpleModule.exists_forall_lsmul_eq`. Consequently the characters `tr ρ_i` are linearly
independent over `k` (`Representation.linearIndependent_character_of_isAbsolutelyIrreducible`; over
an algebraically closed field this gives `TauCeti.linearIndependent_character`), and an absolutely
irreducible representation and a finite-dimensional irreducible one with the same character are
equivalent (`Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible`), so in
particular of the same dimension, in any characteristic. Consequently an absolutely irreducible
representation is equivalent to its twist by a surjective endomorphism of the monoid that leaves
its character invariant (`Representation.IsAbsolutelyIrreducible.nonempty_equiv_comp`).

The module-theoretic inputs are `IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`: for
finitely many pairwise non-isomorphic simple `A`-modules on each of which `A` acts through all of
`End_k`, `A` maps onto the product; its consequence
`IsSemisimpleModule.linearIndependent_trace_lsmul_of_surjective` for the trace functionals; and
its two-module form `IsSemisimpleModule.exists_lsmul_eq_and_lsmul_eq_zero_of_surjective`, which asks
nothing of the second module beyond simplicity and finite dimension.

## Main results

* `Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`: `k[G]` maps onto
  `∏ i, End_k(V_i)` for pairwise inequivalent absolutely irreducible `ρ_i`.
* `Representation.linearIndependent_character_of_isAbsolutelyIrreducible`: their characters are
  linearly independent over `k`.
* `Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible`: an absolutely
  irreducible representation and a finite-dimensional irreducible one with equal characters are
  equivalent.
* `Representation.IsAbsolutelyIrreducible.nonempty_equiv_comp`: an absolutely irreducible
  representation is equivalent to its twist by a surjective endomorphism preserving its character.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group, and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, Definition-Proposition 2.18,
  p. 32.
-/

public section

open Module

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

open scoped MonoidAlgebra

/-- **Jacobson density for absolutely irreducible representations.** For finitely many pairwise
inequivalent absolutely irreducible representations `ρ i` of a monoid over any field, the monoid
algebra maps onto `∏ i, End_k(V i)`: every family of endomorphisms is the action of one element
of `k[G]`. -/
theorem exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) (f : ∀ i, Module.End k (V i)) :
    ∃ a : k[G], ∀ i, (ρ i).asAlgebraHom a = f i := by
  have (i : ι) : (ρ i).IsIrreducible := (hρ i).isIrreducible
  have (i : ι) : FiniteDimensional k (V i) := (hρ i).finiteDimensional
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective (k := k)
    (h.mono fun _ _ ↦ TauCeti.Representation.isEmpty_equiv_iff.mp)
    (fun i ↦ (hρ i).lsmul_surjective) fun i ↦ (ρ i).asModuleEquiv.symm.conj (f i)
  refine ⟨a, fun i ↦ ?_⟩
  rw [asAlgebraHom_eq_conj_lsmul, ha i]
  ext v
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

/-- **Characters of absolutely irreducible representations are linearly independent.** Over any
field, the characters of pairwise inequivalent absolutely irreducible representations of a monoid
are linearly independent. Over an algebraically closed field this is
`TauCeti.linearIndependent_character`. -/
theorem linearIndependent_character_of_isAbsolutelyIrreducible {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent k fun i ↦ (ρ i).character := by
  classical
  have (i : ι) : (ρ i).IsIrreducible := (hρ i).isIrreducible
  have (i : ι) : FiniteDimensional k (V i) := (hρ i).finiteDimensional
  rw [linearIndependent_iff']
  intro s c hc
  -- A linear relation among the characters holds for the traces of every element of `k[G]`.
  have hA (x : k[G]) : ∑ i ∈ s, c i * LinearMap.trace k (V i) ((ρ i).asAlgebraHom x) = 0 := by
    induction x using MonoidAlgebra.induction_on with
    | of g => simpa [asAlgebraHom_of, character] using congrFun hc g
    | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul r x hx =>
      simp only [map_smul, smul_eq_mul, mul_left_comm (c _), ← Finset.mul_sum, hx, mul_zero]
  -- So does the corresponding relation among the trace functionals of the `(ρ i).asModule`, which
  -- are pairwise non-isomorphic simple `k[G]`-modules acted on through all `k`-linear maps.
  refine linearIndependent_iff'.mp (IsSemisimpleModule.linearIndependent_trace_lsmul_of_surjective
    (k := k) (h.mono fun _ _ ↦ TauCeti.Representation.isEmpty_equiv_iff.mp)
    fun i ↦ (hρ i).lsmul_surjective) s c (LinearMap.ext fun x ↦ ?_)
  simpa [asAlgebraHom_eq_conj_lsmul, LinearMap.trace_conj'] using hA x

/-- **Absolutely irreducible representations are determined by their characters.** Over any field,
in any characteristic, an absolutely irreducible representation of a monoid and a
finite-dimensional irreducible one with the same character are equivalent. -/
theorem nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible {ρ : Representation k G V}
    {σ : Representation k G W} (hρ : ρ.IsAbsolutelyIrreducible) [σ.IsIrreducible]
    [FiniteDimensional k W] (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  by_contra hne
  have : ρ.IsIrreducible := hρ.isIrreducible
  have : FiniteDimensional k V := hρ.finiteDimensional
  -- An element acting on `ρ` by an endomorphism of trace one and on `σ` by zero.
  let B := Module.finBasis k V
  let i₀ : Fin (finrank k V) := ⟨0, hρ.finrank_pos⟩
  obtain ⟨a, hρa, hσa⟩ := IsSemisimpleModule.exists_lsmul_eq_and_lsmul_eq_zero_of_surjective
    (k := k) (TauCeti.Representation.isEmpty_equiv_iff.mp (not_nonempty_iff.mp hne))
    hρ.lsmul_surjective (ρ.asModuleEquiv.symm.conj ((B.coord i₀).smulRight (B i₀)))
  have htr := trace_asAlgebraHom_eq_of_character_eq h a
  simp [asAlgebraHom_eq_conj_lsmul, hρa, hσa, B, LinearMap.trace_smulRight] at htr

/-- **An absolutely irreducible representation is equivalent to its twists with the same
character.** Over any field, in any characteristic, if the character of an absolutely irreducible
representation `ρ` of a monoid is invariant under a surjective endomorphism `α` of the monoid,
for instance an automorphism, then `ρ` is equivalent to its twist `ρ ∘ α`: some invertible
operator `T` satisfies `T ∘ ρ g = ρ (α g) ∘ T` for all `g`. -/
theorem IsAbsolutelyIrreducible.nonempty_equiv_comp {ρ : Representation k G V}
    (hρ : ρ.IsAbsolutelyIrreducible) (α : G →* G) (hα : Function.Surjective α)
    (h : ∀ g, ρ.character (α g) = ρ.character g) : Nonempty (ρ.Equiv (ρ.comp α)) := by
  have := hρ.isIrreducible
  have := hρ.finiteDimensional
  have : IsIrreducible (ρ.comp α) := (α.isIrreducible_comp_surjective_iff hα ρ).mpr inferInstance
  exact nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible hρ <|
    ((character_comp ρ α).trans (funext h)).symm

end Representation
