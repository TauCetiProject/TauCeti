/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RingTheory.Semisimple.Burnside
import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# Independence of absolutely irreducible characters

For pairwise inequivalent absolutely irreducible representations `ρ_1, …, ρ_r` of a monoid `G` over
a field `k`, in Burnside's formulation (`Representation.IsAbsolutelyIrreducible`: the operators
`ρ_i g` span `End_k(V_i)`), the monoid algebra maps onto `∏ i, End_k(V_i)`
(`Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`). No condition on `k`
or its characteristic is needed: absolute irreducibility replaces the algebraic closedness used in
`IsSemisimpleModule.exists_forall_lsmul_eq`. Consequently the characters `tr ρ_i` are linearly
independent over `k` (`Representation.linearIndependent_character_of_isAbsolutelyIrreducible`; over
an algebraically closed field this gives `TauCeti.linearIndependent_character`), and two absolutely
irreducible representations with the same character are equivalent
(`Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible`), so in particular of
the same dimension, in any characteristic. This is the *Independence of characters* target of
ArithmeticGaloisRepresentations §5.5.

The module-theoretic inputs are `IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`: for
finitely many pairwise non-isomorphic simple `A`-modules on each of which `A` acts through all of
`End_k`, `A` maps onto the product; and its consequence
`IsSemisimpleModule.linearIndependent_trace_lsmul_of_surjective` for the trace functionals.

## Main results

* `Representation.IsAbsolutelyIrreducible.isIrreducible`: absolutely irreducible representations
  are irreducible.
* `Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`: `k[G]` maps onto
  `∏ i, End_k(V_i)` for pairwise inequivalent absolutely irreducible `ρ_i`.
* `Representation.linearIndependent_character_of_isAbsolutelyIrreducible`: their characters are
  linearly independent over `k`.
* `Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible`: absolutely
  irreducible representations with equal characters are equivalent.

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

/-- **An absolutely irreducible representation exhausts the endomorphisms**: `k[G] → End_k(V)` is
surjective, since its range is the span of the operators `ρ g`. -/
theorem IsAbsolutelyIrreducible.asAlgebraHom_surjective {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : Function.Surjective ρ.asAlgebraHom := by
  rw [← AlgHom.range_eq_top, ← Algebra.toSubmodule_eq_top, toSubmodule_range_asAlgebraHom]
  exact h.span_range_eq_top

/-- The carrier of an absolutely irreducible representation is finite-dimensional. -/
theorem IsAbsolutelyIrreducible.finiteDimensional {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : FiniteDimensional k V :=
  Module.finite_of_finrank_pos h.finrank_pos

/-- **Absolutely irreducible representations are irreducible.** -/
theorem IsAbsolutelyIrreducible.isIrreducible {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : ρ.IsIrreducible :=
  have : Nontrivial V := Module.nontrivial_of_finrank_pos h.finrank_pos
  isIrreducible_of_asAlgebraHom_surjective ρ h.asAlgebraHom_surjective

/-- The action of `k[G]` on `ρ.asModule` exhausts its endomorphisms when `ρ` is absolutely
irreducible. -/
private theorem IsAbsolutelyIrreducible.lsmul_surjective {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) :
    Function.Surjective (Algebra.lsmul k k ρ.asModule : k[G] →ₐ[k] Module.End k ρ.asModule) := by
  intro T
  obtain ⟨a, ha⟩ := h.asAlgebraHom_surjective (ρ.asModuleEquiv.conj T)
  refine ⟨a, ρ.asModuleEquiv.conj.injective ?_⟩
  rw [← asAlgebraHom_eq_conj_lsmul, ha]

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
  have hT : Pairwise fun i j ↦ IsEmpty ((ρ i).asModule ≃ₗ[k[G]] (ρ j).asModule) :=
    fun i j hij ↦ ⟨fun e ↦ (h hij).false (TauCeti.Representation.nonempty_equiv_iff.mpr ⟨e⟩).some⟩
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective (k := k) hT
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
  have hT : Pairwise fun i j ↦ IsEmpty ((ρ i).asModule ≃ₗ[k[G]] (ρ j).asModule) :=
    fun i j hij ↦ ⟨fun e ↦ (h hij).false (TauCeti.Representation.nonempty_equiv_iff.mpr ⟨e⟩).some⟩
  refine linearIndependent_iff'.mp (IsSemisimpleModule.linearIndependent_trace_lsmul_of_surjective
    (k := k) hT fun i ↦ (hρ i).lsmul_surjective) s c (LinearMap.ext fun x ↦ ?_)
  simpa [asAlgebraHom_eq_conj_lsmul, LinearMap.trace_conj'] using hA x

/-- **Absolutely irreducible representations are determined by their characters.** Over any field,
in any characteristic, two absolutely irreducible representations of a monoid with the same
character are equivalent. -/
theorem nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible {ρ : Representation k G V}
    {σ : Representation k G W} (hρ : ρ.IsAbsolutelyIrreducible) (hσ : σ.IsAbsolutelyIrreducible)
    (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  by_contra hne
  have : ρ.IsIrreducible := hρ.isIrreducible
  have : σ.IsIrreducible := hσ.isIrreducible
  have : FiniteDimensional k V := hρ.finiteDimensional
  have : FiniteDimensional k W := hσ.finiteDimensional
  have hT : IsEmpty (ρ.asModule ≃ₗ[k[G]] σ.asModule) :=
    ⟨fun e ↦ hne (TauCeti.Representation.nonempty_equiv_iff.mpr ⟨e⟩)⟩
  -- An endomorphism of `V` of trace one.
  have : Nonempty (Fin (finrank k V)) := ⟨⟨0, hρ.finrank_pos⟩⟩
  obtain ⟨M, hM⟩ := Matrix.trace_surjective (R := k) (n := Fin (finrank k V)) 1
  let B := Module.finBasis k V
  let E := Matrix.toLin B B M
  have hE : LinearMap.trace k V E = 1 := by
    rw [LinearMap.trace_eq_matrix_trace k B, LinearMap.toMatrix_toLin, hM]
  -- An element `e * b` acting by `E` on `ρ` and by zero on `σ`.
  have : Module.Finite (Module.End k[G] (ρ.asModule × σ.asModule)) (ρ.asModule × σ.asModule) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨e, he⟩ := IsSemisimpleModule.exists_forall_smul_eq_ite (R := k[G])
    (M := ρ.asModule × σ.asModule) ρ.asModule
  have hl (y : ρ.asModule) : e • y = y := by
    rw [IsSemisimpleModule.smul_eq_ite_of_injective he (LinearMap.inl _ _ _)
      LinearMap.inl_injective, ite_eq_left ⟨LinearEquiv.refl _ _⟩]
  have hr (y : σ.asModule) : e • y = 0 := by
    rw [IsSemisimpleModule.smul_eq_ite_of_injective he (LinearMap.inr _ _ _)
      LinearMap.inr_injective, ite_eq_right fun ⟨f⟩ ↦ hT.false f]
  obtain ⟨b, hb⟩ := hρ.asAlgebraHom_surjective E
  have hρe : ρ.asAlgebraHom (e * b) = E := LinearMap.ext fun v ↦ by
    simp only [map_mul, mul_apply_eq_comp, asAlgebraHom_eq_conj_lsmul ρ e,
      LinearEquiv.conj_apply_apply, Algebra.lsmul_coe, hl, LinearEquiv.apply_symm_apply, hb]
  have hσe : σ.asAlgebraHom (e * b) = 0 := LinearMap.ext fun w ↦ by
    simp only [map_mul, mul_apply_eq_comp, asAlgebraHom_eq_conj_lsmul σ e,
      LinearEquiv.conj_apply_apply, Algebra.lsmul_coe, hr, map_zero, LinearMap.zero_apply]
  have htr := trace_asAlgebraHom_eq_of_character_eq h (e * b)
  rw [hρe, hσe, hE, map_zero] at htr
  exact one_ne_zero htr

end Representation
