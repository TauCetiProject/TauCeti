/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Finite-rank vector bundles: products of fibres and maps between fibres

A fibre of a vector bundle is finite-dimensional if and only if the model fibre is
(`VectorBundle.finiteDimensional_iff`).

For a vector bundle `E` with finite-dimensional model fibre `F` and finitely many base points
`x : ι → B`, the product `Π i, E (x i)` of the fibres is finite-dimensional
(`VectorBundle.finiteDimensional_pi`), of dimension `Nat.card ι * finrank R F`
(`VectorBundle.finrank_pi`); so is the product of the fibres of a family of such bundles at finitely
many points of the disjoint union of their bases (`VectorBundle.finiteDimensional_pi_sigma`). The
fibres are also finite-dimensional over every division ring over which the scalars are
finite-dimensional, such as `ℝ` for a complex vector bundle
(`VectorBundle.finiteDimensional_of_isScalarTower`).

A bijective linear map between the fibres `E x → E' x` of two vector bundles forces their model
fibres to have the same rank (`TauCeti.finrank_eq_of_bijective_fiber`), and if the zero map
`E x → E' x` is bijective, both model fibres are zero
(`TauCeti.subsingleton_of_bijective_zero_fiber`). Over a complete field, a bijective continuous
linear map between fibres of finite rank is a continuous linear equivalence
(`TauCeti.exists_continuousLinearEquiv_of_bijective_fiber`). An injective continuous linear map from
a normed space `W` into a fibre is an isomorphism as soon as some fibre is isomorphic to `W`
(`TauCeti.isInvertible_of_injective_of_equiv_fiber`). Complementary subspaces of a fibre have ranks
adding up to that of the model fibre (`TauCeti.finrank_add_finrank_eq_of_isCompl`).
-/

public section

namespace VectorBundle

open Bundle Module

variable (R : Type*) {B : Type*} (F : Type*) (E : B → Type*)
  [NontriviallyNormedField R] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)]
  [NormedAddCommGroup F] [NormedSpace R F]
  [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module R (E x)] [VectorBundle R F E]

include F

/-- A fibre of a vector bundle is finite-dimensional if and only if the model fibre is. -/
protected theorem finiteDimensional_iff (b : B) :
    FiniteDimensional R (E b) ↔ FiniteDimensional R F :=
  ⟨fun _ ↦ (continuousLinearEquivAt R F E b).toLinearEquiv.finiteDimensional,
    fun _ ↦ VectorBundle.finiteDimensional R F E b⟩

variable [FiniteDimensional R F]

/-- The product of the fibres of a finite-rank vector bundle at finitely many points is
finite-dimensional. -/
protected theorem finiteDimensional_pi {ι : Type*} [Finite ι] (x : ι → B) :
    FiniteDimensional R (Π i, E (x i)) :=
  have (i : ι) : FiniteDimensional R (E (x i)) := VectorBundle.finiteDimensional R F E (x i)
  inferInstance

/-- The product of the fibres of a finite-rank vector bundle at finitely many points has dimension
the number of points times the rank. -/
protected theorem finrank_pi {ι : Type*} [Finite ι] (x : ι → B) :
    finrank R (Π i, E (x i)) = Nat.card ι * finrank R F := by
  have := Fintype.ofFinite ι
  have (i : ι) : FiniteDimensional R (E (x i)) := VectorBundle.finiteDimensional R F E (x i)
  simp [Module.finrank_pi_fintype, VectorBundle.finrank_eq R F E, Nat.card_eq_fintype_card]

/-- The fibres of a finite-rank vector bundle over `R` are finite-dimensional over every division
ring `K` over which `R` is finite-dimensional, for instance over `ℝ` for a complex vector
bundle. -/
protected theorem finiteDimensional_of_isScalarTower (K : Type*) [DivisionRing K] [Module K R]
    [Module.Finite K R] [(x : B) → Module K (E x)] [∀ x, IsScalarTower K R (E x)] (b : B) :
    FiniteDimensional K (E b) :=
  have := VectorBundle.finiteDimensional R F E b
  Module.Finite.trans R (E b)

end VectorBundle

namespace VectorBundle

open Bundle

variable (R : Type*) [NontriviallyNormedField R]

/-- The product of the fibres of a family of finite-rank vector bundles `E j → B j` at finitely many
points of the disjoint union `Σ j, B j` of the bases is finite-dimensional. -/
protected theorem finiteDimensional_pi_sigma {κ : Type*} {B : κ → Type*}
    [∀ j, TopologicalSpace (B j)] (F : κ → Type*) {E : ∀ j, B j → Type*}
    [∀ j, TopologicalSpace (TotalSpace (F j) (E j))] [∀ j, NormedAddCommGroup (F j)]
    [∀ j, NormedSpace R (F j)] [∀ j x, TopologicalSpace (E j x)] [∀ j, FiberBundle (F j) (E j)]
    [∀ j x, AddCommGroup (E j x)] [∀ j x, Module R (E j x)] [∀ j, VectorBundle R (F j) (E j)]
    [∀ j, FiniteDimensional R (F j)] {ι : Type*} [Finite ι] (x : ι → Σ j, B j) :
    FiniteDimensional R (Π i, E (x i).1 (x i).2) :=
  have (i : ι) : FiniteDimensional R (E (x i).1 (x i).2) :=
    VectorBundle.finiteDimensional R (F (x i).1) (E (x i).1) (x i).2
  inferInstance

end VectorBundle

namespace TauCeti

open Bundle Module

variable {R B F F' : Type*} {E E' : B → Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F] [TopologicalSpace (TotalSpace F E)]
  [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module R (E x)] [VectorBundle R F E]
  [NormedAddCommGroup F'] [NormedSpace R F'] [TopologicalSpace (TotalSpace F' E')]
  [(x : B) → TopologicalSpace (E' x)] [FiberBundle F' E']
  [(x : B) → AddCommGroup (E' x)] [(x : B) → Module R (E' x)] [VectorBundle R F' E']

include F F'

/-- A bijective linear map between the fibres `E x → E' x` of two vector bundles forces the model
fibres to have the same rank. -/
theorem finrank_eq_of_bijective_fiber {x : B} {f : E x →ₗ[R] E' x} (hf : Function.Bijective f) :
    finrank R F = finrank R F' := by
  rw [← VectorBundle.finrank_eq R F E x, ← VectorBundle.finrank_eq R F' E' x]
  exact (LinearEquiv.ofBijective f hf).finrank_eq

/-- If the zero map between the fibres `E x → E' x` of two vector bundles is bijective, both
fibres are zero, and so are the model fibres. -/
theorem subsingleton_of_bijective_zero_fiber (x : B)
    (h : Function.Bijective (0 : E x →ₗ[R] E' x)) : Subsingleton F ∧ Subsingleton F' := by
  have hE : Subsingleton (E x) := ⟨fun u v ↦ h.1 (by simp)⟩
  have hE' : Subsingleton (E' x) := ⟨fun u v ↦ by
    obtain ⟨u', rfl⟩ := h.2 u
    obtain ⟨v', rfl⟩ := h.2 v
    simp⟩
  exact ⟨(VectorBundle.continuousLinearEquivAt R F E x).symm.toEquiv.subsingleton,
    (VectorBundle.continuousLinearEquivAt R F' E' x).symm.toEquiv.subsingleton⟩

/-- **Bijective maps between fibres are isomorphisms.** For vector bundles over a complete field,
the first of finite rank, a bijective continuous linear map between the fibres `E x → E' x` is the
underlying map of a continuous linear equivalence. -/
theorem exists_continuousLinearEquiv_of_bijective_fiber [CompleteSpace R] [FiniteDimensional R F]
    {x : B} {f : E x →L[R] E' x} (hf : Function.Bijective f) : ∃ e : E x ≃L[R] E' x, ⇑e = f := by
  have := VectorBundle.isTopologicalAddGroup R F E x
  have := VectorBundle.continuousSMul R F E x
  have := VectorBundle.isTopologicalAddGroup R F' E' x
  have := VectorBundle.continuousSMul R F' E' x
  have := FiberBundle.t2Space F E x
  have := FiberBundle.t2Space F' E' x
  have := VectorBundle.finiteDimensional R F E x
  exact ⟨(LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv, rfl⟩

end TauCeti

namespace TauCeti

open Bundle Module

variable {R B : Type*} (F : Type*) {E : B → Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F] [FiniteDimensional R F]
  [TopologicalSpace (TotalSpace F E)] [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module R (E x)] [VectorBundle R F E]

/-- Complementary subspaces of a fibre of a finite-rank vector bundle have ranks adding up to that
of the model fibre. -/
theorem finrank_add_finrank_eq_of_isCompl {y : B} {p q : Submodule R (E y)} (h : IsCompl p q) :
    finrank R p + finrank R q = finrank R F := by
  have := VectorBundle.finiteDimensional R F E y
  rw [Submodule.finrank_add_eq_of_isCompl h, VectorBundle.finrank_eq R F E y]

include F in
/-- **Injective maps into a fibre are isomorphisms.** For a finite-rank vector bundle over a
complete field, an injective continuous linear map from a normed space `W` into the fibre at `x` is
invertible, as soon as the fibre at some point `x₀` is isomorphic to `W`: all the fibres have the
dimension of the model fibre. -/
theorem isInvertible_of_injective_of_equiv_fiber [CompleteSpace R] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace R W] {x₀ x : B} (e : W ≃L[R] E x₀) {L : W →L[R] E x}
    (hL : Function.Injective L) : L.IsInvertible := by
  let φ (y : B) : E y ≃L[R] F := VectorBundle.continuousLinearEquivAt R F E y
  obtain ⟨T, hT⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    (A := (φ x : E x →L[R] F) ∘L L) (e.trans (φ x₀)).toLinearEquiv.finrank_eq).2
    ((φ x).injective.comp hL)
  exact ⟨T.trans (φ x).symm, ContinuousLinearMap.ext fun v ↦
    (φ x).symm_apply_eq.2 congr($hT v)⟩

end TauCeti
