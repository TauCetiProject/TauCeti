/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.Trace.Pi

/-!
# Norms and traces of finite products

This file records the determinant, norm, and trace calculations for finite dependent products.
For an algebra equivalent to a finite product of finite free algebras,
`TauCeti.Algebra.normUnits_eq_finprod_of_algEquiv` transports the unit norm to the product,
`AlgEquiv.mem_normGroup_iff_of_pi` characterizes its image, and
`AlgEquiv.normGroup_le_normGroup_of_pi` includes the norms from each factor in it.
The scalar-extension identities used by the number-field local-global development live in
`TauCeti.RingTheory.NormTrace.BaseChange`.
-/

public section

namespace TauCeti

open scoped BigOperators

universe u v

variable {K : Type u} [CommRing K]

variable {ι : Type v} [Fintype ι]

open Module

section Norm

variable {L : ι → Type*} [∀ i, Ring (L i)] [∀ i, Algebra K (L i)]
  [∀ i, Module.Free K (L i)] [∀ i, Module.Finite K (L i)]

/-- The norm of an element of a finite dependent product is the product of its component norms. -/
@[simp]
theorem Algebra.norm_pi (x : ∀ i, L i) :
    Algebra.norm K x = ∏ i, Algebra.norm K (x i) := by
  rw [Algebra.norm_apply, Algebra.lmul_pi]
  simp_rw [LinearMap.det_piMap, Algebra.norm_apply]

end Norm

section NormUnits

variable {ι : Type*} [Finite ι] {S : Type*} [Ring S] [Algebra K S]
  {T : ι → Type*} [∀ i, Ring (T i)] [∀ i, Algebra K (T i)]
  [∀ i, Module.Free K (T i)] [∀ i, Module.Finite K (T i)]

/-- Transporting a norm on units to a finite product gives the product of the component norms. -/
theorem Algebra.normUnits_eq_finprod_of_algEquiv (e : S ≃ₐ[K] ∀ i, T i) (u : Sˣ) :
    Algebra.normUnits K u =
      ∏ᶠ i, Algebra.normUnits K (MulEquiv.piUnits (Units.map e.toMonoidHom u) i) := by
  let := Fintype.ofFinite ι
  apply Units.ext
  rw [Algebra.coe_normUnits, ← Algebra.norm_eq_of_algEquiv e,
    Algebra.norm_pi, finprod_eq_prod_of_fintype]
  simp

/-- A unit lies in the norm group of an algebra equivalent to a finite product of finite free
algebras exactly when it is a product of norms of units of the factors. -/
theorem _root_.AlgEquiv.mem_normGroup_iff_of_pi (e : S ≃ₐ[K] ∀ i, T i) (a : Kˣ) :
    a ∈ normGroup K S ↔
      ∃ u : ∀ i, (T i)ˣ, (∏ᶠ i, Algebra.normUnits K (u i)) = a := by
  rw [mem_normGroup_iff_exists_normUnits]
  let eu := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨eu u, (Algebra.normUnits_eq_finprod_of_algEquiv e u).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨eu.symm u, ?_⟩
    rw [Algebra.normUnits_eq_finprod_of_algEquiv e]
    exact (congrArg (fun z ↦ ∏ᶠ i, Algebra.normUnits K (z i))
      (eu.apply_symm_apply u)).trans hu

/-- The norm group of a finite product of finite free algebras contains each factor's norm group. -/
theorem _root_.AlgEquiv.normGroup_le_normGroup_of_pi (e : S ≃ₐ[K] ∀ i, T i) (i : ι) :
    normGroup K (T i) ≤ normGroup K S := by
  classical
  intro a ha
  obtain ⟨b, rfl⟩ := mem_normGroup_iff_exists_normUnits.mp ha
  rw [e.mem_normGroup_iff_of_pi]
  refine ⟨Pi.mulSingle i b, ?_⟩
  rw [finprod_eq_single _ i fun j hj ↦ by simp [Pi.mulSingle_eq_of_ne hj], Pi.mulSingle_eq_same]

end NormUnits

section Trace

variable {L : ι → Type*} [∀ i, CommRing (L i)] [∀ i, Algebra K (L i)]
  [∀ i, Module.Free K (L i)] [∀ i, Module.Finite K (L i)]

/-- The trace of an element of a finite dependent product is the sum of its component traces. -/
@[simp]
theorem Algebra.trace_pi (x : ∀ i, L i) :
    Algebra.trace K (∀ i, L i) x = ∑ i, Algebra.trace K (L i) (x i) := by
  rw [Algebra.trace_apply, Algebra.lmul_pi]
  simp_rw [LinearMap.trace_piMap, Algebra.trace_apply]

end Trace

end TauCeti
