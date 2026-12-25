/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Cutoff extension for a neighbourhood of a linear subspace

A smooth cutoff supported inside the domain and equal to one on the common
kernel gives an additive extension map. It commutes with multiplication by
restrictions of ambient functions, in particular by the equations.
The extension uses `ContMDiffMap.cutoffExtend` and the choice of cutoff uses
`IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff`.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : ι → E →L[ℝ] ℝ) (U : TopologicalSpace.Opens E)

local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯
local notation "B" => C^∞⟮𝓘(ℝ, E), U; ℝ⟯

/-- A cutoff supported in the domain and equal to one along the common kernel. -/
structure Cutoff where
  /-- Ambient smooth function. -/
  val : A
  /-- The support is contained in the domain of extension. -/
  support : tsupport (⇑val) ⊆ U
  /-- Extension preserves values on the zero set. -/
  one : ∀ x, (∀ i, L i x = 0) → val x = 1

/-- Finite-dimensional neighbourhoods of the full zero set admit cutoffs. -/
theorem nonempty_cutoff [FiniteDimensional ℝ E] (hU : ∀ x, (∀ i, L i x = 0) → x ∈ U) :
    Nonempty (Cutoff L U) := by
  have hc : IsClosed {x | ∀ i, L i x = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (L i).continuous continuous_const
  obtain ⟨ρ, hs, _, ht, he⟩ :=
    hc.exists_contMDiff_tsupport_subset_eq_one_iff (I := 𝓘(ℝ, E)) U.isOpen (fun x hx ↦ hU x hx)
  exact ⟨⟨⟨ρ, hs⟩, ht, fun x hx ↦ (he x).mp hx⟩⟩

private def inclusion : C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, E), E⟯ :=
  ⟨Subtype.val, contMDiff_subtypeVal⟩

/-- Restrict ambient smooth functions to an open set. -/
def restrictTo : A →ₐ[ℝ] B :=
  ContMDiffMap.compRightAlgHom ℝ ℝ (inclusion U)

@[simp] theorem restrictTo_apply (f : A) (x : U) : restrictTo U f x = f x := by
  rw [restrictTo, ContMDiffMap.compRightAlgHom_apply]
  rfl

namespace Cutoff

variable {L U} (ρ : Cutoff L U)

/-- Extend a function after multiplying by the cutoff. -/
def extend : B →+ A where
  toFun := ContMDiffMap.cutoffExtend ρ.val.contMDiff.contMDiffOn ρ.support
  map_zero' := by
    ext x
    by_cases hx : x ∈ U
    · obtain ⟨x, rfl⟩ : ∃ y : U, (y : E) = x := ⟨⟨x, hx⟩, rfl⟩
      simp
    · simp [ContMDiffMap.cutoffExtend_apply_of_notMem _ _ _ hx]
  map_add' f g := by
    ext x
    by_cases hx : x ∈ U
    · obtain ⟨x, rfl⟩ : ∃ y : U, (y : E) = x := ⟨⟨x, hx⟩, rfl⟩
      simp [mul_add]
    · simp [ContMDiffMap.cutoffExtend_apply_of_notMem _ _ _ hx]

@[simp] theorem extend_apply_val (f : B) (x : U) : ρ.extend f x = ρ.val x * f x :=
  ContMDiffMap.cutoffExtend_apply_val _ _ _ _

theorem extend_apply_of_notMem (f : B) {x : E} (hx : x ∉ U) : ρ.extend f x = 0 :=
  ContMDiffMap.cutoffExtend_apply_of_notMem _ _ _ hx

theorem extend_mul (a : A) (f : B) : ρ.extend (restrictTo U a * f) = a * ρ.extend f := by
  ext x
  by_cases hx : x ∈ U
  · obtain ⟨x, rfl⟩ : ∃ y : U, (y : E) = x := ⟨⟨x, hx⟩, rfl⟩
    simp [mul_left_comm]
  · simp [extend_apply_of_notMem _ _ hx]

theorem restrictTo_extend (f : B) : restrictTo U (ρ.extend f) = restrictTo U ρ.val * f := by
  ext x
  simp

end Cutoff

end TauCeti.koszulComplex.Smooth
