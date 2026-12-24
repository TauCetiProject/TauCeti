/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Invariant

/-!
# Invariant submodules of finite jets

For a vector of power series, a dilation-stable linear condition on its jet can be
tested one homogeneous degree at a time when the powers of the dilation parameter
are separated by units. This applies to endpoint jets over nonreduced base rings.
-/

public section

namespace PowerSeries
open scoped Polynomial
open Finset

variable {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}

/-- The jet is the sum of the jets of the individual homogeneous terms. -/
theorem jet_eq_sum_monomial (f : R⟦X⟧) :
    jet R N f = ∑ i ∈ range N, jet R N (monomial i (coeff i f)) := by
  rw [← map_sum, jet_eq_jet_iff]
  intro d hd
  simp [map_sum, coeff_monomial, hd]

/-- A linear condition on vector jets stable under dilation by `q` can be checked on
each homogeneous component if the first `N` powers of `q` have pairwise unit differences.
No freeness assumption on the submodule or finiteness of the coordinate type is needed. -/
theorem jet_mem_iff_forall_monomial_of_rescale
    (P : Submodule R (ι → AdjoinRoot (Polynomial.X ^ N : R[X]))) (q : R)
    (hq : (↑(range N) : Set ℕ).Pairwise fun i j ↦ IsUnit (q ^ i - q ^ j))
    (hP : ∀ g : ι → R⟦X⟧, (fun a ↦ jet R N (g a)) ∈ P →
      (fun a ↦ jet R N (rescale q (g a))) ∈ P) (f : ι → R⟦X⟧) :
    (fun a ↦ jet R N (f a)) ∈ P ↔
      ∀ i < N, (fun a ↦ jet R N (monomial i (coeff i (f a)))) ∈ P := by
  let v (i : ℕ) (a : ι) := monomial i (coeff i (f a))
  have hs : (fun a ↦ jet R N (f a)) = fun a ↦ jet R N ((∑ i ∈ range N, v i) a) := by
    funext a
    rw [jet_eq_sum_monomial (f a), Finset.sum_apply, map_sum]
  rw [hs]
  -- Pull the condition back to series, where dilation acts diagonally on the finite sum.
  let L := LinearMap.pi fun a : ι ↦ (jet R N).toLinearMap.comp (LinearMap.proj a)
  let F : Module.End R (ι → R⟦X⟧) :=
    LinearMap.pi fun a ↦ (rescaleAlgHom q).toLinearMap.comp (LinearMap.proj a)
  change ∑ i ∈ range N, v i ∈ P.comap L ↔ ∀ i < N, v i ∈ P.comap L
  have hF (g : ι → R⟦X⟧) (a : ι) : F g a = rescale q (g a) :=
    -- The algebra homomorphism has the same underlying function as rescale.
    DFunLike.congr_fun (coe_rescaleAlgHom q) (g a)
  have hm : Set.MapsTo F (P.comap L) (P.comap L) := by
    intro g hg
    rw [show F g = fun a ↦ rescale q (g a) from funext (hF g)]
    exact hP g hg
  have hv (i : ℕ) : F (v i) = q ^ i • v i := by
    funext a
    rw [hF, Pi.smul_apply]
    ext d
    rw [coeff_rescale, coeff_smul, smul_eq_mul]
    by_cases h : d = i <;> simp [v, coeff_monomial, h]
  constructor
  · intro h i hi
    apply (P.comap L).mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub
      (f := fun _ : Unit ↦ F) (fun _ ↦ hm) (g := fun j _ ↦ q ^ j) _ _ h (mem_range.mpr hi)
    · exact fun _ hj _ hk hjk ↦ ⟨(), hq hj hk hjk⟩
    · exact fun j _ ↦ (Submodule.mem_iInf _).mpr fun _ ↦ Module.End.mem_eigenspace_iff.mpr (hv j)
  · exact fun h ↦ (P.comap L).sum_mem fun i hi ↦ h i (mem_range.mp hi)

/-- Invariance under one dilation whose powers have pairwise unit differences
implies invariance under every dilation, including nonunits. -/
theorem jet_rescale_mem_of_rescale
    (P : Submodule R (ι → AdjoinRoot (Polynomial.X ^ N : R[X]))) (q : R)
    (hq : (↑(range N) : Set ℕ).Pairwise fun i j ↦ IsUnit (q ^ i - q ^ j))
    (hP : ∀ g : ι → R⟦X⟧, (fun a ↦ jet R N (g a)) ∈ P →
      (fun a ↦ jet R N (rescale q (g a))) ∈ P) (r : R) (f : ι → R⟦X⟧)
    (hf : (fun a ↦ jet R N (f a)) ∈ P) :
    (fun a ↦ jet R N (rescale r (f a))) ∈ P := by
  rw [jet_mem_iff_forall_monomial_of_rescale P q hq hP] at hf ⊢
  intro i hi
  simpa only [Pi.smul_def, coeff_rescale, ← smul_eq_mul, map_smul] using
    P.smul_mem (r ^ i) (hf i hi)

end PowerSeries
