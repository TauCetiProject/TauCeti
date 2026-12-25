/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Point, continuous and residual spectrum of a partial linear map

For a partial linear map `A : X →ₗ.[𝕜] X` and a scalar `z`, consider the shift
`z • I - A : D(A) → X`. This file splits the spectrum of `A` by the behaviour of the shift:

* the **point spectrum** `LinearPMap.pointSpectrum A`: the shift is not injective, that is `z` is
  an eigenvalue;
* the **continuous spectrum** `LinearPMap.continuousSpectrum A`: the shift is injective with dense
  range, but not surjective;
* the **residual spectrum** `LinearPMap.residualSpectrum A`: the shift is injective and its range
  is not dense.

The shift `z • I - A` differs from `A - z • I` by a sign, which changes neither its kernel nor its
range, so these are the usual parts of the spectrum. Only a topology on the module is needed.

The three parts are pairwise disjoint (`LinearPMap.disjoint_pointSpectrum_continuousSpectrum`,
`LinearPMap.disjoint_pointSpectrum_residualSpectrum`,
`LinearPMap.disjoint_continuousSpectrum_residualSpectrum`), none meets the resolvent set, and each
lies in the spectrum. The continuous spectrum consists of the `z` whose shift is injective with
dense range that is not closed (`LinearPMap.mem_continuousSpectrum_iff_not_isClosed_range`). For an
everywhere defined linear map the point spectrum is the set of eigenvalues of Mathlib's
`Module.End.HasEigenvalue` (`LinearMap.mem_pointSpectrum_toPMap_top_iff`). If `A` is closed and
approximate eigenvectors for `z` converge to a nonzero vector, then `z` is an eigenvalue
(`LinearPMap.IsClosed.mem_pointSpectrum_of_tendsto`).

For a closed operator on a Banach space the three parts cover the spectrum; see
`TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Parts`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, Chapter 2.
* T. Kato, *Perturbation Theory for Linear Operators*, Section III.6.
-/

public section

open Set

namespace LinearPMap

section Ring

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X] {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- The **point spectrum** of a partial linear map `A`: the scalars `z` whose shift
`z • I - A : D(A) → X` is not injective, that is the eigenvalues of `A`. -/
def pointSpectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {z | ¬Function.Injective fun x : A.domain ↦ z • (x : X) - A x}

/-- Membership in the point spectrum: the shift `z • I - A` is not injective. -/
theorem mem_pointSpectrum_iff :
    z ∈ A.pointSpectrum ↔ ¬Function.Injective fun x : A.domain ↦ z • (x : X) - A x :=
  Iff.rfl

variable [TopologicalSpace X]

/-- The **continuous spectrum** of a partial linear map `A`: the scalars `z` whose shift
`z • I - A : D(A) → X` is injective with dense range, but not surjective. -/
def continuousSpectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {z | Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
    DenseRange (fun x : A.domain ↦ z • (x : X) - A x) ∧
    ¬Function.Surjective fun x : A.domain ↦ z • (x : X) - A x}

/-- The **residual spectrum** of a partial linear map `A`: the scalars `z` whose shift
`z • I - A : D(A) → X` is injective with a range that is not dense. -/
def residualSpectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {z | Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
    ¬DenseRange fun x : A.domain ↦ z • (x : X) - A x}

/-- Membership in the continuous spectrum: the shift `z • I - A` is injective with dense range,
but not surjective. -/
theorem mem_continuousSpectrum_iff :
    z ∈ A.continuousSpectrum ↔ Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
      DenseRange (fun x : A.domain ↦ z • (x : X) - A x) ∧
      ¬Function.Surjective fun x : A.domain ↦ z • (x : X) - A x :=
  Iff.rfl

/-- Membership in the residual spectrum: the shift `z • I - A` is injective and its range is not
dense. -/
theorem mem_residualSpectrum_iff :
    z ∈ A.residualSpectrum ↔ Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
      ¬DenseRange fun x : A.domain ↦ z • (x : X) - A x :=
  Iff.rfl

/-- The point and continuous spectra are disjoint. -/
theorem disjoint_pointSpectrum_continuousSpectrum :
    Disjoint A.pointSpectrum A.continuousSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h h'.1

/-- The point and residual spectra are disjoint. -/
theorem disjoint_pointSpectrum_residualSpectrum :
    Disjoint A.pointSpectrum A.residualSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h h'.1

/-- The continuous and residual spectra are disjoint. -/
theorem disjoint_continuousSpectrum_residualSpectrum :
    Disjoint A.continuousSpectrum A.residualSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h'.2 h.2.1

/-- A point of the resolvent set is not in the point spectrum. -/
theorem disjoint_continuousResolventSet_pointSpectrum :
    Disjoint A.continuousResolventSet A.pointSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h' (smul_sub_bijective h).1

/-- A point of the resolvent set is not in the continuous spectrum. -/
theorem disjoint_continuousResolventSet_continuousSpectrum :
    Disjoint A.continuousResolventSet A.continuousSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h'.2.2 (smul_sub_bijective h).2

/-- A point of the resolvent set is not in the residual spectrum. -/
theorem disjoint_continuousResolventSet_residualSpectrum :
    Disjoint A.continuousResolventSet A.residualSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h'.2 (smul_sub_bijective h).2.denseRange

/-- The point spectrum lies in the spectrum. -/
theorem pointSpectrum_subset_spectrum : A.pointSpectrum ⊆ A.spectrum :=
  fun z h ↦ (A.mem_spectrum_iff z).2 fun h' ↦
    disjoint_left.1 disjoint_continuousResolventSet_pointSpectrum h' h

/-- The continuous spectrum lies in the spectrum. -/
theorem continuousSpectrum_subset_spectrum : A.continuousSpectrum ⊆ A.spectrum :=
  fun z h ↦ (A.mem_spectrum_iff z).2 fun h' ↦
    disjoint_left.1 disjoint_continuousResolventSet_continuousSpectrum h' h

/-- The residual spectrum lies in the spectrum. -/
theorem residualSpectrum_subset_spectrum : A.residualSpectrum ⊆ A.spectrum :=
  fun z h ↦ (A.mem_spectrum_iff z).2 fun h' ↦
    disjoint_left.1 disjoint_continuousResolventSet_residualSpectrum h' h

/-- **The continuous spectrum through the range.** A scalar `z` is in the continuous spectrum
exactly when the shift `z • I - A` is injective with dense range that is not closed. -/
theorem mem_continuousSpectrum_iff_not_isClosed_range :
    z ∈ A.continuousSpectrum ↔ Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
      DenseRange (fun x : A.domain ↦ z • (x : X) - A x) ∧
      ¬_root_.IsClosed (range fun x : A.domain ↦ z • (x : X) - A x) := by
  rw [mem_continuousSpectrum_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hd ↦ not_congr ⟨fun hs ↦ ?_, fun hc ↦ ?_⟩
  · rw [hs.range_eq]
    exact isClosed_univ
  · exact range_eq_univ.1 (hc.closure_eq ▸ hd.closure_range)

end Ring

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [Module 𝕜 X] {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- A scalar is in the point spectrum exactly when it has an eigenvector in the domain. -/
theorem mem_pointSpectrum_iff_exists :
    z ∈ A.pointSpectrum ↔ ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = z • (x : X) := by
  rw [mem_pointSpectrum_iff, ← funext (A.smulSub_apply z), injective_iff_map_eq_zero]
  simp only [not_forall, exists_prop, smulSub_apply, sub_eq_zero, ne_eq, Submodule.coe_eq_zero]
  exact exists_congr fun x ↦ ⟨fun h ↦ ⟨h.2, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1⟩⟩

/-- A scalar is in the point spectrum exactly when the kernel of the shift `z • I - A` is
nontrivial. -/
theorem mem_pointSpectrum_iff_ker_smulSub_ne_bot :
    z ∈ A.pointSpectrum ↔ LinearMap.ker (A.smulSub z) ≠ ⊥ := by
  rw [mem_pointSpectrum_iff, ← funext (A.smulSub_apply z), ne_eq, LinearMap.ker_eq_bot]

/-- For an everywhere defined linear map, the point spectrum is the set of eigenvalues in the sense
of Mathlib's `Module.End.HasEigenvalue`. -/
@[simp]
theorem _root_.LinearMap.mem_pointSpectrum_toPMap_top_iff (f : Module.End 𝕜 X) (z : 𝕜) :
    z ∈ (f.toPMap ⊤).pointSpectrum ↔ f.HasEigenvalue z := by
  rw [mem_pointSpectrum_iff_exists, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    exact ⟨x, Module.End.mem_eigenspace_iff.2 hx, hx0⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨⟨x, Submodule.mem_top⟩, hx0, Module.End.mem_eigenspace_iff.1 hx⟩

/-- A partial linear map vanishing on its whole domain has no eigenvalue other than `0`. -/
theorem eq_zero_of_mem_pointSpectrum_of_ker_eq_top [IsCancelMulZero 𝕜]
    [Module.IsTorsionFree 𝕜 X] (hker : A.ker = ⊤) (hz : z ∈ A.pointSpectrum) : z = 0 := by
  obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists.1 hz
  rw [coe_mem_ker_iff.1 (hker ▸ Submodule.mem_top), eq_comm, smul_eq_zero] at hx
  exact hx.resolve_right hx0

open Filter Topology in
/-- If `A` is closed and approximate eigenvectors for `z` converge to a nonzero vector, then `z` is
an eigenvalue. -/
theorem IsClosed.mem_pointSpectrum_of_tendsto [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousConstSMul 𝕜 X] (hA : A.IsClosed) {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → A.domain} {y : X} (hy : y ≠ 0) (hx : Tendsto (fun i ↦ (x i : X)) l (𝓝 y))
    (hlim : Tendsto (fun i ↦ A (x i) - z • (x i : X)) l (𝓝 0)) : z ∈ A.pointSpectrum := by
  obtain ⟨hyA, hAy⟩ := hA.apply_eq_smul_of_tendsto hx hlim
  exact mem_pointSpectrum_iff_exists.2 ⟨⟨y, hyA⟩, hy, hAy⟩

end CommRing

end LinearPMap
