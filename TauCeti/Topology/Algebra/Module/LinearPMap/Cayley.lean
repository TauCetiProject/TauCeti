/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# The Cayley transform of a partial linear map

For a partial linear map `A` on a complex topological vector space, the **Cayley transform**
`U = LinearPMap.cayley A = 1 + 2i R(-i)` is a continuous linear map built from the resolvent
`R(z) = (z - A)⁻¹` at `-i`. Whenever `-i` is a resolvent point it sends `-i y - A y` to
`i y - A y` for every `y ∈ dom A` (`LinearPMap.cayley_neg_I_smul_sub_apply`), so it is the
continuous form of `(A - i)(A + i)⁻¹`. If `-i` is not a resolvent point, the resolvent there is `0`
and `U = 1`.

If `-i` is a resolvent point, the Cayley transform determines `A`: the graph of `A`
consists of the pairs `(x - U x, i (x + U x))` (`LinearPMap.mem_graph_iff_exists_cayley`), which
is the operator identity `A = i (1 + U) (1 - U)⁻¹`. In particular `1` is then not an eigenvalue of
`U`. Still for a resolvent point `-i`, a scalar `z ≠ 1` lies in the spectrum of `U` exactly when
`i (1 + z) / (1 - z)` lies in the spectrum of `A`; this is the spectral mapping theorem for the
Cayley transform, and it follows from spectral mapping for the resolvent. A continuous linear map
intertwines two partial linear maps having `-i` as a resolvent point exactly when it intertwines
their Cayley transforms.

Two results do not assume that `-i` is a resolvent point. At a resolvent point `z`, the denominator
`(z - i) - (z + i) w` of the symbol `w ↦ (1 - w) / ((z - i) - (z + i) w)` vanishes nowhere on the
spectrum of `U`. If `i - A` is surjective, then so is the Cayley transform.

The isometry and unitarity of the Cayley transform of a symmetric or self-adjoint operator are in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Basic`.

## Main definitions

* `LinearPMap.cayley`: the Cayley transform `1 + 2i R(-i)` of a partial linear map.

## Main results

* `LinearPMap.cayley_of_notMem_continuousResolventSet`: `U = 1` when `-i` is not a resolvent point.
* `LinearPMap.cayley_neg_I_smul_sub_apply`: `U (-i y - A y) = i y - A y` on `dom A`, when `-i` is a
  resolvent point.
* `LinearPMap.mem_graph_iff_exists_cayley`: the graph of `A` is
  `{(x - U x, i (x + U x)) | x}`, when `-i` is a resolvent point.
* `LinearPMap.cayley_apply_eq_self_iff`, `LinearPMap.not_hasEigenvalue_cayley_one`: `1` is not
  an eigenvalue of `U`, when `-i` is a resolvent point.
* `LinearPMap.mem_spectrum_cayley_iff`: for `z ≠ 1`, `z ∈ σ(U)` exactly when
  `i (1 + z) / (1 - z) ∈ σ(A)`, when `-i` is a resolvent point.
* `LinearPMap.sub_I_sub_add_I_mul_ne_zero_of_mem_spectrum_cayley`,
  `LinearPMap.continuousOn_one_sub_div_sub_I_sub_add_I_mul`: at a resolvent point `z`, the symbol
  `w ↦ (1 - w) / ((z - i) - (z + i) w)` has no pole on the spectrum of `U`.
* `LinearPMap.cayley_surjective`: `U` is surjective when `i - A` maps `dom A` onto the space.
* `LinearPMap.intertwines_iff_comp_cayley_eq`: `X A ⊆ B X` exactly when `X U_A = U_B X`, when `-i`
  is a resolvent point of both `A` and `B`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VIII.3 (the Cayley transform).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Section 13.1.
-/

public section

noncomputable section

open Complex

namespace LinearPMap

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℂ E] {A : E →ₗ.[ℂ] E}

/-- The **Cayley transform** `1 + 2i R(-i)` of a partial linear map `A`, where
`R(-i) = (-i - A)⁻¹` is its resolvent. When `-i` is a resolvent point this is the continuous form of
`(A - i)(A + i)⁻¹` (`LinearPMap.cayley_neg_I_smul_sub_apply`); otherwise the resolvent vanishes and
`A.cayley` is the identity `1` (`LinearPMap.cayley_of_notMem_continuousResolventSet`). -/
def cayley (A : E →ₗ.[ℂ] E) : E →L[ℂ] E :=
  1 + (2 * I) • A.resolvent (-I)

/-- The Cayley transform of `A` is `1 + 2i R(-i)`, as an equality of continuous linear maps. -/
theorem cayley_def (A : E →ₗ.[ℂ] E) : A.cayley = 1 + (2 * I) • A.resolvent (-I) := (rfl)

theorem cayley_apply (A : E →ₗ.[ℂ] E) (x : E) :
    A.cayley x = x + (2 * I) • A.resolvent (-I) x := by
  simp [cayley_def]

/-- If `-i` is not a resolvent point, the Cayley transform is the identity. -/
@[simp]
theorem cayley_of_notMem_continuousResolventSet (h : -I ∉ A.continuousResolventSet) :
    A.cayley = 1 := by
  rw [cayley_def, resolvent_of_notMem_continuousResolventSet h, smul_zero, add_zero]

/-- The Cayley transform sends `-i y - A y` to `i y - A y` on the domain of `A`. -/
theorem cayley_neg_I_smul_sub_apply (h : -I ∈ A.continuousResolventSet) (y : A.domain) :
    A.cayley (-I • (y : E) - A y) = I • (y : E) - A y := by
  rw [cayley_apply, resolvent_smul_sub_apply h y]
  module

/-- **The Cayley transform determines the operator.** If `-i` is a resolvent point of `A`, the
graph of `A` consists exactly of the pairs `(x - U x, i (x + U x))`, where `U` is the Cayley
transform; this is the operator identity `A = i (1 + U) (1 - U)⁻¹`. -/
theorem mem_graph_iff_exists_cayley (h : -I ∈ A.continuousResolventSet) {p : E × E} :
    p ∈ A.graph ↔ ∃ x : E, (x - A.cayley x, I • (x + A.cayley x)) = p := by
  constructor
  · obtain ⟨p₁, p₂⟩ := p
    intro hp
    obtain ⟨y, rfl, rfl⟩ := A.mem_graph_iff.mp hp
    refine ⟨(I / 2) • (-I • (y : E) - A y), ?_⟩
    rw [ContinuousLinearMap.map_smul, cayley_neg_I_smul_sub_apply h, Prod.mk.injEq]
    constructor <;> match_scalars <;> first | ring1 | linear_combination -I_sq
  · rintro ⟨x, rfl⟩
    have hmem := (isResolventAt_iff_forall_mem_graph.mp (isResolventAt_resolvent h)).1 x
    convert A.graph.smul_mem (-(2 * I)) hmem using 1
    rw [Prod.smul_mk, cayley_apply, Prod.mk.injEq]
    constructor <;> match_scalars <;> ring

/-- **`1` is not an eigenvalue of the Cayley transform** at an operator having `-i` as a
resolvent point. -/
@[simp]
theorem cayley_apply_eq_self_iff (h : -I ∈ A.continuousResolventSet) {x : E} :
    A.cayley x = x ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun hx => by rw [hx, ContinuousLinearMap.map_zero]⟩
  have hmem := (mem_graph_iff_exists_cayley h).mpr ⟨x, rfl⟩
  rw [hx, sub_self] at hmem
  have h0 : I • (x + x) = 0 := A.graph_fst_eq_zero_snd hmem rfl
  rwa [← two_smul ℂ x, smul_smul, smul_eq_zero_iff_right (by simp)] at h0

/-- `1` is not an eigenvalue of the Cayley transform at an operator having `-i` as a resolvent
point, stated with `Module.End.HasEigenvalue`. -/
theorem not_hasEigenvalue_cayley_one (h : -I ∈ A.continuousResolventSet) :
    ¬ Module.End.HasEigenvalue (A.cayley : E →ₗ[ℂ] E) 1 := fun hμ => by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact hx.2 ((cayley_apply_eq_self_iff h).mp (by simpa using hx.apply_eq_smul))

/-- **Spectral mapping for the Cayley transform.** If `-i` is a resolvent point of `A`, a scalar
`z ≠ 1` lies in the spectrum of the Cayley transform exactly when its inverse Cayley image
`i (1 + z) / (1 - z)` lies in the spectrum of `A`. -/
theorem mem_spectrum_cayley_iff (h : -I ∈ A.continuousResolventSet) {z : ℂ} (hz : z ≠ 1) :
    z ∈ _root_.spectrum ℂ A.cayley ↔ I * (1 + z) / (1 - z) ∈ A.spectrum := by
  -- Write `U = 1 + (2i) R(-i)` and `z = 1 + (2i) w`, so that `z ∈ σ(U)` iff `w ∈ σ(R(-i))`.
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  set w : ℂ := (z - 1) / (2 * I) with hw_def
  have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz) h2I
  have hzw : z = Units.mk0 (2 * I) h2I • w + 1 := by
    rw [Units.smul_def, Units.val_mk0, smul_eq_mul, hw_def]
    field_simp
    ring
  have hU : A.cayley =
      algebraMap ℂ (E →L[ℂ] E) 1 + Units.mk0 (2 * I) h2I • A.resolvent (-I) := by
    ext x
    rw [cayley_apply, map_one, Units.smul_def, Units.val_mk0]
    simp
  have hinv : -I - w⁻¹ = I * (1 + z) / (1 - z) := by
    rw [hw_def, inv_div]
    field_simp
    ring_nf
  -- Spectral mapping for `U = 1 + (2i) R(-i)`, then for the resolvent `R(-i)`.
  conv_lhs => rw [hU, hzw, spectrum.add_mem_add_iff, spectrum.smul_mem_smul_iff]
  rw [← hinv]
  simpa [LinearPMap.mem_spectrum_iff] using
    (LinearPMap.notMem_spectrum_resolvent_iff h hw).not

/-- At a resolvent point `z` of `A`, the denominator `(z - i) - (z + i) w` of the rational symbol
`w ↦ (1 - w) / ((z - i) - (z + i) w)` does not vanish on the spectrum of the Cayley transform. The
symbol represents the resolvent `R(z)` only if `-i` is a resolvent point as well: otherwise the
Cayley transform is `1`, where the symbol is `0`. -/
theorem sub_I_sub_add_I_mul_ne_zero_of_mem_spectrum_cayley
    {z w : ℂ} (hz : z ∈ A.continuousResolventSet) (hw : w ∈ _root_.spectrum ℂ A.cayley) :
    z - I - (z + I) * w ≠ 0 := by
  -- At `w = 1` the denominator is `-2i`. Otherwise `-i` is a resolvent point, since the Cayley
  -- transform is not the identity, and `z = i (1 + w) / (1 - w)` would lie in the spectrum of `A`.
  intro h0
  by_cases h1 : w = 1
  · have h2 : (2 : ℂ) * I = 0 := by linear_combination -h0 - (z + I) * h1
    simp at h2
  · have h : -I ∈ A.continuousResolventSet := by
      by_contra h
      rw [cayley_of_notMem_continuousResolventSet h, _root_.spectrum.mem_iff,
        ← map_one (algebraMap ℂ (E →L[ℂ] E)), ← _root_.map_sub] at hw
      exact hw ((IsUnit.mk0 _ (sub_ne_zero.mpr h1)).map (algebraMap ℂ (E →L[ℂ] E)))
    refine (A.mem_spectrum_iff z).mp ?_ hz
    convert (mem_spectrum_cayley_iff h h1).mp hw using 1
    rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm h1))]
    linear_combination h0

/-- At a resolvent point `z` of `A`, the rational symbol `w ↦ (1 - w) / ((z - i) - (z + i) w)` is
continuous on the spectrum of the Cayley transform. Recovering the resolvent `R(z)` from this symbol
requires `-i` to be a resolvent point as well: otherwise the Cayley transform is `1`, where the
symbol is `0`. -/
theorem continuousOn_one_sub_div_sub_I_sub_add_I_mul {z : ℂ} (hz : z ∈ A.continuousResolventSet) :
    ContinuousOn (fun w => (1 - w) / (z - I - (z + I) * w)) (_root_.spectrum ℂ A.cayley) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hw =>
    sub_I_sub_add_I_mul_ne_zero_of_mem_spectrum_cayley hz hw

/-- The Cayley transform is surjective when the shift `i - A` is, for instance when `i` is a
resolvent point. If `-i` is not a resolvent point, the Cayley transform is the identity. -/
theorem cayley_surjective (hA : Function.Surjective fun x : A.domain => I • (x : E) - A x) :
    Function.Surjective A.cayley := by
  intro y
  by_cases hm : -I ∈ A.continuousResolventSet
  · obtain ⟨x, hx⟩ := hA y
    exact ⟨-I • (x : E) - A x, (cayley_neg_I_smul_sub_apply hm x).trans hx⟩
  · exact ⟨y, by rw [cayley_of_notMem_continuousResolventSet hm, one_apply_eq_self]⟩

section Intertwining

variable {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module ℂ F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F] {B : F →ₗ.[ℂ] F} {X : E →L[ℂ] F}

/-- **Cayley intertwining.** If `-i` is a resolvent point of both partial linear maps, a
continuous linear map intertwines them exactly when it intertwines their Cayley transforms. -/
theorem intertwines_iff_comp_cayley_eq (hA : -I ∈ A.continuousResolventSet)
    (hB : -I ∈ B.continuousResolventSet) :
    A.Intertwines B X ↔ X ∘L A.cayley = B.cayley ∘L X := by
  simp [intertwines_iff_comp_resolvent_eq hA hB, cayley, ContinuousLinearMap.one_def]

/-- An intertwiner of two partial linear maps having `-i` as a resolvent point intertwines their
Cayley transforms. -/
theorem Intertwines.comp_cayley_eq (h : A.Intertwines B X) (hA : -I ∈ A.continuousResolventSet)
    (hB : -I ∈ B.continuousResolventSet) : X ∘L A.cayley = B.cayley ∘L X :=
  (intertwines_iff_comp_cayley_eq hA hB).mp h

end Intertwining

end LinearPMap

end
