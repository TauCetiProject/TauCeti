/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5, Adam Bornemann
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import Mathlib.Tactic.Module
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining

/-!
# Yosida approximations of partial linear maps on topological modules

For a partial linear map `A` on a topological module over a commutative ring, the continuous Yosida
approximation at `z` is `A_z = z² R(z) - z I`. At a resolvent point it factors through `A` and the
normalized resolvent `z R(z)`, and approximations at any two scalars commute. Along scalars in the
resolvent set, `A_z x` converges to `A x`, for `x` in the domain of `A`, whenever `z R(z) (A x)`
converges to `A x`.

Over `ℂ`, the approximations at the imaginary points `ir`, for real `r`, and the average of those at
`ir` and `-ir` have their own names. The averages commute pairwise, and they are self-adjoint when
`A` is a self-adjoint operator on a Hilbert space.

Norm estimates and the convergence of the normalized resolvents are in
`TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida`, and the results for self-adjoint operators in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Yosida.Basic`.

## Main definitions

* `LinearPMap.yosidaApproximation`: the approximation `z² R(z) - z I`.
* `LinearPMap.imaginaryYosidaApproximation`: the approximation at `ir`, that is `-r² R(ir) - ir I`.
* `LinearPMap.symmetricYosidaApproximation`: the average of the approximations at `ir` and `-ir`.

## Main results

* `LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent` and
  `LinearPMap.yosidaApproximation_apply_eq_smul_resolvent_apply`: at a resolvent point,
  `A_z = z A R(z)`, and `A_z = z R(z) A` on the domain of `A`.
* `LinearPMap.yosidaApproximation_comm` and `LinearPMap.commute_symmetricYosidaApproximation`:
  approximations commute.
* `LinearPMap.tendsto_yosidaApproximation_apply`: convergence of `A_z x` to `A x`.

## Provenance

The imaginary-shift and symmetric approximations are adapted and generalized from
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/YosidaApproximation.lean` in the Kitware DKPS
formalization (Copyright (c) 2026 Kitware, Inc.; Jon Crall and Claude Opus 5; Apache-2.0). That
file adapts the definitions and approximation arguments from Spectra's
`YosidaHille/Approximation/{Helpers,Defs}.lean`, commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`.
Original notice: Copyright (c) 2026 Spectra Formalization Project; Authors: Adam Bornemann;
Apache-2.0.

## References

* Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section II.3.5.
* Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Chapter 1.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I*, Chapter VIII.
-/

public section

noncomputable section

namespace LinearPMap

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]

/-- The **Yosida approximation** of an unbounded operator `A` at `lambda`:
`A_lambda = lambda ^ 2 R(lambda, A) - lambda I`.

The factorization formulas through `A` carry `lambda ∈ A.continuousResolventSet` explicitly, while
off the resolvent set the resolvent vanishes and `A_lambda = -lambda • 1`
(`LinearPMap.yosidaApproximation_of_notMem_continuousResolventSet`), so commutation holds
for all scalars; the norm estimates carry the resolvent bound they use. -/
def yosidaApproximation (A : X →ₗ.[𝕜] X) (lambda : 𝕜) : X →L[𝕜] X :=
  lambda ^ 2 • LinearPMap.resolvent A lambda - lambda • 1

/-- The operator formula for the Yosida approximation. -/
theorem yosidaApproximation_def (A : X →ₗ.[𝕜] X) (lambda : 𝕜) :
    yosidaApproximation A lambda =
      lambda ^ 2 • LinearPMap.resolvent A lambda - lambda • 1 := (rfl)

/-- Pointwise form of the definition of the Yosida approximation. -/
@[simp]
theorem yosidaApproximation_apply (A : X →ₗ.[𝕜] X) (lambda : 𝕜) (x : X) :
    yosidaApproximation A lambda x =
      lambda ^ 2 • LinearPMap.resolvent A lambda x - lambda • x := by
  simp [yosidaApproximation]

/-- Off the resolvent set, the Yosida approximation is multiplication by `-lambda`. -/
@[simp]
theorem yosidaApproximation_of_notMem_continuousResolventSet {A : X →ₗ.[𝕜] X} {lambda : 𝕜}
    (h : lambda ∉ A.continuousResolventSet) : yosidaApproximation A lambda = -lambda • 1 := by
  rw [yosidaApproximation_def, resolvent_of_notMem_continuousResolventSet h, smul_zero, zero_sub,
    neg_smul]

/-- At a point of the resolvent set, the Yosida approximation is `lambda A R(lambda, A)`
pointwise. -/
theorem yosidaApproximation_apply_eq_smul_apply_resolvent {A : X →ₗ.[𝕜] X} {lambda : 𝕜}
    (hlambda : lambda ∈ LinearPMap.continuousResolventSet A) (x : X) :
    yosidaApproximation A lambda x = lambda • A ⟨LinearPMap.resolvent A lambda x,
      A.resolvent_mem_domain lambda x⟩ := by
  rw [yosidaApproximation_apply, LinearPMap.apply_resolvent hlambda]
  module

/-- Yosida approximations at any two scalars commute. -/
theorem yosidaApproximation_comm (A : X →ₗ.[𝕜] X) (lambda mu : 𝕜) :
    Commute (yosidaApproximation A lambda) (yosidaApproximation A mu) := by
  have hRR : Commute (A.resolvent lambda) (A.resolvent mu) := by
    simpa only [Commute, SemiconjBy, ContinuousLinearMap.mul_def] using A.resolvent_comm lambda mu
  rw [yosidaApproximation_def, yosidaApproximation_def]
  exact (((hRR.smul_left _).smul_right _).sub_right ((Commute.one_right _).smul_right _)).sub_left
    ((Commute.one_left _).smul_left _)

/-- At a resolvent point, the Yosida approximation acts on `x ∈ D(A)` as
`A_lambda x = lambda R(lambda, A) (A x)`. -/
theorem yosidaApproximation_apply_eq_smul_resolvent_apply {A : X →ₗ.[𝕜] X} {lambda : 𝕜}
    (hlambda : lambda ∈ LinearPMap.continuousResolventSet A) (x : A.domain) :
    yosidaApproximation A lambda (x : X) =
      lambda • LinearPMap.resolvent A lambda (A x) := by
  rw [yosidaApproximation_apply_eq_smul_apply_resolvent hlambda]
  rw [A.resolvent_apply_comm]

/-- For a scalar family that eventually lies in `A.continuousResolventSet` and `x` in the domain of
`A`, convergence of the normalized resolvents at `A x` to `A x` gives convergence of the Yosida
approximations at `x` to `A x`. -/
theorem tendsto_yosidaApproximation_apply {ι : Type*} {l : Filter ι} {z : ι → 𝕜}
    {A : X →ₗ.[𝕜] X} (hres : ∀ᶠ i in l, z i ∈ A.continuousResolventSet) (x : A.domain)
    (hlim : Filter.Tendsto (fun i => z i • A.resolvent (z i) (A x)) l (nhds (A x))) :
    Filter.Tendsto (fun i => yosidaApproximation A (z i) x) l (nhds (A x)) := by
  apply hlim.congr'
  filter_upwards [hres] with i hi
  exact (yosidaApproximation_apply_eq_smul_resolvent_apply hi x).symm

end CommRing

/-! ## Imaginary shifts -/

section Complex

open Complex

variable {H : Type*} [AddCommGroup H] [TopologicalSpace H] [Module ℂ H]
  [IsTopologicalAddGroup H] [ContinuousConstSMul ℂ H]
variable (A : H →ₗ.[ℂ] H)

/-- The imaginary-shift Yosida approximation `-r² R(ir) - ir I`. -/
noncomputable def imaginaryYosidaApproximation (r : ℝ) : H →L[ℂ] H :=
  LinearPMap.yosidaApproximation A (I * r)

/-- The imaginary-shift approximation is the generic Yosida approximation at `ir`. -/
theorem imaginaryYosidaApproximation_eq_yosidaApproximation (r : ℝ) :
    A.imaginaryYosidaApproximation r = A.yosidaApproximation (I * r) := by
  rw [imaginaryYosidaApproximation]

/-- The average of the positive- and negative-shift approximations; self-adjoint when `A` is
(see `IsSelfAdjoint.isSelfAdjoint_symmetricYosidaApproximation`). -/
noncomputable def symmetricYosidaApproximation (r : ℝ) : H →L[ℂ] H :=
  (-((r : ℂ) ^ 2 / 2)) • (A.resolvent (I * r) + A.resolvent (-I * r))

/-- The resolvent formula for the symmetric approximation. -/
theorem symmetricYosidaApproximation_def (r : ℝ) :
    A.symmetricYosidaApproximation r =
      (-((r : ℂ) ^ 2 / 2)) • (A.resolvent (I * r) + A.resolvent (-I * r)) := by
  rw [symmetricYosidaApproximation]

/-- The formula for the imaginary-shift approximation. -/
theorem imaginaryYosidaApproximation_def (r : ℝ) :
    A.imaginaryYosidaApproximation r = -((r : ℂ) ^ 2 • A.resolvent (I * r)) - (I * r) • 1 := by
  rw [imaginaryYosidaApproximation_eq_yosidaApproximation,
    LinearPMap.yosidaApproximation_def]
  simp [mul_pow]

/-- The symmetric approximation is the average of the two opposite shifts. -/
theorem symmetricYosidaApproximation_eq_avg (r : ℝ) :
    A.symmetricYosidaApproximation r =
      (1 / 2 : ℂ) • (A.imaginaryYosidaApproximation r + A.imaginaryYosidaApproximation (-r)) := by
  simp only [symmetricYosidaApproximation_def, imaginaryYosidaApproximation_def, ofReal_neg,
    mul_neg, neg_mul, neg_sq]
  module

variable {A}

/-- The imaginary-shift approximation at zero is zero. -/
@[simp] theorem imaginaryYosidaApproximation_zero : A.imaginaryYosidaApproximation 0 = 0 := by
  simp [imaginaryYosidaApproximation_def]

/-- The symmetric approximation at zero is zero. -/
@[simp] theorem symmetricYosidaApproximation_zero : A.symmetricYosidaApproximation 0 = 0 := by
  simp [symmetricYosidaApproximation_def]

/-- The symmetric Yosida approximations of any partial linear map commute pairwise. -/
theorem commute_symmetricYosidaApproximation (A : H →ₗ.[ℂ] H) (r s : ℝ) :
    Commute (A.symmetricYosidaApproximation r) (A.symmetricYosidaApproximation s) := by
  rw [symmetricYosidaApproximation_eq_avg, symmetricYosidaApproximation_eq_avg]
  refine Commute.smul_left ?_ _ |>.smul_right _
  have hcomm (u v : ℝ) :
      Commute (A.imaginaryYosidaApproximation u) (A.imaginaryYosidaApproximation v) := by
    simpa only [imaginaryYosidaApproximation_eq_yosidaApproximation] using
      A.yosidaApproximation_comm (I * u) (I * v)
  exact (hcomm r s).add_left (hcomm (-r) s) |>.add_right
    ((hcomm r (-s)).add_left (hcomm (-r) (-s)))

end Complex

end LinearPMap
