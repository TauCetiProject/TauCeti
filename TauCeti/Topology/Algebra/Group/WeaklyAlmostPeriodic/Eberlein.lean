/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Topology.Algebra.Group.WeaklyAlmostPeriodic.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Eberlein's theorem: coefficients of representations are weakly almost periodic

Let `π` be a strongly continuous unitary representation of a topological group on a Hilbert
space. Eberlein's theorem says that every coefficient `x ↦ ⟪π x ξ, η⟫` of `π` is weakly almost
periodic. This is the main source of weakly almost periodic functions; when `π` is
infinite-dimensional its coefficients need not be almost periodic.

The property of Hilbert spaces that matters is reflexivity. For a uniformly bounded representation
`π` of a topological monoid on a reflexive Banach space `E`, the coefficients `x ↦ φ (π x ξ)` with
`φ` in the dual of `E` are weakly almost periodic
(`BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_apply_eq`): the translate by `a` is the
coefficient of the functional `φ ∘ π a`, and these functionals lie in a ball of the dual of `E`,
which is weakly compact.

## Main results

* `BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_apply_eq`: coefficients of uniformly
  bounded, weakly continuous representations on reflexive spaces are weakly almost periodic.
* `BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_apply_eq_inner`: the case of Hilbert spaces.
* `BoundedContinuousFunction.exists_isWeaklyAlmostPeriodic_apply_eq_inner`: **Eberlein's theorem**
  for unitary representations.

## References

* W. F. Eberlein, *Abstract ergodic theorems and weak almost periodic functions*, Trans. Amer.
  Math. Soc. **67** (1949), 217–240.
* R. B. Burckel, *Weakly Almost Periodic Functions on Semigroups*, Gordon and Breach, 1970.
-/

public section

open Bornology Filter Function NormedSpace Set Topology
open scoped BoundedContinuousFunction InnerProductSpace

namespace BoundedContinuousFunction

variable {M 𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace M]

/-- The coefficients `x ↦ φ (π x ξ)` of a uniformly bounded, weakly continuous orbit map depend
linearly and boundedly on `φ`. -/
private theorem exists_coefficientCLM {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (π : M → E →L[𝕜] E) {C : ℝ} (hπ : ∀ x, ‖π x‖ ≤ C) {ξ : E}
    (hξ : ∀ φ : StrongDual 𝕜 E, Continuous fun x ↦ φ (π x ξ)) :
    ∃ T : StrongDual 𝕜 E →L[𝕜] (M →ᵇ 𝕜), ∀ φ x, T φ x = φ (π x ξ) := by
  have hbound (φ : StrongDual 𝕜 E) (x : M) : ‖φ (π x ξ)‖ ≤ C * ‖ξ‖ * ‖φ‖ := by
    have := φ.le_of_opNorm_le_of_le le_rfl ((π x).le_of_opNorm_le (hπ x) ξ)
    linarith
  exact ⟨LinearMap.mkContinuousOfExistsBound
    { toFun φ := ofNormedAddCommGroup (fun x ↦ φ (π x ξ)) (hξ φ) _ (hbound φ)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    ⟨|C * ‖ξ‖|, fun φ ↦ (norm_le (by positivity)).2 fun x ↦ (hbound φ x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))⟩, fun _ _ ↦ rfl⟩

variable [Monoid M] [SeparatelyContinuousMul M]

/-- Let `π` be a uniformly bounded representation of a topological monoid on a reflexive space
`E`, and let `ξ : E` have a weakly continuous orbit map. Then the coefficients `x ↦ φ (π x ξ)`,
for `φ` in the dual of `E`, are weakly almost periodic. -/
theorem isWeaklyAlmostPeriodic_of_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (π : M →* (E →L[𝕜] E)) {C : ℝ}
    (hπ : ∀ x, ‖π x‖ ≤ C) {ξ : E} (hξ : ∀ φ : StrongDual 𝕜 E, Continuous fun x ↦ φ (π x ξ))
    {φ : StrongDual 𝕜 E} {f : M →ᵇ 𝕜} (hf : ∀ x, f x = φ (π x ξ)) : f.IsWeaklyAlmostPeriodic := by
  obtain ⟨T, hT⟩ := exists_coefficientCLM π hπ hξ
  refine isWeaklyAlmostPeriodic_iff_forall_exists_subseq.2 fun x ↦ ?_
  -- The functionals `φ ∘ π (x n)` are bounded, so they have a weakly convergent subsequence.
  have hbdd : IsBounded (range fun n ↦ φ.comp (π (x n))) := by
    refine isBounded_iff_forall_norm_le.2 ⟨‖φ‖ * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (φ.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hπ _) (norm_nonneg _))
  obtain ⟨ψ, σ, hσ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isBounded
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hE) hbdd
  -- The operator `T` maps them to the translates of `f`.
  have htrans (a : M) : f.compContinuous (ContinuousMap.mulLeft a) = T (φ.comp (π a)) := by
    ext y
    simp [hf, hT]
  exact ⟨T ψ, σ, hσ, by simpa only [htrans] using T.tendsto_toWeakSpace_comp hlim⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Let `π` be a uniformly bounded representation of a topological monoid on a Hilbert space `H`,
and let `ξ : H` have a weakly continuous orbit map. Then the coefficients `x ↦ ⟪π x ξ, η⟫` are
weakly almost periodic. -/
theorem isWeaklyAlmostPeriodic_of_apply_eq_inner (π : M →* (H →L[𝕜] H)) {C : ℝ}
    (hπ : ∀ x, ‖π x‖ ≤ C) {ξ : H} (hξ : ∀ η, Continuous fun x ↦ ⟪π x ξ, η⟫_𝕜) {η : H}
    {f : M →ᵇ 𝕜} (hf : ∀ x, f x = ⟪π x ξ, η⟫_𝕜) : f.IsWeaklyAlmostPeriodic := by
  -- The conjugate of `f` is the coefficient of the functional `⟪η, ·⟫`.
  refine isWeaklyAlmostPeriodic_star_iff.1 <| isWeaklyAlmostPeriodic_of_apply_eq
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := 𝕜) (F := H)) π hπ
    (ξ := ξ) (fun φ ↦ ?_) (φ := innerSL 𝕜 η) fun x ↦ by simp [hf]
  obtain ⟨ζ, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective φ
  simpa [Function.comp_def] using RCLike.continuous_conj.comp (hξ ζ)

/-- **Eberlein's theorem.** The coefficients `x ↦ ⟪π x ξ, η⟫` of a strongly continuous unitary
representation `π` of a topological group, or more generally of a topological monoid, on a Hilbert
space are bounded continuous functions, and they are weakly almost periodic. -/
theorem exists_isWeaklyAlmostPeriodic_apply_eq_inner (π : M →* (H →L[𝕜] H))
    (hπ : ∀ x, π x ∈ unitary (H →L[𝕜] H)) (hcont : ∀ ξ, Continuous fun x ↦ π x ξ) (ξ η : H) :
    ∃ f : M →ᵇ 𝕜, (∀ x, f x = ⟪π x ξ, η⟫_𝕜) ∧ f.IsWeaklyAlmostPeriodic := by
  have hinner (ζ : H) : Continuous fun x ↦ ⟪π x ξ, ζ⟫_𝕜 := (hcont ξ).inner continuous_const
  have hnorm (x : M) : ‖⟪π x ξ, η⟫_𝕜‖ ≤ ‖ξ‖ * ‖η‖ :=
    (norm_inner_le_norm _ _).trans_eq (by rw [(π x).norm_map_of_mem_unitary (hπ x)])
  have hle (x : M) : ‖π x‖ ≤ 1 := (π x).opNorm_le_bound zero_le_one fun ζ ↦ by
    rw [(π x).norm_map_of_mem_unitary (hπ x), one_mul]
  exact ⟨ofNormedAddCommGroup _ (hinner η) _ hnorm, fun _ ↦ rfl,
    isWeaklyAlmostPeriodic_of_apply_eq_inner π hle hinner fun _ ↦ rfl⟩

end BoundedContinuousFunction
