/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.PiIntegers
public import TauCeti.Topology.Instances.Matrix.LocallyConstant

/-!
# Functions of matrices modulo an ideal, lifted to the completions at a set of places

Let `N` be a nonzero ideal of a Dedekind domain and `S` a finite set of places containing the places
that divide `N`. A function of matrices over `Ô ⧸ NÔ` lifts to a locally constant function with
compact support of matrices over `∏_{v ∈ S} K_v` along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ`
(`TauCeti.piIntegersQuotientLift`). Read at the components at `S`, it is the lift of the same
function to finite adelic matrices supported on the box `B_S`
(`TauCeti.integralBoxResidueLift_eq_matrixLift`).

## References

Adapted from `New.Exchange.liftFn_eq_and_isLocallyConstant_liftIntegralFn` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the lift is shown to exist; here it
is given by the reduction.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix

namespace TauCeti

variable {R K m n : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite m] [Finite n] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)
  {N : Ideal R} (hN : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)

/-- The lift to finite adelic matrices of a function `Ψ` of matrices modulo `NÔ` is its lift
along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ`, read at the components at `S`. -/
theorem integralBoxResidueLift_eq_matrixLift
    (Ψ : Matrix m n (integralAdeles R K ⧸ completedIdeal K N) → ℂ)
    (x : m × n → FiniteAdeleRing R K) :
    integralBoxResidueLift S N (fun r ↦ Ψ (of (Function.curry r))) x =
      (piIntegers K S).matrixLift (piIntegersQuotient hN) Ψ
        (of fun i j ↦ restrictAt K S (x (i, j))) := by
  by_cases hx : x ∈ integralBox S
  · have hx' := mem_integralBox_iff_forall_restrictAt_mem.1 hx
    rw [integralBoxResidueLift_of_mem _ _ _ hx, Subring.matrixLift_of_forall_mem _ _ _
      (x := of fun i j ↦ restrictAt K S (x (i, j))) fun i j ↦ hx' (i, j)]
    exact congrArg Ψ (Matrix.ext fun i j ↦
      integralBoxResidue_eq_piIntegersQuotient hN ⟨x, hx⟩ (i, j))
  · rw [integralBoxResidueLift_of_notMem _ _ _ hx, Subring.matrixLift_of_not_forall_mem _ _ _
      fun h ↦ hx (mem_integralBox_iff_forall_restrictAt_mem.2 fun i ↦ h i.1 i.2)]

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- The lift along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` of a function `Ψ` of matrices modulo `NÔ`,
for `N ≠ 0`, as a locally constant function with compact support of the entries of a matrix over
`∏_{v ∈ S} K_v`. -/
def piIntegersQuotientLift (hN₀ : N ≠ ⊥)
    (Ψ : Matrix m n (integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    LocallyConstant.compactlySupported ℂ (m × n → ∀ v : S, v.val.adicCompletion K) ℂ :=
  Subring.matrixLiftSchwartzBruhat (readsAt_restrictAt hS).isOpen
    (readsAt_restrictAt hS).isCompact (isLocallyConstant_piIntegersQuotient hN hN₀) Ψ

/-- The values of the lift: `Ψ` of the reduction at a matrix over `∏_{v ∈ S} 𝒪_v`, and `0` at every
other matrix. -/
@[simp]
theorem piIntegersQuotientLift_apply (hN₀ : N ≠ ⊥)
    (Ψ : Matrix m n (integralAdeles R K ⧸ completedIdeal K N) → ℂ)
    (y : m × n → ∀ v : S, v.val.adicCompletion K) :
    (piIntegersQuotientLift hS hN hN₀ Ψ).val y =
      (piIntegers K S).matrixLift (piIntegersQuotient hN) Ψ (of fun i j ↦ y (i, j)) :=
  Subring.matrixLiftSchwartzBruhat_apply ..

end TauCeti
