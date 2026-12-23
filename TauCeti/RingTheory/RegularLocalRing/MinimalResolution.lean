/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Regular.Kernel
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

/-!
# Minimal resolutions over regular local rings of dimension at most two

Let `A` be a regular local ring of dimension at most two with maximal ideal `𝔪`. Every finitely
generated `A`-module `M` has a minimal free resolution `0 → A^{a₂} → A^{a₁} → A^{a₀} → M → 0`: the
entries of its differentials `A^{a₂} → A^{a₁}` and `A^{a₁} → A^{a₀}` lie in `𝔪`. One covers `M` and
then its first syzygy minimally. The second syzygy is the kernel of a map between free modules, so
every pair that is weakly regular on `A` is weakly regular on it, and it is free.

## Main results

* `TauCeti.IsRegularLocalRing.free_ker`: over a regular local ring of dimension at most two, the
  kernel of a linear map between finite free modules is free.
* `TauCeti.IsRegularLocalRing.exists_minimal_resolution`: over such a ring, every finitely
  generated module has a minimal free resolution of length at most two.
-/

public section

open Function IsLocalRing RingTheory.Sequence

namespace TauCeti.IsRegularLocalRing

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]

/-- Over a regular local ring of dimension at most two, the kernel of a linear map between finite
free modules is free. -/
theorem free_ker (hdim : ringKrullDim A ≤ 2) {F G : Type*} [AddCommGroup F] [Module A F]
    [Module.Finite A F] [Module.Free A F] [AddCommGroup G] [Module A G] [Module.Free A G]
    (d : F →ₗ[A] G) : Module.Free A (LinearMap.ker d) := by
  refine free_of_ringKrullDim_le_two hdim _ fun x y hxy ↦ ?_
  have hF := ((TensorProduct.rid A F).isWeaklyRegular_congr _).mp hxy.isWeaklyRegular_lTensor
  have hG := ((TensorProduct.rid A G).isWeaklyRegular_congr _).mp hxy.isWeaklyRegular_lTensor
  exact .ker d hF ((isWeaklyRegular_cons_iff _ _ _).mp hG).1

/-- **Minimal resolutions in dimension two.** Over a regular local ring `A` of dimension at most
two, every finitely generated module `M` has a free resolution
`0 → A^{a₂} → A^{a₁} → A^{a₀} → M → 0` whose differentials `A^{a₂} → A^{a₁}` and
`A^{a₁} → A^{a₀}` have entries in the maximal ideal. -/
theorem exists_minimal_resolution (hdim : ringKrullDim A ≤ 2) (M : Type*) [AddCommGroup M]
    [Module A M] [Module.Finite A M] :
    ∃ (a₀ a₁ a₂ : ℕ) (d₂₁ : (Fin a₂ → A) →ₗ[A] (Fin a₁ → A))
      (d₁₀ : (Fin a₁ → A) →ₗ[A] (Fin a₀ → A)) (ε : (Fin a₀ → A) →ₗ[A] M),
      Injective d₂₁ ∧ Exact d₂₁ d₁₀ ∧ Exact d₁₀ ε ∧ Surjective ε ∧
        (∀ v i, d₂₁ v i ∈ maximalIdeal A) ∧ (∀ v i, d₁₀ v i ∈ maximalIdeal A) := by
  obtain ⟨ε, hε, hεker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  obtain ⟨φ, hφ, hφker⟩ :=
    TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A (LinearMap.ker ε)
  set d₁₀ := (LinearMap.ker ε).subtype ∘ₗ φ
  have hker : LinearMap.ker d₁₀ = LinearMap.ker φ := by
    rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot]
  have := free_ker hdim d₁₀
  let b := Module.finBasis A (LinearMap.ker d₁₀)
  refine ⟨_, _, _, (LinearMap.ker d₁₀).subtype ∘ₗ b.equivFun.symm.toLinearMap, d₁₀, ε,
    (LinearMap.ker d₁₀).injective_subtype.comp b.equivFun.symm.injective, ?_, ?_, hε,
    fun v i ↦ ?_, fun v i ↦ ?_⟩
  · rw [LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      Submodule.range_subtype]
  · rw [LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hφ),
      Submodule.range_subtype]
  · refine (Ideal.mem_smul_top_pi_self_iff _).mp (hφker ?_) i
    rw [← hker]
    exact Submodule.coe_mem _
  · exact (Ideal.mem_smul_top_pi_self_iff _).mp (hεker (φ v).property) i

end TauCeti.IsRegularLocalRing
