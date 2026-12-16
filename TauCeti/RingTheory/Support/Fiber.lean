/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Support

/-!
# The support of a finite module and the rank of its reductions

Let `M` be a finite module over a commutative ring `R` and `𝔭` a prime ideal of `R`. The reduction
`M ⧸ 𝔭 M` is a module over the domain `R ⧸ 𝔭`. By Nakayama's lemma `𝔭` lies in the support of
`M ⧸ 𝔭 M` exactly when it lies in the support of `M` (`Module.support_quotient`), and an element of
`M ⧸ 𝔭 M` survives localization at `𝔭` exactly when no nonzero scalar of `R ⧸ 𝔭` kills it. Hence
`𝔭` lies in the support of `M` exactly when `M ⧸ 𝔭 M` has positive rank over `R ⧸ 𝔭`.

Over a domain, a module that is not torsion has a vector killed by no nonzero scalar, so its
support is the whole prime spectrum.

## Main results

* `Module.mem_support_iff_rank_quotient_smul_top_pos`: for a finite module `M`, `𝔭` lies in the
  support of `M` iff `M ⧸ 𝔭 M` has positive rank over `R ⧸ 𝔭`.
* `Module.mem_support_of_not_isTorsion`: over a domain, every prime lies in the support of a
  module that is not torsion.
-/

public section

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A prime `𝔭` lies in the support of a finite module `M` exactly when the reduction `M ⧸ 𝔭 M`
has positive rank over `R ⧸ 𝔭`. -/
theorem mem_support_iff_rank_quotient_smul_top_pos [Module.Finite R M] (𝔭 : PrimeSpectrum R) :
    𝔭 ∈ support R M ↔
      0 < Module.rank (R ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule R M)) := by
  have h𝔭 : 𝔭 ∈ support R M ↔ 𝔭 ∈ support R (M ⧸ 𝔭.asIdeal • (⊤ : Submodule R M)) := by
    simp [support_quotient]
  rw [h𝔭, mem_support_iff', pos_iff_ne_zero, Ne, rank_eq_zero_iff]
  push Not
  -- A scalar of `R ⧸ 𝔭` is nonzero exactly when its representatives lie outside `𝔭`.
  refine exists_congr fun m ↦ ⟨fun h a ha ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact h r (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem] at ha)
  · exact h (Ideal.Quotient.mk _ r) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])

/-- Over a domain, every prime lies in the support of a module that is not torsion. -/
theorem mem_support_of_not_isTorsion [IsDomain R] (hM : ¬ Module.IsTorsion R M)
    (𝔭 : PrimeSpectrum R) : 𝔭 ∈ support R M := by
  simp only [Module.IsTorsion, not_forall, not_exists] at hM
  obtain ⟨m, hm⟩ := hM
  refine mem_support_iff'.mpr ⟨m, fun r hr hrm ↦ hm ⟨r, mem_nonZeroDivisors_of_ne_zero ?_⟩ hrm⟩
  rintro rfl
  exact hr 𝔭.asIdeal.zero_mem

end Module
