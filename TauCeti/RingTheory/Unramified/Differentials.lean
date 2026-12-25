/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# A differential criterion for unramifiedness at a point

Let `B` be essentially of finite type over an `R`-algebra `A`, and `B → k` a point with values in a
field. If the differentials over `R` of elements coming from `A` span the fibre `k ⊗[B] Ω[B⁄R]`,
then the fibre of `Ω[B⁄A]` vanishes, so by Nakayama's lemma `Ω[B⁄A]` vanishes near the point and
`B` is unramified over `A` there (`Algebra.isUnramifiedAt_of_span_range_tmul_D_eq_top`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean`
(`New.Variety.isUnramifiedAt_of_span_differentials`).
-/

public section

open TensorProduct KaehlerDifferential

namespace Algebra

attribute [local instance] RingHom.ker_isPrime in
/-- Let `B` be essentially of finite type over an `R`-algebra `A`, and `B → k` a point with values
in a field. If the differentials over `R` of elements coming from `A` span the fibre
`k ⊗[B] Ω[B⁄R]`, then `B` is unramified over `A` at the point. -/
theorem isUnramifiedAt_of_span_range_tmul_D_eq_top {R A B k : Type*} {ι : Sort*} [CommRing R]
    [CommRing A] [CommRing B] [Field k] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra B k] [Algebra.EssFiniteType A B] (x : ι → A)
    (hx : Submodule.span k
      (Set.range fun i ↦ (1 : k) ⊗ₜ[B] D R B (algebraMap A B (x i))) = ⊤) :
    IsUnramifiedAt A (RingHom.ker (algebraMap B k)) := by
  -- The surjection onto the relative cotangent space over `A` kills the spanning differentials.
  let pr : k ⊗[B] Ω[B⁄R] →ₗ[k] k ⊗[B] Ω[B⁄A] := (KaehlerDifferential.map R A B B).baseChange k
  have h_pr_zero : pr = 0 := LinearMap.ext_on_range hx (by simp [pr])
  have h_pr_surj : Function.Surjective pr :=
    LinearMap.baseChange_surjective k (KaehlerDifferential.map_surjective R A B)
  have h_fibre : Subsingleton (k ⊗[B] Ω[B⁄A]) :=
    not_nontrivial_iff_subsingleton.mp fun _ ↦
      LinearMap.ne_zero_of_surjective h_pr_surj h_pr_zero
  -- Nakayama gives an annihilator of the relative differentials that is nonzero at the point.
  obtain ⟨g, hg, h_ann⟩ := Module.exists_algebraMap_ne_zero_and_smul_eq_zero h_fibre
  have : (⟨RingHom.ker (algebraMap B k), inferInstance⟩ : PrimeSpectrum B) ∈
      unramifiedLocus A B := by
    rw [unramifiedLocus_eq_compl_support]
    refine fun hp ↦ hg ?_
    have h_mem := Module.mem_support_iff_of_finite.mp hp (Module.mem_annihilator.mpr h_ann)
    simpa [RingHom.mem_ker] using h_mem
  exact this

end Algebra
