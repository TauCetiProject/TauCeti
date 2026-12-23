/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.RingTheory.Invariant.ModuleDescent
import TauCeti.Algebra.Module.LinearMap.Semilinear.Average
import TauCeti.Algebra.Module.Projective.RestrictScalars
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Invariant.Basic

/-!
# Descent of projective modules along a finite group with an element of trace `1`

Let a finite group `G` act on a commutative ring `B` with ring of invariants the image of `A`, and
semilinearly on a `B`-module `N`. Suppose that some `c : B` has trace `∑ g, g • c = 1`, for example
because the order of `G` is invertible in `A`, and that the invariants `Nᴳ` generate `N`. The action
need not be free, and `B` need not be flat over `A`. This file shows that `N` descends:

* If `N` is finite over `B`, then `Nᴳ` is finite over `A`.
* If `N` is projective over `B`, then `N` is the base change of `Nᴳ`.
* If `N` is projective over `B` and the map `A → B` is injective, then `Nᴳ` is projective over `A`.

Without injectivity the last statement can fail, for example for the trivial group, `ℤ/4 → ℤ/2` and
`N = B`.

For the base change, the map `B ⊗[A] Nᴳ → N` is surjective and equivariant. Since `N` is projective,
it has a linear section, and the average of the section against `c` is an equivariant section `t`.
Every invariant of `B ⊗[A] Nᴳ` has the form `1 ⊗ m`, so `t n = 1 ⊗ n` for each invariant `n`.
Hence `t` is also a left inverse.

## Main results

* `TauCeti.MulSemiringAction.finite_invariants_of_span_fixedPoints_eq_top`: `Nᴳ` is finite.
* `TauCeti.MulSemiringAction.baseChangeInvariantsEquivOfProjective`: `B ⊗[A] Nᴳ ≃ₗ[B] N`.
* `TauCeti.MulSemiringAction.projective_invariants_of_span_fixedPoints_eq_top`: `Nᴳ` is projective
  over `A` if `A → B` is injective.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  Automorphic Forms, Shimura Varieties and L-functions I, 1990, III §8, for the role of the
  stabilizers in the descent of equivariant bundles.
-/

public section

open scoped TensorProduct

namespace TauCeti.MulSemiringAction

section Finite

variable (A : Type*) {B G N : Type*} [CommRing A] [Semiring B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [DistribMulAction G N] [SMulDistribClass G B N] [SMulCommClass G A N] [Algebra.IsInvariant A B G]

/-- Let a finite group `G` act on `B` with ring of invariants the image of `A`, with an element of
`B` of trace `1`, and semilinearly on a finite `B`-module `N`. If the invariants of `N` generate
`N`, then they form a finite `A`-module. The ring `B` need not be commutative. -/
theorem finite_invariants_of_span_fixedPoints_eq_top [Fintype G] [Module.Finite B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    Module.Finite A (Representation.ofDistribMulAction A G N).invariants := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (h ▸ Module.Finite.fg_top)
  rw [h, eq_comm] at hspan
  have hsinv (x : N) (hx : x ∈ s) : x ∈ (Representation.ofDistribMulAction A G N).invariants :=
    (Representation.mem_invariants _ _).2 fun g ↦ by
      simpa using MulAction.mem_fixedPoints.1 (hs (Finset.mem_coe.2 hx)) g
  refine Module.Finite.iff_fg.2 ⟨s, le_antisymm (Submodule.span_le.2 fun x hx ↦ ?_) fun n hn ↦ ?_⟩
  · exact hsinv x (Finset.mem_coe.1 hx)
  · have hn' (g : G) : g • n = n := by simpa using hn g
    have hcn : ((Representation.ofDistribMulAction A G N).normInvariants (c • n) : N) = n := by
      simp only [Representation.coe_normInvariants_apply,
        Representation.norm_ofDistribMulAction_eq, smul_distrib_smul, hn', ← Finset.sum_smul, hc,
        one_smul]
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1
      (hspan ▸ Submodule.mem_top : c • n ∈ Submodule.span B (s : Set N))
    rw [← hcn, ← hf, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine sum_mem fun x hx ↦ ?_
    obtain ⟨a, -, ha⟩ := exists_normInvariants_smul_eq_smul_of_mem_invariants A B G N (f x)
      (hsinv x hx)
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

end Finite

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass A G B]

variable (A) {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [DistribMulAction G N] [SMulDistribClass G B N] [SMulCommClass G A N] [Algebra.IsInvariant A B G]

/-- Let a finite group `G` act semilinearly on a projective `B`-module `N`, with an element of `B`
of trace `1`. If the invariants of `N` generate `N`, then the map `B ⊗[A] Nᴳ → N`,
`b ⊗ n ↦ b • n`, is bijective, where the image of `A` in `B` is the ring of invariants of `B`. The
map `A → B` need not be injective. -/
theorem bijective_liftBaseChange_subtype_invariants_of_projective [Fintype G]
    [Module.Projective B N] (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    Function.Bijective
      ((Representation.ofDistribMulAction A G N).invariants.subtype.liftBaseChange B) := by
  have hμ : Function.Surjective
      ((Representation.ofDistribMulAction A G N).invariants.subtype.liftBaseChange B) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, Submodule.range_subtype, ← h]
    exact congrArg _ (Set.ext fun n ↦ by simp)
  set μ := (Representation.ofDistribMulAction A G N).invariants.subtype.liftBaseChange B
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property μ LinearMap.id hμ
  obtain ⟨t, ht, htG⟩ := LinearMap.exists_equivariant_section_of_sum_smul_eq_one hc
    liftBaseChange_subtype_invariants_smul hσ
  have htμ : t ∘ₗ μ = LinearMap.id := by
    refine LinearMap.ext_one_tmul fun n ↦ ?_
    have hn (g : G) : g • (n : N) = n := by simpa using n.property g
    obtain ⟨m, hm⟩ := exists_one_tmul_eq_of_forall_smul_eq (A := A) hc (z := t n)
      fun g ↦ by rw [← htG, hn]
    have hmn : (m : N) = n := by simpa [μ, ← hm] using LinearMap.congr_fun ht (n : N)
    simp [μ, ← hm, Subtype.ext hmn]
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun htμ), hμ⟩

variable (B G N) in
/-- **Descent of projective modules.** Let a finite group `G` act semilinearly on a projective
`B`-module `N`, with an element of `B` of trace `1`. If the invariants of `N` generate `N`, then `N`
is the base change of its invariants: `B ⊗[A] Nᴳ ≃ₗ[B] N`, `b ⊗ n ↦ b • n`. Here the image of
`A` in `B` is the ring of invariants of `B`. The map `A → B` need not be injective. -/
noncomputable def baseChangeInvariantsEquivOfProjective [Fintype G] [Module.Projective B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    B ⊗[A] (Representation.ofDistribMulAction A G N).invariants ≃ₗ[B] N :=
  .ofBijective _ (bijective_liftBaseChange_subtype_invariants_of_projective A hc h)

/-- The descent equivalence sends `b ⊗ n` to `b • n`. -/
@[simp]
theorem baseChangeInvariantsEquivOfProjective_tmul [Fintype G] [Module.Projective B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) (b : B)
    (n : (Representation.ofDistribMulAction A G N).invariants) :
    baseChangeInvariantsEquivOfProjective A B G N hc h (b ⊗ₜ n) = b • (n : N) := by
  simp [baseChangeInvariantsEquivOfProjective]

/-- The inverse of the descent equivalence sends an invariant `n` to `1 ⊗ n`. -/
@[simp]
theorem baseChangeInvariantsEquivOfProjective_symm_coe [Fintype G] [Module.Projective B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤)
    (n : (Representation.ofDistribMulAction A G N).invariants) :
    (baseChangeInvariantsEquivOfProjective A B G N hc h).symm n = 1 ⊗ₜ n := by
  simp [LinearEquiv.symm_apply_eq]

/-- The descent equivalence is equivariant, where `G` acts on the left factor of `B ⊗[A] Nᴳ`. -/
theorem baseChangeInvariantsEquivOfProjective_apply_smul [Fintype G]
    [Module.Projective B N] (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) (g : G)
    (z : B ⊗[A] (Representation.ofDistribMulAction A G N).invariants) :
    baseChangeInvariantsEquivOfProjective A B G N hc h (g • z) =
      g • baseChangeInvariantsEquivOfProjective A B G N hc h z :=
  liftBaseChange_subtype_invariants_smul g z

variable [FaithfulSMul A B]

/-- Let a finite group `G` act on `B` with ring of invariants `A ⊆ B`, with an element of `B` of
trace `1`, and semilinearly on a projective `B`-module `N`. If the invariants of `N` generate `N`,
then they form a projective `A`-module. -/
theorem projective_invariants_of_span_fixedPoints_eq_top [Fintype G] [Module.Projective B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    Module.Projective A (Representation.ofDistribMulAction A G N).invariants := by
  have : Module.Projective B (B ⊗[A] (Representation.ofDistribMulAction A G N).invariants) :=
    .of_equiv (baseChangeInvariantsEquivOfProjective A B G N hc h).symm
  obtain ⟨c, hc⟩ := hc
  have := SMulCommClass.symm A G B
  refine .of_projective_tensorProduct_of_retraction (S := B)
    ⟨traceCoord G c, FaithfulSMul.algebraMap_injective A B ?_⟩
  simp [hc]

end TauCeti.MulSemiringAction
