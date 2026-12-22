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
import TauCeti.RingTheory.Invariant.Basic

/-!
# Descent of projective modules along a finite group with an element of trace `1`

Let a finite group `G` act on a commutative ring `B` with ring of invariants `A`, and semilinearly
on a `B`-module `N`. Suppose that some `c : B` has trace `∑ g, g • c = 1`, for example because the
order of `G` is invertible in `A`, and that the invariants `Nᴳ` generate `N`. The action need not be
free, and `B` need not be flat over `A`. This file shows that `N` descends: `Nᴳ` is finite or
projective over `A` if `N` is so over `B`. In the projective case `N` is the base change of `Nᴳ`.

For the base change, the map `B ⊗[A] Nᴳ → N` is surjective and equivariant. Since `N` is projective,
it has a linear section, and the average of the section against `c` is an equivariant section `t`.
Every invariant of `B ⊗[A] Nᴳ` has the form `1 ⊗ m`, so `t n = 1 ⊗ n` for each invariant `n`.
Hence `t` is also a left inverse.

## Main results

* `TauCeti.MulSemiringAction.finite_invariants_of_span_fixedPoints_eq_top`: `Nᴳ` is finite.
* `TauCeti.MulSemiringAction.baseChangeInvariantsEquivOfProjective`: `B ⊗[A] Nᴳ ≃ₗ[B] N`.
* `TauCeti.MulSemiringAction.projective_invariants_of_span_fixedPoints_eq_top`: `Nᴳ` is projective.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  Automorphic Forms, Shimura Varieties and L-functions I, 1990, III §8, for the role of the
  stabilizers in the descent of equivariant bundles.
-/

public section

open scoped TensorProduct

namespace TauCeti.MulSemiringAction

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

variable (A) {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [DistribMulAction G N] [SMulDistribClass G B N] [SMulCommClass G A N] [Algebra.IsInvariant A B G]

omit [SMulCommClass G A B] in
/-- Let a finite group `G` act semilinearly on a finite `B`-module `N`, with an element of `B` of
trace `1`. If the invariants of `N` generate `N`, then they form a finite module over the ring of
invariants `A`. -/
theorem finite_invariants_of_span_fixedPoints_eq_top [Fintype G] [Module.Finite B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    Module.Finite A (Representation.ofDistribMulAction A G N).invariants := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (h ▸ Module.Finite.fg_top)
  rw [h, eq_comm] at hspan
  have htr (n : N) (hn : n ∈ Submodule.span B (s : Set N)) :
      ∀ b : B, ∑ g : G, g • (b • n) ∈ Submodule.span A (s : Set N) := by
    induction hn using Submodule.span_induction with
    | mem x hx =>
      intro b
      obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) _ (smul_sum_smul (G := G) · b)
      have hx' (g : G) : g • x = x := hs hx g
      simp only [smul_distrib_smul, hx', ← Finset.sum_smul, ← ha, algebraMap_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    | zero => simp
    | add x y _ _ hx hy =>
      intro b
      simpa only [smul_add, Finset.sum_add_distrib] using add_mem (hx b) (hy b)
    | smul b' x _ hx =>
      intro b
      simpa only [mul_smul] using hx (b * b')
  refine Module.Finite.iff_fg.2 ⟨s, le_antisymm (Submodule.span_le.2 fun x hx ↦ ?_) fun n hn ↦ ?_⟩
  · exact (Representation.mem_invariants _ _).2 fun g ↦ hs hx g
  · have hn' (g : G) : g • n = n := by simpa using hn g
    simpa only [smul_distrib_smul, hn', ← Finset.sum_smul, hc, one_smul] using
      htr n (hspan ▸ Submodule.mem_top) c

/-- Let a finite group `G` act semilinearly on a projective `B`-module `N`, with an element of `B`
of trace `1`. If the invariants of `N` generate `N`, then the map `B ⊗[A] Nᴳ → N`,
`b ⊗ n ↦ b • n`, is bijective, where `A` is the ring of invariants. -/
theorem bijective_liftBaseChange_subtype_invariants_of_projective [Fintype G]
    [Module.Projective B N] (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    Function.Bijective
      ((Representation.ofDistribMulAction A G N).invariants.subtype.liftBaseChange B) := by
  have := SMulCommClass.symm G A B
  have hμ : Function.Surjective
      ((Representation.ofDistribMulAction A G N).invariants.subtype.liftBaseChange B) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, Submodule.range_subtype, ← h]
    exact congrArg _ (Set.ext fun n ↦ by simp)
  set μ := (Representation.ofDistribMulAction A G N).invariants.subtype.liftBaseChange B
  have hμG (g : G) (z) : μ (g • z) = g • μ z := by
    induction z using TensorProduct.inductionOn with
    | tmul b n =>
      have hn : g • (n : N) = n := by simpa using n.property g
      simp [μ, TensorProduct.smul_tmul', smul_distrib_smul, hn]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property μ LinearMap.id hμ
  obtain ⟨t, ht, htG⟩ := LinearMap.exists_equivariant_section_of_sum_smul_eq_one hc hμG hσ
  have htμ : t ∘ₗ μ = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.curry_injective
      (LinearMap.ext_ring (LinearMap.ext fun n ↦ ?_))
    have hn (g : G) : g • (n : N) = n := by simpa using n.property g
    obtain ⟨m, hm⟩ := exists_one_tmul_eq_of_forall_smul_eq (A := A) hc (z := t n)
      fun g ↦ by rw [← htG, hn]
    have hmn : (m : N) = n := by simpa [μ, ← hm] using LinearMap.congr_fun ht (n : N)
    simp [μ, ← hm, Subtype.ext hmn]
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun htμ), hμ⟩

/-- The case of `bijective_liftBaseChange_subtype_invariants_of_projective` where the order of `G`
is invertible in the ring of invariants `A`. -/
theorem bijective_liftBaseChange_subtype_invariants_of_isUnit_card [Finite G]
    [Module.Projective B N] (hG : IsUnit (Nat.card G : A))
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    Function.Bijective
      ((Representation.ofDistribMulAction A G N).invariants.subtype.liftBaseChange B) :=
  have := Fintype.ofFinite G
  bijective_liftBaseChange_subtype_invariants_of_projective A
    (exists_sum_smul_eq_one_of_isUnit_card hG) h

variable (B G N) in
/-- **Descent of projective modules.** Let a finite group `G` act semilinearly on a projective
`B`-module `N`, with an element of `B` of trace `1`. If the invariants of `N` generate `N`, then `N`
is the base change of its invariants: `B ⊗[A] Nᴳ ≃ₗ[B] N`, `b ⊗ n ↦ b • n`. -/
noncomputable def baseChangeInvariantsEquivOfProjective [Fintype G] [Module.Projective B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) :
    B ⊗[A] (Representation.ofDistribMulAction A G N).invariants ≃ₗ[B] N :=
  .ofBijective _ (bijective_liftBaseChange_subtype_invariants_of_projective A hc h)

@[simp]
theorem baseChangeInvariantsEquivOfProjective_tmul [Fintype G] [Module.Projective B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤) (b : B)
    (n : (Representation.ofDistribMulAction A G N).invariants) :
    baseChangeInvariantsEquivOfProjective A B G N hc h (b ⊗ₜ n) = b • (n : N) := by
  simp [baseChangeInvariantsEquivOfProjective]

@[simp]
theorem baseChangeInvariantsEquivOfProjective_symm_coe [Fintype G] [Module.Projective B N]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (h : Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤)
    (n : (Representation.ofDistribMulAction A G N).invariants) :
    (baseChangeInvariantsEquivOfProjective A B G N hc h).symm n = 1 ⊗ₜ n := by
  simp [LinearEquiv.symm_apply_eq]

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
  refine .of_projective_tensorProduct_of_linearMap (S := B) (traceCoord G c)
    (FaithfulSMul.algebraMap_injective A B ?_)
  simp [hc]

end TauCeti.MulSemiringAction
