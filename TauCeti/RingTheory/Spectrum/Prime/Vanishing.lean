/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Vanishing modulo a set of primes with zero intersection

Let `A` be a domain, let `B` be an `A`-algebra of finite type and let `M` be a finite `B`-module
that is torsion-free over `A`. An element of `M` that lies in `p • M` for every prime `p` in a set
with zero intersection is zero. For a projective `A`-module this is
`Module.Projective.eq_zero_of_forall_mem_smul_top`. Here `M` is usually neither projective nor
finitely generated over `A`, and generic freeness is used instead.

Katz applies this to a set of maximal ideals of a finitely generated `ℤ`-algebra `A` of
characteristic zero, to show that a section of a vector bundle on a smooth `A`-scheme vanishes if
its reductions vanish.

## Main results

* `Module.subsingleton_tensorProduct_of_le_smul_top`: if a submodule `N` of `M` is contained in
  `p • M`, `N` is free at `p`, and `M ⧸ N` is flat at `p`, then the localization of `N` at `p` is
  zero.
* `Module.eq_zero_of_forall_mem_smul_top_of_finiteType`: the vanishing criterion.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), proof of Theorem 5.1, (5.1.2.1).
-/

public section

open Topology
open scoped TensorProduct

namespace Module

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Let `N` be a submodule of `M` such that `N` is free at the prime `p` and `M ⧸ N` is flat at
`p`. If `N` is contained in `p • M`, then the localization of `N` at `p` is zero. -/
theorem subsingleton_tensorProduct_of_le_smul_top {p : PrimeSpectrum A} {N : Submodule A M}
    (hN : p ∈ freeLocus A N)
    [Module.Flat (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] (M ⧸ N))]
    (h : N ≤ p.asIdeal • (⊤ : Submodule A M)) :
    Subsingleton (Localization.AtPrime p.asIdeal ⊗[A] N) := by
  let A' := Localization.AtPrime p.asIdeal
  let m := IsLocalRing.maximalIdeal A'
  have hN' : Module.Free A' (A' ⊗[A] N) := (mem_freeLocus_iff_tensor p A').mp hN
  let f : A' ⊗[A] N →ₗ[A'] A' ⊗[A] M := N.subtype.baseChange A'
  let g : A' ⊗[A] M →ₗ[A'] A' ⊗[A] (M ⧸ N) := N.mkQ.baseChange A'
  have hf : Function.Injective f := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := A') N.subtype
      N.subtype_injective
    simpa only [f, ← LinearMap.baseChange_eq_lTensor] using this
  have hg : Function.Surjective g := LinearMap.baseChange_surjective A' N.mkQ_surjective
  have hfg : LinearMap.ker g = LinearMap.range f := by
    have hex := lTensor_exact A' (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective
    rw [LinearMap.exact_iff] at hex
    ext x
    simpa only [f, g, LinearMap.mem_ker, LinearMap.mem_range, ← LinearMap.baseChange_eq_lTensor]
      using SetLike.ext_iff.mp hex x
  have hle : LinearMap.range f ≤ m • ⊤ := by
    have hbc : N.baseChange A' ≤ m • ⊤ := by
      simpa only [A', m, Submodule.baseChange_smul, Submodule.baseChange_top,
        Localization.AtPrime.map_eq_maximalIdeal] using Submodule.baseChange_mono A' h
    simpa only [f, Submodule.baseChange] using hbc
  have hmul : LinearMap.range f = m • LinearMap.range f := by
    rw [← hfg, ← LinearMap.ker_inf_smul_top_eq_smul_of_flat m g hg, hfg]
    exact (inf_eq_left.mpr hle).symm
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  refine Module.FaithfullyFlat.submodule_ne_top (M := A' ⊗[A] N)
    (IsLocalRing.maximalIdeal.isMaximal A') (Submodule.map_injective_of_injective hf ?_)
  rw [Submodule.map_smul'', Submodule.map_top]
  exact hmul.symm

/-- **Vanishing modulo primes with zero intersection.** Let `A` be a domain, let `B` be an
`A`-algebra of finite type and let `M` be a finite `B`-module that is torsion-free over `A`. If `S`
is a set of prime ideals of `A` with zero intersection and `x ∈ p • M` for all `p ∈ S`, then
`x = 0`. -/
theorem eq_zero_of_forall_mem_smul_top_of_finiteType [IsDomain A] [Module.IsTorsionFree A M]
    (B : Type*) [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [Module B M]
    [IsScalarTower A B M] [Module.Finite B M] {S : Set (Ideal A)}
    (hprime : ∀ p ∈ S, p.IsPrime) (hS : sInf S = ⊥) {x : M}
    (hx : ∀ p ∈ S, x ∈ p • (⊤ : Submodule A M)) : x = 0 := by
  let N : Submodule B M := Submodule.span B {x}
  have : Module.Finite B N := Module.Finite.span_singleton B x
  obtain ⟨_, ⟨a, rfl⟩, ha, hfree⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).mem_nhds_iff.mp
      (Filter.inter_mem (freeLocus_mem_nhds_bot (A := A) (B := B) N)
        (freeLocus_mem_nhds_bot (A := A) (B := B) (M ⧸ N)))
  obtain ⟨p, hpS, hap⟩ : ∃ p ∈ S, a ∉ p := by
    by_contra! h
    have : a ∈ sInf S := Submodule.mem_sInf.mpr h
    rw [hS] at this
    exact ha this
  have hp_prime := hprime p hpS
  have hp := hfree (a := ⟨p, hp_prime⟩) hap
  have hle : N.restrictScalars A ≤ p • (⊤ : Submodule A M) := by
    intro y hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.smul_top_le_comap_smul_top p (Algebra.lsmul A A M b) (hx p hpS)
  have : Module.Free (Localization.AtPrime p)
      (Localization.AtPrime p ⊗[A] (M ⧸ N.restrictScalars A)) :=
    (mem_freeLocus_iff_tensor ⟨p, hp_prime⟩ _).mp hp.2
  have := subsingleton_tensorProduct_of_le_smul_top (p := ⟨p, hp_prime⟩) (N := N.restrictScalars A)
    hp.1 hle
  have := (Module.IsTorsionFree.mk_one_injective_of_isLocalization (N := N.restrictScalars A)
    (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors).subsingleton
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨x, Submodule.mem_span_singleton_self x⟩ : N.restrictScalars A) 0)

end Module
