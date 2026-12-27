/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Smooth.Quotient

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
  `p • M`, and `N` and `M ⧸ N` are free at `p`, then the localization of `N` at `p` is zero.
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

/-- Let `N` be a submodule of `M` such that `N` and `M ⧸ N` are free at the prime `p`. If `N` is
contained in `p • M`, then the localization of `N` at `p` is zero. -/
theorem subsingleton_tensorProduct_of_le_smul_top {p : PrimeSpectrum A} {N : Submodule A M}
    (hN : p ∈ freeLocus A N) (hQ : p ∈ freeLocus A (M ⧸ N))
    (h : N ≤ p.asIdeal • (⊤ : Submodule A M)) :
    Subsingleton (Localization.AtPrime p.asIdeal ⊗[A] N) := by
  let A' := Localization.AtPrime p.asIdeal
  let m := IsLocalRing.maximalIdeal A'
  have hN' : Module.Free A' (A' ⊗[A] N) := (mem_freeLocus_iff_tensor p A').mp hN
  have hQ' : Module.Free A' (A' ⊗[A] (M ⧸ N)) := (mem_freeLocus_iff_tensor p A').mp hQ
  let f : A' ⊗[A] N →ₗ[A'] A' ⊗[A] M := N.subtype.baseChange A'
  let g : A' ⊗[A] M →ₗ[A'] A' ⊗[A] (M ⧸ N) := N.mkQ.baseChange A'
  have hf : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap (M := A')
    N.subtype N.subtype_injective
  have hg : Function.Surjective g := LinearMap.lTensor_surjective A' N.mkQ_surjective
  have hfg : LinearMap.ker g = LinearMap.range f :=
    LinearMap.exact_iff.mp (lTensor_exact A' (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective)
  have hle : LinearMap.range f ≤ m • ⊤ := by
    rintro _ ⟨t, rfl⟩
    induction t with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul a y =>
      have hy : (1 : A') ⊗ₜ[A] (y : M) ∈ m • (⊤ : Submodule A' (A' ⊗[A] M)) := by
        refine Submodule.smul_induction_on (h y.property) (fun r hr x _ ↦ ?_) fun x x' hx hx' ↦ ?_
        · rw [TensorProduct.tmul_smul, ← algebraMap_smul A' r]
          exact Submodule.smul_mem_smul
            ((IsLocalization.AtPrime.to_map_mem_maximal_iff A' p.asIdeal r).mpr hr) trivial
        · rw [TensorProduct.tmul_add]; exact add_mem hx hx'
      simpa [f, TensorProduct.smul_tmul'] using Submodule.smul_mem _ a hy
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
  have := hprime p hpS
  have hp := hfree (a := ⟨p, this⟩) hap
  have hle : N.restrictScalars A ≤ p • (⊤ : Submodule A M) := by
    intro y hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.smul_top_le_comap_smul_top p (Algebra.lsmul A A M b) (hx p hpS)
  have := subsingleton_tensorProduct_of_le_smul_top (p := ⟨p, this⟩) (N := N.restrictScalars A)
    hp.1 hp.2 hle
  have hx0 : (1 : Localization.AtPrime p) ⊗ₜ[A]
      (⟨x, Submodule.mem_span_singleton_self x⟩ : N.restrictScalars A) = 0 := Subsingleton.elim _ _
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
    (TensorProduct.mk A (Localization.AtPrime p) (N.restrictScalars A) 1)).mp hx0
  have hs' : (s : A) • x = 0 := by simpa [Submonoid.smul_def] using congrArg Subtype.val hs
  exact (smul_eq_zero_iff_right fun h0 : (s : A) = 0 ↦ s.property (by simp [h0])).mp hs'

end Module
