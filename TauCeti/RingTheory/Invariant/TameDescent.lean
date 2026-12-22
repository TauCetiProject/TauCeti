/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.Invariant.Basic

/-!
# Invariants of a semilinear action generate a module if the inertia groups act trivially

Let a finite group `G` act on a commutative ring `B`, and semilinearly on a `B`-module `N`. So `N`
is a `G`-equivariant quasi-coherent module on `Spec B`. If the invariants of `N` generate `N`, then
each inertia group acts trivially on the fibre of `N` at its point. This file proves that the
converse holds for a finite `B`-module `N` when the action is *tame*: the order of the inertia group
of each closed point is not zero in the residue field. The action need not be free.

The result is about generation only. It says that `B ⊗ Nᴳ → N` is surjective, where `Nᴳ` is the
module of invariants over `Bᴳ`. It does not say that this map is injective, so it does not say that
`N` descends to `Spec Bᴳ`.

The statement for one point is about a field `K` over `B`. Its inertia group is the inertia group
of the kernel of `B → K`. The maps `a ↦ algebraMap B K (g • a)` are characters `B → K`. By
Dedekind's theorem, different characters are linearly independent. If a linear form `f` on
`K ⊗[B] N` vanishes on the invariants, then it vanishes on `∑ g, g • (a • n)` for all `a`. The
coefficient of the character `algebraMap B K` in this relation is the sum of `f (1 ⊗ₜ (g • n))` over
the inertia group. If the inertia group acts trivially on the fibre, then this sum is `f (1 ⊗ₜ n)`
times the order of the inertia group. If this order is also not zero in `K`, then `f = 0`.

This adapts the proof of `TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex`, which is about
semilinear representations over a field. There the sum runs over cosets, and different cosets give
different characters. Here the sum runs over `G`, and the elements of the inertia group all give
the character of `1`. So the group sum is grouped by characters, and this introduces the order of
the inertia group.

## Main results

* `TauCeti.MulSemiringAction.span_tmul_fixedPoints_eq_top_iff`: the invariants of `N` generate the
  fibre `K ⊗[B] N` at a tame point if and only if the inertia group acts trivially on the fibre.
* `TauCeti.MulSemiringAction.span_fixedPoints_eq_top_iff`: for a tame action on a finite module `N`,
  the invariants generate `N` if and only if the inertia group of each maximal ideal `m` acts
  trivially on the fibre of `N` at `m`.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  Automorphic Forms, Shimura Varieties and L-functions I, 1990, III §8, for the role of the
  stabilizers in the descent of equivariant bundles.
-/

public section

open scoped TensorProduct

namespace TauCeti.MulSemiringAction

variable {G B N : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
  [AddCommGroup N] [Module B N] [DistribMulAction G N] [SMulDistribClass G B N]

section Ring

variable (K : Type*) [CommRing K] [Algebra B K]

/-- Let `K` be a commutative ring over `B`. If the invariants of a semilinear action generate
`K ⊗[B] N`, then the inertia group of the kernel of `B → K` acts trivially on `K ⊗[B] N`. For a
field `K`, this is a statement on the fibre at a point. -/
theorem one_tmul_smul_eq_of_span_tmul_fixedPoints_eq_top
    (h : Submodule.span K (TensorProduct.mk B K N 1 '' MulAction.fixedPoints G N) = ⊤)
    {g : G} (hg : g ∈ (RingHom.ker (algebraMap B K)).inertia G) (n : N) :
    (1 : K) ⊗ₜ[B] (g • n) = 1 ⊗ₜ n := by
  have ha (a : B) : algebraMap B K (g • a) = algebraMap B K a := by
    simpa [RingHom.mem_ker, sub_eq_zero] using Ideal.mem_inertia.1 hg a
  let L : K ⊗[B] N →ₗ[K] K ⊗[B] N :=
    (TauCeti.DistribMulAction.toSemilinearMap B N g).baseChangeₛₗ (τ := RingHom.id K)
      fun a ↦ by simp [ha]
  have hL : L = LinearMap.id := by
    refine LinearMap.ext_on h ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [L, hx g]
  simpa [L] using LinearMap.congr_fun hL (1 ⊗ₜ n)

end Ring

section Point

variable (K : Type*) [Field K] [Algebra B K]

/-- **Invariants generate the fibre at a tame point.** Let a finite group `G` act semilinearly
on `N`, and let `K` be a field over `B`. If the inertia group of the point `B → K` acts trivially on
the fibre `K ⊗[B] N` and its order is not zero in `K`, then the invariants of `N` generate the
fibre. -/
theorem span_tmul_fixedPoints_eq_top [Finite G]
    (hK : (Nat.card ((RingHom.ker (algebraMap B K)).inertia G) : K) ≠ 0)
    (h : ∀ g ∈ (RingHom.ker (algebraMap B K)).inertia G, ∀ n : N,
      (1 : K) ⊗ₜ[B] (g • n) = 1 ⊗ₜ n) :
    Submodule.span K (TensorProduct.mk B K N 1 '' MulAction.fixedPoints G N) = ⊤ := by
  classical
  have := Fintype.ofFinite G
  by_contra hne
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  refine hf (LinearMap.ext_one_tmul fun n ↦ ?_)
  let χ (g : G) : B →* K := (algebraMap B K).toMonoidHom.comp (MulDistribMulAction.toMonoidHom B g)
  have hχ (g : G) : χ g = χ 1 ↔ g ∈ (RingHom.ker (algebraMap B K)).inertia G := by
    simp [χ, MonoidHom.ext_iff, RingHom.mem_ker, sub_eq_zero]
  -- The coefficients `f (1 ⊗ₜ (g • n))`, pushed forward along `χ`, are a relation of characters.
  let c : G →₀ K := (Finsupp.linearEquivFunOnFinite K K G).symm fun g ↦ f (1 ⊗ₜ (g • n))
  have hrel : Finsupp.linearCombination K (fun ψ : B →* K ↦ (ψ : B → K)) (c.mapDomain χ) = 0 := by
    ext a
    have hinv : ∑ g : G, g • (a • n) ∈ MulAction.fixedPoints G N :=
      fun h ↦ smul_sum_smul h (a • n)
    have h0 := hker (Submodule.subset_span ⟨_, hinv, rfl⟩)
    rw [LinearMap.mem_ker, TensorProduct.mk_apply, TensorProduct.tmul_sum, map_sum] at h0
    simp only [c, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_eq_fintype_linearCombination_apply, Fintype.linearCombination_apply,
      Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h0]
    exact Finset.sum_congr rfl fun g _ ↦ by
      simp [χ, smul_distrib_smul, TensorProduct.tmul_smul, Algebra.smul_def, mul_comm]
  have h1 := DFunLike.congr_fun
    ((linearIndependent_monoidHom B K).eq_zero_of_finsuppLinearCombination hrel) (χ 1)
  rw [Finsupp.mapDomain_apply_eq_sum, Finsupp.zero_apply,
    Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun g hg hg' ↦ by
      simp_all,
    Finset.sum_eq_card_nsmul (b := f (1 ⊗ₜ n)) fun g hg ↦ by
      simp [c, h g ((hχ g).1 (Finset.mem_filter.1 hg).2) n],
    nsmul_eq_mul, mul_eq_zero] at h1
  refine h1.resolve_left ?_
  rwa [← Nat.subtype_card (p := (· ∈ (RingHom.ker (algebraMap B K)).inertia G)) _ fun g ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hχ]]

/-- **The generation criterion at a tame point.** The invariants of `N` generate the fibre
`K ⊗[B] N` if and only if the inertia group of the point acts trivially on the fibre. -/
theorem span_tmul_fixedPoints_eq_top_iff [Finite G]
    (hK : (Nat.card ((RingHom.ker (algebraMap B K)).inertia G) : K) ≠ 0) :
    Submodule.span K (TensorProduct.mk B K N 1 '' MulAction.fixedPoints G N) = ⊤ ↔
      ∀ g ∈ (RingHom.ker (algebraMap B K)).inertia G, ∀ n : N,
        (1 : K) ⊗ₜ[B] (g • n) = 1 ⊗ₜ n :=
  ⟨fun h _ hg n ↦ one_tmul_smul_eq_of_span_tmul_fixedPoints_eq_top K h hg n,
    span_tmul_fixedPoints_eq_top K hK⟩

end Point

/-- **The generation criterion for a tame action.** Let a finite group `G` act semilinearly on a
`B`-module `N`. Suppose that the quotient of `N` by the span of its invariants is finite, for
example because `N` is finite, and that the order of the inertia group of each maximal ideal `m` is
not in `m`. Then the invariants of `N` generate `N` if and only if the inertia group of each maximal
ideal `m` acts trivially on the fibre of `N` at `m`. -/
theorem span_fixedPoints_eq_top_iff [Finite G]
    [Module.Finite B (N ⧸ Submodule.span B (MulAction.fixedPoints G N : Set N))]
    (hG : ∀ m : Ideal B, m.IsMaximal → (Nat.card (m.inertia G) : B) ∉ m) :
    Submodule.span B (MulAction.fixedPoints G N : Set N) = ⊤ ↔
      ∀ m : Ideal B, m.IsMaximal → ∀ g ∈ m.inertia G, ∀ n : N,
        (1 : B ⧸ m) ⊗ₜ[B] (g • n) = 1 ⊗ₜ n := by
  constructor
  · intro h m _ g hg n
    refine one_tmul_smul_eq_of_span_tmul_fixedPoints_eq_top (B ⧸ m) ?_
      (by rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]) n
    rw [← Submodule.baseChange_span, h, Submodule.baseChange_top]
  · refine fun h ↦ Submodule.eq_top_of_forall_isMaximal_baseChange_eq_top fun m hm ↦ ?_
    let := Ideal.Quotient.field m
    rw [Submodule.baseChange_span]
    refine span_tmul_fixedPoints_eq_top (B ⧸ m) ?_
      (by simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using h m hm)
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, ← map_natCast (Ideal.Quotient.mk m), Ne,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hG m hm

end TauCeti.MulSemiringAction
