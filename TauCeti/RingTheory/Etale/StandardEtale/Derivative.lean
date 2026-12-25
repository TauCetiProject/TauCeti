/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Invariant.Defs
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Lifts
import TauCeti.LinearAlgebra.Lagrange

/-!
# Étale localizations at a root of a polynomial

Let `S` be an `R`-algebra, let `P = (f, g)` be a standard étale pair over `R`, and let `a : S` be a
root of `f`. The standard étale algebra `(R[X] ⧸ (f))[1/g]` maps to `S[1/g(a)]` by `X ↦ a`. This map
is an isomorphism, so that `S[1/g(a)]` is étale over `R`, as soon as every element of `S`
multiplied by a power of `g(a)` is a polynomial in `a`, and every polynomial vanishing at `a`
becomes a multiple of `f` after multiplication by a power of `g`
(`StandardEtalePair.etale_away_aeval_g`). Neither finiteness of `S` over `R` nor any normality
hypothesis is needed.

These two conditions hold for `g = f'` when `f` is the product of the `X - vᵢ(a)` over a finite
family of `R`-algebra maps `vᵢ : S → B` permuted by a group `G` acting on `B` with invariants `R`,
one of which is injective. By Lagrange interpolation, for `s : S` the polynomial
`∑ᵢ vᵢ(s) ∏_{j ≠ i} (X - vⱼ(a))` takes the value `vᵢ(s f'(a))` at `vᵢ(a)`, and being invariant it
has coefficients in `R`. So `S` is étale over `R` where the conjugate `vᵢ₀(a)` differs from all
others (`Algebra.IsInvariant.exists_etale_away`).

## Main results

* `StandardEtalePair.etale_away_aeval_g`: a criterion for `S[1/g(a)]` to be étale over `R`.
* `Algebra.IsInvariant.mem_lifts`: polynomials with invariant coefficients come from the base.
* `Algebra.IsInvariant.exists_etale_away`: the locus where an element is distinct from its
  other conjugates is étale over the ring of invariants.

## References

* [Stacks Project, Tag 00UE](https://stacks.math.columbia.edu/tag/00UE) (standard étale algebras).
* J.-P. Serre, *Local Fields*, Chapter III, §6, Lemma 2 (Euler), for the interpolation formula.
-/

public section

open Polynomial Lagrange

/-- **A criterion for `S[1/g(a)]` to be standard étale.** Let `P = (f, g)` be a standard étale pair
over `R`, and let `a` be a root of `f` in an `R`-algebra `S`. If every element of `S` multiplied by
some power of `g(a)` is a polynomial in `a`, and every polynomial vanishing at `a` becomes a
multiple of `f` after multiplication by some power of `g`, then `S[1/g(a)]` is étale over `R`. -/
theorem StandardEtalePair.etale_away_aeval_g {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : StandardEtalePair R) {a : S} (ha : aeval a P.f = 0)
    (hsurj : ∀ s : S, ∃ (p : R[X]) (n : ℕ), aeval a p = aeval a P.g ^ n * s)
    (hinj : ∀ p : R[X], aeval a p = 0 → ∃ n : ℕ, P.f ∣ P.g ^ n * p) :
    Algebra.Etale R (Localization.Away (aeval a P.g)) := by
  let π : AdjoinRoot P.f →ₐ[R] S := AdjoinRoot.liftAlgHom P.f (Algebra.ofId R S) a ha
  have hπ (p : R[X]) : π (AdjoinRoot.mk P.f p) = aeval a p := by
    simp [π, aeval_def, Algebra.ofId]
  have hbij : Function.Bijective (Localization.awayMapₐ π (AdjoinRoot.mk P.f P.g)) := by
    refine ⟨Localization.awayMap_injective_iff.mpr fun c hc ↦ ?_,
      Localization.awayMap_surjective_iff.mpr fun s ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
      obtain ⟨n, hn⟩ := hinj p ((hπ p).symm.trans hc)
      exact ⟨n, by simpa using AdjoinRoot.mk_eq_zero.mpr hn⟩
    · obtain ⟨p, n, hp⟩ := hsurj s
      exact ⟨AdjoinRoot.mk P.f p, n, by simp [hπ, hp]⟩
  rw [← hπ]
  exact .of_equiv (P.equivAwayAdjoinRoot.trans (.ofBijective _ hbij))

namespace Algebra

namespace IsInvariant

/-- A polynomial over `B` whose coefficients are invariant under `G` comes from the ring `R` of
invariants. -/
theorem mem_lifts {R B G : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Group G]
    [MulSemiringAction G B] [Algebra.IsInvariant R B G] {p : B[X]} (hp : ∀ g : G, g • p = p) :
    p ∈ lifts (algebraMap R B) :=
  (lifts_iff_coeff_lifts p).mpr fun n ↦ isInvariant (G := G) _ fun g ↦ by
    conv_rhs => rw [← hp g]
    simp

variable {R S B G : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]
  [Group G] [MulSemiringAction G B] [Algebra.IsInvariant R B G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MulAction G ι] (v : ι → S →ₐ[R] B)

omit [Fintype ι] [DecidableEq ι] [Algebra.IsInvariant R B G] in
variable {v} in
/-- For a family `v` of maps permuted by `G`, translation by `g` permutes the polynomials
`∏ᵢ (X - vᵢ(a))`. -/
private theorem smul_nodal (hv : ∀ (g : G) i s, g • v i s = v (g • i) s) (a : S) {g : G}
    {s t : Finset ι} (h : ∀ i, i ∈ s ↔ g • i ∈ t) :
    g • nodal s (v · a) = nodal t (v · a) := by
  simp only [nodal_eq, Finset.smul_prod', smul_sub, smul_X, smul_C, hv]
  exact Finset.prod_equiv (MulAction.toPerm g) h fun _ _ ↦ rfl

include G in
/-- For a family `v` of maps permuted by `G`, the interpolation polynomial
`∑ᵢ vᵢ(s) ∏_{j ≠ i} (X - vⱼ(a))` has coefficients in the ring of invariants. -/
private theorem exists_map_eq_sum_nodal (hv : ∀ (g : G) i s, g • v i s = v (g • i) s) (a s : S) :
    ∃ p : R[X], p.map (algebraMap R B) =
      ∑ i, C (v i s) * nodal (Finset.univ.erase i) (v · a) := by
  refine (Polynomial.mem_lifts _).mp (mem_lifts (G := G) fun g ↦ ?_)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun i ↦ ?_
  rw [smul_mul', smul_C, hv, smul_nodal hv a (t := Finset.univ.erase (g • i)) (by simp),
    MulAction.toPerm_apply]

include G in
/-- **The étale locus of an element with distinct conjugates.** Let a group `G` act on `B` with
ring of invariants `R ⊆ B`, and let `v i : S → B` be a finite family of `R`-algebra maps permuted
by `G`, with `v i₀` injective. For every `a : S`, the product `∏_{i ≠ i₀} (v i₀ a - v i a)` is the
image under `v i₀` of some `d : S` such that `S[1/d]` is étale over `R`. -/
theorem exists_etale_away [FaithfulSMul R B] (hv : ∀ (g : G) i s, g • v i s = v (g • i) s)
    {i₀ : ι} (hi₀ : Function.Injective (v i₀)) (a : S) :
    ∃ d : S, v i₀ d = ∏ i ∈ Finset.univ.erase i₀, (v i₀ a - v i a) ∧
      Algebra.Etale R (Localization.Away d) := by
  have hR := FaithfulSMul.algebraMap_injective R B
  -- The polynomial `∏ᵢ (X - vᵢ(a))` is invariant, so it comes from a monic `f` over `R`.
  have hnod : nodal Finset.univ (v · a) ∈ lifts (algebraMap R B) :=
    mem_lifts (G := G) fun g ↦ smul_nodal hv a (by simp)
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic hnod nodal_monic
  have heval (p : R[X]) (i : ι) : v i (aeval a p) = (p.map (algebraMap R B)).eval (v i a) := by
    rw [← aeval_algHom_apply, aeval_def, eval₂_eq_eval_map]
  have hdf : v i₀ (aeval a (derivative f)) =
      eval (v i₀ a) (nodal (Finset.univ.erase i₀) (v · a)) := by
    rw [heval, ← derivative_map, hf]
    exact eval_nodal_derivative_eval_node_eq (v := (v · a)) (Finset.mem_univ i₀)
  let P : StandardEtalePair R := ⟨f, hfm, derivative f, 1, 0, 1, by simp⟩
  refine ⟨aeval a (derivative f), by rw [hdf, eval_nodal],
    P.etale_away_aeval_g (hi₀ ?_) (fun s ↦ ?_) fun p hp ↦ ⟨1, ?_⟩⟩
  · rw [heval, hf, map_zero]
    exact eval_nodal_at_node (v := (v · a)) (Finset.mem_univ i₀)
  · -- `s * f'(a)` is the value at `a` of the interpolation polynomial.
    obtain ⟨p, hp⟩ := exists_map_eq_sum_nodal v hv a s
    refine ⟨p, 1, hi₀ ?_⟩
    rw [pow_one, mul_comm, map_mul, hdf, heval, hp, eval_finsetSum, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      rw [eval_mul, eval_nodal_at_node (v := (v · a)) (by simp [hi.symm]), mul_zero]
    · simp
  · -- `p` vanishes at every `vᵢ(a)`, so each summand `p * ∏_{j ≠ i} (X - vⱼ(a))` of `p * f'` is
    -- divisible by `∏ⱼ (X - vⱼ(a))`.
    rw [pow_one, mul_comm, ← map_dvd_map _ hR hfm, Polynomial.map_mul, ← derivative_map, hf,
      derivative_nodal, Finset.mul_sum]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [nodal_eq_mul_nodal_erase (Finset.mem_univ i)]
    exact mul_dvd_mul_right (dvd_iff_isRoot.mpr (by rw [IsRoot, ← heval, hp, map_zero])) _

end IsInvariant

end Algebra
