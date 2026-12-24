/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.WeightedSampleTotal
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.HeckeOperator.WeightedTrace

/-!
# Twisted traces of Hecke operators as sample totals

Let `e : Γ →* G` be an injective homomorphism of groups, `ρ` a representation of `Γ` on a
finite-dimensional vector space `W` over a field `A` of characteristic zero, and `L ≤ K` subgroups
of `G`. Suppose that `e(Γ) \ G / L` is finite and that the stabilizers `e(Γ) ∩ g K g⁻¹` are finite.
Let `M` be the space of the functions `F : G → W` with `F (e γ * g) = ρ γ (F g)` which are right
invariant under `L`.

Let `σ` be an automorphism of `G` which preserves `L` and restricts to an automorphism `τ` of `Γ`,
and let `s` be an endomorphism of `W` with `s ∘ ρ γ = ρ (τ γ) ∘ s`. The weighted trace formula
`Representation.trace_eq_sum_mul_finsum_mul_trace` computes the trace on `M` of a Hecke operator
composed with `ψ ↦ s ∘ ψ ∘ σ⁻¹`. This file writes the result as a weighted sample total in the
sense of `TauCeti.IsWeightedSampleTotal`: the points are the pairs `(x, γ)` in `G × Γ`, a move from
`(x, γ)` to `(y, δ)` is a `g : Γ` with `y⁻¹ * e g * x ∈ K` and `g⁻¹ * δ * τ g = γ`, the kernel is
the number of moves, the function is `(x, γ) ↦ f (x⁻¹ * e γ * σ x) * tr (ρ γ ∘ s)`, and the
marginal constant is the index `[K : L]`.

In this form twisted traces on two different groups can be compared by
`TauCeti.IsWeightedSampleTotal.mul_eq_mul_of_bijOn`.

## Main results

* `Representation.isWeightedSampleTotal_trace`: the twisted trace is a weighted sample total with
  marginal constant `[K : L]`.

## References

* J. Arthur, L. Clozel, *Simple algebras, base change and the advanced theory of the trace
  formula*, Annals of Math. Studies 120 (1989), ch. 1 §2.

## Provenance

Adapted from `New.Space.isSampleTotal_twisted_trace` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), generalized from
the finite adelic points of definite unitary groups to an arbitrary group.
-/

public section

open Function LinearMap

namespace Representation

open TauCeti

variable {A G Γ W M : Type*} [Field A] [Group G] [Group Γ] {e : Γ →* G}
  [AddCommGroup W] [Module A W] [Module.Finite A W] {ρ : Representation A Γ W}
  [AddCommGroup M] [Module A M] {K L : Subgroup G}

/-- The summand `γ ↦ f (x⁻¹ * e γ * z) * t γ` of the trace formula has finite support, if `f` is
right `L`-invariant and supported on finitely many cosets. -/
private theorem finite_support_apply_inv_mul_mul (he : Injective e)
    (hfin : ∀ g, Finite (mackeySubgroup g L e.range)) {f : G → A}
    (hf : ∀ g, ∀ k ∈ L, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ L ↦ f q.out).Finite) (x z : G) (t : Γ → A) :
    (support fun γ ↦ f (x⁻¹ * e γ * z) * t γ).Finite := by
  -- `f` lives on finitely many cosets `q`, and finitely many `γ` reach each of them.
  refine (hf_fin.biUnion fun q _ ↦
    have := hfin (x * q.out)
    finite_setOf_inv_mul_apply_mul_mem he L (x * q.out) z).subset fun γ hγ ↦ ?_
  have h0 : f (x⁻¹ * e γ * z) ≠ 0 := left_ne_zero_of_mul hγ
  refine Set.mem_biUnion (x := ((x⁻¹ * e γ * z : G) : G ⧸ L)) ?_ ?_
  · rwa [mem_support, QuotientGroup.apply_out_mk hf]
  · have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((x⁻¹ * e γ * z : G) : G ⧸ L))
    rw [Set.mem_ofPred_eq]
    simpa only [mul_inv_rev, mul_assoc] using h

/-- **The twisted trace of a Hecke operator is a weighted sample total.** Let `e : Γ →* G` be
injective, `L ≤ K`, `e(Γ) \ G / L` finite and the stabilizers `e(Γ) ∩ g K g⁻¹` finite. Let `ι`
identify `M` with the functions `F : G → W` which are equivariant along `e` and
right `L`-invariant. Let `σ` be an automorphism of `G` which preserves `L`, let `τ` be an
automorphism of `Γ` with `e ∘ τ = σ ∘ e`, and let `s * ρ γ = ρ (τ γ) * s`. Let `f : G → A` be right
`L`-invariant and supported on finitely many cosets, and let `T` send `ψ` to
`x ↦ ∑_{q ∈ G ⧸ L} f q · s (ψ (σ⁻¹ (x q)))`.

Then `tr T` is a weighted sample total, with marginal constant `[K : L]`, of the function
`(x, γ) ↦ f (x⁻¹ * e γ * σ x) * tr (ρ γ * s)` on `G × Γ`, where the moves from `(x, γ)` to `(y, δ)`
are the `g : Γ` with `y⁻¹ * e g * x ∈ K` and `g⁻¹ * δ * τ g = γ`. -/
theorem isWeightedSampleTotal_trace [CharZero A] (he : Injective e) (hLK : L ≤ K)
    [Finite (DoubleCoset.Quotient (e.range : Set G) L)]
    (hfin : ∀ g, Finite (mackeySubgroup g K e.range))
    (ι : M →ₗ[A] G → W) (hι_injective : Injective ι)
    (hι_range : ∀ F : G → W, F ∈ range ι ↔
      F ∈ coindV e ρ ∧ ∀ g, ∀ k ∈ L, F (g * k) = F g)
    (σ : G ≃* G) (hσ : L.comap (σ : G →* G) = L) (τ : Γ ≃* Γ) (hτ : ∀ γ, e (τ γ) = σ (e γ))
    {s : Module.End A W} (hs : ∀ γ, s * ρ γ = ρ (τ γ) * s) {f : G → A}
    (hf : ∀ g, ∀ k ∈ L, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ L ↦ f q.out).Finite) {T : Module.End A M}
    (hT : ∀ (ψ : M) (x : G),
      ι (T ψ) x = ∑ᶠ q : G ⧸ L, f q.out • s (ι ψ (σ.symm (x * q.out)))) :
    IsWeightedSampleTotal
      (fun p q : G × Γ ↦ ({g : Γ | q.1⁻¹ * e g * p.1 ∈ K ∧ g⁻¹ * q.2 * τ g = p.2}.ncard : A))
      (fun p ↦ f (p.1⁻¹ * e p.2 * σ p.1) * trace A W (ρ p.2 * s)) (L.relIndex K : A)
      (trace A M T) := by
  classical
  have := Fintype.ofFinite (DoubleCoset.Quotient (e.range : Set G) L)
  have hfinL (g : G) : Finite (mackeySubgroup g L e.range) :=
    have := hfin g
    Finite.of_injective _ (Subgroup.inclusion_injective (mackeySubgroup_mono_left hLK))
  let wt (i : DoubleCoset.Quotient (e.range : Set G) L) : A :=
    (Nat.card (mackeySubgroup i.out L e.range) : A)⁻¹
  have hsupp (x : G) := finite_support_apply_inv_mul_mul he hfinL hf hf_fin x (σ x)
    fun γ ↦ trace A W (ρ γ * s)
  -- The sample consists of the pairs `(i.out, γ)` with nonzero summand, `i` a double coset.
  rw [isWeightedSampleTotal_iff]
  refine ⟨∑ i, ∑ γ ∈ (hsupp i.out).toFinset, Finsupp.single (i.out, γ) (wt i), ?_, ?_⟩
  · -- The total is the weighted trace formula, reindexed by `τ`.
    have hS (i : DoubleCoset.Quotient (e.range : Set G) L) (g : G) :
        {γ : Γ | g⁻¹ * e γ * i.out ∈ L}.Finite :=
      have := hfinL g
      finite_setOf_inv_mul_apply_mul_mem he L g i.out
    rw [trace_eq_sum_mul_finsum_mul_trace (D := ∅) ι hι_injective (by simpa using hι_range)
      (fun i : DoubleCoset.Quotient (e.range : Set G) L ↦ i.out) wt (fun i g ↦ (hS i g).toFinset)
      (fun i g γ ↦ by simp [mul_assoc]) (by simp) (fun g _ ↦ ?_) σ hσ hf hf_fin hT]
    · simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul, ← Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (wt i * ·) ?_
      simp only [← hτ, hs]
      exact (finsum_comp_equiv τ.toEquiv
        (f := fun γ ↦ f (i.out⁻¹ * e γ * σ i.out) * trace A W (ρ γ * s))).trans
          (finsum_eq_sum _ (hsupp i.out))
    · -- At level `L` the weighted number of transporters is `1`.
      have := hfinL g
      simpa only [← Set.ncard_eq_toFinset_card, Subgroup.relIndex_self, Nat.cast_one] using
        sum_inv_natCard_mackeySubgroup_mul_ncard_eq_relIndex (A := A) he le_rfl g
  · -- Sort the transporters from `x` to `y` by the second coordinate `g⁻¹ * δ * τ g`.
    rintro ⟨y, δ⟩ hy
    have := hfin y
    rw [← sum_inv_natCard_mackeySubgroup_mul_ncard_eq_relIndex (A := A) he hLK y]
    simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (wt i * ·) ?_
    have hS := finite_setOf_inv_mul_apply_mul_mem he K y i.out
    rw [Set.ncard_eq_toFinset_card _ hS, Finset.card_eq_sum_card_fiberwise
      (f := fun g ↦ g⁻¹ * δ * τ g) (t := (hsupp i.out).toFinset) fun g hg ↦ ?_, Nat.cast_sum]
    · refine Finset.sum_congr rfl fun γ _ ↦ congrArg Nat.cast ?_
      rw [← Set.ncard_coe_finset]
      congr 1
      ext g
      simp
    · exact SetLike.mem_coe.2 ((hsupp i.out).mem_toFinset.2
        (hy (i.out, g⁻¹ * δ * τ g) (Nat.cast_ne_zero.2
          (Set.ncard_ne_zero_of_mem ⟨hS.mem_toFinset.1 hg, rfl⟩ (hS.subset fun _ h ↦ h.1)))))

end Representation
