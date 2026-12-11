/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Trivialized

/-!
# Constructing trivialised cocycles

A trivialised cocycle `(f, z)` for a `G`-set `X` and a set `I ⊆ G` is a continuous `z : G → M`
vanishing on `I` together with `f : X → M` satisfying `g • f x = f (g • x) + z g`
(`TauCeti.ContCohomology.trivializedCocycles`). This file builds such pairs in two ways.

From orbit representatives: let `x i` be one point in each `G`-orbit of `X`. A continuous cocycle
`z` vanishing on `I` admits a trivialisation `f` with prescribed values `f (x i) = m i` as soon as
`z g = g • m i - m i` for every `g` fixing `x i`. The other values are forced: writing a point as
`y = s • x i`, one has `f y = s • m i - z s`.

By corestriction: let `P` be an open subgroup of finite index, `t : G ⧸ P → G` a transversal and
`ℓᵗ_u(g)` the transversal word `TauCeti.lWord`. A trivialised cocycle `(f, c)` of `P` gives the
trivialised cocycle `(y ↦ ∑ u, t u • f ((t u)⁻¹ • y), cor¹_t c)` of `G`, with `cor¹_t` the
degree-one corestriction cochain `TauCeti.ContCohomology.cochainsCor1`. For the vanishing on `I`,
the set `I` must lie in `P` and be stable under conjugation; then every `g ∈ I` fixes each coset
of `P`, and each transversal word of `g` is a conjugate of `g`.

## Main results

* `TauCeti.ContCohomology.TrivializedCocycles.exists_mem_of_bijective_orbitRel`: a cocycle that
  vanishes on `I` and is a coboundary on the stabiliser of one point in each orbit extends to a
  trivialised cocycle with prescribed values at those points.
* `TauCeti.ContCohomology.TrivializedCocycles.corestrict_mem`: corestriction of trivialised
  cocycles from an open subgroup of finite index.

## Provenance

The results are adapted from `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`
and `New.DiscreteModule.trivialisedCocycles.corestrict_mem` in
`grh/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean` of
https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0, Copyright 2026 Anthropic,
PBC). There the coefficients are discrete modules. Here they are topological abelian groups, and
corestriction needs only continuity of each translation `m ↦ g • m`. The coset lemma
`out_inv_mul_mul_out_mem` of the source is `TauCeti.lWord_mem`.
-/

public section

namespace TauCeti.ContCohomology.TrivializedCocycles

open MulAction

variable {G : Type*} [Group G] [TopologicalSpace G] {X M : Type*} [MulAction G X]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  {I : Set G}

/-- Let the points `x i` represent the `G`-orbits of `X`, and let `z` be a continuous cocycle
vanishing on `I`. If `z g = g • m i - m i` for every `g` fixing `x i`, then `z` has a trivialisation
`f` on all of `X` with `f (x i) = m i`. -/
theorem exists_mem_of_bijective_orbitRel {ι : Sort*} {x : ι → X}
    (hx : Function.Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z : G → M} (hz : z ∈ Z1 G M)
    (hI : ∀ g ∈ I, z g = 0) (m : ι → M)
    (hstab : ∀ (i : ι) (g : G), g • x i = x i → z g = g • m i - m i) :
    ∃ f : X → M, (f, z) ∈ trivializedCocycles X I M ∧ ∀ i, f (x i) = m i := by
  obtain ⟨hzc, hz⟩ := mem_Z1_iff.mp hz
  have index_unique (i j : ι) (g : G) (hg : g • x j = x i) : i = j :=
    hx.injective (Quotient.sound ⟨g, hg⟩)
  -- The value `a • m j - z a` depends only on the point `a • x j`.
  have h_well (j : ι) (a b : G) (hab : a • x j = b • x j) :
      a • m j - z a = b • m j - z b := by
    have h_fix : (b⁻¹ * a) • x j = x j := by rw [mul_smul, hab, inv_smul_smul]
    have hza : z a = b • z (b⁻¹ * a) + z b := by rw [← hz, mul_inv_cancel_left]
    rw [hza, hstab j _ h_fix, smul_sub, ← mul_smul, mul_inv_cancel_left]
    abel
  -- Write each point as `y = s y • x (i y)`.
  have exists_rep (y : X) : ∃ i, ∃ g : G, g • x i = y := by
    obtain ⟨i, hi⟩ := hx.surjective ⟦y⟧
    exact ⟨i, Quotient.exact hi.symm⟩
  obtain ⟨i, s, hs⟩ : ∃ (i : X → ι) (s : X → G), ∀ y, s y • x (i y) = y := by
    simpa only [Classical.skolem] using exists_rep
  refine ⟨fun y ↦ s y • m (i y) - z (s y),
    mem_trivializedCocycles_iff.mpr ⟨hzc, hI, fun g y ↦ ?_⟩, fun j ↦ ?_⟩
  · have h_point : (g * s y) • x (i y) = g • y := by rw [mul_smul, hs]
    have h_index : i (g • y) = i y := index_unique _ _ ((s (g • y))⁻¹ * (g * s y)) <| by
      rw [mul_smul, h_point, inv_smul_eq_iff, hs]
    have h_value : s (g • y) • m (i y) - z (s (g • y)) = (g * s y) • m (i y) - z (g * s y) :=
      h_well (i y) _ _ (by rw [h_point, ← h_index, hs])
    change g • (s y • m (i y) - z (s y)) = s (g • y) • m (i (g • y)) - z (s (g • y)) + z g
    rw [h_index, h_value, hz, mul_smul, smul_sub]
    abel
  · have h_index : j = i (x j) := index_unique _ _ (s (x j)) (hs _)
    have h_fix := hs (x j)
    rw [← h_index] at h_fix
    change s (x j) • m (i (x j)) - z (s (x j)) = m j
    rw [← h_index, hstab j _ h_fix, sub_sub_cancel]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **Corestriction of trivialised cocycles.** Let `P` be an open subgroup of finite index with a
transversal `t`, and let `I ⊆ P` be stable under conjugation. A trivialised cocycle `(f, c)` of `P`
for `I` gives the trivialised cocycle of `G` for `I` whose components are
`y ↦ ∑ u, t u • f ((t u)⁻¹ • y)` and the corestriction `cor¹_t c`. -/
theorem corestrict_mem [SeparatelyContinuousMul G] [ContinuousConstSMul G M]
    (P : Subgroup G) [P.FiniteIndex] (hP : IsOpen (P : Set G)) (t : G ⧸ P → G)
    (ht : ∀ u : G ⧸ P, (QuotientGroup.mk (t u) : G ⧸ P) = u) (hIP : I ⊆ P)
    (hI : ∀ g ∈ I, ∀ s : G, s⁻¹ * g * s ∈ I) {p : (X → M) × (P → M)}
    (hp : p ∈ trivializedCocycles X (Subtype.val ⁻¹' I) M) :
    (fun y ↦ ∑ u : G ⧸ P, t u • p.1 ((t u)⁻¹ • y), cochainsCor1 G M P t ht p.2) ∈
      trivializedCocycles X I M := by
  obtain ⟨hc, hcI, hlaw⟩ := mem_trivializedCocycles_iff.mp hp
  refine mem_trivializedCocycles_iff.mpr
    ⟨continuous_cochainsCor1 G M P t ht hP hc, fun g hg ↦ ?_, fun g y ↦ ?_⟩
  · -- Every conjugate of `g` lies in `P`: `g` fixes each coset, and each word is a conjugate.
    change cochainsCor1 G M P t ht p.2 g = 0
    rw [cochainsCor1_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h_fix : g⁻¹ • u = u := by
      induction u using QuotientGroup.induction_on with
      | H s =>
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_inv_rev, inv_inv]
        exact hIP (hI g hg s)
    have h_mem : lWord P t u g ∈ I := by
      simpa only [lWord_def, h_fix] using hI g hg (t u)
    rw [hcI _ h_mem, smul_zero]
  · -- Match the term of the coset `g⁻¹ • v` on the left with the term of `v` on the right.
    simp only [cochainsCor1_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine (Fintype.sum_equiv (toPerm g⁻¹) _ _ fun v ↦ ?_).symm
    have hw := hlaw ⟨lWord P t v g, lWord_mem P t ht v g⟩ ((t (g⁻¹ • v))⁻¹ • y)
    have h_point : lWord P t v g • (t (g⁻¹ • v))⁻¹ • y = (t v)⁻¹ • g • y := by
      simp only [lWord_def, mul_smul, smul_inv_smul]
    change lWord P t v g • _ = p.1 (lWord P t v g • _) + _ at hw
    rw [h_point] at hw
    rw [toPerm_apply, smul_smul g, ← transversal_mul_lWord P t v g, mul_smul, hw, smul_add]

end TauCeti.ContCohomology.TrivializedCocycles
