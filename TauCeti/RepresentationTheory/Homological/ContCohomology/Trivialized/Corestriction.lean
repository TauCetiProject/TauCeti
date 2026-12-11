/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Trivialized

/-!
# Corestriction of trivialised cocycles

A trivialised cocycle `(f, z)` for a `G`-set `X` and a set `I ⊆ G` is a continuous `z : G → M`
vanishing on `I` together with `f : X → M` satisfying `g • f x = f (g • x) + z g`
(`TauCeti.ContCohomology.trivializedCocycles`).

Let `P` be an open subgroup of finite index, `t : G ⧸ P → G` a transversal and `ℓᵗ_u(g)` the
transversal word `TauCeti.lWord`. A trivialised cocycle `(f, c)` of `P` gives the trivialised
cocycle `(y ↦ ∑ u, t u • f ((t u)⁻¹ • y), cor¹_t c)` of `G`, with `cor¹_t` the degree-one
corestriction cochain `TauCeti.ContCohomology.cochainsCor1`. For the vanishing on `I`, the set `I`
must lie in `P` and be stable under conjugation; then every `g ∈ I` fixes each coset of `P`, and
each transversal word of `g` is a conjugate of `g`.

## Main results

* `TauCeti.ContCohomology.TrivializedCocycles.cor`: corestriction of trivialised cocycles from an
  open subgroup of finite index, as an additive map.
* `TauCeti.ContCohomology.TrivializedCocycles.val_cor`: its two components.

## Provenance

The construction is adapted from `New.DiscreteModule.trivialisedCocycles.corestrict_mem` in
`grh/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean` of
https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0, Copyright 2026 Anthropic,
PBC). There the coefficients are discrete modules and `G` is a topological group. Here the
coefficients are topological abelian groups, and continuity of the corestricted cocycle needs only
`SeparatelyContinuousMul G`, openness of `P` and continuity of each translation `m ↦ g • m`. The
coset lemma `out_inv_mul_mul_out_mem` of the source is `TauCeti.lWord_mem`.
-/

public section

namespace TauCeti.ContCohomology.TrivializedCocycles

open MulAction

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {X M : Type*}
  [MulAction G X] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousConstSMul G M] {I : Set G}

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable (P : Subgroup G) [P.FiniteIndex] (hP : IsOpen (P : Set G)) (t : G ⧸ P → G)
  (ht : ∀ u : G ⧸ P, (QuotientGroup.mk (t u) : G ⧸ P) = u) (hIP : I ⊆ P)
  (hI : ∀ g ∈ I, ∀ s : G, s⁻¹ * g * s ∈ I)

include hP hIP hI in
/-- The two components of the corestriction of a trivialised cocycle of `P` form a trivialised
cocycle of `G`. -/
private theorem cor_mem {p : (X → M) × (P → M)}
    (hp : p ∈ trivializedCocycles X (Subtype.val ⁻¹' I) M) :
    (fun y ↦ ∑ u : G ⧸ P, t u • p.1 ((t u)⁻¹ • y), cochainsCor1 G M P t ht p.2) ∈
      trivializedCocycles X I M := by
  obtain ⟨hc, hcI, hlaw⟩ := mem_trivializedCocycles_iff.mp hp
  refine mem_trivializedCocycles_iff.mpr
    ⟨continuous_cochainsCor1 G M P t ht hP hc, fun g hg ↦ ?_, fun g y ↦ ?_⟩
  · -- Every conjugate of `g` lies in `P`: `g` fixes each coset, and each word is a conjugate.
    dsimp only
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
    simp only [Subgroup.mk_smul] at hw
    rw [h_point] at hw
    rw [toPerm_apply, smul_smul g, ← transversal_mul_lWord P t v g, mul_smul, hw, smul_add]

include hP hIP hI in
/-- **Corestriction of trivialised cocycles.** Let `P` be an open subgroup of finite index with a
transversal `t`, and let `I ⊆ P` be stable under conjugation. A trivialised cocycle `(f, c)` of `P`
for `I` goes to the trivialised cocycle of `G` for `I` whose components are
`y ↦ ∑ u, t u • f ((t u)⁻¹ • y)` and the corestriction `cor¹_t c`. -/
noncomputable def cor :
    trivializedCocycles X (Subtype.val ⁻¹' I : Set P) M →+ trivializedCocycles X I M where
  toFun p := ⟨(fun y ↦ ∑ u : G ⧸ P, t u • p.val.1 ((t u)⁻¹ • y),
    cochainsCor1 G M P t ht p.val.2), cor_mem P hP t ht hIP hI p.property⟩
  map_zero' := by
    apply Subtype.ext
    ext <;> simp
  map_add' p q := by
    apply Subtype.ext
    ext <;> simp [smul_add, Finset.sum_add_distrib]

include hP hIP hI in
/-- The components of the corestriction of a trivialised cocycle. -/
@[simp] theorem val_cor (p : trivializedCocycles X (Subtype.val ⁻¹' I : Set P) M) :
    (cor P hP t ht hIP hI p).val =
      (fun y ↦ ∑ u : G ⧸ P, t u • p.val.1 ((t u)⁻¹ • y), cochainsCor1 G M P t ht p.val.2) :=
  (rfl)

end TauCeti.ContCohomology.TrivializedCocycles
