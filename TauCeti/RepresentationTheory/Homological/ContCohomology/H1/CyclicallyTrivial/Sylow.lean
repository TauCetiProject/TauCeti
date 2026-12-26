/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.CyclicallyTrivial
import TauCeti.Algebra.Group.Exponent
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Restriction

/-!
# Cyclically trivial first cohomology and Sylow subgroups

Let `G` act on a module `M` that is killed by a power of a prime `p`, and suppose that `G` acts
through a finite group whose Sylow `p`-subgroups are cyclic. Then a class in `H¹(G, M)` that
vanishes on all cyclic subgroups of `G` is zero. Let `S` be the preimage of a Sylow `p`-subgroup.
A cocycle that is a coboundary on `S` is a coboundary on `G`, because the index of `S` is prime to
`p`, and `S` acts on `M` through a cyclic group.

The condition holds for every action on a finite `M` if the Sylow `p`-subgroups of the
automorphism group of `M` are cyclic. An example is `M = (ℤ/p)²`, where the order of `GL₂(𝔽_p)` is
`p (p - 1)² (p + 1)`. For a number field `K` and an elliptic curve `E` over `K`, the module `E[p]`
is of this form, and the result gives `Sha¹(K, E[p]) = 0` through the Chebotarev density theorem.

## Main results

* `TauCeti.ContCohomology.H1Cyc_eq_bot_of_bijective_index`: if multiplication by the index of a
  subgroup is bijective on `M`, the vanishing for the subgroup implies the vanishing for `G`.
* `TauCeti.ContCohomology.H1Cyc_eq_bot_of_coprime_index`: the case of an index prime to an
  exponent of `M`.
* `TauCeti.ContCohomology.H1Cyc_eq_bot_of_isCyclic_sylow_quotient`: the case of an action through a
  finite group with cyclic Sylow `p`-subgroups.
* `TauCeti.ContCohomology.H1Cyc_eq_bot_of_isCyclic_sylow_addAut`: the criterion on the automorphism
  group of `M`.

## References

* B. Poonen, E. Rains, *Random maximal isotropic subspaces and Selmer groups*, J. Amer. Math. Soc.
  **25** (2012), Proposition 3.3.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Let `S` be a subgroup of `G` such that multiplication by the index of `S` is bijective on `M`.
If the cyclically trivial first cohomology of `S` vanishes, then that of `G` vanishes. -/
theorem H1Cyc_eq_bot_of_bijective_index (S : Subgroup G)
    (hS : Function.Bijective fun m : M ↦ S.index • m) (h : H1Cyc S M = ⊥) : H1Cyc G M = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  have h0 : explicitRes1 G M S x = 0 :=
    (AddSubgroup.eq_bot_iff_forall _).1 h _ (S.explicitRes1_mem_H1Cyc hx)
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h0
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine (mem_Z1_iff.1 c.property).2.isCoboundary₁_of_restrict_of_bijective S ?_ hS
    obtain ⟨m, hm⟩ := h0
    -- The restricted cocycle takes the values of `c` on `S`.
    exact ⟨m, fun g ↦ (hm g).trans (cocyclesMap1_apply ..)⟩

/-- If an integer `e` kills `M` and `S` is a subgroup of index prime to `e`, the cyclically trivial
first cohomology of `G` vanishes as soon as that of `S` vanishes. -/
theorem H1Cyc_eq_bot_of_coprime_index (S : Subgroup G) {e : ℕ} (he : ∀ y : M, e • y = 0)
    (hcop : S.index.Coprime e) (h : H1Cyc S M = ⊥) : H1Cyc G M = ⊥ :=
  H1Cyc_eq_bot_of_bijective_index S (nsmul_right_bijective_of_coprime he hcop) h

/-- **Cyclic Sylow subgroups.** Let `p` be a prime and let `M` be killed by a power of `p`. Let `N`
be a normal subgroup of finite index that acts trivially on `M`. If a Sylow `p`-subgroup of
`G ⧸ N` is cyclic, the cyclically trivial first cohomology of `M` vanishes. -/
theorem H1Cyc_eq_bot_of_isCyclic_sylow_quotient {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hM : ∀ y : M, p ^ n • y = 0) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (htriv : ∀ g ∈ N, ∀ m : M, g • m = m) (P : Sylow p (G ⧸ N))
    [IsCyclic P] : H1Cyc G M = ⊥ := by
  let S : Subgroup G := (P : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)
  have hNS : N ≤ S := QuotientGroup.le_comap_mk' N P
  have : S.FiniteIndex := Subgroup.finiteIndex_of_le hNS
  have hindex : S.index = (P : Subgroup (G ⧸ N)).index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
  refine H1Cyc_eq_bot_of_coprime_index S hM
    (Nat.Prime.coprime_pow_of_not_dvd Fact.out ?_) ?_
  · exact hindex ▸ P.not_dvd_index
  -- `S` acts on `M` through its image in `P`, which is cyclic.
  let f : S →* P := (QuotientGroup.mk' N).subgroupComap P
  have : IsCyclic (S ⧸ f.ker) :=
    isCyclic_of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
  refine H1Cyc_eq_bot_of_isCyclic_quotient S M f.ker fun u hu ↦ htriv u ?_
  have h1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hu)
  have h2 : QuotientGroup.mk' N (u : G) = 1 :=
    (MonoidHom.subgroupComap_apply_coe (QuotientGroup.mk' N) P u).symm.trans h1
  rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2

/-- **A criterion on the automorphism group of the module.** Let `M` be a finite module
killed by a power of a prime `p`. If a Sylow `p`-subgroup of the automorphism group of `M` is
cyclic, the cyclically trivial first cohomology of `M` vanishes for every group that acts on `M`. -/
theorem H1Cyc_eq_bot_of_isCyclic_sylow_addAut [Finite M] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hM : ∀ y : M, p ^ n • y = 0) (P : Sylow p (Multiplicative (AddAut M)))
    [IsCyclic P] : H1Cyc G M = ⊥ := by
  let ρ : G →* Multiplicative (AddAut M) := DistribMulAction.toAddAut G M
  have hker (g : G) : g ∈ ρ.ker ↔ ∀ m : M, g • m = m := by
    rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff, AddEquiv.ext_iff]
    -- `ρ g` is the automorphism `m ↦ g • m`, and the zero of `AddAut M` is the identity.
    exact Iff.rfl
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_ker ρ
  let Q : Sylow p (G ⧸ ρ.ker) := default
  let i : G ⧸ ρ.ker →* Multiplicative (AddAut M) := QuotientGroup.kerLift ρ
  -- The image of `Q` in the automorphism group lies in a conjugate of `P`.
  have hQ : IsCyclic Q := by
    obtain ⟨P', hP'⟩ := (Q.isPGroup.map i).exists_le_sylow
    have : IsCyclic P' := (P.equiv P').isCyclic.1 ‹_›
    exact ((Q : Subgroup (G ⧸ ρ.ker)).equivMapOfInjective i
      (QuotientGroup.kerLift_injective ρ)).isCyclic.2 (Subgroup.isCyclic_of_le hP')
  exact H1Cyc_eq_bot_of_isCyclic_sylow_quotient hM ρ.ker (fun g ↦ (hker g).1) Q

end TauCeti.ContCohomology
