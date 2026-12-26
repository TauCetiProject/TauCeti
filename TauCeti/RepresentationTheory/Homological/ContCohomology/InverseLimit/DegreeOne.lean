/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# First cohomology of a compact module is detected on quotients

Let `M` be a compact topological module over a topological monoid `G`, and let `p i : M → N i` be a
codirected family of continuous equivariant surjections onto T1 (for example Hausdorff or discrete)
modules that separates the points of `M`; the main case is a profinite module `M = lim N i`. A
cocycle of `G` in `M` is a coboundary as soon as its image in each `N i` is. So the map
`H¹(G, M) → ∏ H¹(G, N i)` is injective, for an arbitrary directed index set and with no finiteness
condition on `G`.

For a tower indexed by the natural numbers this is the vanishing of the term `lim¹ H⁰(G, N i)` in
Tate's sequence, see `TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor`.
The proof here is direct: the elements of `M` whose coboundary is the given cocycle modulo the
kernel of `p i` form a nonempty subset of `M`, closed because `N i` is T1, and these subsets are
codirected.

## Main results

* `TauCeti.ContCohomology.H1.eq_zero_of_forall_explicitCoeff1_eq_zero`: a class in `H¹(G, M)` that
  vanishes in every `H¹(G, N i)` is zero.
* `TauCeti.ContCohomology.subsingleton_H1_of_forall_exists_explicitCoeff1_eq_zero`: `H¹(G, M) = 0`
  if every `p i` factors through some `p j` by a map `N j → N i` that is zero on `H¹(G, -)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. II §7, for
  continuous cohomology with values in inverse limits.
-/

public section

namespace TauCeti.ContCohomology

variable {G M ι : Type*} [Monoid G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [DistribMulAction G M] [ContinuousSMul G M]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalAddGroup (N i)] [∀ i, T1Space (N i)] [∀ i, DistribMulAction G (N i)]
  [∀ i, ContinuousSMul G (N i)] (p : ∀ i, M →+[G] N i) (hp : ∀ i, Continuous (p i))
  (hsurj : ∀ i, Function.Surjective (p i))
  (hdir : Directed (· ≥ ·) fun i => (p i : M →+ N i).ker) (hsep : ∀ m, (∀ i, p i m = 0) → m = 0)

include hsurj hdir hsep

/-- **The first cohomology of a compact module is detected on quotients**: if `p i : M → N i` is a
codirected family of continuous equivariant surjections from a compact module `M` onto T1 modules
that separates the points of `M`, a class in `H¹(G, M)` is zero when its images in all
`H¹(G, N i)` are. -/
theorem H1.eq_zero_of_forall_explicitCoeff1_eq_zero {x : H1 G M}
    (hx : ∀ i, explicitCoeff1 G M (p i) (hp i) x = 0) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    obtain hι | _ := isEmpty_or_nonempty ι
    · have : (c : G → M) = 0 := funext fun g => hsep _ hι.elim
      rw [H1pi_eq_zero_iff, this]
      exact zero_mem _
    -- the elements whose coboundary is `c` modulo the kernel of `p i`
    let S (i : ι) : Set M := {m | ∀ g, d0 G M m g - (c : G → M) g ∈ (p i : M →+ N i).ker}
    have hclosed (i : ι) : IsClosed (S i) := by
      simp only [S, Set.ofPred_forall, d0_apply]
      exact isClosed_iInter fun g => (isClosed_singleton.preimage (hp i)).preimage (by fun_prop)
    have hne (i : ι) : (S i).Nonempty := by
      obtain ⟨n, hn⟩ := (explicitCoeff1_eq_zero_iff _ _ _ _ c).1 (hx i)
      obtain ⟨m, rfl⟩ := hsurj i n
      refine ⟨m, fun g => ?_⟩
      rw [AddMonoidHom.mem_ker, DistribMulActionHom.coe_fn_coe, map_sub, d0_apply, map_sub,
        map_smul, hn, sub_self]
    have hdirS : Directed (· ⊇ ·) S := fun i j =>
      (hdir i j).imp fun _ hk => ⟨fun _ hm g => hk.1 (hm g), fun _ hm g => hk.2 (hm g)⟩
    obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdirS
      hne (fun i => (hclosed i).isCompact) hclosed
    have h : d0 G M m = c :=
      funext fun g => sub_eq_zero.1 <| hsep _ fun i => Set.mem_iInter.1 hm i g
    exact H1pi_eq_zero_iff.2 (h ▸ d0_mem_B1 m)

include hp in
/-- **Vanishing of the first cohomology of a compact module**: let `p i : M → N i` be a codirected
family of continuous equivariant surjections from a compact module `M` onto T1 modules that
separates the points of `M`. If every `p i` factors through some `p j` by a continuous equivariant
map `N j → N i` that is zero on `H¹(G, -)`, then `H¹(G, M) = 0`. -/
theorem subsingleton_H1_of_forall_exists_explicitCoeff1_eq_zero
    (h : ∀ i, ∃ (j : ι) (q : N j →+[G] N i) (hq : Continuous q),
      (∀ m, q (p j m) = p i m) ∧ ∀ x, explicitCoeff1 G (N j) q hq x = 0) :
    Subsingleton (H1 G M) := by
  refine subsingleton_of_forall_eq 0 fun x =>
    H1.eq_zero_of_forall_explicitCoeff1_eq_zero p hp hsurj hdir hsep fun i => ?_
  obtain ⟨j, q, hq, hqp, h0⟩ := h i
  rw [← explicitCoeff1_explicitCoeff1 G M (p j) q (p i) (hp j) hq (hp i) hqp, h0]

end TauCeti.ContCohomology
