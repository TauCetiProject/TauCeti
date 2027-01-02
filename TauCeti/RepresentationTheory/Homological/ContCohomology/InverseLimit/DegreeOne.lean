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
* `TauCeti.ContCohomology.H1.exists_forall_explicitCoeff1_eq`: for a tower `⋯ → N 1 → N 0`, every
  compatible sequence of classes in the groups `H¹(G, N n)` comes from `H¹(G, M)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. II §7, for
  continuous cohomology with values in inverse limits.
-/

public section

namespace TauCeti.ContCohomology

section Directed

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

end Directed

section Tower

variable {G M : Type*} [Monoid G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [DistribMulAction G M] [ContinuousSMul G M]
  {N : ℕ → Type*} [∀ n, AddCommGroup (N n)] [∀ n, TopologicalSpace (N n)]
  [∀ n, IsTopologicalAddGroup (N n)] [∀ n, T1Space (N n)] [∀ n, DistribMulAction G (N n)]
  [∀ n, ContinuousSMul G (N n)] (p : ∀ n, M →+[G] N n) (hp : ∀ n, Continuous (p n))
  (hsurj : ∀ n, Function.Surjective (p n)) (q : ∀ n, N (n + 1) →+[G] N n)
  (hqp : ∀ n m, q n (p (n + 1) m) = p n m)

include hsurj hqp in
/-- **Compatible classes in the first cohomology of a tower lift to the limit.** Let `M` be a
compact module with a tower `⋯ → N 1 → N 0` of continuous equivariant T1 quotients that separates
the points of `M`. Every sequence of classes `x n` in `H¹(G, N n)` that is compatible with the
transition maps is the sequence of images of a class in `H¹(G, M)`, which is unique by
`H1.eq_zero_of_forall_explicitCoeff1_eq_zero`. -/
theorem H1.exists_forall_explicitCoeff1_eq (hq : ∀ n, Continuous (q n))
    (hsep : ∀ m, (∀ n, p n m = 0) → m = 0) (x : ∀ n, H1 G (N n))
    (hx : ∀ n, explicitCoeff1 G (N (n + 1)) (q n) (hq n) (x (n + 1)) = x n) :
    ∃ y : H1 G M, ∀ n, explicitCoeff1 G M (p n) (hp n) y = x n := by
  have hqsurj (n : ℕ) : Function.Surjective (q n) := .of_comp (g := p (n + 1)) <| by
    simpa only [Function.comp_def, hqp] using hsurj n
  -- choose representing cocycles that are compatible with the transition maps
  choose next hnext hnextq using fun (n : ℕ) (c : {c : Z1 G (N n) // (c : H1 G (N n)) = x n}) ↦
    exists_mk_eq_and_forall_apply_eq_of_explicitCoeff1_eq (hqsurj n) ((hx n).trans c.property.symm)
  obtain ⟨c₀, hc₀⟩ := QuotientAddGroup.mk_surjective (x 0)
  let c (n : ℕ) : {c : Z1 G (N n) // (c : H1 G (N n)) = x n} :=
    Nat.rec ⟨c₀, hc₀⟩ (fun n c ↦ ⟨next n c, hnext n c⟩) n
  have hc (n : ℕ) (g : G) : q n (((c (n + 1)).val : G → N (n + 1)) g) = ((c n).val : G → N n) g :=
    hnextq n (c n) g
  -- by compactness, their values at `g` are the images of an element of `M`
  have hlift (g : G) : ∃ m, ∀ n, p n m = ((c n).val : G → N n) g := by
    obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ p n ⁻¹' {((c n).val : G → N n) g})
      (fun n m hm ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hm ⊢
        rw [← hqp, hm, hc])
      (fun n ↦ hsurj n _) (isClosed_singleton.preimage (hp 0)).isCompact
      fun n ↦ isClosed_singleton.preimage (hp n)
    exact ⟨m, Set.mem_iInter.1 hm⟩
  choose f hf using hlift
  -- `M` is a subspace of the product of the `N n`, and `f` is a cocycle in every coordinate
  have hinj : Function.Injective fun m n ↦ p n m := fun a b hab ↦ sub_eq_zero.1 <|
    hsep _ fun n ↦ by rw [map_sub, sub_eq_zero]; exact congrFun hab n
  have hind : Topology.IsInducing fun m n ↦ p n m :=
    ((continuous_pi hp).isClosedEmbedding hinj).isInducing
  have hfZ : f ∈ Z1 G M := mem_Z1_iff.2 ⟨hind.continuous_iff.2 <| continuous_pi fun n ↦
      (mem_Z1_iff.1 (c n).val.property).1.congr fun g ↦ (hf g n).symm,
    fun g h ↦ hinj <| funext fun n ↦ by
      simpa only [map_add, map_smul, hf] using (mem_Z1_iff.1 (c n).val.property).2 g h⟩
  refine ⟨((⟨f, hfZ⟩ : Z1 G M) : H1 G M), fun n ↦ ?_⟩
  rw [← (c n).property]
  exact explicitCoeff1_eq_of_apply G (p n) (hp n) ⟨f, hfZ⟩ (c n).val fun g ↦ (hf g n).symm

end Tower

end TauCeti.ContCohomology
