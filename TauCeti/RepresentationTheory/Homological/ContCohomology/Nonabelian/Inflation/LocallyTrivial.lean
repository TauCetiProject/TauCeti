/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation
import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Classes of nonabelian `H¹` that are trivial on a family of subgroups

Let a topological group `G` act on a T1 topological group `A`, and let `N` be a subgroup of `G`
that acts trivially on `A`. Let `(D i)` be a family of subgroups of `G` such that `N` lies in the
closure of the normal closure of the union of the sets `N ∩ D i`. This file proves that a class
of `H¹(G, A)` that restricts to the base point of every `H¹(D i, A)` restricts to the base point
of `H¹(N, A)`. For `N` normal it is therefore inflated from `H¹(G ⧸ N, Aᴺ)`, and for `G ⧸ N` and
`A` finite there are only finitely many such classes.

For a finite Galois module `A` of a number field `F`, split by a finite Galois extension `K`, take
`G = Gal(F̄/F)`, `N = Gal(F̄/K)` and the decomposition groups as the `D i`. The density hypothesis
then follows from the Chebotarev density theorem, and the result reduces the finiteness of the
locally trivial classes to the finite group `Gal(K/F)`.

## Main results

* `TauCeti.NonabelianH1.res_eq_one_of_forall_res_eq_one`: a class trivial on every `D i` is
  trivial on `N`.
* `TauCeti.NonabelianH1.mem_range_infl_of_forall_res_eq_one`: such a class is inflated from
  `H¹(G ⧸ N, Aᴺ)`.
* `TauCeti.NonabelianH1.finite_setOf_forall_res_eq_one`: for `G ⧸ N` and `A` finite, the classes
  trivial on every `D i` form a finite set.
* The instances `TauCeti.NonabelianH1.Cocycle.instFinite` and `TauCeti.NonabelianH1.instFinite`:
  for `G` and `A` finite there are finitely many cocycles and classes.

## References

* A. Borel and J.-P. Serre, *Théorèmes de finitude en cohomologie galoisienne*, Comment. Math.
  Helv. 39 (1964), §7.
-/

public section

namespace TauCeti

namespace NonabelianH1

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A]

/-- For `G` and `A` finite there are finitely many cocycles of `G` with values in `A`. -/
instance Cocycle.instFinite [Finite G] [Finite A] : Finite (Cocycle G A) :=
  Finite.of_injective _ DFunLike.coe_injective

/-- For `G` and `A` finite, `H¹(G, A)` is finite. -/
instance instFinite [Finite G] [Finite A] : Finite (NonabelianH1 G A) :=
  Finite.of_surjective mk mk_surjective

/-- If the class of `f` restricts to the base point of `H¹(S, A)`, then `f` takes the value `1`
at each element of `S` that acts trivially on `A`. -/
theorem Cocycle.apply_eq_one_of_res_eq_one {S : Subgroup G} {f : Cocycle G A}
    (h : res S (NonabelianH1.mk f) = 1) {s : G} (hs : s ∈ S) (hsA : ∀ a : A, s • a = a) :
    f s = 1 := by
  rw [res_mk, mk_eq_one_iff] at h
  obtain ⟨a, ha⟩ := h
  simpa [hsA] using ha ⟨s, hs⟩

/-- **Classes trivial on a dense family of subgroups.** Let `N` act trivially on the T1 group
`A`, and let `N` lie in the closure of the normal closure of the union of the sets `N ∩ D i`.
Then a class of `H¹(G, A)` that restricts to the base point of `H¹(D i, A)` for every `i`
restricts to the base point of `H¹(N, A)`. -/
theorem res_eq_one_of_forall_res_eq_one [T1Space A] {N : Subgroup G}
    (hN : ∀ n ∈ N, ∀ a : A, n • a = a) {ι : Type*} {D : ι → Subgroup G}
    (hD : (N : Set G) ⊆ closure (Subgroup.normalClosure (⋃ i, (N : Set G) ∩ D i)))
    {c : NonabelianH1 G A} (hc : ∀ i, res (D i) c = 1) : res N c = 1 := by
  induction c using induction_on with | mk f =>
  have hs : ∀ r ∈ ⋃ i, (N : Set G) ∩ D i, MulDistribMulAction.toMulAut G A r = 1 :=
    fun r hr ↦ MulEquiv.ext fun a ↦ by
      obtain ⟨i, hrN, -⟩ := Set.mem_iUnion.1 hr
      simpa using hN r hrN a
  let f' := f.toCrossedCocycle (α := MulDistribMulAction.toMulAut G A) fun _ _ ↦ rfl
  have hf' (γ : G) : f' γ = f γ := congrFun (Cocycle.coe_toCrossedCocycle _ f) γ
  have hcl := f'.forall_mem_normalClosure_iff hs
  simp only [hf'] at hcl
  have h1 := hcl.2 fun r hr ↦ by
    obtain ⟨i, hrN, hrD⟩ := Set.mem_iUnion.1 hr
    exact Cocycle.apply_eq_one_of_res_eq_one (hc i) hrD (hN r hrN)
  rw [res_mk, mk_eq_one_iff]
  refine ⟨1, fun n ↦ ?_⟩
  have hn := closure_minimal (fun γ hγ ↦ by simpa using h1 γ hγ)
    (isClosed_singleton.preimage f.continuous) (hD n.property)
  simpa using hn

/-- **Classes trivial on a dense family of subgroups are inflated.** Let the normal subgroup `N`
act trivially on the T1 group `A`, and let `N` lie in the closure of the normal closure of the
union of the sets `N ∩ D i`. Then a class of `H¹(G, A)` that restricts to the base point of
`H¹(D i, A)` for every `i` is inflated from `H¹(G ⧸ N, Aᴺ)`. -/
theorem mem_range_infl_of_forall_res_eq_one [ContinuousMul A] [ContinuousSMul G A] [T1Space A]
    {N : Subgroup G} [N.Normal] (hN : ∀ n ∈ N, ∀ a : A, n • a = a) {ι : Type*}
    {D : ι → Subgroup G}
    (hD : (N : Set G) ⊆ closure (Subgroup.normalClosure (⋃ i, (N : Set G) ∩ D i)))
    {c : NonabelianH1 G A} (hc : ∀ i, res (D i) c = 1) : c ∈ Set.range (infl N) :=
  (res_eq_one_iff N).1 (res_eq_one_of_forall_res_eq_one hN hD hc)

/-- **Finiteness of the classes trivial on a dense family of subgroups.** Let the normal subgroup
`N` act trivially on the finite T1 group `A`, let `G ⧸ N` be finite, and let `N` lie in the
closure of the normal closure of the union of the sets `N ∩ D i`. Then the classes of `H¹(G, A)`
that restrict to the base point of `H¹(D i, A)` for every `i` form a finite set. -/
theorem finite_setOf_forall_res_eq_one [ContinuousMul A] [ContinuousSMul G A] [T1Space A]
    [Finite A] {N : Subgroup G} [N.Normal] [Finite (G ⧸ N)]
    (hN : ∀ n ∈ N, ∀ a : A, n • a = a) {ι : Type*} {D : ι → Subgroup G}
    (hD : (N : Set G) ⊆ closure (Subgroup.normalClosure (⋃ i, (N : Set G) ∩ D i))) :
    {c : NonabelianH1 G A | ∀ i, res (D i) c = 1}.Finite :=
  (Set.finite_range (infl N)).subset fun _ hc ↦ mem_range_infl_of_forall_res_eq_one hN hD hc

end NonabelianH1

end TauCeti
