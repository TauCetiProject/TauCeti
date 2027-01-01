/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
public import TauCeti.RepresentationTheory.Species.Crystallographic.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Orbit
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange

/-!
# Crystallographic branches are the positive roots

Let `G` be a crystallographic labeled graph and let `b` be a base of a finite
crystallographic root system whose simple roots are indexed by the vertices of `G`, with the Cartan
matrix of `G` as Cartan matrix. Sending a vector `x` to `∑ xᵢ αᵢ` turns sink reflections into simple
reflections. We show that it identifies the branch system of `G` with the set of positive roots.

A branch is carried to a simple root by an element of the Weyl group, so it is a root, and it is
positive because its coordinates are nonnegative. Conversely, a complete sink ordering spells a
Coxeter element. Since this element fixes no nonzero vector, repeating the ordering eventually makes
a given positive root negative, and just before that happens the root has become simple. All
reflections up to this point are reflections at sinks.

Mathlib's Cartan matrix of a base has rows indexed by roots and columns indexed by coroots, while
row `i` of `LabeledGraph.cartanMatrix` belongs to the reflection at `i`. The two matrices are
therefore compared by transposition.

## Main results

* `TauCeti.DimensionSequence.LabeledGraph.wordProd_smul_linearCombination_root`: a sink-admissible
  word acts as the corresponding word in the simple reflections.
* `TauCeti.DimensionSequence.LabeledGraph.IsCrystallographic.mem_branchSystem_iff`: the branches are
  the coordinate vectors of the positive roots.
* `TauCeti.DimensionSequence.LabeledGraph.IsCrystallographic.ncard_branchSystem`: there are as many
  branches as positive roots.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
  type*, LNM 832 (1980), §3, Theorem 1 and the following paragraph, p. 237.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1, no. 11.
-/

public section

open Matrix

namespace TauCeti.DimensionSequence.LabeledGraph

variable {V : Type*} [Fintype V] {G : LabeledGraph V}
  {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} {b : P.Base} {e : V ≃ b.support}

section Coordinates

variable [CharZero R]

/-- A vector is determined by the corresponding combination of simple roots. -/
private theorem injective_linearCombination_root :
    Function.Injective (Fintype.linearCombination ℤ fun i ↦ P.root (e i)) := by
  have hl : LinearIndependent R fun i : V ↦ P.root (e i) := b.linearIndepOn_root.comp e e.injective
  exact (hl.restrict_scalars' ℤ).fintypeLinearCombination_injective

/-- A positive root has nonnegative coordinates. -/
private theorem exists_nonneg_linearCombination_root_eq {k : ι} (hk : k ∈ posRoots P b) :
    ∃ x : V → ℤ, 0 ≤ x ∧ Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x = P.root k := by
  obtain ⟨f, -, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b hk
  refine ⟨fun i ↦ f (e i), fun i ↦ Int.natCast_nonneg _, ?_⟩
  rw [hf, Fintype.linearCombination_apply, ← b.support.sum_coe_sort fun j ↦ f j • P.root j,
    ← e.sum_comp]
  simp

/-- A root with nonnegative coordinates is positive. -/
private theorem mem_posRoots_of_nonneg {x : V → ℤ} (hx : 0 ≤ x) {k : ι}
    (hk : P.root k = Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x) :
    k ∈ posRoots P b := by
  rw [mem_posRoots_iff_root_mem_posRootCone, hk, Fintype.linearCombination_apply]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hx i)
  rw [hn, natCast_zsmul]
  exact nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b
    (support_subset_posRoots P b (e i).property)) n

end Coordinates

variable [DecidableEq V] [P.IsCrystallographic]

/-- The reflection of `G` at a sink `i` becomes the reflection in the simple root of `i` under
`x ↦ ∑ xᵢ αᵢ`. -/
theorem reflection_linearCombination_root
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i)) {i : V}
    (hi : @Quiver.IsSink V G.toQuiver i) (x : V → ℤ) :
    P.reflection (e i) (Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x) =
      Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) (G.reflection i x) := by
  have hc : P.coroot' (e i) (Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x) =
      (((G.cartanMatrix *ᵥ x) i : ℤ) : R) := by
    rw [Fintype.linearCombination_apply, map_sum, mulVec_apply_eq_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, RootPairing.root_coroot'_eq_pairing, zsmul_eq_mul, Int.cast_mul, hA,
      ← b.algebraMap_cartanMatrixIn_apply ℤ, mul_comm]
    rfl
  rw [RootPairing.reflection_apply, hc, G.reflection_eq_sub_single_mulVec hi, map_sub,
    Fintype.linearCombination_apply_single, Int.cast_smul_eq_zsmul]

/-- **A sink-admissible word acts as an element of the Weyl group.** Under `x ↦ ∑ xᵢ αᵢ` the
reflections of `G` along `l`, starting at the head, become the product of the corresponding simple
reflections. The list is reversed because the head of a product acts last. -/
theorem wordProd_smul_linearCombination_root (h : G.IsCrystallographic)
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i)) {l : List V}
    (hl : Quiver.IsSinkAdmissible G.toQuiver l) (x : V → ℤ) :
    wordProd P b (l.map e).reverse • Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x =
      Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) (G.reflectionList l x) := by
  induction l generalizing G x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := Quiver.isSinkAdmissible_cons.mp hl
    rw [← toQuiver_reflectAt] at ht
    rw [List.map_cons, List.reverse_cons, wordProd_append, wordProd_cons, wordProd_nil, mul_one,
      mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      reflection_linearCombination_root hA hi, ih (h.reflectAt i)
        (by simpa only [h.cartanMatrix_reflectAt] using hA) ht, reflectionList_cons,
      LinearEquiv.trans_apply]

namespace IsCrystallographic

variable [CharZero R]

/-- Every branch gives a positive root, even if the graph has loops or oriented cycles. -/
theorem exists_mem_posRoots_of_mem_branchSystem (h : G.IsCrystallographic)
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i)) {x : V → ℤ}
    (hx : x ∈ G.branchSystem) :
    ∃ k ∈ posRoots P b,
      P.root k = Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x := by
  obtain ⟨hx, l, hl, i, hi⟩ := G.mem_branchSystem_iff.mp hx
  have hw := wordProd_smul_linearCombination_root h hA hl x
  rw [hi, Fintype.linearCombination_apply_single, one_smul, ← eq_inv_smul_iff,
    P.weylGroup_apply_root] at hw
  exact ⟨_, mem_posRoots_of_nonneg hx hw.symm, hw.symm⟩

/-- **A crystallographic branch system is finite** if its Cartan matrix belongs to a base of a
finite root pairing. -/
theorem finite_branchSystem_of_base [Finite ι] (h : G.IsCrystallographic)
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i)) : G.branchSystem.Finite := by
  refine Set.Finite.of_finite_image (((posRoots_finite P b).image P.root).subset ?_)
    (injective_linearCombination_root (b := b) (e := e)).injOn
  rintro _ ⟨x, hx, rfl⟩
  exact h.exists_mem_posRoots_of_mem_branchSystem hA hx

variable [IsDomain R] [Finite ι] [P.IsRootSystem]

/-- Some sink-admissible word carries the coordinate vector of a given root to a simple vector. -/
private theorem exists_reflectionList_eq_single (h : G.IsCrystallographic)
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i))
    (hloop : ∀ i, G.label i i = [0, 0]) {x : V → ℤ} {k : ι}
    (hk : P.root k = Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x) :
    ∃ l : List V, Quiver.IsSinkAdmissible G.toQuiver l ∧
      ∃ i, G.reflectionList l x = Pi.single i 1 := by
  let _ := G.toQuiver
  have := b.isReduced
  have hft : IsFiniteType G.cartanMatrix := by
    rw [show G.cartanMatrix = b.cartanMatrixᵀ.submatrix e e from Matrix.ext hA]
    exact (isFiniteType_cartanMatrix b).transpose.submatrix e.injective
  obtain ⟨l, hnd, hall, hl⟩ :=
    (isAcyclic_toQuiver_of_isFiniteType hloop hft).exists_isSinkAdmissible
  have hret := Quiver.reflectList_eq_self G.toQuiver hnd hall
  have hnd' : (l.map e).reverse.Nodup := List.nodup_reverse.mpr (hnd.map e.injective)
  have hall' (i : b.support) : i ∈ (l.map e).reverse := by
    rw [List.mem_reverse, List.mem_map]
    exact ⟨e.symm i, hall _, e.apply_symm_apply i⟩
  -- After `n` passes through `l` the root is positive, and one more pass makes it negative.
  obtain ⟨n, -, hn⟩ := exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions b
    (fun _ hy ↦ (wordProd_smul_eq_self_iff_eq_zero b hnd' hall').mp hy) k
  obtain ⟨hpos, hneg⟩ := (mem_inversions P b _ _).mp hn
  -- During this last pass a prefix of `l` makes the root simple.
  obtain ⟨j, hj, hs, -⟩ := P.exists_wordProd_drop_apply_eq_and_wordProd_eraseIdx_eq_mul_ofIdx
    b hpos _ hneg
  rw [List.length_reverse, List.length_map] at hj
  set r := l.length - (j + 1)
  have hdrop : (l.map e).reverse.drop (j + 1) = ((l.take r).map e).reverse := by
    rw [List.drop_reverse, List.length_map, List.map_take]
  have hadm : Quiver.IsSinkAdmissible G.toQuiver ((List.replicate n l).flatten ++ l.take r) :=
    Quiver.isSinkAdmissible_append.mpr ⟨hl.flatten_replicate hret n, by
      rw [Quiver.reflectList_flatten_replicate hret n]
      exact (Quiver.isSinkAdmissible_append.mp (by rwa [List.take_append_drop])).1⟩
  have hpow (m : ℕ) : wordProd P b ((List.replicate m l).flatten.map e).reverse =
      wordProd P b (l.map e).reverse ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.reverse_append,
        wordProd_append, ih, pow_succ]
  refine ⟨_, hadm, e.symm ((l.map e).reverse[j]'(by simpa using hj)), ?_⟩
  apply injective_linearCombination_root (b := b) (e := e)
  rw [← wordProd_smul_linearCombination_root h hA hadm, ← hk, List.map_append, List.reverse_append,
    wordProd_append, hpow, ← hdrop, mul_smul, P.weylGroup_apply_root, P.weylGroup_apply_root, hs]
  simp [Fintype.linearCombination_apply_single]

/-- **The branches of a crystallographic graph are the positive roots.** A vector `x` is a branch
of a loopless crystallographic graph `G` exactly when `∑ xᵢ αᵢ` is a positive root for a base whose
Cartan matrix is the transpose of that of `G`. Looplessness is needed: a vertex with a loop is never
a sink, so an arrow labeled `[1, 1, 1]` into such a vertex leaves only the two simple vectors as
branches. -/
theorem mem_branchSystem_iff (h : G.IsCrystallographic)
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i))
    (hloop : ∀ i, G.label i i = [0, 0]) {x : V → ℤ} :
    x ∈ G.branchSystem ↔ ∃ k ∈ posRoots P b,
      P.root k = Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) x := by
  refine ⟨h.exists_mem_posRoots_of_mem_branchSystem hA, fun ⟨k, hk, hx⟩ ↦
    G.mem_branchSystem_iff.mpr ⟨?_, exists_reflectionList_eq_single h hA hloop hx⟩⟩
  obtain ⟨y, hy, hyk⟩ := exists_nonneg_linearCombination_root_eq (e := e) hk
  rwa [← injective_linearCombination_root (hyk.trans hx)]

/-- The map `x ↦ ∑ xᵢ αᵢ` carries the branch system onto the set of positive roots. -/
theorem image_branchSystem (h : G.IsCrystallographic)
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i))
    (hloop : ∀ i, G.label i i = [0, 0]) :
    Fintype.linearCombination ℤ (fun i ↦ P.root (e i)) '' G.branchSystem =
      P.root '' posRoots P b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h.exists_mem_posRoots_of_mem_branchSystem hA hx
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, -, hx⟩ := exists_nonneg_linearCombination_root_eq (e := e) hk
    exact ⟨x, (h.mem_branchSystem_iff hA hloop).mpr ⟨k, hk, hx.symm⟩, hx⟩

/-- A loopless crystallographic graph has as many branches as there are positive roots. -/
theorem ncard_branchSystem (h : G.IsCrystallographic)
    (hA : ∀ i j, G.cartanMatrix i j = b.cartanMatrix (e j) (e i))
    (hloop : ∀ i, G.label i i = [0, 0]) :
    G.branchSystem.ncard = (posRoots P b).ncard := by
  rw [← Set.ncard_image_of_injective _ (injective_linearCombination_root (b := b) (e := e)),
    h.image_branchSystem hA hloop, Set.ncard_image_of_injective _ P.root.injective]

end IsCrystallographic

end TauCeti.DimensionSequence.LabeledGraph
