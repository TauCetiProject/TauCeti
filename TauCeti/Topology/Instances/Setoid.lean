/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Data.Setoid.Finite

/-!
# The space of equivalence relations

An equivalence relation `p` on `α` is recorded by its Boolean relation matrix
`Setoid.relMatrix p : α → α → Bool`, whose entry at `(a, b)` says whether `p a b`. The matrix
determines `p`, so `Setoid α` carries the topology induced from the product topology on
`α → α → Bool`: a sequence of relations converges exactly when each pair of labels is eventually
related, or eventually unrelated, as it is in the limit (`Setoid.tendsto_nhds_iff`).

Failure of reflexivity, symmetry or transitivity is witnessed on at most three labels, so the
matrices of equivalence relations form a closed set (`Setoid.isClosed_range_relMatrix`).
Hence `Setoid α` is compact Hausdorff, metrizable and second countable for countable `α`, and
discrete for finite `α`. Pulling back along any map is continuous (`Setoid.continuous_comap`).

For partitions of `ℕ`, the *cylinders* `Setoid.finCylinders` are the events that the
restriction `Setoid.comap Fin.val` to the first `n` labels is a given partition of `Fin n`.
They are nonempty clopen sets forming a countable basis of the topology
(`Setoid.isTopologicalBasis_finCylinders`). A partition of `ℕ` is determined by its
restrictions, and every sequence of partitions of the initial segments that is compatible under
deleting the last label consists of the restrictions of exactly one partition of `ℕ`
(`Setoid.existsUnique_forall_comap_val_eq`). Every partition of an initial segment extends, by
Mathlib's `Setoid.comap_surjective`.

These are the spaces on which exchangeable random partitions are defined. The measurable
structure is in `TauCeti.MeasureTheory.Constructions.Setoid`.

## Main declarations

* `Setoid.relMatrix`: the Boolean relation matrix of an equivalence relation.
* `Setoid.isClosedEmbedding_relMatrix`: the matrix map is a closed embedding.
* `Setoid.nhds_eq`, `Setoid.tendsto_nhds_iff`: neighbourhoods are given by agreement on
  finitely many pairs.
* `Setoid.finCylinders`, `Setoid.isTopologicalBasis_finCylinders`,
  `Setoid.countable_finCylinders`: the cylinders of partitions of `ℕ` form a countable clopen
  basis.
* `Setoid.existsUnique_forall_comap_val_eq`: compatible restrictions glue to a unique partition.

## References

* J. Bertoin, *Random Fragmentation and Coagulation Processes*, Cambridge University Press,
  2006, Section 2.3, Lemmas 2.5 and 2.6.
-/

public section

open Filter Topology TopologicalSpace

namespace Setoid

variable {α β : Type*}

section Matrix

open Classical in
/-- The Boolean relation matrix of an equivalence relation: the entry at `(a, b)` is `true`
exactly when `p a b`. -/
noncomputable def relMatrix (p : Setoid α) (a b : α) : Bool :=
  decide (p a b)

/-- An entry of the relation matrix is `true` exactly when the labels are related. -/
@[simp]
theorem relMatrix_eq_true_iff (p : Setoid α) {a b : α} : p.relMatrix a b = true ↔ p a b := by
  simp [relMatrix]

/-- An entry of the relation matrix is `false` exactly when the labels are unrelated. -/
@[simp]
theorem relMatrix_eq_false_iff (p : Setoid α) {a b : α} : p.relMatrix a b = false ↔ ¬p a b := by
  simp [relMatrix]

/-- Two equivalence relations have equal entries at `(a, b)` exactly when both or neither
relate `a` and `b`. -/
theorem relMatrix_eq_relMatrix_iff (p q : Setoid α) {a b : α} :
    p.relMatrix a b = q.relMatrix a b ↔ (p a b ↔ q a b) := by
  rw [Bool.eq_iff_iff, relMatrix_eq_true_iff, relMatrix_eq_true_iff]

/-- An equivalence relation is determined by its relation matrix. -/
theorem relMatrix_injective : Function.Injective (relMatrix : Setoid α → α → α → Bool) :=
  fun p q h => Setoid.ext fun a b => (relMatrix_eq_relMatrix_iff p q).1 (congrFun₂ h a b)

/-- The relation matrices of equivalence relations are the Boolean matrices that are reflexive,
symmetric and transitive. -/
theorem range_relMatrix :
    Set.range (relMatrix : Setoid α → α → α → Bool) =
      {m | (∀ a, m a a = true) ∧ (∀ a b, m a b = true → m b a = true) ∧
        ∀ a b c, m a b = true → m b c = true → m a c = true} := by
  ext m
  constructor
  · rintro ⟨p, rfl⟩
    simp only [Set.mem_ofPred_eq, relMatrix_eq_true_iff]
    exact ⟨p.refl', fun _ _ => p.symm', fun _ _ _ => p.trans'⟩
  · rintro ⟨hr, hs, ht⟩
    refine ⟨⟨fun a b => m a b = true, ⟨hr, hs _ _, ht _ _ _⟩⟩, ?_⟩
    ext a b
    rw [Bool.eq_iff_iff, relMatrix_eq_true_iff]
    exact Iff.rfl

end Matrix

/-- Equivalence relations carry the topology induced by their Boolean relation matrices from the
product topology on `α → α → Bool`, the topology of convergence on each pair of labels. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (Setoid α) :=
  .induced relMatrix inferInstance

/-- The relation matrix map is a topological embedding. -/
theorem isEmbedding_relMatrix : Topology.IsEmbedding (relMatrix : Setoid α → α → α → Bool) :=
  ⟨⟨rfl⟩, relMatrix_injective⟩

/-- The relation matrix map is continuous. -/
@[fun_prop]
theorem continuous_relMatrix : Continuous (relMatrix : Setoid α → α → α → Bool) :=
  isEmbedding_relMatrix.continuous

/-- The relation matrices of equivalence relations form a closed set: each of reflexivity,
symmetry and transitivity is checked on at most three labels at a time. -/
theorem isClosed_range_relMatrix : IsClosed (Set.range (relMatrix : Setoid α → α → α → Bool)) := by
  rw [range_relMatrix]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun a => ?_) (.inter (isClosed_iInter fun a => isClosed_iInter
    fun b => ?_) (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c => ?_))
  -- Each condition reads finitely many entries, which range over a discrete space.
  · exact (isClosed_discrete {x : Bool | x = true}).preimage
      (show Continuous fun m : α → α → Bool => m a a by fun_prop)
  · exact (isClosed_discrete {x : Bool × Bool | x.1 = true → x.2 = true}).preimage
      (show Continuous fun m : α → α → Bool => (m a b, m b a) by fun_prop)
  · exact (isClosed_discrete
      {x : Bool × Bool × Bool | x.1 = true → x.2.1 = true → x.2.2 = true}).preimage
      (show Continuous fun m : α → α → Bool => (m a b, m b c, m a c) by fun_prop)

/-- The relation matrix map is a closed embedding. -/
theorem isClosedEmbedding_relMatrix :
    Topology.IsClosedEmbedding (relMatrix : Setoid α → α → α → Bool) :=
  ⟨isEmbedding_relMatrix, isClosed_range_relMatrix⟩

instance : CompactSpace (Setoid α) :=
  isClosedEmbedding_relMatrix.compactSpace

instance : T2Space (Setoid α) :=
  isEmbedding_relMatrix.t2Space

instance [Countable α] : SecondCountableTopology (Setoid α) :=
  isEmbedding_relMatrix.secondCountableTopology

instance [Finite α] : DiscreteTopology (Setoid α) :=
  isEmbedding_relMatrix.discreteTopology

/-- The relations relating two given labels form a clopen set. -/
theorem isClopen_setOf_rel (a b : α) : IsClopen {p : Setoid α | p a b} := by
  have h : {p : Setoid α | p a b} = (fun p : Setoid α => p.relMatrix a b) ⁻¹' {true} := by
    ext p
    simp
  rw [h]
  exact (isClopen_discrete {true}).preimage (by fun_prop)

/-- The neighbourhood filter of an equivalence relation `p` is generated by the sets of relations
that agree with `p` on one pair of labels. -/
theorem nhds_eq (p : Setoid α) :
    𝓝 p = ⨅ (a : α) (b : α), 𝓟 {q : Setoid α | q a b ↔ p a b} := by
  simp only [nhds_induced, nhds_pi, Filter.pi, comap_iInf, comap_comap, Function.comp_def,
    Function.eval, nhds_discrete, comap_pure]
  refine iInf_congr fun a => iInf_congr fun b => ?_
  rw [comap_principal]
  congr 1
  ext q
  simp [relMatrix_eq_relMatrix_iff]

/-- A family of equivalence relations converges to `p` exactly when every pair of labels is
eventually related by the family if and only if it is related by `p`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → Setoid α} {p : Setoid α} :
    Tendsto f l (𝓝 p) ↔ ∀ a b, ∀ᶠ i in l, f i a b ↔ p a b := by
  simp [nhds_eq, tendsto_iInf, tendsto_principal]

/-- Pulling back an equivalence relation along a map is continuous. -/
@[fun_prop]
theorem continuous_comap (f : β → α) : Continuous (comap f : Setoid α → Setoid β) :=
  continuous_iff_continuousAt.2 fun p => tendsto_nhds_iff.2 fun a b =>
    tendsto_nhds_iff.1 (tendsto_id (x := 𝓝 p)) (f a) (f b)

/-! ### Cylinders of partitions of `ℕ` -/

/-- Restricting to the first `m` labels a partition already restricted to the first `n ≥ m`
labels gives its restriction to the first `m` labels. -/
@[simp]
theorem comap_castLE_comap_val {m n : ℕ} (h : m ≤ n) (r : Setoid ℕ) :
    comap (Fin.castLE h) (comap (Fin.val : Fin n → ℕ) r) = comap Fin.val r :=
  Setoid.ext fun _ _ => Iff.rfl

/-- Deleting the last label of the restriction to `n + 1` labels gives the restriction to `n`
labels. -/
@[simp]
theorem comap_castSucc_comap_val {n : ℕ} (r : Setoid ℕ) :
    comap Fin.castSucc (comap (Fin.val : Fin (n + 1) → ℕ) r) = comap Fin.val r :=
  Setoid.ext fun _ _ => Iff.rfl

/-- A partition of `ℕ` is determined by its restrictions to the initial segments. -/
theorem eq_of_forall_comap_val_eq {r r' : Setoid ℕ}
    (h : ∀ n, comap (Fin.val : Fin n → ℕ) r = comap Fin.val r') : r = r' := by
  ext a b
  have hab := (Setoid.ext_iff.1 (h (max a b + 1))) ⟨a, by omega⟩ ⟨b, by omega⟩
  simpa only [comap_rel] using hab

/-- The *cylinders* of partitions of `ℕ`: the events that the restriction to the first `n`
labels is a given partition of `Fin n`. -/
def finCylinders : Set (Set (Setoid ℕ)) :=
  {s | ∃ (n : ℕ) (p : Setoid (Fin n)), s = comap Fin.val ⁻¹' {p}}

/-- Membership in the cylinders unfolds to a level and a prescribed partition of it. -/
theorem mem_finCylinders {s : Set (Setoid ℕ)} :
    s ∈ finCylinders ↔ ∃ (n : ℕ) (p : Setoid (Fin n)), s = comap Fin.val ⁻¹' {p} :=
  Iff.rfl

/-- The event that the restriction to the first `n` labels is `p` is a cylinder. -/
theorem preimage_comap_val_mem_finCylinders {n : ℕ} (p : Setoid (Fin n)) :
    comap Fin.val ⁻¹' {p} ∈ finCylinders :=
  ⟨n, p, rfl⟩

/-- There are countably many cylinders. -/
theorem countable_finCylinders : finCylinders.Countable := by
  have h : finCylinders = ⋃ n : ℕ,
      Set.range fun p : Setoid (Fin n) => comap Fin.val ⁻¹' ({p} : Set (Setoid (Fin n))) := by
    ext s
    simp [mem_finCylinders, eq_comm]
  rw [h]
  exact Set.countable_iUnion fun n => Set.countable_range _

/-- Every cylinder is nonempty: a partition of `Fin n` extends to a partition of `ℕ`. -/
theorem nonempty_of_mem_finCylinders {s : Set (Setoid ℕ)} (hs : s ∈ finCylinders) :
    s.Nonempty := by
  obtain ⟨n, p, rfl⟩ := hs
  obtain ⟨r, hr⟩ := comap_surjective _ Fin.val_injective p
  exact ⟨r, hr⟩

/-- Every cylinder is clopen. -/
theorem isClopen_of_mem_finCylinders {s : Set (Setoid ℕ)} (hs : s ∈ finCylinders) :
    IsClopen s := by
  obtain ⟨n, p, rfl⟩ := hs
  exact (isClopen_discrete {p}).preimage (continuous_comap _)

/-- The neighbourhoods of a partition of `ℕ` are generated by the cylinders of its restrictions
to the initial segments. -/
theorem hasBasis_nhds_comap_val (r : Setoid ℕ) :
    (𝓝 r).HasBasis (fun _ : ℕ => True)
      fun n => comap (Fin.val : Fin n → ℕ) ⁻¹' {comap Fin.val r} := by
  have hb : (𝓝 r).HasBasis (fun t : Set (ℕ × ℕ) => t.Finite)
      fun t => ⋂ x ∈ t, {q : Setoid ℕ | q x.1 x.2 ↔ r x.1 x.2} := by
    rw [nhds_eq]
    simpa only [iInf_prod] using
      hasBasis_iInf_principal_finite fun x : ℕ × ℕ => {q : Setoid ℕ | q x.1 x.2 ↔ r x.1 x.2}
  refine hb.to_hasBasis (fun t ht => ?_) fun n _ => ⟨Set.Iio n ×ˢ Set.Iio n,
    (Set.finite_Iio n).prod (Set.finite_Iio n), fun q hq => ?_⟩
  · -- A finite set of pairs is read in the restriction to a long enough initial segment.
    obtain ⟨N, hN⟩ := (ht.image fun x => max x.1 x.2).bddAbove
    refine ⟨N + 1, trivial, fun q hq => ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro x hx
    have hxN : max x.1 x.2 ≤ N := hN ⟨x, hx, rfl⟩
    have h := Setoid.ext_iff.1 hq ⟨x.1, by omega⟩ ⟨x.2, by omega⟩
    simpa only [comap_rel] using h
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iio] at hq
    ext a b
    exact hq (a, b) ⟨a.isLt, b.isLt⟩

/-- **The cylinders form a basis** of the topology on partitions of `ℕ`. -/
theorem isTopologicalBasis_finCylinders : IsTopologicalBasis finCylinders := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => (isClopen_of_mem_finCylinders hs).2)
    fun r u hr hu => ?_
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_comap_val r).mem_iff.1 (hu.mem_nhds hr)
  exact ⟨_, preimage_comap_val_mem_finCylinders _, rfl, hn⟩

/-- **Compatible restrictions glue.** A sequence of partitions of the initial segments `Fin n`,
each obtained from the next by deleting the last label, consists of the restrictions of exactly
one partition of `ℕ`. -/
theorem existsUnique_forall_comap_val_eq {q : ∀ n, Setoid (Fin n)}
    (hq : ∀ n, comap Fin.castSucc (q (n + 1)) = q n) :
    ∃! r : Setoid ℕ, ∀ n, comap Fin.val r = q n := by
  refine existsUnique_of_exists_of_unique ?_ fun r r' hr hr' =>
    eq_of_forall_comap_val_eq fun n => (hr n).trans (hr' n).symm
  -- The cylinders of the `q n` are a decreasing sequence of nonempty closed sets.
  have hne : (⋂ n, comap Fin.val ⁻¹' {q n}).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n r hr => ?_)
      (fun n => nonempty_of_mem_finCylinders (preimage_comap_val_mem_finCylinders _))
      (isClopen_of_mem_finCylinders (preimage_comap_val_mem_finCylinders _)).1.isCompact
      fun n => (isClopen_of_mem_finCylinders (preimage_comap_val_mem_finCylinders _)).1
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hr ⊢
    rw [← hq, ← hr, comap_castSucc_comap_val]
  obtain ⟨r, hr⟩ := hne
  exact ⟨r, by simpa using hr⟩

end Setoid
