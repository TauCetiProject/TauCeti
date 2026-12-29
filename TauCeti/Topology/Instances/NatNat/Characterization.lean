/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.InductiveDimension.Pi
import TauCeti.Topology.MetricSpace.Polish.ZeroDimensional

/-!
# The Alexandrov–Urysohn characterization of Baire space

The Alexandrov–Urysohn theorem says that Baire space `ℕ → ℕ` is, up to homeomorphism, the only
nonempty zero-dimensional Polish space in which every compact set has empty interior
(`TauCeti.nonempty_homeomorph_baire_iff`). The direction producing a homeomorphism
(`TauCeti.nonempty_homeomorph_baire`) is the tool for recognizing concrete spaces, such as the
irrational numbers, as copies of Baire space.

The proof codes each point by a sequence of natural numbers. Fix a complete metric. In such a
space a nonempty clopen set is not compact, so it is the union of pairwise disjoint nonempty clopen
pieces `P 0, P 1, …` of mesh less than any given `ε > 0`
(`IsClopen.exists_nat_partition_of_not_isCompact`). Choosing such a partition of every nonempty
clopen set at every depth `n`, with `ε = 1 / (n + 1)`, the whole space is split, the piece number
`m 0` of it is split again, and so on: every sequence `m` determines a decreasing sequence of
nonempty clopen nodes whose diameters tend to `0`, and every point `x` lies in the nodes of exactly
one sequence, its code. By completeness every sequence is the code of a point, distinct points are
eventually separated by the shrinking nodes, and the code is locally constant in each coordinate.
Its inverse is continuous because the node of depth `n + 1` along `m` depends only on
`m 0, …, m n`.

## Main results

* `TauCeti.nonempty_homeomorph_baire`: a nonempty zero-dimensional Polish space in which every
  compact set has empty interior is homeomorphic to `ℕ → ℕ`.
* `TauCeti.nonempty_homeomorph_baire_iff`: the Alexandrov–Urysohn theorem, a space is homeomorphic
  to `ℕ → ℕ` if and only if it is a nonempty zero-dimensional Polish space in which every compact
  set has empty interior.

## References

* P. Alexandroff and P. Urysohn, *Über nulldimensionale Punktmengen*, Math. Ann. 98 (1928),
  89–106.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 7.7.
* A. Tserunyan, *Introduction to descriptive set theory*, lecture notes, Theorem 5.4.
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace TauCeti

section Coding

variable {X : Type*} (p : Set X → ℕ → ℕ → Set X)

/-- The index of the piece of `P` at depth `n` containing `x` (`0` if there is none, a value that
is never used). -/
private noncomputable def pieceIndex (P : Set X) (n : ℕ) (x : X) : ℕ :=
  sInf {i | x ∈ p P n i}

/-- The nodes along the sequence `m`: the node of depth `n + 1` is the piece number `m n` of the
node of depth `n`. -/
private def node (m : ℕ → ℕ) : ℕ → Set X
  | 0 => univ
  | n + 1 => p (node m n) n (m n)

/-- The nodes containing the point `x`. -/
private noncomputable def pointNode (x : X) : ℕ → Set X
  | 0 => univ
  | n + 1 => p (pointNode x n) n (pieceIndex p (pointNode x n) n x)

/-- The code of the point `x`: the indices of the pieces containing it. -/
private noncomputable def code (x : X) (n : ℕ) : ℕ :=
  pieceIndex p (pointNode p x n) n x

private theorem node_succ (m : ℕ → ℕ) (n : ℕ) : node p m (n + 1) = p (node p m n) n (m n) :=
  rfl

private theorem pointNode_succ (x : X) (n : ℕ) :
    pointNode p x (n + 1) = p (pointNode p x n) n (pieceIndex p (pointNode p x n) n x) :=
  rfl

private theorem node_code (x : X) : node p (code p x) = pointNode p x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [node_succ, pointNode_succ, ih, code]

/-- The node of depth `n` along `m` depends only on `m 0, …, m (n - 1)`. -/
private theorem node_congr {m m' : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, m k = m' k) :
    node p m n = node p m' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [node_succ, node_succ, ih fun k hk => h k (hk.trans n.lt_succ_self), h n n.lt_succ_self]

variable [MetricSpace X]

/-- `p` splits every nonempty clopen set `P` at every depth `n` into pairwise disjoint nonempty
clopen pieces `p P n i` covering `P`, any two points of each of which are at distance less than
`1 / (n + 1)`. -/
private structure IsSplitting : Prop where
  isClopen {P : Set X} : IsClopen P → P.Nonempty → ∀ n i, IsClopen (p P n i)
  nonempty {P : Set X} : IsClopen P → P.Nonempty → ∀ n i, (p P n i).Nonempty
  disjoint {P : Set X} : IsClopen P → P.Nonempty → ∀ n, Pairwise (Disjoint on p P n)
  iUnion_eq {P : Set X} : IsClopen P → P.Nonempty → ∀ n, ⋃ i, p P n i = P
  dist_lt {P : Set X} : IsClopen P → P.Nonempty → ∀ n i, ∀ x ∈ p P n i, ∀ y ∈ p P n i,
    dist x y < 1 / ((n : ℝ) + 1)

variable {p}

/-- Each piece of a nonempty clopen set lies in it. -/
private theorem IsSplitting.subset (hp : IsSplitting p) {P : Set X} (hP : IsClopen P)
    (hne : P.Nonempty) (n i : ℕ) : p P n i ⊆ P :=
  (subset_iUnion (p P n) i).trans (hp.iUnion_eq hP hne n).subset

private theorem IsSplitting.pieceIndex_eq (hp : IsSplitting p) {P : Set X} (hP : IsClopen P)
    (hne : P.Nonempty) {n i : ℕ} {x : X} (hx : x ∈ p P n i) : pieceIndex p P n x = i := by
  have : {j | x ∈ p P n j} = {i} := by
    ext j
    refine ⟨fun hj => ?_, fun hj => (mem_singleton_iff.1 hj) ▸ hx⟩
    by_contra hji
    exact disjoint_left.1 (hp.disjoint hP hne n hji) hj hx
  rw [pieceIndex, this, csInf_singleton]

private theorem IsSplitting.isClopen_node (hp : IsSplitting p) [Nonempty X] (m : ℕ → ℕ)
    (n : ℕ) : IsClopen (node p m n) ∧ (node p m n).Nonempty := by
  induction n with
  | zero => exact ⟨isClopen_univ, univ_nonempty⟩
  | succ n ih => exact ⟨hp.isClopen ih.1 ih.2 n (m n), hp.nonempty ih.1 ih.2 n (m n)⟩

/-- The nodes containing a point are clopen and nonempty. -/
private theorem IsSplitting.isClopen_pointNode (hp : IsSplitting p) (x : X) (n : ℕ) :
    IsClopen (pointNode p x n) ∧ (pointNode p x n).Nonempty :=
  have : Nonempty X := ⟨x⟩
  node_code p x ▸ hp.isClopen_node (code p x) n

private theorem IsSplitting.node_antitone (hp : IsSplitting p) [Nonempty X] (m : ℕ → ℕ) :
    Antitone (node p m) :=
  antitone_nat_of_succ_le fun n => by
    rw [node_succ]
    exact hp.subset (hp.isClopen_node m n).1 (hp.isClopen_node m n).2 n (m n)

private theorem IsSplitting.dist_lt_of_mem_node (hp : IsSplitting p) [Nonempty X] {m : ℕ → ℕ}
    {n : ℕ} {x y : X} (hx : x ∈ node p m (n + 1)) (hy : y ∈ node p m (n + 1)) :
    dist x y < 1 / ((n : ℝ) + 1) := by
  rw [node_succ] at hx hy
  exact hp.dist_lt (hp.isClopen_node m n).1 (hp.isClopen_node m n).2 n (m n) x hx y hy

private theorem IsSplitting.mem_pointNode (hp : IsSplitting p) (x : X) (n : ℕ) :
    x ∈ pointNode p x n := by
  induction n with
  | zero => exact mem_univ x
  | succ n ih =>
    obtain ⟨hcl, hne⟩ := hp.isClopen_pointNode x n
    rw [← hp.iUnion_eq hcl hne n] at ih
    obtain ⟨i, hi⟩ := mem_iUnion.1 ih
    rw [pointNode_succ, hp.pieceIndex_eq hcl hne hi]
    exact hi

private theorem IsSplitting.mem_node_code (hp : IsSplitting p) (x : X) (n : ℕ) :
    x ∈ node p (code p x) n :=
  node_code p x ▸ hp.mem_pointNode x n

/-- A point lying in the node of `x` at depth `n` has the same node at depth `n`. -/
private theorem IsSplitting.pointNode_eq_of_mem (hp : IsSplitting p) {x y : X} {n : ℕ}
    (h : y ∈ pointNode p x n) : pointNode p y n = pointNode p x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hcl, hne⟩ := hp.isClopen_pointNode x n
    rw [pointNode_succ] at h
    rw [pointNode_succ, pointNode_succ, ih (hp.subset hcl hne n _ h), hp.pieceIndex_eq hcl hne h]

private theorem IsSplitting.code_eq_of_mem (hp : IsSplitting p) {x y : X} {n : ℕ}
    (h : y ∈ pointNode p x (n + 1)) : code p y n = code p x n := by
  obtain ⟨hcl, hne⟩ := hp.isClopen_pointNode x n
  rw [pointNode_succ] at h
  rw [code, code, hp.pointNode_eq_of_mem (hp.subset hcl hne n _ h), hp.pieceIndex_eq hcl hne h]

private theorem IsSplitting.continuous_code (hp : IsSplitting p) : Continuous (code p) := by
  refine continuous_pi fun n => continuous_iff_continuousAt.2 fun x => ?_
  have hopen : IsOpen (pointNode p x (n + 1)) := (hp.isClopen_pointNode x (n + 1)).1.isOpen
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hopen.mem_nhds (hp.mem_pointNode x _)] with y hy using hp.code_eq_of_mem hy

private theorem IsSplitting.code_injective (hp : IsSplitting p) : Injective (code p) := by
  intro x y hxy
  have : Nonempty X := ⟨x⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hy := hp.mem_node_code y (n + 1)
  rw [← hxy] at hy
  exact ((hp.dist_lt_of_mem_node (hp.mem_node_code x (n + 1)) hy).trans hn).le

/-- In a complete space, every sequence is the code of a point: the nodes along it are nonempty,
closed, decreasing and shrinking. -/
private theorem IsSplitting.code_surjective [CompleteSpace X] [Nonempty X] (hp : IsSplitting p) :
    Surjective (code p) := by
  intro m
  choose x hx using fun n => (hp.isClopen_node m n).2
  have hcauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n + 1, fun k hk =>
      (hp.dist_lt_of_mem_node (hp.node_antitone m hk (hx k)) (hx (n + 1))).trans hn⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzm : ∀ n, z ∈ node p m n := fun n =>
    (hp.isClopen_node m n).1.isClosed.mem_of_tendsto hz
      (eventually_atTop.2 ⟨n, fun k hk => hp.node_antitone m hk (hx k)⟩)
  -- The point `z` lies in piece number `m n` at each depth `n`, so its nodes are those along `m`.
  have hidx : ∀ n, pieceIndex p (node p m n) n z = m n := fun n => by
    obtain ⟨hcl, hne⟩ := hp.isClopen_node m n
    exact hp.pieceIndex_eq hcl hne (node_succ p m n ▸ hzm (n + 1))
  have hpn : ∀ n, pointNode p z n = node p m n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pointNode_succ, ih, hidx, node_succ]
  exact ⟨z, funext fun n => by rw [code, hpn, hidx]⟩

/-- A nonempty complete metric space with a splitting rule `p` is homeomorphic to Baire space,
through the coding map. -/
private theorem IsSplitting.nonempty_homeomorph [CompleteSpace X] [Nonempty X]
    (hp : IsSplitting p) : Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  have hbij : Bijective (code p) := ⟨hp.code_injective, hp.code_surjective⟩
  refine ⟨⟨Equiv.ofBijective _ hbij, hp.continuous_code, ?_⟩⟩
  rw [Equiv.invFun_as_coe]
  -- The point with code `m` lies in the node of depth `n + 1` along `m`, which only depends on
  -- `m 0, …, m n` and has mesh less than `1 / (n + 1)`.
  have hmem : ∀ m n, (Equiv.ofBijective _ hbij).symm m ∈ node p m n := fun m n => by
    simpa only [Equiv.ofBijective_apply_symm_apply] using
      hp.mem_node_code ((Equiv.ofBijective _ hbij).symm m) n
  refine continuous_iff_continuousAt.2 fun m => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [(PiNat.isOpen_cylinder _ m (n + 1)).mem_nhds (PiNat.self_mem_cylinder m (n + 1))]
    with m' hm'
  have hnode : node p m' (n + 1) = node p m (n + 1) :=
    node_congr p fun k hk => PiNat.mem_cylinder_iff.1 hm' k hk
  exact (hp.dist_lt_of_mem_node (hnode ▸ hmem m' (n + 1)) (hmem m (n + 1))).trans hn

end Coding

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty zero-dimensional Polish space in which every compact set has empty interior is
homeomorphic to Baire space `ℕ → ℕ`. -/
theorem nonempty_homeomorph_baire [Nonempty X] [PolishSpace X] [ZeroDimensionalSpace X]
    (h : ∀ K : Set X, IsCompact K → interior K = ∅) : Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  let := upgradeIsCompletelyMetrizable X
  -- A nonempty clopen set is its own interior, so it is not compact; split it at every depth.
  have hnc : ∀ P : Set X, IsClopen P → P.Nonempty → ¬IsCompact P := fun P hP hne hc =>
    hne.ne_empty (hP.isOpen.interior_eq ▸ h P hc)
  choose! q hq using fun (P : Set X) (n : ℕ) (hP : IsClopen P ∧ P.Nonempty) =>
    hP.1.exists_nat_partition_of_not_isCompact (hnc P hP.1 hP.2) (Nat.one_div_pos_of_nat (n := n))
  exact IsSplitting.nonempty_homeomorph (p := q)
    { isClopen := fun {P} hP hne n => (hq P n ⟨hP, hne⟩).1
      nonempty := fun {P} hP hne n => (hq P n ⟨hP, hne⟩).2.1
      disjoint := fun {P} hP hne n => (hq P n ⟨hP, hne⟩).2.2.1
      iUnion_eq := fun {P} hP hne n => (hq P n ⟨hP, hne⟩).2.2.2.1
      dist_lt := fun {P} hP hne n => (hq P n ⟨hP, hne⟩).2.2.2.2 }

/-- **The Alexandrov–Urysohn theorem**: a topological space is homeomorphic to Baire space
`ℕ → ℕ` if and only if it is a nonempty zero-dimensional Polish space in which every compact set
has empty interior. -/
theorem nonempty_homeomorph_baire_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ (ℕ → ℕ)) ↔
      Nonempty X ∧ PolishSpace X ∧ ZeroDimensionalSpace X ∧
        ∀ K : Set X, IsCompact K → interior K = ∅ := by
  refine ⟨fun ⟨e⟩ => ⟨⟨e.symm fun _ => 0⟩, e.isClosedEmbedding.polishSpace, ?_, fun K hK => ?_⟩,
    fun ⟨_, _, _, h⟩ => nonempty_homeomorph_baire h⟩
  · exact zeroDimensionalSpace_def.2
      (e.isInducing.hasSmallInductiveDimensionLT (zeroDimensionalSpace_def.1 inferInstance))
  · rw [← image_eq_empty (f := e), e.image_interior]
    exact (hK.image e.continuous).interior_eq_empty_pi

end TauCeti
