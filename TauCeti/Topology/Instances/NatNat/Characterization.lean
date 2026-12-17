/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.InductiveDimension.Functions
import TauCeti.Topology.InductiveDimension.Pi
import TauCeti.Topology.MetricSpace.Polish.ZeroDimensional

/-!
# The Alexandrov–Urysohn characterization of Baire space

The Alexandrov–Urysohn theorem says that Baire space `ℕ → ℕ` is, up to homeomorphism, the only
nonempty zero-dimensional Polish space in which every compact set has empty interior
(`TauCeti.nonempty_homeomorph_baire_iff`). The direction producing a homeomorphism is
`TauCeti.nonempty_homeomorph_baire`, all of whose hypotheses but the one on compact sets are type
classes. It is the tool for recognizing concrete spaces, such as the irrational numbers, as copies
of Baire space. That Baire space itself has the property on compact sets is
`PiNat.interior_eq_empty_of_isCompact`, stated for `ℕ → E` with `E` infinite and discrete.

The proof codes each point by a sequence of natural numbers. Fix a complete metric. A nonempty
clopen set `U` is not compact, since its interior is `U` itself; being complete, it is therefore
not totally bounded. Take a partition of the whole space into countably many clopen sets of
diameter less than a given `ε`, from `TauCeti.exists_continuous_nat_dist_lt`; when `ε` is small
enough, `U` meets infinitely many of its pieces, which we number `0, 1, 2, …` in increasing order.
This gives a continuous map `σ` to `ℕ` which takes every value on `U` and whose fibres meet `U` in
sets of diameter less than `ε`. Starting from the whole space, a point `x` follows the sets
`U ∩ σ ⁻¹' {σ x}`, with `ε = (1 / 2) ^ n` at depth `n`, and its code records the values `σ x`
along the way. The code is locally constant in each coordinate, hence continuous. Two points with
the same code are arbitrarily close, so the code is injective. Every sequence is the code of a
point, the limit of the Cauchy sequence of points chosen in the sets it prescribes. Finally points
whose codes agree on a long initial segment are close, so the inverse is continuous.

## Main results

* `PiNat.interior_eq_empty_of_isCompact`: for an infinite discrete `E`, every compact subset of
  `ℕ → E` has empty interior.
* `TauCeti.nonempty_homeomorph_baire`: a nonempty zero-dimensional Polish space in which every
  compact set has empty interior is homeomorphic to `ℕ → ℕ`.
* `TauCeti.nonempty_homeomorph_baire_iff`: the Alexandrov–Urysohn theorem, a space is
  homeomorphic to `ℕ → ℕ` if and only if it is a nonempty zero-dimensional Polish space in which
  every compact set has empty interior.

## References

* P. Alexandroff and P. Urysohn, *Über nulldimensionale Punktmengen*, Math. Ann. 98 (1928),
  89–106.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 7.7.
* A. Tserunyan, *Introduction to descriptive set theory*, lecture notes, Theorem 5.4.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace

namespace PiNat

/-- **Compact subsets of Baire space have empty interior.** For an infinite discrete space `E`,
every compact subset of `ℕ → E` has empty interior. In particular this holds in Baire space
`ℕ → ℕ`. -/
theorem interior_eq_empty_of_isCompact {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    [Infinite E] {K : Set (ℕ → E)} (hK : IsCompact K) : interior K = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨_, ⟨z, n, rfl⟩, hxz, hzK⟩ :=
    (isTopologicalBasis_cylinders (E := fun _ => E)).mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  rw [mem_cylinder_iff_eq] at hxz
  -- Changing the `n`-th coordinate of `x` arbitrarily stays in `cylinder x n ⊆ K`.
  refine infinite_univ (α := E) ((hK.image (continuous_apply n)).finite_of_discrete.subset
    fun e _ => ⟨update x n e, hzK ?_, by simp⟩)
  rw [← hxz]
  exact fun i hi => update_of_ne hi.ne _ _

end PiNat

namespace TauCeti

section Coding

variable {X : Type*} [MetricSpace X]

/-- The map `σ` splits `U` at depth `n`: it is continuous, takes every value on `U`, and any two
points of `U` with the same value are at distance less than `(1 / 2) ^ n`. -/
private def IsSplit (U : Set X) (n : ℕ) (σ : X → ℕ) : Prop :=
  Continuous σ ∧ (∀ i, ∃ x ∈ U, σ x = i) ∧
    ∀ x ∈ U, ∀ y ∈ U, σ x = σ y → dist x y < (1 / 2) ^ n

open Classical in
/-- A chosen map splitting `U` at depth `n` (the constant map `0` if there is none, a value that
is never used). -/
private noncomputable def split (U : Set X) (n : ℕ) : X → ℕ :=
  if h : ∃ σ, IsSplit U n σ then h.choose else fun _ => 0

/-- The `i`-th piece of `U` at depth `n`: the points of `U` at which the chosen split takes the
value `i`. -/
private def child (U : Set X) (n i : ℕ) : Set X :=
  {x ∈ U | split U n x = i}

/-- The sets prescribed by the sequence `y`. -/
private noncomputable def node (y : ℕ → ℕ) : ℕ → Set X
  | 0 => univ
  | n + 1 => child (node y n) n (y n)

/-- The sets followed by the point `x`. -/
private noncomputable def pointNode (x : X) : ℕ → Set X
  | 0 => univ
  | n + 1 => child (pointNode x n) n (split (pointNode x n) n x)

/-- The code of the point `x`: the indices of the pieces it follows. -/
private noncomputable def code (x : X) (n : ℕ) : ℕ :=
  split (pointNode x n) n x

private theorem node_code (x : X) : node (code x) = pointNode x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [node, pointNode, code, ih]

private theorem mem_node_code (x : X) (n : ℕ) : x ∈ node (code x) n := by
  rw [node_code]
  induction n with
  | zero => exact mem_univ x
  | succ n ih => exact ⟨ih, rfl⟩

/-- A point lying in the set prescribed by `y` at depth `n` follows the same sets up to depth
`n`. -/
private theorem pointNode_eq_of_mem {x : X} {y : ℕ → ℕ} {n : ℕ} (h : x ∈ node y n) :
    pointNode x n = node y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := h
    simp only [pointNode, node, ih h₁, h₂]

private theorem code_eq_of_mem {x : X} {y : ℕ → ℕ} {n : ℕ} (h : x ∈ node y (n + 1)) :
    code x n = y n := by
  rw [code, pointNode_eq_of_mem h.1]
  exact h.2

/-- The set prescribed by `y` at depth `n` depends only on the first `n` terms of `y`. -/
private theorem node_eq_of_mem_cylinder {y y' : ℕ → ℕ} {n : ℕ} (h : y' ∈ PiNat.cylinder y n) :
    node y' n = (node y n : Set X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [node, ih fun i hi => h i (hi.trans n.lt_succ_self), h n n.lt_succ_self]

private theorem node_antitone (y : ℕ → ℕ) : Antitone (node y : ℕ → Set X) :=
  antitone_nat_of_succ_le fun _ _ hx => hx.1

/-- Every nonempty clopen set can be split at every depth. -/
private def CanSplit (X : Type*) [MetricSpace X] : Prop :=
  ∀ U : Set X, IsClopen U → U.Nonempty → ∀ n, ∃ σ, IsSplit U n σ

private theorem isSplit_split (hsplit : CanSplit X) {U : Set X} (hU : IsClopen U)
    (hne : U.Nonempty) (n : ℕ) : IsSplit U n (split U n) := by
  have h := hsplit U hU hne n
  simp only [split, h, ↓reduceDIte]
  exact h.choose_spec

private theorem isClopen_node_and_nonempty [Nonempty X] (hsplit : CanSplit X) (y : ℕ → ℕ)
    (n : ℕ) :
    IsClopen (node y n : Set X) ∧ (node y n : Set X).Nonempty := by
  induction n with
  | zero => exact ⟨isClopen_univ, univ_nonempty⟩
  | succ n ih =>
    obtain ⟨hcont, hsurj, -⟩ := isSplit_split hsplit ih.1 ih.2 n
    obtain ⟨x, hx, hxy⟩ := hsurj (y n)
    exact ⟨ih.1.inter ((isClopen_discrete {y n}).preimage hcont), x, hx, hxy⟩

private theorem dist_lt_of_mem_node [Nonempty X] (hsplit : CanSplit X) {y : ℕ → ℕ} {n : ℕ}
    {x x' : X} (hx : x ∈ node y (n + 1)) (hx' : x' ∈ node y (n + 1)) : dist x x' < (1 / 2) ^ n :=
  have h := isClopen_node_and_nonempty hsplit y n
  (isSplit_split hsplit h.1 h.2 n).2.2 x hx.1 x' hx'.1 (hx.2.trans hx'.2.symm)

/-- If every nonempty clopen set can be split at every depth, the coding map is a homeomorphism
onto Baire space. -/
private theorem nonempty_homeomorph_baire_of_canSplit [CompleteSpace X] [Nonempty X]
    (hsplit : CanSplit X) :
    Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  have hsmall : ∀ ε > 0, ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε := fun ε hε =>
    exists_pow_lt_of_lt_one hε (by norm_num)
  -- Each coordinate of the code is constant on the clopen set the point has reached.
  have hcont : Continuous (code : X → ℕ → ℕ) := by
    refine continuous_pi fun n => continuous_iff_continuousAt.2 fun x => ?_
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(isClopen_node_and_nonempty hsplit (code x) (n + 1)).1.isOpen.mem_nhds
      (mem_node_code x (n + 1))] with x' hx' using code_eq_of_mem hx'
  -- Points with the same code lie in common sets of arbitrarily small diameter.
  have hinj : Injective (code : X → ℕ → ℕ) := fun x x' h => eq_of_forall_dist_le fun ε hε => by
    obtain ⟨n, hn⟩ := hsmall ε hε
    have hx' := mem_node_code x' (n + 1)
    rw [← h] at hx'
    exact (dist_lt_of_mem_node hsplit (mem_node_code x (n + 1)) hx' |>.trans hn).le
  -- Points chosen along the sets prescribed by `y` converge to a point with code `y`.
  have hsurj : Surjective (code : X → ℕ → ℕ) := fun y => by
    choose p hp using fun n => (isClopen_node_and_nonempty hsplit y (n + 1)).2
    have hcauchy : CauchySeq p := cauchySeq_of_le_geometric_two (C := 2) fun n => by
      refine (dist_lt_of_mem_node hsplit (hp n) (node_antitone y (Nat.succ_le_succ n.le_succ)
        (hp (n + 1)))).le.trans_eq ?_
      simp [div_eq_mul_inv]
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨z, funext fun n => code_eq_of_mem ?_⟩
    exact (isClopen_node_and_nonempty hsplit y (n + 1)).1.isClosed.mem_of_tendsto hz
      (eventually_atTop.2 ⟨n, fun m hm => node_antitone y (Nat.succ_le_succ hm) (hp m)⟩)
  -- Sequences agreeing on a long initial segment prescribe the same small set.
  obtain ⟨e, he⟩ : ∃ e : X ≃ (ℕ → ℕ), ⇑e = code := ⟨.ofBijective _ ⟨hinj, hsurj⟩, rfl⟩
  have hsymm : Continuous e.symm := continuous_iff_continuousAt.2 fun y =>
    Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨n, hn⟩ := hsmall ε hε
      filter_upwards [(PiNat.isOpen_cylinder (E := fun _ => ℕ) y (n + 1)).mem_nhds
        (PiNat.self_mem_cylinder _ _)] with y' hy'
      have hmem : ∀ y'' : ℕ → ℕ, e.symm y'' ∈ node y'' (n + 1) := fun y'' => by
        have h := mem_node_code (e.symm y'') (n + 1)
        rwa [← he, e.apply_symm_apply] at h
      have h' := hmem y'
      rw [node_eq_of_mem_cylinder hy'] at h'
      exact (dist_lt_of_mem_node hsplit h' (hmem y)).trans hn
  rw [← he] at hcont
  exact ⟨⟨e, hcont, hsymm⟩⟩

/-- In a complete second countable zero-dimensional metric space in which every compact set has
empty interior, every nonempty clopen set can be split at every depth. -/
private theorem canSplit [CompleteSpace X] [SecondCountableTopology X]
    [ZeroDimensionalSpace X] (h : ∀ K : Set X, IsCompact K → interior K = ∅) : CanSplit X := by
  classical
  intro U hU hne n
  -- `U` is complete and not compact, so it is not totally bounded.
  have hnc : ¬TotallyBounded U := fun htb => hne.ne_empty <| by
    simpa [hU.isOpen.interior_eq] using h U (htb.isCompact_of_isClosed hU.isClosed)
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ t : Set X, t.Finite → ¬U ⊆ ⋃ y ∈ t, ball y δ := by
    simpa [Metric.totallyBounded_iff] using hnc
  obtain ⟨c, hc, hcd⟩ := exists_continuous_nat_dist_lt (X := X)
    (lt_min hδ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n))
  -- Pieces of diameter less than `δ` cannot cover `U` when finitely many meet it.
  have : Nonempty X := ⟨hne.some⟩
  have hinf : (c '' U).Infinite := fun hfin => by
    choose! r hcr using fun j (hj : j ∈ c '' U) => hj.imp fun _ => And.right
    refine hδU (r '' (c '' U)) (hfin.image r) fun x hx => mem_iUnion₂.2
      ⟨r (c x), mem_image_of_mem _ (mem_image_of_mem _ hx), mem_ball.2 ?_⟩
    exact (hcd x _ (hcr _ (mem_image_of_mem _ hx)).symm).trans_le (min_le_left _ _)
  -- Number the pieces meeting `U` in increasing order.
  refine ⟨fun x => Nat.count (· ∈ c '' U) (c x), (continuous_of_discreteTopology
    (f := Nat.count (· ∈ c '' U))).comp hc,
    fun i => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨x, hx, hcx⟩ := Nat.nth_mem_of_infinite (p := (· ∈ c '' U)) hinf i
    refine ⟨x, hx, ?_⟩
    beta_reduce
    rw [hcx, Nat.count_nth_of_infinite (p := (· ∈ c '' U)) hinf]
  · have hcxy : c x = c y := by
      rw [← Nat.nth_count (p := (· ∈ c '' U)) (mem_image_of_mem c hx), show Nat.count _ (c x) = _
        from hxy,
        Nat.nth_count (mem_image_of_mem c hy)]
    exact (hcd x y hcxy).trans_le (min_le_right _ _)

end Coding

/-- **Alexandrov–Urysohn**: a nonempty zero-dimensional Polish space in which every compact set
has empty interior is homeomorphic to Baire space `ℕ → ℕ`. -/
theorem nonempty_homeomorph_baire {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [ZeroDimensionalSpace X] [Nonempty X] (h : ∀ K : Set X, IsCompact K → interior K = ∅) :
    Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  let := upgradeIsCompletelyMetrizable X
  exact nonempty_homeomorph_baire_of_canSplit (canSplit h)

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
    exact PiNat.interior_eq_empty_of_isCompact (hK.image e.continuous)

end TauCeti
