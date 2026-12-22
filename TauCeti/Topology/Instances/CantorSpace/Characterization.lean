/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Topology.Perfect

/-!
# Brouwer's characterization of Cantor space

Brouwer's theorem says that Cantor space `ℕ → Bool` is, up to homeomorphism, the only nonempty,
compact, metrizable, totally disconnected space without isolated points
(`TauCeti.nonempty_homeomorph_cantor_iff`). The direction producing a homeomorphism is stated
for nonempty compact Hausdorff second countable totally disconnected perfect spaces
(`TauCeti.nonempty_homeomorph_cantor`), all of whose hypotheses are type classes. It is the tool
for recognizing concrete spaces as copies of Cantor space.

In the real line, and more generally in a nontrivial densely ordered conditionally complete linear
order, a set is totally disconnected exactly when its interior is empty
(`TauCeti.isTotallyDisconnected_iff_interior_eq_empty`). So a set `K ⊆ ℝ` is homeomorphic to Cantor
space if and only if it is nonempty, compact and perfect and has empty interior
(`TauCeti.nonempty_homeomorph_cantor_iff_of_real`, a special case of
`TauCeti.nonempty_homeomorph_cantor_iff_of_orderTopology` for second countable such orders).

The proof codes each point by a sequence of bits. Fix clopen sets `U 0, U 1, …` such that any two
distinct points `x ≠ y` are separated by sets `U j`, with `x ∈ U j` and `y ∉ U j`, of arbitrarily
large index `j`; these come from a countable clopen basis. A state is a set `P` with a search
index `k`. From it, let `j` be the least index `j ≥ k` for which `U j` cuts `P` into two nonempty
parts; the bit `true` passes to `(P ∩ U j, j + 1)` and the bit `false` to `(P \ U j, j + 1)`.
Starting from `(univ, 0)`, every point follows the bits recording on which side of the chosen set
it lies. Since the space is perfect, every nonempty clopen set contains two distinct points, so it
can always be cut; by compactness, every sequence of bits is followed by some point; and the search
indices grow, so two distinct points are eventually told apart by the set `U j` separating them.
The coding map is locally constant in each coordinate, hence continuous, and a continuous bijection
from a compact space to Cantor space is a homeomorphism.

## Main results

* `TauCeti.nonempty_homeomorph_cantor`: a nonempty compact Hausdorff second countable totally
  disconnected perfect space is homeomorphic to `ℕ → Bool`.
* `TauCeti.nonempty_homeomorph_cantor_iff`: Brouwer's theorem, a space is homeomorphic to
  `ℕ → Bool` if and only if it is nonempty, compact, metrizable, totally disconnected and perfect.
* `TauCeti.nonempty_homeomorph_cantor_iff_of_metrizableSpace`: a subset of a metrizable space is
  homeomorphic to `ℕ → Bool` if and only if it is nonempty, compact, perfect and totally
  disconnected.
* `TauCeti.nonempty_homeomorph_cantor_iff_of_orderTopology`,
  `TauCeti.nonempty_homeomorph_cantor_iff_of_real`: a subset of `ℝ`, or of a second countable
  densely ordered conditionally complete linear order, is homeomorphic to `ℕ → Bool` if and only if
  it is nonempty, compact and perfect and has empty interior.

## References

* L. E. J. Brouwer, *On the structure of perfect sets of points*, Proc. Akad. Amsterdam 12
  (1910), 785–794.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 7.4.
* M. Francis, *Two topological uniqueness theorems for spaces of real numbers*,
  arXiv:1210.1008 (2012), Example 1(b).
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace TauCeti

section Coding

variable {X : Type*} (U : ℕ → Set X)

/-- The least index `j ≥ k` such that `U j` cuts `P` into two nonempty parts (`0` if there is
none, a value that is never used). -/
private noncomputable def splitIndex (P : Set X) (k : ℕ) : ℕ :=
  sInf {j | k ≤ j ∧ (P ∩ U j).Nonempty ∧ (P \ U j).Nonempty}

private theorem splitIndex_spec {P : Set X} {k : ℕ}
    (h : ∃ j, k ≤ j ∧ (P ∩ U j).Nonempty ∧ (P \ U j).Nonempty) :
    k ≤ splitIndex U P k ∧ (P ∩ U (splitIndex U P k)).Nonempty ∧
      (P \ U (splitIndex U P k)).Nonempty :=
  Nat.sInf_mem (s := {j | k ≤ j ∧ (P ∩ U j).Nonempty ∧ (P \ U j).Nonempty}) h

private theorem splitIndex_le {P : Set X} {k j : ℕ} (hkj : k ≤ j) (h₁ : (P ∩ U j).Nonempty)
    (h₂ : (P \ U j).Nonempty) : splitIndex U P k ≤ j :=
  Nat.sInf_le ⟨hkj, h₁, h₂⟩

open Classical in
/-- The bit of `x` at the state `s = (P, k)`: whether `x` lies in the set `U j` chosen to cut
`P`. -/
private noncomputable def bit (s : Set X × ℕ) (x : X) : Bool :=
  decide (x ∈ U (splitIndex U s.1 s.2))

/-- The state reached from `s = (P, k)` by the bit `b`: the points of `P` with bit `b`, with the
search restarting after the index of the set used to cut `P`. -/
private noncomputable def step (s : Set X × ℕ) (b : Bool) : Set X × ℕ :=
  ({x ∈ s.1 | bit U s x = b}, splitIndex U s.1 s.2 + 1)

private theorem mem_step {s : Set X × ℕ} {b : Bool} {x : X} :
    x ∈ (step U s b).1 ↔ x ∈ s.1 ∧ bit U s x = b :=
  Iff.rfl

private theorem step_subset (s : Set X × ℕ) (b : Bool) : (step U s b).1 ⊆ s.1 :=
  fun _ hx => ((mem_step U).1 hx).1

private theorem step_snd (s : Set X × ℕ) (b : Bool) :
    (step U s b).2 = splitIndex U s.1 s.2 + 1 :=
  rfl

private theorem step_fst_true (s : Set X × ℕ) :
    (step U s true).1 = s.1 ∩ U (splitIndex U s.1 s.2) := by
  ext x
  simp [mem_step, bit]

private theorem step_fst_false (s : Set X × ℕ) :
    (step U s false).1 = s.1 \ U (splitIndex U s.1 s.2) := by
  ext x
  simp [mem_step, bit]

private theorem isClopen_step [TopologicalSpace X] (hU : ∀ j, IsClopen (U j)) {s : Set X × ℕ}
    (hs : IsClopen s.1) (b : Bool) : IsClopen (step U s b).1 := by
  cases b
  · rw [step_fst_false]
    exact hs.diff (hU _)
  · rw [step_fst_true]
    exact hs.inter (hU _)

private theorem step_nonempty {s : Set X × ℕ}
    (h : ∃ j, s.2 ≤ j ∧ (s.1 ∩ U j).Nonempty ∧ (s.1 \ U j).Nonempty) (b : Bool) :
    (step U s b).1.Nonempty := by
  cases b
  · rw [step_fst_false]
    exact (splitIndex_spec U h).2.2
  · rw [step_fst_true]
    exact (splitIndex_spec U h).2.1

/-- The states along the sequence of bits `c`. -/
private noncomputable def branch (c : ℕ → Bool) : ℕ → Set X × ℕ
  | 0 => (univ, 0)
  | n + 1 => step U (branch c n) (c n)

/-- The states followed by the point `x`. -/
private noncomputable def pointState (x : X) : ℕ → Set X × ℕ
  | 0 => (univ, 0)
  | n + 1 => step U (pointState x n) (bit U (pointState x n) x)

/-- The sequence of bits followed by the point `x`. -/
private noncomputable def code (x : X) (n : ℕ) : Bool :=
  bit U (pointState U x n) x

private theorem branch_code (x : X) : branch U (code U x) = pointState U x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [branch, pointState, code, ih]

private theorem mem_pointState (x : X) (n : ℕ) : x ∈ (pointState U x n).1 := by
  induction n with
  | zero => exact mem_univ x
  | succ n ih => exact (mem_step U).2 ⟨ih, rfl⟩

/-- A point lying in the state of `x` at stage `n` has reached that same state. -/
private theorem pointState_eq_of_mem {x y : X} {n : ℕ} (h : y ∈ (pointState U x n).1) :
    pointState U y n = pointState U x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pointState, mem_step] at h
    simp only [pointState, ih h.1, h.2]

private theorem code_eq_of_mem {x y : X} {n : ℕ} (h : y ∈ (pointState U x (n + 1)).1) :
    code U y n = code U x n := by
  rw [pointState, mem_step] at h
  rw [code, pointState_eq_of_mem U h.1]
  exact h.2

private theorem isClopen_branch [TopologicalSpace X] (hU : ∀ j, IsClopen (U j)) (c : ℕ → Bool)
    (n : ℕ) : IsClopen (branch U c n).1 := by
  induction n with
  | zero => exact isClopen_univ
  | succ n ih => exact isClopen_step U hU ih _

private theorem isClopen_pointState [TopologicalSpace X] (hU : ∀ j, IsClopen (U j)) (x : X)
    (n : ℕ) : IsClopen (pointState U x n).1 := by
  rw [← branch_code]
  exact isClopen_branch U hU _ n

private theorem continuous_code [TopologicalSpace X] (hU : ∀ j, IsClopen (U j)) :
    Continuous (code U) := by
  refine continuous_pi fun n => continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [(isClopen_pointState U hU x (n + 1)).isOpen.mem_nhds (mem_pointState U x _)]
    with y hy using code_eq_of_mem U hy

/-- If the sets `U j` separate points, then distinct points have distinct codes. -/
private theorem code_injective (hsep : ∀ x y, x ≠ y → ∃ j, x ∈ U j ∧ y ∉ U j) :
    Injective (code U) := by
  intro x y hxy
  by_contra hne
  obtain ⟨j, hxj, hyj⟩ := hsep x y hne
  -- The points `x` and `y` lie in the same states. The search indices of these states grow, but
  -- stay at most `j` as long as `U j` has not been used, and using `U j` would separate them.
  have hps : pointState U y = pointState U x := by rw [← branch_code, ← branch_code, hxy]
  have hy : ∀ n, y ∈ (pointState U x n).1 := fun n => hps ▸ mem_pointState U y n
  have key : ∀ n, n ≤ (pointState U x n).2 ∧ (pointState U x n).2 ≤ j := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, Nat.zero_le j⟩
    | succ n ih =>
      have hle : splitIndex U (pointState U x n).1 (pointState U x n).2 ≤ j :=
        splitIndex_le U ih.2 ⟨x, mem_pointState U x n, hxj⟩ ⟨y, hy n, hyj⟩
      have hne : splitIndex U (pointState U x n).1 (pointState U x n).2 ≠ j := by
        intro heq
        have hcode := congrFun hxy n
        simp [code, bit, hps, heq, hxj, hyj] at hcode
      have := (splitIndex_spec U ⟨j, ih.2, ⟨x, mem_pointState U x n, hxj⟩, ⟨y, hy n, hyj⟩⟩).1
      rw [pointState, step_snd]
      omega
  have := key (j + 1)
  omega

/-- In a compact space, if every nonempty open set can be cut by sets `U j` of arbitrarily large
index, then every sequence of bits is the code of a point. -/
private theorem code_surjective [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (hU : ∀ j, IsClopen (U j))
    (hsplit : ∀ P, IsOpen P → P.Nonempty →
      ∀ k, ∃ j, k ≤ j ∧ (P ∩ U j).Nonempty ∧ (P \ U j).Nonempty) :
    Surjective (code U) := by
  intro c
  have hcl := isClopen_branch U hU c
  have hne : ∀ n, (branch U c n).1.Nonempty := by
    intro n
    induction n with
    | zero => exact univ_nonempty
    | succ n ih => exact step_nonempty U (hsplit _ (hcl n).isOpen ih _) _
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (branch U c n).1) (fun n => step_subset U _ _) hne (hcl 0).isClosed.isCompact
    fun n => (hcl n).isClosed
  rw [mem_iInter] at hx
  have hps : ∀ n, pointState U x n = branch U c n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [pointState, branch, ih, ((mem_step U).1 (hx (n + 1))).2]
  refine ⟨x, funext fun n => ?_⟩
  rw [code, hps]
  exact ((mem_step U).1 (hx (n + 1))).2

/-- A nonempty compact perfect space carrying clopen sets that separate any two distinct points
with arbitrarily large indices is homeomorphic to Cantor space. -/
private theorem nonempty_homeomorph_cantor_of_separating [TopologicalSpace X] [CompactSpace X]
    [PerfectSpace X] [Nonempty X] (hU : ∀ j, IsClopen (U j))
    (hsep : ∀ x y, x ≠ y → ∀ k, ∃ j, k ≤ j ∧ x ∈ U j ∧ y ∉ U j) :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  have hsplit : ∀ P, IsOpen P → P.Nonempty → ∀ k,
      ∃ j, k ≤ j ∧ (P ∩ U j).Nonempty ∧ (P \ U j).Nonempty := by
    rintro P hP ⟨x, hx⟩ k
    obtain ⟨y, ⟨hyP, -⟩, hyx⟩ :=
      accPt_iff_nhds.1 (PerfectSpace.univ_preperfect x (mem_univ x)) P (hP.mem_nhds hx)
    obtain ⟨j, hkj, hxj, hyj⟩ := hsep x y hyx.symm k
    exact ⟨j, hkj, ⟨x, hx, hxj⟩, ⟨y, hyP, hyj⟩⟩
  have hbij : Bijective (code U) :=
    ⟨code_injective U fun x y hne => (hsep x y hne 0).imp fun _ h => h.2,
      code_surjective U hU hsplit⟩
  exact ⟨(continuous_code U hU).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)⟩

end Coding

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty compact Hausdorff second countable totally disconnected space without isolated
points is homeomorphic to Cantor space `ℕ → Bool`. -/
theorem nonempty_homeomorph_cantor [Nonempty X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X] [PerfectSpace X] :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  -- List a countable clopen basis as `V 0, V 1, …` and repeat each set infinitely often.
  obtain ⟨s, hs, hsc, hsb⟩ := isTopologicalBasis_isClopen.exists_countable (X := X)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨v, hv, -⟩ := hsb.exists_subset_of_mem_open (mem_univ x₀) isOpen_univ
  obtain ⟨V, rfl⟩ := hsc.exists_eq_range ⟨v, hv⟩
  refine nonempty_homeomorph_cantor_of_separating (fun j => V (Nat.unpair j).1)
    (fun j => hs (mem_range_self _)) fun x y hne k => ?_
  obtain ⟨_, ⟨i, rfl⟩, hxi, hiy⟩ :=
    hsb.exists_subset_of_mem_open (mem_compl_singleton_iff.2 hne) isOpen_compl_singleton
  exact ⟨Nat.pair i k, Nat.right_le_pair i k, by simpa using hxi,
    by simpa using fun hy => mem_compl_singleton_iff.1 (hiy hy) rfl⟩

/-- **Brouwer's theorem**: a topological space is homeomorphic to Cantor space `ℕ → Bool` if and
only if it is nonempty, compact, metrizable, totally disconnected and has no isolated points. -/
theorem nonempty_homeomorph_cantor_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ (ℕ → Bool)) ↔
      Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧ TotallyDisconnectedSpace X ∧
        PerfectSpace X := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨h.symm default⟩, h.symm.compactSpace, h.isEmbedding.metrizableSpace,
      h.symm.totallyDisconnectedSpace, h.symm.perfectSpace⟩
  · rintro ⟨_, _, _, _, _⟩
    exact nonempty_homeomorph_cantor

/-- **Subsets of a metrizable space as copies of Cantor space.** A subset of a metrizable space is
homeomorphic to Cantor space `ℕ → Bool` if and only if it is nonempty, compact, perfect and totally
disconnected. -/
theorem nonempty_homeomorph_cantor_iff_of_metrizableSpace [MetrizableSpace X] (K : Set X) :
    Nonempty (K ≃ₜ (ℕ → Bool)) ↔
      K.Nonempty ∧ IsCompact K ∧ Perfect K ∧ IsTotallyDisconnected K := by
  rw [nonempty_homeomorph_cantor_iff, nonempty_coe_sort, ← isCompact_iff_compactSpace,
    ← totallyDisconnectedSpace_subtype_iff, ← IsEmbedding.subtypeVal.preperfect_range,
    Subtype.range_coe]
  refine ⟨fun ⟨hne, hK, _, htd, hpre⟩ ↦ ⟨hne, hK, ⟨hK.isClosed, hpre⟩, htd⟩,
    fun ⟨hne, hK, hperf, htd⟩ ↦ ⟨hne, hK, inferInstance, htd, hperf.preperfect⟩⟩

section Order

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [SecondCountableTopology α]

/-- In a second countable densely ordered conditionally complete linear order, a set is
homeomorphic to Cantor space `ℕ → Bool` if and only if it is nonempty, compact and perfect and has
empty interior. -/
theorem nonempty_homeomorph_cantor_iff_of_orderTopology (K : Set α) :
    Nonempty (K ≃ₜ (ℕ → Bool)) ↔ K.Nonempty ∧ IsCompact K ∧ Perfect K ∧ interior K = ∅ := by
  rw [nonempty_homeomorph_cantor_iff_of_metrizableSpace]
  refine ⟨fun ⟨hne, hK, hperf, htd⟩ ↦ ⟨hne, hK, hperf, ?_⟩,
    fun ⟨hne, hK, hperf, hint⟩ ↦ ⟨hne, hK, hperf, isTotallyDisconnected_of_interior_eq_empty hint⟩⟩
  -- `K` is perfect and nonempty, so it has two points and the ambient order is nontrivial.
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, -, hyx⟩ := preperfect_iff_nhds.1 hperf.preperfect x hx univ univ_mem
  have : Nontrivial α := nontrivial_of_ne y x hyx
  exact isTotallyDisconnected_iff_interior_eq_empty.1 htd

end Order

/-- A set of real numbers is homeomorphic to Cantor space `ℕ → Bool` if and only if it is
nonempty, compact and perfect and has empty interior. -/
theorem nonempty_homeomorph_cantor_iff_of_real (K : Set ℝ) :
    Nonempty (K ≃ₜ (ℕ → Bool)) ↔ K.Nonempty ∧ IsCompact K ∧ Perfect K ∧ interior K = ∅ :=
  nonempty_homeomorph_cantor_iff_of_orderTopology K

end TauCeti
