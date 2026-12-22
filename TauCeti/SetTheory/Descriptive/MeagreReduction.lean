/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.HJGraph
public import TauCeti.SetTheory.Descriptive.Odometer
import Mathlib.Data.List.GetD
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Reducing `E₀` to a meagre equivalence relation containing `H_J`

Let `J` be a set of pairs of words that is dense: every pair of words extends coordinatewise to a
member of `J`, as for `TauCeti.DensePairWords`. Let `R` be a meagre equivalence relation on Cantor
space containing the edges of `TauCeti.orientedHJ J`. Miller's Proposition 11 produces a
continuous map `ψ` of Cantor space into itself that reduces eventual equality `E₀` to `R`, and
sends distinct points to pairs outside any prescribed nowhere dense set `C` of pairs. This is the
Mycielski-style half of Miller's proof of the Glimm–Effros dichotomy: once a continuous map `φ` of
Cantor space into a space `X` sends the edges of `orientedHJ J` into an equivalence relation `E`
whose pullback along `φ` is meagre, the composite `φ ∘ ψ`, with `C` the closed set of pairs that
`φ` identifies, is a continuous injective reduction of `E₀` to `E`.

The map is built as an infinite concatenation of blocks. At step `n` two words are chosen, one
appended to the word built so far when the `n`-th coordinate of the input is `false`, the other
when it is `true`. The choice makes every pair of points differing at coordinate `n` land in a
prescribed dense open set (`TauCeti.exists_prependWord_append_mem_of_dense`, Miller's Lemma 12,
applied to the finitely many words built so far), and it glues the words of `1ⁿ` and `0ⁿ` into a
member of `J`. The second condition sends each odometer pair `(1ⁿ0z, 0ⁿ1z)` to an edge of
`orientedHJ J`, and the odometer pairs generate `E₀` (`TauCeti.eZero_iff_eqvGen_odometerRel`).

## Main results

* `TauCeti.exists_prependWord_append_mem_of_dense`: Miller's Lemma 12. Every pair of words
  extends to a pair whose product of cylinders lies in a given dense open set of pairs.
* `TauCeti.exists_continuous_odometerRel_hom_orientedHJ`: for a sequence of dense open sets
  `D n` of pairs, a continuous map sending pairs that differ at coordinate `n` into `D n` and
  odometer pairs to edges of `orientedHJ J`.
* `TauCeti.exists_continuous_reduction_eZero_of_isNowhereDense`: Miller's Proposition 11, with
  the avoided set nowhere dense.
* `TauCeti.exists_continuous_reduction_eZero_of_isClosed`: Miller's Proposition 11 as stated, for
  a closed set of `R`-related pairs.

## References

* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), Proposition 11 and Lemma 12,
  pp. 6–7.
-/

public section

open Set Filter Topology PiNat

namespace TauCeti

/-! ### Refinement inside a dense open set -/

/-- **Miller's Lemma 12.** Inside a dense open set `D` of pairs of points of `ℕ → α`, over a
discrete alphabet, every pair of words `(p, q)` extends to a pair of words
`(p ++ a, q ++ b)` whose product of cylinders lies in `D`. -/
theorem exists_prependWord_append_mem_of_dense {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {D : Set ((ℕ → α) × (ℕ → α))} (hDo : IsOpen D) (hDd : Dense D)
    (p q : List α) :
    ∃ a b : List α, ∀ y z, (prependWord (p ++ a) y, prependWord (q ++ b) z) ∈ D := by
  -- Over an empty alphabet there are no points, and any words will do.
  cases isEmpty_or_nonempty α
  · exact ⟨[], [], fun y => isEmptyElim (y 0)⟩
  -- A point of `D` in the product of the cylinders of `p` and `q`, and a product of Mathlib
  -- cylinders around it inside `D`.
  obtain ⟨⟨y₀, z₀⟩, ⟨hy₀, hz₀⟩, hD⟩ := hDd.inter_open_nonempty _
    ((isOpen_wordCylinder p).prod (isOpen_wordCylinder q))
    ((wordCylinder_nonempty p).prod (wordCylinder_nonempty q))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hDo.mem_nhds hD)
  have hcyl {x : ℕ → α} {s : Set (ℕ → α)} (hs : s ∈ 𝓝 x) {w : List α}
      (hw : x ∈ wordCylinder w) : ∃ a, wordCylinder (w ++ a) ⊆ s := by
    obtain ⟨_, ⟨x', n, rfl⟩, hx, hxs⟩ := (isTopologicalBasis_cylinders _).mem_nhds_iff.1 hs
    have hxL : x ∈ wordCylinder (res x (w.length + n)).reverse := by
      rw [wordCylinder_reverse_res]
      exact self_mem_cylinder x _
    have hpre : w <+: (res x (w.length + n)).reverse := by
      refine (prefix_or_prefix_of_mem_wordCylinder hw hxL).elim id fun h => ?_
      rw [h.eq_of_length_le (by simp)]
    obtain ⟨a, ha⟩ := hpre
    refine ⟨a, ?_⟩
    rw [ha, wordCylinder_reverse_res]
    refine (cylinder_anti x (Nat.le_add_left n _)).trans ?_
    rwa [mem_cylinder_iff_eq.1 hx]
  obtain ⟨a, ha⟩ := hcyl hu hy₀
  obtain ⟨b, hb⟩ := hcyl hv hz₀
  exact ⟨a, b, fun y z => huv ⟨ha (prependWord_mem_wordCylinder _ y),
    hb (prependWord_mem_wordCylinder _ z)⟩⟩

/-- Lemma 12 for finitely many pairs of words at once: a single pair of extensions `(a, b)` puts
the product of the cylinders of `p ++ a` and `q ++ b` inside `D` for every pair `(p, q)` of a
finite set `S`. -/
private theorem exists_forall_prependWord_append_mem {D : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hDo : IsOpen D) (hDd : Dense D) {S : Set (List Bool × List Bool)} (hS : S.Finite) :
    ∃ a b : List Bool, ∀ r ∈ S, ∀ y z,
      (prependWord (r.1 ++ a) y, prependWord (r.2 ++ b) z) ∈ D := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨[], [], by simp⟩
  | @insert r S _ _ ih =>
    obtain ⟨a, b, hab⟩ := ih
    obtain ⟨a', b', hr⟩ := exists_prependWord_append_mem_of_dense hDo hDd (r.1 ++ a) (r.2 ++ b)
    refine ⟨a ++ a', b ++ b', ?_⟩
    rintro r' (rfl | hr') y z
    · simpa using hr y z
    · simpa using hab r' hr' (prependWord a' y) (prependWord b' z)

/-! ### One step of the construction -/

variable {J : Set (List Bool × List Bool)}

/-- One step of the construction of Proposition 11: for a finite set `W` of words and two words
`p₀` and `q₀`, there are words `w false` and `w true` such that `(p₀ ++ w false, q₀ ++ w true)`
lies in `J`, and the product of the cylinders of `p ++ w false ++ [false]` and
`q ++ w true ++ [true]` lies in `D` for all `p q ∈ W`. -/
private theorem exists_step (hJ : ∀ r : List Bool × List Bool, ∃ s ∈ J, r.1 <+: s.1 ∧ r.2 <+: s.2)
    {D : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hDo : IsOpen D) (hDd : Dense D) {W : Set (List Bool)} (hW : W.Finite) (p₀ q₀ : List Bool) :
    ∃ w : Bool → List Bool, (p₀ ++ w false, q₀ ++ w true) ∈ J ∧ ∀ p ∈ W, ∀ q ∈ W, ∀ y z,
      (prependWord (p ++ w false ++ [false]) y, prependWord (q ++ w true ++ [true]) z) ∈ D := by
  obtain ⟨a, b, hab⟩ := exists_forall_prependWord_append_mem hDo hDd (hW.prod hW)
  obtain ⟨s, hs, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hJ (p₀ ++ a, q₀ ++ b)
  refine ⟨fun c => bif c then b ++ b' else a ++ a', ?_, fun p hp q hq y z => ?_⟩
  · convert hs using 1
    exact Prod.ext (by simp [← ha']) (by simp [← hb'])
  · simpa using hab (p, q) ⟨hp, hq⟩ (prependWord a' (prependWord [false] y))
      (prependWord b' (prependWord [true] z))

/-! ### The words of the construction and their limit -/

/-- The words of the construction of Proposition 11, for a choice `step n W p₀ q₀` of the words
of `TauCeti.exists_step` with the `n`-th dense open set. The word `stageWord step n x` depends on
the first `n` coordinates of `x`. Its successor appends `step n W p₀ q₀ (x n) ++ [x n]`, where
`W` is the set of all words at stage `n`, and `p₀` and `q₀` are the words of the constant
points `true` and `false`. -/
private def stageWord (step : ℕ → Set (List Bool) → List Bool → List Bool → Bool → List Bool) :
    ℕ → (ℕ → Bool) → List Bool
  | 0, _ => []
  | n + 1, x => stageWord step n x ++
      (step n (range (stageWord step n)) (stageWord step n fun _ => true)
        (stageWord step n fun _ => false) (x n) ++ [x n])

/-- The words chosen at step `n` of the construction, before the letter `false` or `true` is
appended. -/
private def stepWord (step : ℕ → Set (List Bool) → List Bool → List Bool → Bool → List Bool)
    (n : ℕ) : Bool → List Bool :=
  step n (range (stageWord step n)) (stageWord step n fun _ => true)
    (stageWord step n fun _ => false)

variable {step : ℕ → Set (List Bool) → List Bool → List Bool → Bool → List Bool}

private theorem stageWord_succ (n : ℕ) (x : ℕ → Bool) :
    stageWord step (n + 1) x = stageWord step n x ++ (stepWord step n (x n) ++ [x n]) :=
  rfl

private theorem stageWord_congr {n : ℕ} {x y : ℕ → Bool} (h : ∀ i < n, x i = y i) :
    stageWord step n x = stageWord step n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stageWord_succ, stageWord_succ, ih fun i hi => h i (by omega), h n (by omega)]

private theorem finite_range_stageWord (n : ℕ) : (range (stageWord step n)).Finite := by
  induction n with
  | zero => exact (finite_singleton []).subset (range_subset_iff.2 fun _ => rfl)
  | succ n ih =>
    refine (ih.image2 (fun w c => w ++ (stepWord step n c ++ [c])) finite_univ).subset
      (range_subset_iff.2 fun x => ?_)
    rw [stageWord_succ]
    exact mem_image2_of_mem (mem_range_self x) (mem_univ (x n))

private theorem le_length_stageWord (n : ℕ) (x : ℕ → Bool) : n ≤ (stageWord step n x).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [stageWord_succ, List.length_append, List.length_singleton]; omega

private theorem stageWord_prefix {m n : ℕ} (h : m ≤ n) (x : ℕ → Bool) :
    stageWord step m x <+: stageWord step n x := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

/-- If `x` and `y` agree from coordinate `k` on, their words at every later stage are obtained
from their words at stage `k` by appending a common word. -/
private theorem exists_stageWord_add_eq_append {k : ℕ} {x y : ℕ → Bool}
    (h : ∀ i, k ≤ i → x i = y i) (m : ℕ) :
    ∃ t, stageWord step (k + m) x = stageWord step k x ++ t ∧
      stageWord step (k + m) y = stageWord step k y ++ t := by
  induction m with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ m ih =>
    obtain ⟨t, hx, hy⟩ := ih
    refine ⟨t ++ (stepWord step (k + m) (x (k + m)) ++ [x (k + m)]), ?_, ?_⟩
    · rw [← Nat.add_assoc, stageWord_succ, hx, List.append_assoc]
    · rw [← Nat.add_assoc, stageWord_succ, hy, List.append_assoc, h (k + m) (by omega)]

/-- The limit point of the words `stageWord step n x`: its `m`-th coordinate is the `m`-th letter
of the word at stage `m + 1`, which has length at least `m + 1`. -/
private def limitPoint (step : ℕ → Set (List Bool) → List Bool → List Bool → Bool → List Bool)
    (x : ℕ → Bool) : ℕ → Bool :=
  fun m => (stageWord step (m + 1) x).getD m false

private theorem limitPoint_mem_wordCylinder (n : ℕ) (x : ℕ → Bool) :
    limitPoint step x ∈ wordCylinder (stageWord step n x) := by
  refine mem_wordCylinder_iff.2 fun i hi => ?_
  have hi' : i < (stageWord step (i + 1) x).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_length_stageWord _ x)
  rw [limitPoint, List.getD_eq_getElem _ _ hi',
    (stageWord_prefix (Nat.le_max_left (i + 1) n) x).getElem hi',
    (stageWord_prefix (Nat.le_max_right (i + 1) n) x).getElem hi]

private theorem continuous_limitPoint : Continuous (limitPoint step) := by
  refine continuous_pi fun m => IsLocallyConstant.continuous <|
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [(isOpen_cylinder _ x (m + 1)).mem_nhds (self_mem_cylinder x (m + 1))] with z hz
  simp only [limitPoint]
  rw [stageWord_congr fun i hi => mem_cylinder_iff.1 hz i hi]

/-- Points agreeing from coordinate `k` on have limit points agreeing after their words at stage
`k`. -/
private theorem limitPoint_apply_length_add {k : ℕ} {x y : ℕ → Bool}
    (h : ∀ i, k ≤ i → x i = y i) (j : ℕ) :
    limitPoint step x ((stageWord step k x).length + j) =
      limitPoint step y ((stageWord step k y).length + j) := by
  obtain ⟨t, hx, hy⟩ := exists_stageWord_add_eq_append (step := step) h
    ((stageWord step k x).length + (stageWord step k y).length + j + 1)
  have hlx := le_length_stageWord (step := step)
    (k + ((stageWord step k x).length + (stageWord step k y).length + j + 1)) x
  have hly := le_length_stageWord (step := step)
    (k + ((stageWord step k x).length + (stageWord step k y).length + j + 1)) y
  rw [hx, List.length_append] at hlx
  rw [hy, List.length_append] at hly
  have hj : j < t.length := by omega
  rw [mem_wordCylinder_iff.1 (limitPoint_mem_wordCylinder _ x) _ (by rw [hx]; simp; omega),
    mem_wordCylinder_iff.1 (limitPoint_mem_wordCylinder _ y) _ (by rw [hy]; simp; omega)]
  simp only [hx, hy, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- If at each step `n` the products of cylinders of the words `p ++ stepWord step n false ++
[false]` and `q ++ stepWord step n true ++ [true]`, for `p` and `q` words at stage `n`, lie in a
set `D n` closed under swapping the two points, then limit points of inputs that differ at
coordinate `n` form a pair in `D n`. -/
private theorem limitPoint_mem_of_ne {D : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))}
    (hD : ∀ n, ∀ p ∈ range (stageWord step n), ∀ q ∈ range (stageWord step n), ∀ y z,
      (prependWord (p ++ stepWord step n false ++ [false]) y,
        prependWord (q ++ stepWord step n true ++ [true]) z) ∈ D n)
    (hDs : ∀ n, ∀ y z, (y, z) ∈ D n → (z, y) ∈ D n) {n : ℕ} {x y : ℕ → Bool} (hxy : x n ≠ y n) :
    (limitPoint step x, limitPoint step y) ∈ D n := by
  have hmem (x : ℕ → Bool) : ∃ a, limitPoint step x = prependWord
      (stageWord step n x ++ stepWord step n (x n) ++ [x n]) a :=
    ⟨_, by
      rw [List.append_assoc, ← stageWord_succ]
      exact (prependWord_eq_self (mem_wordCylinder_iff.1
        (limitPoint_mem_wordCylinder (step := step) (n + 1) x))).symm⟩
  obtain ⟨a, ha⟩ := hmem x
  obtain ⟨b, hb⟩ := hmem y
  rw [ha, hb]
  cases hx : x n <;> cases hy : y n <;> simp only [hx, hy, ne_eq, not_true_eq_false] at hxy
  · exact hD n _ (mem_range_self x) _ (mem_range_self y) a b
  · exact hDs n _ _ (hD n _ (mem_range_self y) _ (mem_range_self x) b a)

/-- If at each step `n` the words at stage `n` of the constant points `true` and `false`, followed
by `stepWord step n false` and `stepWord step n true`, form a member of `J`, then the limit points
of an odometer pair `(1ⁿ0z, 0ⁿ1z)` form an edge of `orientedHJ J`. -/
private theorem limitPoint_mem_orientedHJ
    (hJ : ∀ n, ((stageWord step n fun _ => true) ++ stepWord step n false,
      (stageWord step n fun _ => false) ++ stepWord step n true) ∈ J)
    {x y : ℕ → Bool} (h : odometerRel x y) :
    (limitPoint step x, limitPoint step y) ∈ orientedHJ J := by
  obtain ⟨n, z, rfl, rfl⟩ := odometerRel_def.1 h
  -- The inputs begin with `1ⁿ0` and `0ⁿ1` and agree from coordinate `n + 1` on.
  have hx : stageWord step (n + 1) (prependWord (List.replicate n true ++ [false]) z) =
      (stageWord step n fun _ => true) ++ stepWord step n false ++ [false] := by
    have h₁ : stageWord step n (prependWord (List.replicate n true ++ [false]) z) =
        stageWord step n fun _ => true :=
      stageWord_congr fun i hi => by rw [prependWord_apply_of_lt (by simp; omega)]; simp [hi]
    rw [stageWord_succ, List.append_assoc, h₁, prependWord_apply_of_lt (by simp)]
    simp
  have hy : stageWord step (n + 1) (prependWord (List.replicate n false ++ [true]) z) =
      (stageWord step n fun _ => false) ++ stepWord step n true ++ [true] := by
    have h₁ : stageWord step n (prependWord (List.replicate n false ++ [true]) z) =
        stageWord step n fun _ => false :=
      stageWord_congr fun i hi => by rw [prependWord_apply_of_lt (by simp; omega)]; simp [hi]
    rw [stageWord_succ, List.append_assoc, h₁, prependWord_apply_of_lt (by simp)]
    simp
  have htail : ∀ i, n + 1 ≤ i → prependWord (List.replicate n true ++ [false]) z i =
      prependWord (List.replicate n false ++ [true]) z i := fun i hi => by
    rw [prependWord_apply_of_le (by simp; omega), prependWord_apply_of_le (by simp; omega)]
    simp
  -- Both limit points continue with the same point after the words at stage `n + 1`.
  refine mem_orientedHJ_iff.2 ⟨_, hJ n, fun j => limitPoint step
    (prependWord (List.replicate n false ++ [true]) z)
      ((stageWord step (n + 1) (prependWord (List.replicate n false ++ [true]) z)).length + j),
    ?_, ?_⟩
  · rw [← hx]
    conv_lhs => rw [← prependWord_eq_self (mem_wordCylinder_iff.1
      (limitPoint_mem_wordCylinder (step := step) (n + 1) _))]
    simp only [limitPoint_apply_length_add htail]
  · rw [← hy]
    exact (prependWord_eq_self (mem_wordCylinder_iff.1
      (limitPoint_mem_wordCylinder (step := step) (n + 1) _))).symm

/-! ### The construction -/

/-- **The fusion construction of Proposition 11.** Let `J` be a set of pairs of words such that
every pair of words extends coordinatewise to a member of `J`, and let `D n` be dense open sets of
pairs of points of Cantor space. Some continuous map `ψ` of Cantor space into itself sends every
pair of points that differ at coordinate `n` into `D n`, and every odometer pair `(1ⁿ0z, 0ⁿ1z)` to
an edge of `orientedHJ J`. -/
theorem exists_continuous_odometerRel_hom_orientedHJ
    (hJ : ∀ r : List Bool × List Bool, ∃ s ∈ J, r.1 <+: s.1 ∧ r.2 <+: s.2)
    {D : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hDo : ∀ n, IsOpen (D n)) (hDd : ∀ n, Dense (D n)) :
    ∃ ψ : (ℕ → Bool) → ℕ → Bool, Continuous ψ ∧
      (∀ n x y, x n ≠ y n → (ψ x, ψ y) ∈ D n) ∧
      ∀ x y, odometerRel x y → (ψ x, ψ y) ∈ orientedHJ J := by
  -- Symmetrize `D n`, so that a pair lands in it in either order.
  set D' : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun n => D n ∩ Prod.swap ⁻¹' D n
  have hD'o (n : ℕ) : IsOpen (D' n) := (hDo n).inter ((hDo n).preimage continuous_swap)
  have hD'd (n : ℕ) : Dense (D' n) :=
    (hDd n).inter_of_isOpen_left ((hDd n).preimage (Homeomorph.prodComm _ _).isOpenMap) (hDo n)
  -- Choose the words of each step, for every finite set of words built so far.
  have hex (n : ℕ) (W : Set (List Bool)) (p₀ q₀ : List Bool) : ∃ w : Bool → List Bool,
      W.Finite → (p₀ ++ w false, q₀ ++ w true) ∈ J ∧ ∀ p ∈ W, ∀ q ∈ W, ∀ y z,
        (prependWord (p ++ w false ++ [false]) y,
          prependWord (q ++ w true ++ [true]) z) ∈ D' n := by
    by_cases hW : W.Finite
    · exact (exists_step hJ (hD'o n) (hD'd n) hW p₀ q₀).imp fun _ h _ => h
    · exact ⟨fun _ => [], fun h => (hW h).elim⟩
  choose step hstep using hex
  have hfin (n : ℕ) := hstep n (range (stageWord step n)) (stageWord step n fun _ => true)
    (stageWord step n fun _ => false) (finite_range_stageWord n)
  exact ⟨limitPoint step, continuous_limitPoint,
    fun n x y hxy => (limitPoint_mem_of_ne (fun n => (hfin n).2)
      (fun _ _ _ h => ⟨h.2, h.1⟩) hxy).1,
    fun x y h => limitPoint_mem_orientedHJ (fun n => (hfin n).1) h⟩

/-! ### Proposition 11 -/

/-- **Miller's Proposition 11**, for a nowhere dense set of pairs. Let `J` be a set of pairs of
words such that every pair of words extends coordinatewise to a member of `J`, `R` a meagre
equivalence relation on Cantor space containing the edges of `orientedHJ J`, and `C` a nowhere
dense set of pairs. Some continuous map `ψ` of Cantor space into itself reduces `E₀` to `R` and
sends distinct points to pairs outside `C`. -/
theorem exists_continuous_reduction_eZero_of_isNowhereDense
    (hJ : ∀ r : List Bool × List Bool, ∃ s ∈ J, r.1 <+: s.1 ∧ r.2 <+: s.2)
    {R : Setoid (ℕ → Bool)} (hR : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | R p.1 p.2})
    (hJR : ∀ ⦃y z⦄, (y, z) ∈ orientedHJ J → R y z) {C : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hC : IsNowhereDense C) :
    ∃ ψ : (ℕ → Bool) → ℕ → Bool, Continuous ψ ∧ (∀ ⦃x y⦄, x ≠ y → (ψ x, ψ y) ∉ C) ∧
      ∀ x y, eZero x y ↔ R (ψ x) (ψ y) := by
  -- Dense open sets `f m` whose intersection misses `R`, and the dense open complement of the
  -- closure of `C`.
  obtain ⟨t, htR, htG, htd⟩ := mem_residual.1 hR
  obtain ⟨f, hfo, rfl⟩ := isGδ_iff_eq_iInter_nat.1 htG
  have hOo : IsOpen (closure C)ᶜ := isClosed_closure.isOpen_compl
  have hOd : Dense (closure C)ᶜ := interior_eq_empty_iff_dense_compl.1 hC
  set D : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun n => (closure C)ᶜ ∩ ⋂ m ≤ n, f m
  have hDo (n : ℕ) : IsOpen (D n) := hOo.inter ((finite_le_nat n).isOpen_biInter fun m _ => hfo m)
  have hDd (n : ℕ) : Dense (D n) := dense_of_mem_residual <| mem_of_superset
    (inter_mem (residual_of_dense_open hOo hOd) (residual_of_dense_Gδ htG htd))
    (inter_subset_inter_right _ fun p hp => mem_iInter₂.2 fun m _ => mem_iInter.1 hp m)
  obtain ⟨ψ, hψ, hD, hodo⟩ := exists_continuous_odometerRel_hom_orientedHJ hJ hDo hDd
  refine ⟨ψ, hψ, fun x y hxy hC' => ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨n, hn⟩ := Function.ne_iff.1 hxy
    exact (hD n x y hn).1 (subset_closure hC')
  · have h' := eZero_iff_eqvGen_odometerRel.1 h
    clear h
    induction h' with
    | rel x y h => exact hJR (hodo x y h)
    | refl x => exact R.refl' (ψ x)
    | symm x y _ ih => exact R.symm' ih
    | trans x y z _ _ ih₁ ih₂ => exact R.trans' ih₁ ih₂
  · -- Points that are not `E₀`-equivalent differ at arbitrarily large coordinates, so their
    -- images lie in every `f m`, which `R` misses.
    by_contra hxy
    have hinf : {n | x n ≠ y n}.Infinite := mt eZero_iff_finite.2 hxy
    refine htR (a := (ψ x, ψ y)) (mem_iInter.2 fun m => ?_) h
    obtain ⟨n, hn, hmn⟩ := hinf.exists_gt m
    exact mem_iInter₂.1 (hD n x y hn).2 m hmn.le

/-- **Miller's Proposition 11.** Let `J` be a set of pairs of words such that every pair of words
extends coordinatewise to a member of `J`, `R` a meagre
equivalence relation on Cantor space containing the edges of `orientedHJ J`, and `C` a closed set
of `R`-related pairs. Some continuous map `ψ` of Cantor space into itself reduces `E₀` to `R` and
sends distinct points to pairs outside `C`. -/
theorem exists_continuous_reduction_eZero_of_isClosed
    (hJ : ∀ r : List Bool × List Bool, ∃ s ∈ J, r.1 <+: s.1 ∧ r.2 <+: s.2)
    {R : Setoid (ℕ → Bool)} (hR : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | R p.1 p.2})
    (hJR : ∀ ⦃y z⦄, (y, z) ∈ orientedHJ J → R y z) {C : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hC : IsClosed C) (hCR : ∀ p ∈ C, R p.1 p.2) :
    ∃ ψ : (ℕ → Bool) → ℕ → Bool, Continuous ψ ∧ (∀ ⦃x y⦄, x ≠ y → (ψ x, ψ y) ∉ C) ∧
      ∀ x y, eZero x y ↔ R (ψ x) (ψ y) := by
  refine exists_continuous_reduction_eZero_of_isNowhereDense hJ hR hJR
    (hC.isNowhereDense_iff.2 (not_nonempty_iff_eq_empty.1 fun hne => ?_))
  exact not_isMeagre_of_isOpen isOpen_interior hne
    (hR.mono (interior_subset.trans fun p hp => hCR p hp))

end TauCeti
