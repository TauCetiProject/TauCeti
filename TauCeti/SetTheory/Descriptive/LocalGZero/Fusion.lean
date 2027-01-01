/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.LocalGZero.Approximation
import TauCeti.Data.List.OfFn

/-!
# Continuous point and edge parameters for the local G₀ dichotomy

A chain of global approximations determines a map `pointLimit` from Cantor space to Baire space
and, for each index `k`, a second such map `edgeLimit` on the common tails of edges. Both maps are
continuous. The first `k + 1` entries of an edge parameter are already fixed before any letters
of the tail are read.

For continuous parametrizations into a Hausdorff space, suppose every level is realized by a
local approximation. Then `Data.edge_edgeLimit` identifies the pair parametrized by the edge
limit with the points parametrized by the two point limits. The corollary
`Data.exists_continuous_forall_mem_range_edge` gives a continuous map from Cantor space into
the target space that sends each edge of index `k` into the range of `S.edge k`. The edge limit
witnesses this membership and varies continuously with the common tail.

## References

* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), proof of Theorem 5, pp. 5–6.
-/

public section

open Filter PiNat Topology

namespace TauCeti.LocalGZero

namespace GlobalApproximation

variable (p : ∀ n, GlobalApproximation n)

/-- The point parameter along `x`, reading each coordinate at the first level that records it. -/
def pointLimit (x : ℕ → Bool) (j : ℕ) : ℕ :=
  ((p (j + 1)).point (List.Vector.ofFn fun i => x i))[j]

/-- The edge parameter at index `k` along the tail `x`. A tail of length `j - k` suffices to
read coordinate `j`, since the edge occurs at level `k + (j - k) + 1`. -/
def edgeLimit (k : ℕ) (x : ℕ → Bool) (j : ℕ) : ℕ :=
  ((p (k + (j - k) + 1)).edge ⟨k, List.ofFn fun i : Fin (j - k) => x i, by simp⟩)[j]'(by omega)

@[simp]
theorem pointLimit_apply (x : ℕ → Bool) (j : ℕ) :
    pointLimit p x j = ((p (j + 1)).point (List.Vector.ofFn fun i => x i))[j] :=
  (rfl)

@[simp]
theorem edgeLimit_apply (k : ℕ) (x : ℕ → Bool) (j : ℕ) :
    edgeLimit p k x j = ((p (k + (j - k) + 1)).edge
      ⟨k, List.ofFn fun i : Fin (j - k) => x i, by simp⟩)[j]'(by omega) :=
  (rfl)

/-- The limit point parameter depends continuously on the branch. -/
@[fun_prop]
theorem continuous_pointLimit : Continuous (pointLimit p) :=
  continuous_pi fun j => (continuous_of_discreteTopology (f := fun u : Fin (j + 1) → Bool =>
    ((p (j + 1)).point (List.Vector.ofFn u))[j])).comp
      (by fun_prop : Continuous fun (x : ℕ → Bool) (i : Fin (j + 1)) => x i)

/-- At a fixed index the limit edge parameter depends continuously on the common tail. -/
@[fun_prop]
theorem continuous_edgeLimit (k : ℕ) : Continuous (edgeLimit p k) :=
  continuous_pi fun j => (continuous_of_discreteTopology (f := fun u : Fin (j - k) → Bool =>
    ((p (k + (j - k) + 1)).edge ⟨k, List.ofFn u, by simp⟩)[j]'(by omega))).comp
      (by fun_prop : Continuous fun (x : ℕ → Bool) (i : Fin (j - k)) => x i)

variable {p} (hext : ∀ n, (p (n + 1)).Extends (p n))

include hext

/-- Each point word along the branch agrees with the limit throughout its length. -/
theorem pointLimit_apply_of_lt (x : ℕ → Bool) {j n : ℕ} (hj : j < n) :
    pointLimit p x j = ((p n).point (List.Vector.ofFn fun i => x i))[j] := by
  have hpre := (extends_of_le hext (Nat.succ_le_of_lt hj)).point_prefix
    (s := List.Vector.ofFn fun i => x i) (s' := List.Vector.ofFn fun i => x i)
    (by simpa only [List.Vector.toList_ofFn] using List.ofFn_prefix_ofFn x hj)
  rw [pointLimit_apply, List.Vector.getElem_def, List.Vector.getElem_def]
  exact hpre.getElem _

/-- Each edge word along the common tail agrees with the limit throughout its length. -/
theorem edgeLimit_apply_of_lt (k : ℕ) (x : ℕ → Bool) {j m : ℕ} (hj : j < k + m + 1) :
    edgeLimit p k x j = ((p (k + m + 1)).edge
      ⟨k, List.ofFn fun i : Fin m => x i, by simp⟩)[j] := by
  have hpre := (extends_of_le hext (by omega : k + (j - k) + 1 ≤ k + m + 1)).edge_prefix
    (e := ⟨k, List.ofFn fun i : Fin (j - k) => x i, by simp⟩)
    (e' := ⟨k, List.ofFn fun i : Fin m => x i, by simp⟩)
    rfl (List.ofFn_prefix_ofFn x (by omega))
  rw [edgeLimit_apply, List.Vector.getElem_def, List.Vector.getElem_def]
  exact hpre.getElem _

/-- Along a branch, any choice of streams extending the successive point words converges to
the point parameter. -/
theorem tendsto_pointLimit (x : ℕ → Bool) {γ : ℕ → ℕ → ℕ}
    (hγ : ∀ n, γ n ∈ wordCylinder ((p n).point (List.Vector.ofFn fun i => x i)).toList) :
    Tendsto γ atTop (𝓝 (pointLimit p x)) := by
  refine tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  rw [pointLimit_apply_of_lt hext x hn, List.Vector.getElem_def]
  exact (mem_wordCylinder_iff.1 (hγ n) j _).symm

/-- Along a common tail, any choice of streams extending the successive edge words converges to
the edge parameter. -/
theorem tendsto_edgeLimit (k : ℕ) (x : ℕ → Bool) {γ : ℕ → ℕ → ℕ}
    (hγ : ∀ m, γ m ∈ wordCylinder ((p (k + m + 1)).edge
      ⟨k, List.ofFn fun i : Fin m => x i, by simp⟩).toList) :
    Tendsto γ atTop (𝓝 (edgeLimit p k x)) := by
  refine tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with m hm
  rw [edgeLimit_apply_of_lt hext k x (by omega : j < k + m + 1), List.Vector.getElem_def]
  exact (mem_wordCylinder_iff.1 (hγ m) j _).symm

end GlobalApproximation

open GlobalApproximation

/-- **Fusion for the local G₀ dichotomy** (Miller, pp. 5–6). If each member of a chain is
realized by a local approximation for continuous parametrizations into a Hausdorff space, the
limit edge parameter realizes the pair of limit points at the ends of the edge. -/
theorem Data.edge_edgeLimit {X : Type*} [TopologicalSpace X] [T2Space X] {S : Data X}
    (hpoint : Continuous S.point) {k : ℕ} (hedge : Continuous (S.edge k))
    {p : ∀ n, GlobalApproximation n} (hext : ∀ n, (p (n + 1)).Extends (p n))
    {l : ∀ n, (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)}
    (hl : ∀ n, S.IsLocalApproximation (l n).1 (l n).2)
    (htrunc : ∀ n, truncate (l n).1 (l n).2 = p n) (x : ℕ → Bool) :
    S.edge k (edgeLimit p k x) =
      (S.point (pointLimit p (prependWord ((S.word k).1.toList ++ [false]) x)),
        S.point (pointLimit p (prependWord ((S.word k).2.toList ++ [true]) x))) := by
  let e (m : ℕ) : EdgeIndex (k + m + 1) := ⟨k, List.ofFn fun i : Fin m => x i, by simp⟩
  have hlevel : Tendsto (fun m => k + m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ k + m + 1)) tendsto_id
  have hlim (y : ℕ → Bool) :
      Tendsto (fun n => (l n).1 (List.Vector.ofFn fun i => y i)) atTop (𝓝 (pointLimit p y)) := by
    refine tendsto_pointLimit hext y fun n => ?_
    rw [← htrunc n, toList_point_truncate]
    exact mem_wordCylinder_ofFn_iff.2 rfl
  have htail : Tendsto (fun m => (l (k + m + 1)).2 (e m)) atTop (𝓝 (edgeLimit p k x)) := by
    refine tendsto_edgeLimit hext k x fun m => ?_
    rw [← htrunc _, toList_edge_truncate]
    exact mem_wordCylinder_ofFn_iff.2 rfl
  refine tendsto_nhds_unique ((hedge.tendsto _).comp htail) ?_
  have hpair := fun y z => ((hpoint.tendsto _).comp (hlim y)).prodMk_nhds
    ((hpoint.tendsto _).comp (hlim z))
  refine ((hpair _ _).comp hlevel).congr fun m => ?_
  -- The two words at this finite edge are exactly the prefixes of the infinite endpoints.
  have hword (w : List.Vector Bool k) (b : Bool) :
      (List.Vector.ofFn fun i : Fin (k + m + 1) => prependWord (w.toList ++ [b]) x i).toList =
        w.toList ++ b :: List.ofFn fun i : Fin m => x i := by
    rw [List.Vector.toList_ofFn, ofFn_prependWord _ x (m := m) (by simp; omega)]
    simp
  have hfst : S.edgeWordFst (e m) = List.Vector.ofFn fun i =>
      prependWord ((S.word k).1.toList ++ [false]) x i :=
    List.Vector.toList_injective <| by rw [hword]; simp [e]
  have hsnd : S.edgeWordSnd (e m) = List.Vector.ofFn fun i =>
      prependWord ((S.word k).2.toList ++ [true]) x i :=
    List.Vector.toList_injective <| by rw [hword]; simp [e]
  have := (S.isLocalApproximation_iff.1 (hl _)) (e m)
  rw [hfst, hsnd] at this
  exact this.symm

/-- **The limit of a coherent sequence of local approximations** (Miller, pp. 5–6). Let `X` be a
Hausdorff space and let the parametrizations `S.point` and `S.edge k` be continuous. Let `l n` be a
local `n`-approximation for each `n`, such that the initial segments of `l (n + 1)` extend those of
`l n`. Then some continuous map of Cantor space sends the ends of every edge built along the words
of index `k` to a pair parametrized by `S.edge k`. -/
theorem Data.exists_continuous_forall_mem_range_edge {X : Type*} {S : Data X}
    [TopologicalSpace X] [T2Space X]
    (hpoint : Continuous S.point) (hedge : ∀ k, Continuous (S.edge k))
    {l : ∀ n, (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)}
    (hl : ∀ n, S.IsLocalApproximation (l n).1 (l n).2)
    (hext : ∀ n, (GlobalApproximation.truncate (l (n + 1)).1 (l (n + 1)).2).Extends
      (GlobalApproximation.truncate (l n).1 (l n).2)) :
    ∃ φ : (ℕ → Bool) → X, Continuous φ ∧ ∀ k x,
      (φ (prependWord ((S.word k).1.toList ++ [false]) x),
        φ (prependWord ((S.word k).2.toList ++ [true]) x)) ∈ Set.range (S.edge k) := by
  let p (n : ℕ) := truncate (l n).1 (l n).2
  exact ⟨S.point ∘ pointLimit p, hpoint.comp (continuous_pointLimit p), fun k x =>
    ⟨edgeLimit p k x, Data.edge_edgeLimit hpoint (hedge k) hext hl (fun _ => rfl) x⟩⟩

end TauCeti.LocalGZero
