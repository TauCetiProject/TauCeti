/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Asymptotic dimension

The asymptotic dimension of a pseudometric space `X`, introduced by Gromov, is the least `n`
such that, at every scale `r`, the space can be painted with `n + 1` colours so that the patches
of one colour are uniformly bounded and more than `r` apart. It is a large-scale analogue of the
covering dimension: it ignores the local structure of `X` and is an invariant of
quasi-isometry.

A set `s` has *dimension zero at scale `r`* (`Metric.HasDimZeroAtScale s r`) if it is covered by a
uniformly bounded family of subsets of `X` any two of which are `r`-disjoint, that is, every
point of one is at distance more than `r` from every point of the other. Equivalently
(`Metric.hasDimZeroAtScale_iff_exists_dist_le_of_reflTransGen`), the points of `s` joined to one
another by chains in `s` with steps at most `r` are uniformly close together: the patches can be
taken to be these chain components. The property only becomes harder as `r` grows: at scale `0`
every subset of `X` has it.

`Metric.AsdimLE X n` says that for every `r` the space is the union of `n + 1` sets of dimension
zero at scale `r`, and `Metric.asdim X : ℕ∞` is the least such `n`, or `⊤` if there is none. The
empty space has asymptotic dimension `0`.

## Main definitions

* `Metric.HasDimZeroAtScale s r`: `s` is covered by a uniformly bounded family of pairwise
  `r`-disjoint subsets.
* `Metric.AsdimLE X n`: at every scale, `X` is a union of `n + 1` sets of dimension zero.
* `Metric.asdim X`: the asymptotic dimension of `X`, in `ℕ∞`.

## Main results

* `Metric.HasDimZeroAtScale.mono`: dimension zero at a scale passes to subsets and to smaller
  scales.
* `Bornology.IsBounded.hasDimZeroAtScale`: a bounded set has dimension zero at every scale.
* `Metric.IsSeparated.hasDimZeroAtScale`: an `r`-separated set has dimension zero at scale `r`.
* `Metric.hasDimZeroAtScale_zero`: every set has dimension zero at scale `0`.
* `Metric.hasDimZeroAtScale_iff_exists_dist_le_of_reflTransGen`: the characterization by chains.
* `Metric.AsdimLE.mono`: `Metric.AsdimLE X n` is monotone in `n`.
* `Metric.asdim_le_iff`: `Metric.asdim X ≤ n` if and only if `Metric.AsdimLE X n`.
* `Metric.asdim_eq_zero_of_isBounded_univ`: a bounded space has asymptotic dimension `0`.

## References

* M. Gromov, *Asymptotic invariants of infinite groups*, in Geometric Group Theory, Vol. 2,
  London Math. Soc. Lecture Note Ser. 182, Cambridge University Press (1993).
* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017).
-/

public section

open Set Bornology
open scoped NNReal ENNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {s t : Set X} {r r' : ℝ≥0}

/-! ### Dimension zero at a scale -/

/-- A set `s` has *dimension zero at scale `r`* if there are a bound `D` and a family `𝒰` of
subsets of `X` covering `s` such that any two points of one member are at distance at most `D`,
and any two points of distinct members are at distance more than `r`. -/
def HasDimZeroAtScale (s : Set X) (r : ℝ≥0) : Prop :=
  ∃ (D : ℝ≥0) (𝒰 : Set (Set X)), s ⊆ ⋃₀ 𝒰 ∧
    (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
    𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y

theorem hasDimZeroAtScale_iff :
    HasDimZeroAtScale s r ↔ ∃ (D : ℝ≥0) (𝒰 : Set (Set X)), s ⊆ ⋃₀ 𝒰 ∧
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y :=
  Iff.rfl

/-- Dimension zero at a scale passes to subsets and to smaller scales. -/
theorem HasDimZeroAtScale.mono (h : HasDimZeroAtScale s r) (hts : t ⊆ s) (hr : r' ≤ r) :
    HasDimZeroAtScale t r' := by
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := h
  exact ⟨D, 𝒰, hts.trans hcov, hD, hdisj.mono' fun U V hUV x hx y hy ↦
    (NNReal.coe_le_coe.2 hr).trans_lt (hUV x hx y hy)⟩

theorem HasDimZeroAtScale.subset (h : HasDimZeroAtScale s r) (hts : t ⊆ s) :
    HasDimZeroAtScale t r :=
  h.mono hts le_rfl

/-- Dimension zero at a scale is antitone in the scale. -/
theorem antitone_hasDimZeroAtScale (s : Set X) : Antitone (HasDimZeroAtScale s) :=
  fun _ _ hr h ↦ h.mono subset_rfl hr

/-- A bounded set has dimension zero at every scale: it is covered by itself. -/
theorem _root_.Bornology.IsBounded.hasDimZeroAtScale (hs : IsBounded s) (r : ℝ≥0) :
    HasDimZeroAtScale s r :=
  ⟨⟨diam s, diam_nonneg⟩, {s}, by simp, by
    rintro U rfl x hx y hy
    exact dist_le_diam_of_mem hs hx hy, pairwise_singleton _ _⟩

/-- An `r`-separated set has dimension zero at scale `r`: it is covered by its singletons. -/
theorem IsSeparated.hasDimZeroAtScale (h : IsSeparated r s) : HasDimZeroAtScale s r := by
  refine ⟨0, (fun x ↦ {x}) '' s, fun x hx ↦ mem_sUnion.2 ⟨{x}, mem_image_of_mem _ hx, rfl⟩,
    ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩ x rfl y rfl
    simp
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne x' rfl y' rfl
    have hxy : (r : ℝ≥0∞) < edist x' y' := h hx hy fun hxy ↦ hne (hxy ▸ rfl)
    rwa [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at hxy

@[simp]
theorem hasDimZeroAtScale_empty (r : ℝ≥0) : HasDimZeroAtScale (∅ : Set X) r :=
  isBounded_empty.hasDimZeroAtScale r

/-- **Chains.** A set `s` has dimension zero at scale `r` if and only if there is a bound `D` on
the distance between any two points of `s` that are joined by a chain of points of `s` with
consecutive distances at most `r`. -/
theorem hasDimZeroAtScale_iff_exists_dist_le_of_reflTransGen :
    HasDimZeroAtScale s r ↔ ∃ D : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s,
      Relation.ReflTransGen (fun a b ↦ a ∈ s ∧ b ∈ s ∧ dist a b ≤ r) x y → dist x y ≤ D := by
  set R : X → X → Prop := fun a b ↦ a ∈ s ∧ b ∈ s ∧ dist a b ≤ r
  constructor
  · -- A chain starting in a member of the cover stays in that member, by disjointness.
    rintro ⟨D, 𝒰, hcov, hD, hdisj⟩
    refine ⟨D, fun x hx y _ hxy ↦ ?_⟩
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 (hcov hx)
    have hchain : ∀ z, Relation.ReflTransGen R x z → z ∈ U := by
      intro z hz
      induction hz with
      | refl => exact hxU
      | tail _ hbc ih =>
        obtain ⟨-, hc, hbc⟩ := hbc
        obtain ⟨V, hV, hcV⟩ := mem_sUnion.1 (hcov hc)
        by_contra hcU
        exact (hdisj hU hV (fun hUV ↦ hcU (hUV ▸ hcV)) _ ih _ hcV).not_ge hbc
    exact hD U hU x hxU y (hchain y hxy)
  · -- Conversely, the chain components of the points of `s` form the required cover.
    rintro ⟨D, hD⟩
    have : Std.Symm R := ⟨fun a b h ↦ ⟨h.2.1, h.1, dist_comm a b ▸ h.2.2⟩⟩
    have hsymm {a b : X} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a :=
      Std.Symm.symm _ _ h
    have hmem {a b : X} (ha : a ∈ s) (h : Relation.ReflTransGen R a b) : b ∈ s := by
      rcases h.cases_tail with rfl | ⟨c, -, hcb⟩
      exacts [ha, hcb.2.1]
    refine ⟨D, (fun x ↦ {y | Relation.ReflTransGen R x y}) '' s,
      fun x hx ↦ mem_sUnion.2 ⟨_, mem_image_of_mem _ hx, Relation.ReflTransGen.refl⟩, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ x hx y hy
      exact hD x (hmem hz hx) y (hmem hz hy) ((hsymm hx).trans hy)
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hne x hx y hy
      by_contra! hxy
      have hzw : Relation.ReflTransGen R z w :=
        (hx.tail ⟨hmem hz hx, hmem hw hy, hxy⟩).trans (hsymm hy)
      exact hne (ext fun u ↦ ⟨fun hu ↦ (hsymm hzw).trans hu, fun hu ↦ hzw.trans hu⟩)

/-- Every set has dimension zero at scale `0`: points joined by a chain of steps of length `0`
are at distance `0` from each other. -/
@[simp]
theorem hasDimZeroAtScale_zero (s : Set X) : HasDimZeroAtScale s 0 :=
  hasDimZeroAtScale_iff_exists_dist_le_of_reflTransGen.2 ⟨0, fun x _ y _ hxy ↦ by
    induction hxy with
    | refl => simp
    | tail _ hbc ih =>
      have hbc' := hbc.2.2
      have ih := ih hbc.1
      push_cast at ih hbc' ⊢
      exact (dist_triangle _ _ _).trans (add_nonpos ih hbc')⟩

/-! ### Asymptotic dimension -/

variable (X) in
/-- The asymptotic dimension of `X` is at most `n`: for every scale `r`, the space `X` is the
union of `n + 1` sets each of dimension zero at scale `r`. -/
def AsdimLE (n : ℕ) : Prop :=
  ∀ r : ℝ≥0, ∃ s : Fin (n + 1) → Set X, (⋃ i, s i) = univ ∧ ∀ i, HasDimZeroAtScale (s i) r

theorem asdimLE_iff {n : ℕ} :
    AsdimLE X n ↔
      ∀ r : ℝ≥0, ∃ s : Fin (n + 1) → Set X, (⋃ i, s i) = univ ∧ ∀ i, HasDimZeroAtScale (s i) r :=
  Iff.rfl

/-- `Metric.AsdimLE X n` is monotone in `n`: reindex the colouring along a surjection
`Fin (n + 1) → Fin (m + 1)`. -/
theorem AsdimLE.mono {m n : ℕ} (h : AsdimLE X m) (hmn : m ≤ n) : AsdimLE X n := by
  intro r
  obtain ⟨s, hs, hr⟩ := h r
  have hf := Function.invFun_surjective (Fin.castLE_injective (Nat.succ_le_succ hmn))
  exact ⟨s ∘ Function.invFun (Fin.castLE (Nat.succ_le_succ hmn)), (hf.iUnion_comp s).trans hs,
    fun i ↦ hr _⟩

variable (X) in
theorem monotone_asdimLE : Monotone (AsdimLE X) :=
  fun _ _ hmn h ↦ h.mono hmn

/-- Asymptotic dimension at most `0` means that the whole space has dimension zero at every
scale. -/
theorem asdimLE_zero_iff : AsdimLE X 0 ↔ ∀ r : ℝ≥0, HasDimZeroAtScale (univ : Set X) r := by
  refine ⟨fun h r ↦ ?_, fun h r ↦ ⟨fun _ ↦ univ, iUnion_const _, fun _ ↦ h r⟩⟩
  obtain ⟨s, hs, hr⟩ := h r
  exact ((iSup_unique (ι := Fin 1) (f := s)).symm.trans hs) ▸ hr _

variable (X) in
/-- The asymptotic dimension of a pseudometric space: the least `n` such that
`Metric.AsdimLE X n`, and `⊤` if there is no such `n`. -/
noncomputable def asdim : ℕ∞ :=
  ⨅ n : {n : ℕ // AsdimLE X n}, ((n : ℕ) : ℕ∞)

theorem AsdimLE.asdim_le {n : ℕ} (h : AsdimLE X n) : asdim X ≤ n :=
  iInf_le (fun m : {m : ℕ // AsdimLE X m} ↦ ((m : ℕ) : ℕ∞)) ⟨n, h⟩

/-- The asymptotic dimension is at most `n` if and only if `Metric.AsdimLE X n`. -/
theorem asdim_le_iff {n : ℕ} : asdim X ≤ n ↔ AsdimLE X n := by
  refine ⟨fun h ↦ ?_, AsdimLE.asdim_le⟩
  cases isEmpty_or_nonempty {m : ℕ // AsdimLE X m} with
  | inl hX =>
    rw [asdim, ENat.iInf_eq_top_of_isEmpty] at h
    exact absurd h (by simp)
  | inr hX =>
    obtain ⟨⟨m, hm⟩, hmin⟩ := ENat.exists_eq_iInf fun m : {m : ℕ // AsdimLE X m} ↦ ((m : ℕ) : ℕ∞)
    rw [asdim, ← hmin, Nat.cast_le] at h
    exact hm.mono h

theorem lt_asdim_iff {n : ℕ} : n < asdim X ↔ ¬AsdimLE X n := by
  rw [← asdim_le_iff, not_le]

theorem asdim_eq_top_iff : asdim X = ⊤ ↔ ∀ n, ¬AsdimLE X n := by
  simp [asdim]

theorem asdim_lt_top_iff : asdim X < ⊤ ↔ ∃ n, AsdimLE X n := by
  simp [lt_top_iff_ne_top, asdim_eq_top_iff]

theorem asdim_eq_zero_iff : asdim X = 0 ↔ AsdimLE X 0 := by
  rw [← nonpos_iff_eq_zero]
  exact_mod_cast asdim_le_iff (X := X) (n := 0)

/-- A bounded space has asymptotic dimension `0`. -/
theorem asdim_eq_zero_of_isBounded_univ (hX : IsBounded (univ : Set X)) : asdim X = 0 :=
  asdim_eq_zero_iff.2 <| asdimLE_zero_iff.2 hX.hasDimZeroAtScale

end Metric
