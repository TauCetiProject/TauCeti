/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Topology.Compactification.SeparationMatrix.Stratum

/-!
# Corner charts of the extended separation matrices

The extended separation matrices (`TauCeti.IsSeparationMatrix`) compactify the families of times
`τ : S → ℝ` modulo a common translation. Their strata (`TauCeti.separationStratum`) are indexed by
ordered partitions of the indices into blocks: within a block the times stay at finite separations,
and each block is infinitely far ahead of the earlier ones. This file shows that a
neighbourhood of a stratum in the compactification is homeomorphic to the product of a real vector
space with the corner `[0, ∞)^k`, whose corner coordinates are the *gluing parameters* `ρ = e^{-T}`
of the time gaps `T` between consecutive blocks.

Let `b : S → Fin (k + 1)` put the indices into `k + 1` blocks, with a base point `c m` in the block
`m` (`b (c m) = m`). There are `k` breaks, the break `m : Fin k` separating the blocks
`m.castSucc` and `m.succ`. Given times `x : S → ℝ` within the blocks and gluing parameters
`ρ : Fin k → ℝ≥0`, run each block a time `T m = -log (ρ m) ∈ (-∞, ⊤]` ahead of the previous one.
The matrix of separations of the result is `TauCeti.separationCornerMatrix b x ρ`:

`D i j = (x i - x j) - log ∏_{b j < m.succ ≤ b i} ρ m` for `b j ≤ b i`,

and `D i j = (x i - x j) + log ∏_{b i < m.succ ≤ b j} ρ m` otherwise, with `log 0 = ⊥`.

* **Positive parameters.** When every `ρ m` is positive, the matrix is the separation matrix of the
  times `x i + t (b i)`, where the block `a` starts at the time `t a = ∑_{m.succ ≤ a} T m`
  (`TauCeti.separationCornerMatrix_eq_separationMatrix`). In general it is an extended separation
  matrix (`TauCeti.isSeparationMatrix_separationCornerMatrix`), by continuity in `ρ`.
* **Faces.** An entry `D i j` is `⊤` exactly when one of the breaks between the blocks of `j` and of
  `i` has gluing parameter `0` (`TauCeti.separationCornerMatrix_apply_eq_top_iff`). So the matrix
  is a separation matrix, with no break, exactly when all gluing parameters are positive
  (`TauCeti.separationCornerMatrix_mem_range_separationMatrix_iff`), and it lies in the stratum of
  `b`, with all `k` breaks, exactly when they all vanish
  (`TauCeti.separationCornerMatrix_mem_separationStratum_iff`). At `ρ = 0` it is assembled from the
  separation matrices of `x` on the blocks (`TauCeti.separationCornerMatrix_zero`).
* **The corner chart.** The extended separation matrices with `D i j ≠ ⊥` whenever `b j ≤ b i`
  form a set `TauCeti.separationCornerSet b`, which contains the stratum of `b`
  (`TauCeti.separationStratum_subset_separationCornerSet`) and is open in the compactification
  (`TauCeti.separationCornerSet_mem_nhdsWithin`). For finite `S`, the corner matrix is a
  homeomorphism

  `TauCeti.separationCornerChart b c hc : ker (x ↦ x ∘ c) × (Fin k → ℝ≥0) ≃ₜ separationCornerSet b`

  from the times vanishing at the base points and the gluing parameters onto this set. Its inverse
  reads `x i = D i (c (b i))` and `ρ m = exp (-D (c m.succ) (c m.castSucc))`.
* **The charts cover.** For finite nonempty `S`, every extended separation matrix lies in the
  stratum of a surjective `b : S → Fin (k + 1)` for some `k`
  (`TauCeti.IsSeparationMatrix.exists_surjective_mem_separationStratum`), hence in the domain of a
  corner chart.

The gluing parameter `ρ = e^{-T}` is the one in which the trajectories of the Euclidean quartic
converge smoothly to broken trajectories (`TauCeti.Analysis.Calculus.Morse.Quartic.Gluing`), and
the compactified spaces of trajectories of the quartic are spaces of extended separation matrices
(`TauCeti.quarticConnectingOrbitSeparationHomeomorph`).

## Main definitions

* `TauCeti.gluingProduct ρ a c`: the product of the gluing parameters of the breaks crossed from
  the block `a` up to the block `c`.
* `TauCeti.separationCornerMatrix b x ρ`: the extended separation matrix with times `x` within the
  blocks and gluing parameters `ρ` between them.
* `TauCeti.separationCornerSet b`: the domain of the corner chart, a neighbourhood of the stratum
  of `b`.
* `TauCeti.separationCornerChart b c hc`: the corner chart.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (the compactified spaces of broken trajectories, with one
  gluing parameter for each break).
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713, Theorem 2.3 and Remark 2.4
  (the corner charts of the compactified trajectory spaces, with one gluing parameter per break).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal ENNReal

namespace TauCeti

variable {S : Type*} {k : ℕ}

/-! ### Gluing parameters -/

/-- The product of the gluing parameters `ρ m` of the breaks crossed from the block `a` up to the
block `c`: the breaks `m` with `a < m.succ ≤ c`. It is `1` when `c ≤ a`
(`TauCeti.gluingProduct_eq_one_of_le`). -/
def gluingProduct (ρ : Fin k → ℝ≥0) (a c : Fin (k + 1)) : ℝ≥0 :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ a < m.succ ∧ m.succ ≤ c), ρ m

theorem gluingProduct_def (ρ : Fin k → ℝ≥0) (a c : Fin (k + 1)) :
    gluingProduct ρ a c = ∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ a < m.succ ∧ m.succ ≤ c), ρ m :=
  (rfl)

theorem gluingProduct_eq_one_of_le (ρ : Fin k → ℝ≥0) {a c : Fin (k + 1)} (h : c ≤ a) :
    gluingProduct ρ a c = 1 :=
  Finset.prod_eq_one fun m hm ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def] at hm h
    omega

@[simp]
theorem gluingProduct_self (ρ : Fin k → ℝ≥0) (a : Fin (k + 1)) : gluingProduct ρ a a = 1 :=
  gluingProduct_eq_one_of_le ρ le_rfl

/-- Crossing the single break `m` multiplies by its gluing parameter. -/
@[simp]
theorem gluingProduct_castSucc_succ (ρ : Fin k → ℝ≥0) (m : Fin k) :
    gluingProduct ρ m.castSucc m.succ = ρ m := by
  rw [gluingProduct, ← Finset.prod_singleton ρ m]
  congr 1
  ext m'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def,
    Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  omega

theorem gluingProduct_eq_zero_iff {ρ : Fin k → ℝ≥0} {a c : Fin (k + 1)} :
    gluingProduct ρ a c = 0 ↔ ∃ m, a < m.succ ∧ m.succ ≤ c ∧ ρ m = 0 := by
  simp [gluingProduct, Finset.prod_eq_zero_iff, and_assoc]

/-- At vanishing gluing parameters, the product over a nonempty range of breaks vanishes. -/
theorem gluingProduct_zero_eq_zero_of_lt {a c : Fin (k + 1)} (h : a < c) :
    gluingProduct (0 : Fin k → ℝ≥0) a c = 0 := by
  obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 (h.trans_le' (Fin.zero_le _)).ne'
  exact gluingProduct_eq_zero_iff.2 ⟨m, hm ▸ h, hm.le, rfl⟩

/-- Crossing the breaks from the block `a` up to `b` and then up to `c` crosses those from `a` up
to `c`. -/
theorem gluingProduct_mul_gluingProduct (ρ : Fin k → ℝ≥0) {a b c : Fin (k + 1)} (hab : a ≤ b)
    (hbc : b ≤ c) : gluingProduct ρ a b * gluingProduct ρ b c = gluingProduct ρ a c := by
  -- Split the breaks crossed from `a` up to `c` at the block `b`.
  rw [gluingProduct, gluingProduct, gluingProduct, ← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun m : Fin k ↦ a < m.succ ∧ m.succ ≤ c) (fun m ↦ m.succ ≤ b),
    Finset.filter_filter, Finset.filter_filter]
  rw [Fin.le_def] at hab hbc
  congr 1 <;> refine Finset.prod_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def] <;> omega

/-- For positive gluing parameters, every product of gluing parameters is positive. -/
theorem gluingProduct_ne_zero {ρ : Fin k → ℝ≥0} (hρ : ∀ m, ρ m ≠ 0) (a c : Fin (k + 1)) :
    gluingProduct ρ a c ≠ 0 := fun h ↦ by
  obtain ⟨m, -, -, hm⟩ := gluingProduct_eq_zero_iff.1 h
  exact hρ m hm

theorem continuous_gluingProduct (a c : Fin (k + 1)) :
    Continuous fun ρ : Fin k → ℝ≥0 ↦ gluingProduct ρ a c :=
  continuous_finsetProd _ fun m _ ↦ continuous_apply m

/-- The time at which the block `a` starts when the break `m` lasts `-log (ρ m)`: the sum of the
durations of the breaks before the block. -/
def blockStartTime (ρ : Fin k → ℝ≥0) (a : Fin (k + 1)) : ℝ :=
  -∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.succ ≤ a), Real.log (ρ m)

theorem blockStartTime_def (ρ : Fin k → ℝ≥0) (a : Fin (k + 1)) :
    blockStartTime ρ a = -∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.succ ≤ a), Real.log (ρ m) :=
  (rfl)

/-- The first block starts at time `0`. -/
@[simp]
theorem blockStartTime_zero (ρ : Fin k → ℝ≥0) : blockStartTime ρ 0 = 0 := by
  simp [blockStartTime, Fin.succ_ne_zero]

/-- The block `a.succ` starts a time `-log (ρ a)` after the block `a.castSucc`. -/
theorem blockStartTime_succ (ρ : Fin k → ℝ≥0) (a : Fin k) :
    blockStartTime ρ a.succ = blockStartTime ρ a.castSucc - Real.log (ρ a) := by
  have hsplit : Finset.univ.filter (fun m : Fin k ↦ m.succ ≤ a.succ) =
      insert a (Finset.univ.filter (fun m : Fin k ↦ m.succ ≤ a.castSucc)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [blockStartTime, blockStartTime, hsplit,
    Finset.sum_insert (by simp [Fin.succ_le_castSucc_iff])]
  ring

/-- For positive gluing parameters, the block `a` starts at minus the logarithm of the product of
the gluing parameters of the breaks before it. -/
theorem blockStartTime_eq_neg_log_gluingProduct {ρ : Fin k → ℝ≥0} (hρ : ∀ m, ρ m ≠ 0)
    (a : Fin (k + 1)) : blockStartTime ρ a = -Real.log (gluingProduct ρ 0 a) := by
  simp [blockStartTime, gluingProduct, Real.log_prod fun m _ ↦ NNReal.coe_ne_zero.2 (hρ m),
    Fin.succ_pos]

/-- For positive gluing parameters, the time from the start of the block `a` to that of a later
block `c` is minus the logarithm of the product of the gluing parameters in between. -/
theorem blockStartTime_sub_blockStartTime {ρ : Fin k → ℝ≥0} (hρ : ∀ m, ρ m ≠ 0)
    {a c : Fin (k + 1)} (h : a ≤ c) :
    blockStartTime ρ c - blockStartTime ρ a = -Real.log (gluingProduct ρ a c) := by
  have hne (a c : Fin (k + 1)) : (gluingProduct ρ a c : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.2 (gluingProduct_ne_zero hρ a c)
  rw [blockStartTime_eq_neg_log_gluingProduct hρ, blockStartTime_eq_neg_log_gluingProduct hρ,
    ← gluingProduct_mul_gluingProduct ρ (Fin.zero_le a) h, NNReal.coe_mul,
    Real.log_mul (hne _ _) (hne _ _)]
  ring

/-! ### The corner matrix -/

/-- The **corner matrix** of times `x` within the blocks of `b : S → Fin (k + 1)` and gluing
parameters `ρ` between them: each block runs a time `-log (ρ m)` ahead of the previous one, the
break `m` separating the blocks `m.castSucc` and `m.succ`. For positive parameters it is a
separation matrix (`TauCeti.separationCornerMatrix_eq_separationMatrix`), and a vanishing parameter
breaks the blocks on its two sides infinitely far apart
(`TauCeti.separationCornerMatrix_apply_eq_top_iff`). -/
def separationCornerMatrix (b : S → Fin (k + 1)) (x : S → ℝ) (ρ : Fin k → ℝ≥0) :
    S → S → EReal := fun i j ↦
  ((x i - x j : ℝ) : EReal) +
    if b j ≤ b i then -ENNReal.log (gluingProduct ρ (b j) (b i))
    else ENNReal.log (gluingProduct ρ (b i) (b j))

variable {b : S → Fin (k + 1)} {x : S → ℝ} {ρ : Fin k → ℝ≥0}

theorem separationCornerMatrix_apply_of_le {i j : S} (h : b j ≤ b i) :
    separationCornerMatrix b x ρ i j =
      ((x i - x j : ℝ) : EReal) - ENNReal.log (gluingProduct ρ (b j) (b i)) := by
  simp [separationCornerMatrix, h, sub_eq_add_neg]

theorem separationCornerMatrix_apply_of_gt {i j : S} (h : b i < b j) :
    separationCornerMatrix b x ρ i j =
      ((x i - x j : ℝ) : EReal) + ENNReal.log (gluingProduct ρ (b i) (b j)) := by
  simp [separationCornerMatrix, h.not_ge]

/-- Within a block, the corner matrix records the separations of the times `x`. -/
theorem separationCornerMatrix_apply_of_eq {i j : S} (h : b i = b j) :
    separationCornerMatrix b x ρ i j = ((x i - x j : ℝ) : EReal) := by
  rw [separationCornerMatrix_apply_of_le h.ge, h, gluingProduct_self]
  simp

/-- The corner matrix depends continuously on the times and on the gluing parameters. -/
theorem continuous_separationCornerMatrix (b : S → Fin (k + 1)) :
    Continuous fun p : (S → ℝ) × (Fin k → ℝ≥0) ↦ separationCornerMatrix b p.1 p.2 := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hlog (a c : Fin (k + 1)) :
      Continuous fun p : (S → ℝ) × (Fin k → ℝ≥0) ↦
        ENNReal.log (gluingProduct p.2 a c : ℝ≥0∞) :=
    ENNReal.continuous_log.comp
      (ENNReal.continuous_coe.comp ((continuous_gluingProduct a c).comp continuous_snd))
  have hx : Continuous fun p : (S → ℝ) × (Fin k → ℝ≥0) ↦ p.1 i - p.1 j :=
    ((continuous_apply i).comp continuous_fst).sub ((continuous_apply j).comp continuous_fst)
  -- The addition of `EReal` is continuous where its first summand is real.
  have hadd {g : (S → ℝ) × (Fin k → ℝ≥0) → EReal} (hg : Continuous g) :
      Continuous fun p ↦ ((p.1 i - p.1 j : ℝ) : EReal) + g p :=
    continuous_iff_continuousAt.2 fun p ↦
      (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).comp
        ((continuous_coe_real_ereal.comp hx).prodMk hg).continuousAt
  by_cases h : b j ≤ b i
  · simpa only [separationCornerMatrix, h, ↓reduceIte, Pi.neg_apply] using hadd (hlog _ _).neg
  · simpa only [separationCornerMatrix, h, ↓reduceIte] using hadd (hlog _ _)

/-- **Positive gluing parameters.** When every gluing parameter is positive, the corner matrix is
the separation matrix of the times `x i` shifted by the start `TauCeti.blockStartTime ρ (b i)` of
the block of `i`. -/
theorem separationCornerMatrix_eq_separationMatrix (hρ : ∀ m, ρ m ≠ 0) :
    separationCornerMatrix b x ρ = separationMatrix fun i ↦ x i + blockStartTime ρ (b i) := by
  have hlog (a c : Fin (k + 1)) :
      ENNReal.log (gluingProduct ρ a c : ℝ≥0∞) = (Real.log (gluingProduct ρ a c) : EReal) :=
    ENNReal.log_of_nnreal (gluingProduct_ne_zero hρ a c)
  funext i j
  rw [separationMatrix_apply]
  rcases le_or_gt (b j) (b i) with h | h
  · rw [separationCornerMatrix_apply_of_le h, hlog, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith [blockStartTime_sub_blockStartTime hρ h]
  · rw [separationCornerMatrix_apply_of_gt h, hlog, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith [blockStartTime_sub_blockStartTime hρ h.le]

/-- **The corner matrix is an extended separation matrix**, for all gluing parameters, vanishing or
not. -/
theorem isSeparationMatrix_separationCornerMatrix (b : S → Fin (k + 1)) (x : S → ℝ)
    (ρ : Fin k → ℝ≥0) : IsSeparationMatrix (separationCornerMatrix b x ρ) := by
  have hρ : Tendsto (fun ε : ℝ≥0 ↦ ρ + fun _ : Fin k ↦ ε) (𝓝[>] 0) (𝓝 ρ) := by
    have hcont : Continuous fun ε : ℝ≥0 ↦ ρ + fun _ : Fin k ↦ ε :=
      continuous_const.add (continuous_pi fun _ ↦ continuous_id)
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [← Pi.zero_def, add_zero] at h
  have hlim := ((continuous_separationCornerMatrix b).tendsto (x, ρ)).comp
    (tendsto_const_nhds.prodMk_nhds hρ : Tendsto (fun ε : ℝ≥0 ↦ (x, ρ + fun _ : Fin k ↦ ε))
      (𝓝[>] 0) (𝓝 (x, ρ)))
  refine IsSeparationMatrix.of_tendsto ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Function.comp_apply, separationCornerMatrix_eq_separationMatrix fun m ↦ by simp [hε.ne']]
  exact isSeparationMatrix_separationMatrix _

/-! ### Faces -/

/-- **The faces of the corner chart.** An entry of the corner matrix is `⊤` exactly when one of
the breaks between the blocks of `j` and of `i` has gluing parameter `0`. -/
theorem separationCornerMatrix_apply_eq_top_iff {i j : S} :
    separationCornerMatrix b x ρ i j = ⊤ ↔ ∃ m, b j < m.succ ∧ m.succ ≤ b i ∧ ρ m = 0 := by
  rcases le_or_gt (b j) (b i) with h | h
  · rw [separationCornerMatrix_apply_of_le h, sub_eq_add_neg, EReal.coe_add_eq_top_iff]
    simp [← gluingProduct_eq_zero_iff]
  · rw [separationCornerMatrix_apply_of_gt h, EReal.coe_add_eq_top_iff, ENNReal.log_eq_top_iff]
    exact ⟨fun h' ↦ absurd h' ENNReal.coe_ne_top,
      fun ⟨m, h₁, h₂, _⟩ ↦ absurd (h₁.trans_le h₂) h.not_gt⟩

/-- The corner matrix has no infinite entry, and so is a separation matrix, exactly when every
gluing parameter is positive: no block is broken off. -/
theorem separationCornerMatrix_mem_range_separationMatrix_iff (hb : Function.Surjective b) :
    separationCornerMatrix b x ρ ∈ range separationMatrix ↔ ∀ m, ρ m ≠ 0 := by
  rw [mem_range_separationMatrix_iff]
  refine ⟨fun ⟨_, hfin⟩ m hm ↦ ?_, fun hρ ↦ ⟨isSeparationMatrix_separationCornerMatrix b x ρ,
    fun i j h ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hb m.succ
    obtain ⟨j, hj⟩ := hb m.castSucc
    exact hfin i j (separationCornerMatrix_apply_eq_top_iff.2
      ⟨m, hj ▸ @Fin.castSucc_lt_succ _ m, hi.ge, hm⟩)
  · obtain ⟨m, -, -, hm⟩ := separationCornerMatrix_apply_eq_top_iff.1 h
    exact hρ m hm

/-- In the stratum of `b`, every block is infinitely far ahead of the previous ones: the corner
matrix lies in this stratum exactly when every gluing parameter vanishes. -/
theorem separationCornerMatrix_mem_separationStratum_iff (hb : Function.Surjective b) :
    separationCornerMatrix b x ρ ∈ separationStratum b ↔ ρ = 0 := by
  rw [mem_separationStratum_iff]
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun hρ ↦
    ⟨isSeparationMatrix_separationCornerMatrix b x ρ, fun i j ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hb m.succ
    obtain ⟨j, hj⟩ := hb m.castSucc
    obtain ⟨m', h₁, h₂, hm'⟩ := separationCornerMatrix_apply_eq_top_iff.1
      ((h.2 i j).2 (hi ▸ hj ▸ @Fin.castSucc_lt_succ _ m))
    rw [hi, Fin.succ_le_succ_iff] at h₂
    rw [hj, Fin.castSucc_lt_succ_iff] at h₁
    rwa [← le_antisymm h₂ h₁]
  · subst hρ
    rw [separationCornerMatrix_apply_eq_top_iff, ← gluingProduct_eq_zero_iff]
    exact ⟨fun h ↦ lt_of_not_ge fun h' ↦ by simp [gluingProduct_eq_one_of_le _ h'] at h,
      gluingProduct_zero_eq_zero_of_lt⟩

/-- **The corner of the chart.** At vanishing gluing parameters, the corner matrix is assembled
from the separation matrices of the times `x` on the blocks, every block infinitely far ahead of
the previous ones. -/
theorem separationCornerMatrix_zero (b : S → Fin (k + 1)) (x : S → ℝ) :
    separationCornerMatrix b x 0 =
      blockSeparationMatrix b fun m ↦ separationMatrix fun i : {i // b i = m} ↦ x i := by
  funext i j
  rcases lt_trichotomy (b j) (b i) with h | h | h
  · rw [blockSeparationMatrix_apply_of_lt h, separationCornerMatrix_apply_eq_top_iff,
      ← gluingProduct_eq_zero_iff]
    exact gluingProduct_zero_eq_zero_of_lt h
  · rw [blockSeparationMatrix_apply_of_eq rfl h, separationCornerMatrix_apply_of_eq h.symm,
      separationMatrix_apply]
  · simp [blockSeparationMatrix_apply_of_gt h, separationCornerMatrix_apply_of_gt h,
      gluingProduct_zero_eq_zero_of_lt h]

/-! ### The domain of the corner chart -/

section CornerSet

variable {ι : Type*} [LinearOrder ι]

/-- The domain of the corner chart of the stratum of `b`: the extended separation matrices in
which no index is infinitely far behind an index of an earlier or the same fibre of `b`. It
contains the stratum of `b` (`TauCeti.separationStratum_subset_separationCornerSet`) and is open in
the compactification (`TauCeti.separationCornerSet_mem_nhdsWithin`). -/
def separationCornerSet (b : S → ι) : Set (S → S → EReal) :=
  {D | IsSeparationMatrix D ∧ ∀ i j, b j ≤ b i → D i j ≠ ⊥}

theorem mem_separationCornerSet_iff {b : S → ι} {D : S → S → EReal} :
    D ∈ separationCornerSet b ↔ IsSeparationMatrix D ∧ ∀ i j, b j ≤ b i → D i j ≠ ⊥ :=
  Iff.rfl

/-- In the domain of the corner chart, an entry `D i j` with `b i ≤ b j` is not `⊤`. -/
theorem apply_ne_top_of_mem_separationCornerSet {b : S → ι} {D : S → S → EReal}
    (hD : D ∈ separationCornerSet b) {i j : S} (h : b i ≤ b j) : D i j ≠ ⊤ :=
  fun ht ↦ hD.2 j i h (hD.1.apply_eq_bot_iff.2 ht)

/-- The domain of the corner chart contains the stratum of `b`. -/
theorem separationStratum_subset_separationCornerSet (b : S → ι) :
    separationStratum b ⊆ separationCornerSet b :=
  fun _ hD ↦ ⟨separationStratum_subset_setOf_isSeparationMatrix b hD, fun _ _ h hbot ↦
    h.not_gt ((apply_eq_bot_iff_of_mem_separationStratum hD).1 hbot)⟩

/-- **The domain of the corner chart is open in the compactification.** -/
theorem separationCornerSet_mem_nhdsWithin [Finite S] {b : S → ι} {D : S → S → EReal}
    (hD : D ∈ separationCornerSet b) :
    separationCornerSet b ∈ 𝓝[{D | IsSeparationMatrix D}] D := by
  have hopen : IsOpen {D : S → S → EReal | ∀ i j, b j ≤ b i → D i j ≠ ⊥} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_apply_apply i j) continuous_const
  filter_upwards [inter_mem_nhdsWithin _ (hopen.mem_nhds hD.2)] with D' hD' using hD'

end CornerSet

/-- The corner matrix lies in the domain of the corner chart. -/
theorem separationCornerMatrix_mem_separationCornerSet (b : S → Fin (k + 1)) (x : S → ℝ)
    (ρ : Fin k → ℝ≥0) : separationCornerMatrix b x ρ ∈ separationCornerSet b := by
  refine ⟨isSeparationMatrix_separationCornerMatrix b x ρ, fun i j h ↦ ?_⟩
  simp [separationCornerMatrix_apply_of_le h, sub_eq_add_neg, EReal.add_eq_bot_iff]

/-! ### The corner chart -/

section Chart

variable (c : Fin (k + 1) → S)

/-- The gluing parameter of the break `m` of an extended separation matrix, read at the base points
of the two blocks it separates: `exp (-D (c m.succ) (c m.castSucc))`, the inverse of the corner
chart in the gluing parameters. -/
def separationGluingParameter (D : S → S → EReal) (m : Fin k) : ℝ≥0 :=
  (EReal.exp (-D (c m.succ) (c m.castSucc))).toNNReal

theorem separationGluingParameter_def (D : S → S → EReal) (m : Fin k) :
    separationGluingParameter c D m = (EReal.exp (-D (c m.succ) (c m.castSucc))).toNNReal :=
  (rfl)

theorem coe_separationGluingParameter {D : S → S → EReal} {m : Fin k}
    (h : D (c m.succ) (c m.castSucc) ≠ ⊥) :
    (separationGluingParameter c D m : ℝ≥0∞) = EReal.exp (-D (c m.succ) (c m.castSucc)) :=
  ENNReal.coe_toNNReal (by simpa using h)

variable {c} (hc : ∀ m, b (c m) = m)
include hc

/-- The corner coordinates, the separations from the base points of the blocks and the gluing
parameters, depend continuously on a matrix in the domain of the corner chart. -/
private theorem continuousOn_separationCornerCoordinates :
    ContinuousOn (fun D : S → S → EReal ↦ ((fun i ↦ (D i (c (b i))).toReal),
      separationGluingParameter c D)) (separationCornerSet b) := by
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun i ↦ ?_) (continuousOn_pi.2 fun m ↦ ?_)
  · refine EReal.continuousOn_toReal.comp (continuous_apply_apply i (c (b i))).continuousOn
      fun D hD ↦ ?_
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hD.2 i _ (hc _).le, apply_ne_top_of_mem_separationCornerSet hD (hc _).ge⟩
  · refine ENNReal.continuousOn_toNNReal.comp (ENNReal.continuous_exp.comp
      (continuous_neg.comp (continuous_apply_apply _ _))).continuousOn fun D hD ↦ ?_
    simpa [ne_eq, EReal.exp_eq_top_iff, EReal.neg_eq_top_iff] using
      hD.2 _ _ (by simp [hc, Fin.castSucc_le_succ])

omit hc in
/-- On separation matrices, reading the corner coordinates and forming the corner matrix gives the
matrix back. -/
private theorem separationCornerMatrix_separationCornerCoordinates_separationMatrix
    (τ : S → ℝ) :
    separationCornerMatrix b (fun i ↦ (separationMatrix τ i (c (b i))).toReal)
      (separationGluingParameter c (separationMatrix τ)) = separationMatrix τ := by
  have hρ (m : Fin k) : (separationGluingParameter c (separationMatrix τ) m : ℝ) =
      Real.exp (-(τ (c m.succ) - τ (c m.castSucc))) := by
    simp [separationGluingParameter_def, separationMatrix_apply, -EReal.coe_sub,
      ← EReal.coe_neg, ENNReal.coe_toNNReal_eq_toReal, Real.exp_nonneg]
  rw [separationCornerMatrix_eq_separationMatrix fun m ↦ by
    simp [← NNReal.coe_ne_zero, hρ, (Real.exp_pos _).ne']]
  refine separationMatrix_eq_separationMatrix_iff.2 (Submodule.mem_span_singleton.2
    ⟨-τ (c 0), funext fun i ↦ ?_⟩)
  -- The block `a` starts at the time `τ (c a) - τ (c 0)`, by telescoping over the breaks.
  have htel (a : Fin (k + 1)) :
      blockStartTime (separationGluingParameter c (separationMatrix τ)) a = τ (c a) - τ (c 0) := by
    induction a using Fin.induction with
    | zero => simp
    | succ a ih =>
      rw [blockStartTime_succ, ih, hρ, Real.log_exp]
      ring
  simp only [separationMatrix_apply, EReal.toReal_coe, htel, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply]
  ring

variable [Finite S]

/-- **The corner chart** of the stratum of `b : S → Fin (k + 1)`, for base points `c m` of the
blocks. Times vanishing at the base points and gluing parameters `ρ : Fin k → ℝ≥0` give the corner
matrix `TauCeti.separationCornerMatrix b x ρ`, and this is a homeomorphism onto the domain
`TauCeti.separationCornerSet b`, a neighbourhood of the stratum of `b` in the compactification. The
face `ρ m = 0` is where the break `m` occurs
(`TauCeti.separationCornerMatrix_apply_eq_top_iff`), and the corner `ρ = 0` is the stratum of `b`
(`TauCeti.separationCornerMatrix_mem_separationStratum_iff`). -/
def separationCornerChart :
    (LinearMap.ker (LinearMap.funLeft ℝ ℝ c) × (Fin k → ℝ≥0)) ≃ₜ separationCornerSet b where
  toFun p := ⟨separationCornerMatrix b p.1 p.2,
    separationCornerMatrix_mem_separationCornerSet b p.1 p.2⟩
  invFun D := (⟨fun i ↦ (D.val i (c (b i))).toReal, LinearMap.mem_ker.2 <| funext fun m ↦ by
      simp [LinearMap.funLeft_apply, hc, D.property.1.apply_self]⟩,
    separationGluingParameter c D.val)
  left_inv := by
    rintro ⟨⟨x, hx⟩, ρ⟩
    dsimp only
    have hx0 (m : Fin (k + 1)) : x (c m) = 0 := congr_fun (LinearMap.mem_ker.1 hx) m
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (funext fun m ↦ ?_)
    · simp [separationCornerMatrix_apply_of_eq (hc (b i)).symm, hx0]
    · have h : b (c m.castSucc) ≤ b (c m.succ) := by simp [hc, Fin.castSucc_le_succ]
      simp [separationGluingParameter_def, separationCornerMatrix_apply_of_le h, hc, hx0]
  right_inv D := by
    obtain ⟨D, hD⟩ := D
    refine Subtype.ext ?_
    -- Both sides are continuous on the domain and agree on the separation matrices, which
    -- approximate `D` from within the domain.
    obtain ⟨τ, hτ⟩ := hD.1.exists_tendsto
    have hmem : ∀ n, separationMatrix (τ n) ∈ separationCornerSet b := fun n ↦
      ⟨isSeparationMatrix_separationMatrix _, fun _ _ _ ↦ by
        rw [separationMatrix_apply]
        exact EReal.coe_ne_bot _⟩
    have hF := ((continuous_separationCornerMatrix b).comp_continuousOn
      (continuousOn_separationCornerCoordinates hc) D hD).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hmem⟩)
    refine tendsto_nhds_unique (hF.congr fun n ↦ ?_) hτ
    exact separationCornerMatrix_separationCornerCoordinates_separationMatrix (τ n)
  continuous_toFun := Continuous.subtype_mk ((continuous_separationCornerMatrix b).comp
    (continuous_subtypeVal.prodMap continuous_id)) _
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact (continuous_fst.comp ((continuousOn_iff_continuous_domRestrict.1
        (continuousOn_separationCornerCoordinates hc))))
    · exact continuous_snd.comp ((continuousOn_iff_continuous_domRestrict.1
        (continuousOn_separationCornerCoordinates hc)))

@[simp]
theorem coe_separationCornerChart_apply
    (p : LinearMap.ker (LinearMap.funLeft ℝ ℝ c) × (Fin k → ℝ≥0)) :
    (separationCornerChart hc p : S → S → EReal) = separationCornerMatrix b p.1 p.2 :=
  (rfl)

@[simp]
theorem coe_separationCornerChart_symm_apply_fst (D : separationCornerSet b) (i : S) :
    (((separationCornerChart hc).symm D).1 : S → ℝ) i = (D.val i (c (b i))).toReal :=
  (rfl)

@[simp]
theorem separationCornerChart_symm_apply_snd (D : separationCornerSet b) :
    ((separationCornerChart hc).symm D).2 = separationGluingParameter c D.val :=
  (rfl)

end Chart

end TauCeti
