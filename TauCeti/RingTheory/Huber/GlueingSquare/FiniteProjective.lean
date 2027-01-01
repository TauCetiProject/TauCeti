/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.GlueingSquare.Basic
public import TauCeti.RingTheory.Patching.FiniteProjective.Basic
import TauCeti.RingTheory.Huber.Matrix
import TauCeti.RingTheory.Patching.MatrixFactorization

/-!
# Finite projective glueing data on a glueing square are effective

Let `R → R₁, R₂ → L` be a glueing square in which `R` is a Tate ring, `R₁` and `R₂` are complete
Huber rings, `L` is a topological ring, and `R₁` and `L` are Hausdorff. Patching data with
finite projective pieces on this square come from finite projective `R`-modules of sections.

## Main results (under these hypotheses)

* `TauCeti.Huber.GlueingSquare.surjective_compareLeft`: the sections of a patching datum whose
  right piece is finite generate its left piece.
* `TauCeti.Huber.GlueingSquare.projective_sections`: the sections of a patching datum with finite
  projective pieces form a finite projective `R`-module, and both comparison maps are bijective.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 1.3.9, Lemma 2.7.4 and Proposition 2.7.5
  ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

open Filter Topology

universe u

namespace TauCeti.Huber

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

/-- The differences of elements of two open additive subgroups of `R₁` and `R₂` form an open
additive subgroup of the overlap ring of a glueing square. -/
private theorem GlueingSquare.exists_isOpen_forall_mem_exists_sub_eq [TopologicalSpace R]
    [TopologicalSpace R₁] [TopologicalSpace R₂] [TopologicalSpace L]
    (h : GlueingSquare R R₁ R₂ L) {A₁ : AddSubgroup R₁} {A₂ : AddSubgroup R₂}
    (h₁ : IsOpen (A₁ : Set R₁)) (h₂ : IsOpen (A₂ : Set R₂)) :
    ∃ H : AddSubgroup L, IsOpen (H : Set L) ∧
      ∀ z ∈ H, ∃ x ∈ A₁, ∃ y ∈ A₂, algebraMap R₁ L x - algebraMap R₂ L y = z := by
  refine ⟨(A₁.prod A₂).map (((algebraMap R₁ L : R₁ →+ L).comp (.fst R₁ R₂)) -
    ((algebraMap R₂ L : R₂ →+ L).comp (.snd R₁ R₂))), ?_, ?_⟩
  · simpa [AddSubgroup.coe_prod] using h.isOpenMap_sub _ (h₁.prod h₂)
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨x, hxy.1, y, hxy.2, by simp⟩

/-- Let `S` be a bounded subset and `H` an open additive subgroup of `L`, and let `v` be in `L`.
For `T` near the identity, `v * (M * (T - 1))` has entries in `H` for each `M` over `S`. -/
private theorem eventually_forall_mul_mul_sub_one_mem [TopologicalSpace L] [IsTopologicalRing L]
    {n : Type*} [Fintype n] [DecidableEq n] {S : Set L} (hS : IsBounded S)
    {H : AddSubgroup L} (hH : IsOpen (H : Set L)) (v : L) :
    ∀ᶠ T : Matrix n n L in 𝓝 1, ∀ M : Matrix n n L, (∀ i j, M i j ∈ S) →
      ∀ i j, v * (M * (T - 1)) i j ∈ H := by
  obtain ⟨V, hV, hVS⟩ := isBounded_iff.mp hS ((v * ·) ⁻¹' H)
    ((hH.preimage (continuous_const_mul v)).mem_nhds (by simp [H.zero_mem]))
  have hT : ∀ᶠ T : Matrix n n L in 𝓝 1, ∀ i j, (T - 1) i j ∈ V :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (((continuous_id.sub continuous_const).matrix_elem i j).tendsto' 1 0 (by simp)) hV
  filter_upwards [hT] with T hT M hM i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine H.sum_mem fun k _ ↦ ?_
  exact mul_comm (M i k) _ ▸ hVS (Set.mul_mem_mul (hT k j) (hM i k))

/-- If `f k = z k - c * z (k + 1)` and `c ^ k * z k` tends to zero, then `∑ c ^ k * f k = z 0`. -/
private theorem eq_of_hasSum_pow_mul [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    {c s : L} {f z : ℕ → L} (hf : ∀ k, f k = z k - c * z (k + 1))
    (hs : HasSum (fun k ↦ c ^ k * f k) s) (hz : Tendsto (fun k ↦ c ^ k * z k) atTop (𝓝 0)) :
    s = z 0 := by
  refine tendsto_nhds_unique hs.tendsto_sum_nat ?_
  have hlim := hz.const_sub (z 0)
  rw [sub_zero] at hlim
  refine hlim.congr fun N ↦ ?_
  have hk : ∀ k, c ^ k * f k = c ^ k * z k - c ^ (k + 1) * z (k + 1) := fun k ↦ by
    rw [hf]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_range_sub' fun k ↦ c ^ k * z k]
  simp

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  [TopologicalSpace R] [UniformSpace R₁] [IsUniformAddGroup R₁] [IsTopologicalRing R₁]
  [CompleteSpace R₁] [UniformSpace R₂] [IsUniformAddGroup R₂] [IsTopologicalRing R₂]
  [CompleteSpace R₂] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]

/-- Suppose that each element of `H` is a difference of elements of the rings of definition, and
that `ϖ⁻¹ • (M * (T - 1))` has entries in `H` for each `M` over the image of the second one.
Then each matrix over `H` is `X - Y * T` with `X` over the first ring of definition. -/
private theorem GlueingSquare.exists_map_sub_map_mul_eq (h : GlueingSquare R R₁ R₂ L)
    (P₁ : PairOfDefinition R₁) (P₂ : PairOfDefinition R₂) {ϖ : R}
    (hϖ : IsTopologicallyNilpotent ϖ) (hϖ₁ : algebraMap R R₁ ϖ ∈ P₁.ringOfDefinition)
    {v : L} (hv : algebraMap R L ϖ * v = 1)
    {H : AddSubgroup L} (hH : ∀ z ∈ H, ∃ x ∈ P₁.ringOfDefinition, ∃ y ∈ P₂.ringOfDefinition,
      algebraMap R₁ L x - algebraMap R₂ L y = z)
    {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n L}
    (hT : ∀ M : Matrix n n L, (∀ i j, M i j ∈ algebraMap R₂ L '' P₂.ringOfDefinition) →
      ∀ i j, v * (M * (T - 1)) i j ∈ H)
    (Z : Matrix n n L) (hZ : ∀ i j, Z i j ∈ H) :
    ∃ (X : Matrix n n R₁) (Y : Matrix n n R₂), (∀ i j, X i j ∈ P₁.ringOfDefinition) ∧
      X.map (algebraMap R₁ L) - Y.map (algebraMap R₂ L) * T = Z := by
  have := P₁.toNonarchimedeanRing
  have := P₂.toNonarchimedeanRing
  choose! p hp q hq hpq using hH
  -- The error after one step, divided by `ϖ`, and its iterates.
  let E : Matrix n n L → Matrix n n L := fun W ↦
    v • ((W.map q).map (algebraMap R₂ L) * (T - 1))
  let S : ℕ → Matrix n n L := fun k ↦ E^[k] Z
  have hS : ∀ k i j, S k i j ∈ H := fun k ↦ by
    induction k with
    | zero => exact hZ
    | succ k ih =>
      simp only [S, Function.iterate_succ_apply']
      exact hT _ fun i j ↦ ⟨_, hq _ (ih i j), rfl⟩
  have hstep : ∀ k i j, algebraMap R₁ L (p (S k i j)) -
      ∑ l, algebraMap R₂ L (q (S k i l)) * T l j =
        S k i j - algebraMap R L ϖ * S (k + 1) i j := fun k i j ↦ by
    have hE : algebraMap R L ϖ * S (k + 1) i j =
        ∑ l, algebraMap R₂ L (q (S k i l)) * T l j - algebraMap R₂ L (q (S k i j)) := by
      simp only [S, Function.iterate_succ_apply', E, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc, hv, one_mul, mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
      simp
    linear_combination hpq _ (hS k i j) + hE
  have ht₁ : ∀ i j, Tendsto (fun k ↦ algebraMap R R₁ ϖ ^ k * p (S k i j)) atTop (𝓝 0) :=
    fun i j ↦ P₁.isBounded_ringOfDefinition.tendsto_mul (hϖ.map h.continuous_algebraMap_left)
      (.of_forall fun k ↦ hp _ (hS k i j))
  have ht₂ : ∀ i j, Tendsto (fun k ↦ algebraMap R R₂ ϖ ^ k * q (S k i j)) atTop (𝓝 0) :=
    fun i j ↦ P₂.isBounded_ringOfDefinition.tendsto_mul (hϖ.map h.continuous_algebraMap_right)
      (.of_forall fun k ↦ hq _ (hS k i j))
  have hs₁ := fun i j ↦ (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ ht₁ i j)).hasSum
  have hs₂ := fun i j ↦ (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ ht₂ i j)).hasSum
  refine ⟨.of fun i j ↦ ∑' k, algebraMap R R₁ ϖ ^ k * p (S k i j),
    .of fun i j ↦ ∑' k, algebraMap R R₂ ϖ ^ k * q (S k i j), fun i j ↦ ?_, ?_⟩
  · exact (hs₁ i j).mem (s := P₁.ringOfDefinition) P₁.isClosed_ringOfDefinition fun k ↦
      P₁.ringOfDefinition.mul_mem (pow_mem hϖ₁ k) (hp _ (hS k i j))
  · ext i j
    have hmap₁ := (hs₁ i j).map (algebraMap R₁ L) h.continuous_algebraMap_left_overlap
    have hmap₂ := hasSum_sum (s := Finset.univ) fun l _ ↦
      ((hs₂ i l).map (algebraMap R₂ L) h.continuous_algebraMap_right_overlap).mul_right (T l j)
    have hlim : Tendsto (fun k ↦ algebraMap R L ϖ ^ k * S k i j) atTop (𝓝 0) := by
      refine sub_zero (0 : L) ▸ (((h.continuous_algebraMap_left_overlap.tendsto' 0 0
        (map_zero _)).comp (ht₁ i j)).sub ((h.continuous_algebraMap_right_overlap.tendsto' 0 0
        (map_zero _)).comp (ht₂ i j))).congr fun k ↦ ?_
      simp only [Function.comp_apply, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
      rw [← mul_sub, hpq _ (hS k i j)]
    have hsum := hmap₁.sub hmap₂
    simp only [Function.comp_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, mul_assoc,
      ← Finset.mul_sum, ← mul_sub] at hsum
    exact eq_of_hasSum_pow_mul (fun k ↦ hstep k i j) hsum hlim

variable [IsTopologicalRing R] [T2Space R₁] [IsTateRing R] [IsHuberRing R₁] [IsHuberRing R₂]

/-- Matrices over the overlap ring near the identity factor through the two sides. -/
private theorem GlueingSquare.eventually_exists_map_eq_map_mul
    (h : GlueingSquare R R₁ R₂ L) (n : Type*) [Fintype n] [DecidableEq n] :
    ∀ᶠ T : Matrix n n L in 𝓝 1, ∃ (U : (Matrix n n R₁)ˣ) (V : Matrix n n R₂),
      U.val.map (algebraMap R₁ L) = V.map (algebraMap R₂ L) * T := by
  obtain ⟨P₁⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₁)
  obtain ⟨P₂⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₂)
  obtain ⟨ϖ₀, hϖ₀⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  -- A positive power of the pseudouniformiser maps into the first ring of definition.
  have hpow : ∀ᶠ k in atTop, algebraMap R R₁ ϖ₀ ^ k ∈ P₁.ringOfDefinition :=
    (hϖ₀.map h.continuous_algebraMap_left).isTopologicallyNilpotent.eventually
      (P₁.isOpen_ringOfDefinition.mem_nhds (zero_mem _))
  obtain ⟨N, hN, hN₀⟩ := (hpow.and (eventually_ne_atTop 0)).exists
  let ϖ := ϖ₀ ^ N
  have hϖ : IsPseudoUniformizer ϖ := isPseudoUniformizer_iff.mpr
    ⟨hϖ₀.isUnit.pow N, (isTopologicallyNilpotent_pow_iff hN₀).mpr hϖ₀.isTopologicallyNilpotent⟩
  have hϖ₁ : algebraMap R R₁ ϖ ∈ P₁.ringOfDefinition := by simpa [ϖ] using hN
  obtain ⟨v, hv⟩ := (hϖ.isUnit.map (algebraMap R L)).exists_right_inv
  obtain ⟨H, hHo, hH⟩ := h.exists_isOpen_forall_mem_exists_sub_eq
    (A₁ := P₁.ringOfDefinition.toAddSubgroup) (A₂ := P₂.ringOfDefinition.toAddSubgroup)
    P₁.isOpen_ringOfDefinition P₂.isOpen_ringOfDefinition
  have hbdd := P₂.isBounded_ringOfDefinition.image_of_isPseudoUniformizer
    (hϖ.map h.continuous_algebraMap_right) h.continuous_algebraMap_right_overlap.continuousAt
  filter_upwards [eventually_forall_mul_mul_sub_one_mem hbdd hHo v] with T hT
  obtain ⟨X, Y, hX, hXY⟩ := h.exists_map_sub_map_mul_eq P₁ P₂ hϖ.isTopologicallyNilpotent hϖ₁ hv
    hH hT (v • (T - 1)) fun i j ↦ by
      simpa using hT 1 (fun i j ↦ by
        rw [Matrix.one_apply]
        split_ifs
        exacts [⟨1, one_mem _, map_one _⟩, ⟨0, zero_mem _, map_zero _⟩]) i j
  have := P₁.toNonarchimedeanRing
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_isTopologicallyNilpotent_entries
    (B := -(algebraMap R R₁ ϖ • X)) fun i j ↦ by
      rw [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
      exact ((P₁.isBounded_ringOfDefinition.isPowerBounded_of_mem
        (hX i j)).isTopologicallyNilpotent_mul
          (hϖ.map h.continuous_algebraMap_left).isTopologicallyNilpotent).neg
  rw [sub_neg_eq_add] at hU
  refine ⟨U, 1 + algebraMap R R₂ ϖ • Y, ?_⟩
  ext i j
  have hij := congrFun₂ hXY i j
  have hV : (1 + algebraMap R R₂ ϖ • Y).map (algebraMap R₂ L) =
      1 + algebraMap R L ϖ • Y.map (algebraMap R₂ L) := by
    ext
    simp [Matrix.one_apply, apply_ite (algebraMap R₂ L), ← IsScalarTower.algebraMap_apply,
      -algebraMap_smul]
  rw [hV, add_mul, one_mul, smul_mul_assoc, hU]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, ← IsScalarTower.algebraMap_apply, Matrix.one_apply,
    apply_ite (algebraMap R₁ L), map_one, map_zero] at hij ⊢
  linear_combination algebraMap R L ϖ * hij + (T i j - if i = j then 1 else 0) * hv

/-- **Kedlaya–Liu, Lemma 2.7.4**: on a glueing square of a Tate ring `R`, two complete Huber rings
`R₁` and `R₂` and a topological ring `L`, with `R₁` and `L` Hausdorff, the first comparison map `R₁
⊗[R] sections D → D.left` of a patching datum `D` is surjective if `D.right` is finite. -/
theorem GlueingSquare.surjective_compareLeft (h : GlueingSquare R R₁ R₂ L)
    (D : PatchingData R R₁ R₂ L) [Module.Finite R₂ D.right] :
    Function.Surjective D.compareLeft :=
  D.surjective_compareLeft_of_denseRange h.denseRange fun n ↦ h.eventually_exists_map_eq_map_mul n

/-- **Kedlaya–Liu, Proposition 2.7.5**: finite projective patching data on a glueing square are
effective. If `R` is a Tate ring, `R₁` and `R₂` are complete Huber rings, `L` is a topological
ring, and `R₁` and `L` are Hausdorff, then the sections of a patching datum `D` with finite
projective pieces form a finite projective `R`-module, and both comparison maps `R₁ ⊗[R] sections D
→ D.left` and `R₂ ⊗[R] sections D → D.right` are bijective. -/
theorem GlueingSquare.projective_sections (h : GlueingSquare R R₁ R₂ L)
    (D : PatchingData R R₁ R₂ L) [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] :
    Module.Finite R D.sections ∧ Module.Projective R D.sections ∧
      Function.Bijective D.compareLeft ∧ Function.Bijective D.compareRight := by
  have hs : UniversalPatching R R₁ R₂ L :=
    universalPatching_iff.mpr fun D _ _ _ _ ↦ h.surjective_compareLeft D
  exact ⟨h.finite_sections hs, h.toExactSquare.projective_sections hs h.coversMaximal D,
    h.bijective_compareLeft hs, h.bijective_compareRight hs⟩

end TauCeti.Huber
