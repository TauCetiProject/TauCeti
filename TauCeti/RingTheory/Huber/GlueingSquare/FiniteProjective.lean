/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.GlueingSquare.Basic
public import TauCeti.RingTheory.Patching.FiniteProjective.Basic
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.RingTheory.Huber.Matrix
import TauCeti.RingTheory.Patching.MatrixFactorization
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# Finite projective glueing data on a glueing square are effective

Let `R → R₁, R₂ → L` be a glueing square in which `R` is a Tate ring, `R₁` and `R₂` are complete
Huber rings, `L` is a topological ring, and `R₁` and `L` are Hausdorff. Patching data with
finite projective pieces on this square come from finite projective `R`-modules of sections.

The surjectivity of the first comparison map needs neither exactness of the square nor the condition
on maximal ideals: it holds as soon as the four maps are continuous, the difference map
`R₁ × R₂ → L` is open and `R₂ → L` has dense range.

## Main results (under these hypotheses)

* `TauCeti.PatchingData.surjective_compareLeft_of_isOpenMap_sub`: the surjectivity under the weaker
  conditions on the square named above, for a patching datum with finite overlap module.
* `TauCeti.Huber.universalPatching_of_isOpenMap_sub`: `UniversalPatching` under the same conditions.
* `TauCeti.Huber.GlueingSquare.surjective_compareLeft`: if the overlap module of a patching
  datum is finite, then its sections generate its left piece.
* `TauCeti.Huber.GlueingSquare.universalPatching`: the square satisfies `UniversalPatching`, the
  hypothesis of the results on finite projective patching data over an exact square.
* `TauCeti.Huber.GlueingSquare.finite_projective_sections_and_bijective_compare`: the sections of
  a patching datum with finite projective pieces form a finite projective `R`-module, and both
  comparison maps are bijective.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 1.3.9, Lemma 2.7.2, Lemma 2.7.4 and Proposition 2.7.5
  ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

open Filter TensorProduct Topology

universe u

namespace TauCeti.Huber

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

/-- The differences of elements of two open additive subgroups of `R₁` and `R₂` form an open
additive subgroup of `L` if the difference map `R₁ × R₂ → L` is open. -/
private theorem exists_isOpen_forall_mem_exists_sub_eq
    [TopologicalSpace R₁] [TopologicalSpace R₂] [TopologicalSpace L]
    (ho : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2)
    {A₁ : AddSubgroup R₁} {A₂ : AddSubgroup R₂}
    (h₁ : IsOpen (A₁ : Set R₁)) (h₂ : IsOpen (A₂ : Set R₂)) :
    ∃ H : AddSubgroup L, IsOpen (H : Set L) ∧
      ∀ z ∈ H, ∃ x ∈ A₁, ∃ y ∈ A₂, algebraMap R₁ L x - algebraMap R₂ L y = z := by
  refine ⟨(A₁.prod A₂).map (((algebraMap R₁ L : R₁ →+ L).comp (.fst R₁ R₂)) -
    ((algebraMap R₂ L : R₂ →+ L).comp (.snd R₁ R₂))), ?_, ?_⟩
  · simpa [AddSubgroup.coe_prod] using ho _ (h₁.prod h₂)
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

/-- If the image of `ϖ` in an algebra is topologically nilpotent and the matrices `s k` have entries
in a bounded subset, then `ϖ ^ k • s k` tends to zero. -/
private theorem IsBounded.tendsto_pow_smul_matrix {A : Type*} [CommRing A] [TopologicalSpace A]
    [Algebra R A] {S : Set A} (hS : IsBounded S) {ϖ : R}
    (hϖ : IsTopologicallyNilpotent (algebraMap R A ϖ)) {n : Type*} {s : ℕ → Matrix n n A}
    (hs : ∀ k i j, s k i j ∈ S) : Tendsto (fun k ↦ ϖ ^ k • s k) atTop (𝓝 0) := by
  -- The topology of matrices is by definition the product topology on the entries.
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa [Algebra.smul_def (A := A)] using hS.tendsto_mul hϖ (.of_forall fun k ↦ hs k i j)

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  [TopologicalSpace R] [UniformSpace R₁] [IsUniformAddGroup R₁] [IsTopologicalRing R₁]
  [CompleteSpace R₁] [UniformSpace R₂] [IsUniformAddGroup R₂] [IsTopologicalRing R₂]
  [CompleteSpace R₂] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]

/-- Suppose that each element of `H` is a difference of elements of the rings of definition, and
that `ϖ⁻¹ • (M * (T - 1))` has entries in `H` for each `M` over the image of the second one.
Then each matrix over `H` is `X - Y * T` with `X` over the first ring of definition. -/
private theorem exists_map_sub_map_mul_eq
    (h₁ : Continuous (algebraMap R R₁)) (h₂ : Continuous (algebraMap R R₂))
    (h₁L : Continuous (algebraMap R₁ L)) (h₂L : Continuous (algebraMap R₂ L))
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
  have : NonarchimedeanAddGroup (Matrix n n R₁) :=
    inferInstanceAs (NonarchimedeanAddGroup (n → n → R₁))
  have : NonarchimedeanAddGroup (Matrix n n R₂) :=
    inferInstanceAs (NonarchimedeanAddGroup (n → n → R₂))
  choose! p hp q hq hpq using hH
  let φ₁ : Matrix n n R₁ →ₗ[R] Matrix n n L := (IsScalarTower.toAlgHom R R₁ L).toLinearMap.mapMatrix
  let φ₂ : Matrix n n R₂ →ₗ[R] Matrix n n L := (IsScalarTower.toAlgHom R R₂ L).toLinearMap.mapMatrix
  have hφ₁ (X) : φ₁ X = X.map (algebraMap R₁ L) := by ext; simp [φ₁]
  have hφ₂ (Y) : φ₂ Y = Y.map (algebraMap R₂ L) := by ext; simp [φ₂]
  have hφ₁c : Continuous φ₁ :=
    (continuous_id.matrix_map h₁L).congr fun X ↦ (hφ₁ X).symm
  have hφ₂c : Continuous φ₂ :=
    (continuous_id.matrix_map h₂L).congr fun Y ↦ (hφ₂ Y).symm
  -- The map `(X, Y) ↦ X - Y * T` is the difference of `f (X, Y) = X - Y` and
  -- `ε (X, Y) = Y * (T - 1)`.
  let f := φ₁ ∘ₗ .fst R _ _ - φ₂ ∘ₗ .snd R _ _
  let ε := LinearMap.mulRight R (T - 1) ∘ₗ φ₂ ∘ₗ .snd R (Matrix n n R₁) _
  let S : Set (Matrix n n R₁ × Matrix n n R₂) :=
    {m | (∀ i j, m.1 i j ∈ P₁.ringOfDefinition) ∧ ∀ i j, m.2 i j ∈ P₂.ringOfDefinition}
  have hlift (W : Matrix n n L) (hW : ∀ i j, W i j ∈ H) :
      (W.map p, W.map q) ∈ S ∧ f (W.map p, W.map q) = W := by
    refine ⟨by simpa [S] using ⟨fun i j ↦ hp _ (hW i j), fun i j ↦ hq _ (hW i j)⟩, ?_⟩
    ext i j
    simp [f, hφ₁, hφ₂, hpq _ (hW i j)]
  obtain ⟨s, x, hs, hx, hfx⟩ := f.exists_hasSum_sub_apply_eq ε
    ((hφ₁c.comp continuous_fst).sub (hφ₂c.comp continuous_snd))
    ((hφ₂c.comp continuous_snd).mul continuous_const) (ϖ := ϖ) (S := S)
    (fun s hs ↦ (Prod.tendsto_iff _ _).mpr
      ⟨P₁.isBounded_ringOfDefinition.tendsto_pow_smul_matrix
        (hϖ.map h₁) fun k ↦ (hs k).1,
      P₂.isBounded_ringOfDefinition.tendsto_pow_smul_matrix
        (hϖ.map h₂) fun k ↦ (hs k).2⟩)
    (fun m hm ↦ by
      let W := v • (φ₂ m.2 * (T - 1))
      have hW : ∀ i j, W i j ∈ H := fun i j ↦ by
        simp only [W, Matrix.smul_apply, smul_eq_mul, hφ₂]
        exact hT _ (fun i j ↦ ⟨_, hm.2 i j, (Matrix.map_apply ..).symm⟩) i j
      refine ⟨(W.map p, W.map q), (hlift W hW).1, ?_⟩
      rw [map_smul, (hlift W hW).2, ← algebraMap_smul L ϖ, smul_smul, hv]
      simp [ε])
    (hlift Z hZ).1
  refine ⟨x.1, x.2, fun i j ↦ ?_, by
    simpa [f, ε, hφ₁, hφ₂, mul_sub] using hfx.trans (hlift Z hZ).2⟩
  refine (hx.map ((Matrix.entryAddMonoidHom R₁ i j).comp (.fst _ _))
    (continuous_fst.matrix_elem i j)).mem (s := P₁.ringOfDefinition)
      P₁.isClosed_ringOfDefinition fun k ↦ ?_
  simpa [Algebra.smul_def (A := R₁)] using
    P₁.ringOfDefinition.mul_mem (pow_mem hϖ₁ k) ((hs k).1 i j)

variable [IsTopologicalRing R] [T2Space R₁] [IsTateRing R] [IsHuberRing R₁] [IsHuberRing R₂]

/-- Matrices over `L` near the identity factor through the two sides if the difference map
`R₁ × R₂ → L` is open. This is a version of **Kedlaya–Liu, Lemma 2.7.2** with open subgroups in
place of norms: `X - Y * T = T - 1` is solved by successive approximation, and then
`1 + X = (1 + Y) * T`. -/
private theorem eventually_exists_map_eq_map_mul
    (h₁ : Continuous (algebraMap R R₁)) (h₂ : Continuous (algebraMap R R₂))
    (h₁L : Continuous (algebraMap R₁ L)) (h₂L : Continuous (algebraMap R₂ L))
    (ho : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2)
    (n : Type*) [Fintype n] [DecidableEq n] :
    ∀ᶠ T : Matrix n n L in 𝓝 1, ∃ (U : (Matrix n n R₁)ˣ) (V : Matrix n n R₂),
      U.val.map (algebraMap R₁ L) = V.map (algebraMap R₂ L) * T := by
  obtain ⟨P₁⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₁)
  obtain ⟨P₂⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₂)
  obtain ⟨ϖ₀, hϖ₀⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  -- A positive power of the pseudouniformiser maps into the first ring of definition.
  have hpow : ∀ᶠ k in atTop, algebraMap R R₁ ϖ₀ ^ k ∈ P₁.ringOfDefinition :=
    (hϖ₀.map h₁).isTopologicallyNilpotent.eventually
      (P₁.isOpen_ringOfDefinition.mem_nhds (zero_mem _))
  obtain ⟨N, hN, hN₀⟩ := (hpow.and (eventually_ne_atTop 0)).exists
  let ϖ := ϖ₀ ^ N
  have hϖ : IsPseudoUniformizer ϖ := isPseudoUniformizer_iff.mpr
    ⟨hϖ₀.isUnit.pow N, (isTopologicallyNilpotent_pow_iff hN₀).mpr hϖ₀.isTopologicallyNilpotent⟩
  have hϖ₁ : algebraMap R R₁ ϖ ∈ P₁.ringOfDefinition := by simpa [ϖ] using hN
  obtain ⟨v, hv⟩ := (hϖ.isUnit.map (algebraMap R L)).exists_right_inv
  obtain ⟨H, hHo, hH⟩ := exists_isOpen_forall_mem_exists_sub_eq ho
    (A₁ := P₁.ringOfDefinition.toAddSubgroup) (A₂ := P₂.ringOfDefinition.toAddSubgroup)
    P₁.isOpen_ringOfDefinition P₂.isOpen_ringOfDefinition
  have hbdd := P₂.isBounded_ringOfDefinition.image_of_isPseudoUniformizer
    (hϖ.map h₂) h₂L.continuousAt
  filter_upwards [eventually_forall_mul_mul_sub_one_mem hbdd hHo v] with T hT
  obtain ⟨X, Y, hX, hXY⟩ :=
    exists_map_sub_map_mul_eq h₁ h₂ h₁L h₂L P₁ P₂ hϖ.isTopologicallyNilpotent hϖ₁ hv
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
          (hϖ.map h₁).isTopologicallyNilpotent).neg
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

/-- **Kedlaya–Liu, Lemma 2.7.4**, without exactness of the square. Let `R` be a Tate ring, `R₁` and
`R₂` complete Huber rings and `L` a topological ring, with `R₁` and `L` Hausdorff. If the four maps
are continuous, the difference map `R₁ × R₂ → L` is open and `R₂ → L` has dense range, then the
first comparison map `R₁ ⊗[R] sections D → D.left` of a patching datum `D` is surjective as soon as
the overlap module `L ⊗[R₂] D.right` is finite over `L`. -/
theorem _root_.TauCeti.PatchingData.surjective_compareLeft_of_isOpenMap_sub
    (D : PatchingData R R₁ R₂ L) [Module.Finite L (L ⊗[R₂] D.right)]
    (h₁ : Continuous (algebraMap R R₁)) (h₂ : Continuous (algebraMap R R₂))
    (h₁L : Continuous (algebraMap R₁ L)) (h₂L : Continuous (algebraMap R₂ L))
    (ho : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2)
    (hd : DenseRange (algebraMap R₂ L)) : Function.Surjective D.compareLeft :=
  D.surjective_compareLeft_of_denseRange hd fun n ↦
    eventually_exists_map_eq_map_mul h₁ h₂ h₁L h₂L ho n

/-- Let `R` be a Tate ring, `R₁` and `R₂` complete Huber rings and `L` a topological ring, with `R₁`
and `L` Hausdorff. If the four maps are continuous, the difference map `R₁ × R₂ → L` is open and
`R₂ → L` has dense range, then the square satisfies `UniversalPatching`. -/
theorem universalPatching_of_isOpenMap_sub
    (h₁ : Continuous (algebraMap R R₁)) (h₂ : Continuous (algebraMap R R₂))
    (h₁L : Continuous (algebraMap R₁ L)) (h₂L : Continuous (algebraMap R₂ L))
    (ho : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2)
    (hd : DenseRange (algebraMap R₂ L)) : UniversalPatching R R₁ R₂ L :=
  universalPatching_iff.mpr fun D _ _ _ _ ↦
    D.surjective_compareLeft_of_isOpenMap_sub h₁ h₂ h₁L h₂L ho hd

/-- **Kedlaya–Liu, Lemma 2.7.4**: on a glueing square of a Tate ring `R`, two complete Huber rings
`R₁` and `R₂` and a topological ring `L`, with `R₁` and `L` Hausdorff, the first comparison map `R₁
⊗[R] sections D → D.left` of a patching datum `D` is surjective if the overlap module
`L ⊗[R₂] D.right` is finite over `L`. This holds in particular if `D.right` is finite over `R₂`. -/
theorem GlueingSquare.surjective_compareLeft (h : GlueingSquare R R₁ R₂ L)
    (D : PatchingData R R₁ R₂ L) [Module.Finite L (L ⊗[R₂] D.right)] :
    Function.Surjective D.compareLeft :=
  D.surjective_compareLeft_of_isOpenMap_sub h.continuous_algebraMap_left
    h.continuous_algebraMap_right h.continuous_algebraMap_left_overlap
    h.continuous_algebraMap_right_overlap h.isOpenMap_sub h.denseRange

/-- A glueing square of a Tate ring `R`, two complete Huber rings `R₁` and `R₂` and a topological
ring `L`, with `R₁` and `L` Hausdorff, satisfies `UniversalPatching`: the first comparison map of
every patching datum with finite projective pieces is surjective. -/
theorem GlueingSquare.universalPatching (h : GlueingSquare R R₁ R₂ L) :
    UniversalPatching R R₁ R₂ L :=
  universalPatching_of_isOpenMap_sub h.continuous_algebraMap_left h.continuous_algebraMap_right
    h.continuous_algebraMap_left_overlap h.continuous_algebraMap_right_overlap h.isOpenMap_sub
    h.denseRange

/-- **Kedlaya–Liu, Proposition 2.7.5**: finite projective patching data on a glueing square are
effective. If `R` is a Tate ring, `R₁` and `R₂` are complete Huber rings, `L` is a topological
ring, and `R₁` and `L` are Hausdorff, then the sections of a patching datum `D` with finite
projective pieces form a finite projective `R`-module, and both comparison maps `R₁ ⊗[R] sections D
→ D.left` and `R₂ ⊗[R] sections D → D.right` are bijective. -/
theorem GlueingSquare.finite_projective_sections_and_bijective_compare
    (h : GlueingSquare R R₁ R₂ L)
    (D : PatchingData R R₁ R₂ L) [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] :
    Module.Finite R D.sections ∧ Module.Projective R D.sections ∧
      Function.Bijective D.compareLeft ∧ Function.Bijective D.compareRight :=
  ⟨h.finite_sections h.universalPatching,
    h.toExactSquare.projective_sections h.universalPatching h.coversMaximal D,
    h.bijective_compareLeft h.universalPatching, h.bijective_compareRight h.universalPatching⟩

end TauCeti.Huber
