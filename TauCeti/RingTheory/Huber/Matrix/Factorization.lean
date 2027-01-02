/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.RingTheory.Huber.Matrix.Basic
import TauCeti.RingTheory.Huber.Matrix.Bounded
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Map
import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# Factorization of matrices near the identity over two Huber rings

Let `R₁` and `R₂` be complete Huber rings over a commutative semiring `R`, and let `L` be a
commutative Hausdorff topological ring with continuous maps `R₁ → L` and `R₂ → L` over `R`. Suppose
that the difference map `R₁ × R₂ → L` is open and that an element `ϖ` of `R` maps to topologically
nilpotent elements of `R₁` and `R₂` and to a unit of `L`. Then for each matrix `T` over `L` near the
identity the equation `1 - B₁ = (1 - B₂) * T` has a solution in matrices over `R₁` and `R₂` with
topologically nilpotent entries. If `R₁` and `R₂` are also Hausdorff, then `1 - B₁` and `1 - B₂` are
invertible, and `T` factors through the two sides.

The condition on `T` is that the entries of `T - 1` lie in a neighbourhood of zero of `L` that does
not depend on the size of `T`. If `R` is a Tate ring with continuous maps to `R₁` and `R₂`, then a
pseudouniformiser of `R` is such an element `ϖ`.

The factorization is a step in the descent of finite projective modules over a glueing square. An
isomorphism over `L` between free modules over `R₁` and `R₂` is an invertible matrix. If it is
`V * U` with `U` invertible over `R₁` and `V` invertible over `R₂`, then changes of bases over `R₁`
and `R₂` turn it into the identity, and the two free modules glue to a free module.

## Main results

* `Continuous.exists_mem_nhds_forall_exists_map_one_sub_eq`: the solution of
  `1 - B₁ = (1 - B₂) * T`, for matrices `T` of all sizes with the entries of `T - 1` in one
  neighbourhood of zero.
* `Continuous.exists_mem_nhds_forall_exists_eq_map_mul_map`: if `R₁` and `R₂` are also Hausdorff,
  then `T = V * U` with `U` invertible over `R₁` and `V` invertible over `R₂`.
* `Continuous.eventually_exists_map_one_sub_eq` and `Continuous.eventually_exists_eq_map_mul_map`:
  the same two statements over a Tate ring `R` with continuous maps to `R₁` and `R₂`, for all `T` of
  a fixed size near the identity.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 2.7.2 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).

## Provenance

The argument was first written for Tau Ceti pull request #78177, on finite projective modules over
glueing squares.
-/

public section

open Filter Topology

namespace TauCeti.Huber

variable {R R₁ R₂ L : Type*} [CommSemiring R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

/-- A topologically nilpotent scalar times a matrix over a ring of definition has topologically
nilpotent entries. -/
private theorem isTopologicallyNilpotent_smul_apply [TopologicalSpace R₁] [IsTopologicalRing R₁]
    (P : PairOfDefinition R₁) {c : R₁} (hc : IsTopologicallyNilpotent c) {n : Type*}
    {X : Matrix n n R₁} (hX : ∀ i j, X i j ∈ P.ringOfDefinition) (i j : n) :
    IsTopologicallyNilpotent ((c • X) i j) := by
  have := P.toNonarchimedeanRing
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  exact (P.isBounded_ringOfDefinition.isPowerBounded_of_mem
    (hX i j)).isTopologicallyNilpotent_mul hc

/-- A sum `∑ ϖ ^ k • s k` of matrices over a ring of definition that contains `ϖ` is a matrix over
this ring. -/
private theorem mem_ringOfDefinition_of_hasSum [TopologicalSpace R₁] [IsTopologicalRing R₁]
    (P : PairOfDefinition R₁) {ϖ : R} (hϖ : algebraMap R R₁ ϖ ∈ P.ringOfDefinition) {n : Type*}
    {s : ℕ → Matrix n n R₁} (hs : ∀ k i j, s k i j ∈ P.ringOfDefinition) {X : Matrix n n R₁}
    (hX : HasSum (fun k ↦ ϖ ^ k • s k) X) (i j : n) : X i j ∈ P.ringOfDefinition :=
  (hX.map (Matrix.entryAddMonoidHom R₁ i j) (continuous_id.matrix_elem i j)).mem
    P.isClosed_ringOfDefinition fun k ↦ by
      simpa [Algebra.smul_def (A := R₁)] using mul_mem (pow_mem hϖ k) (hs k i j)

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

/-- If `X - Y * T = ϖ⁻¹ • (1 - T)`, then `1 - ϖ • X = (1 - ϖ • Y) * T`. -/
private theorem map_one_sub_smul_eq {ϖ : R} {v : L} (hv : algebraMap R L ϖ * v = 1)
    {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n R₁} {Y : Matrix n n R₂}
    {T : Matrix n n L}
    (h : X.map (algebraMap R₁ L) - Y.map (algebraMap R₂ L) * T = v • (1 - T)) :
    (1 - algebraMap R R₁ ϖ • X).map (algebraMap R₁ L) =
      (1 - algebraMap R R₂ ϖ • Y).map (algebraMap R₂ L) * T := by
  have hX : algebraMap R L ϖ • X.map (algebraMap R₁ L) =
      1 - T + algebraMap R L ϖ • (Y.map (algebraMap R₂ L) * T) := by
    simp only [sub_eq_iff_eq_add.mp h, smul_add, smul_smul, hv, one_smul]
  simp only [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_smul' _ _ _ (map_mul _), ← IsScalarTower.algebraMap_apply, hX, sub_mul, one_mul,
    smul_mul_assoc]
  abel

variable [UniformSpace R₁] [IsUniformAddGroup R₁] [IsTopologicalRing R₁] [CompleteSpace R₁]
  [UniformSpace R₂] [IsUniformAddGroup R₂] [IsTopologicalRing R₂] [CompleteSpace R₂]
  [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
  (h₁L : Continuous (algebraMap R₁ L)) (h₂L : Continuous (algebraMap R₂ L))

include h₁L h₂L in
/-- Suppose that each element of `H` is a difference of elements of the rings of definition, and
that `ϖ⁻¹ • (M * (T - 1))` has entries in `H` for each `M` over the image of the second one.
Then each matrix over `H` is `X - Y * T` with `X` and `Y` over the rings of definition. -/
private theorem exists_map_sub_map_mul_eq
    (P₁ : PairOfDefinition R₁) (P₂ : PairOfDefinition R₂) {ϖ : R}
    (hϖ₁ : IsTopologicallyNilpotent (algebraMap R R₁ ϖ))
    (hϖ₂ : IsTopologicallyNilpotent (algebraMap R R₂ ϖ))
    (hϖP₁ : algebraMap R R₁ ϖ ∈ P₁.ringOfDefinition)
    (hϖP₂ : algebraMap R R₂ ϖ ∈ P₂.ringOfDefinition)
    {v : L} (hv : algebraMap R L ϖ * v = 1)
    {H : Set L} (hH : ∀ z ∈ H, ∃ x ∈ P₁.ringOfDefinition, ∃ y ∈ P₂.ringOfDefinition,
      algebraMap R₁ L x - algebraMap R₂ L y = z)
    {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n L}
    (hT : ∀ M : Matrix n n L, (∀ i j, M i j ∈ algebraMap R₂ L '' P₂.ringOfDefinition) →
      ∀ i j, v * (M * (T - 1)) i j ∈ H)
    (Z : Matrix n n L) (hZ : ∀ i j, Z i j ∈ H) :
    ∃ (X : Matrix n n R₁) (Y : Matrix n n R₂), (∀ i j, X i j ∈ P₁.ringOfDefinition) ∧
      (∀ i j, Y i j ∈ P₂.ringOfDefinition) ∧
        X.map (algebraMap R₁ L) - Y.map (algebraMap R₂ L) * T = Z := by
  have := P₁.toNonarchimedeanRing
  have := P₂.toNonarchimedeanRing
  have : NonarchimedeanAddGroup (Matrix n n R₁) :=
    inferInstanceAs (NonarchimedeanAddGroup (n → n → R₁))
  have : NonarchimedeanAddGroup (Matrix n n R₂) :=
    inferInstanceAs (NonarchimedeanAddGroup (n → n → R₂))
  choose! p hp q hq hpq using hH
  let φ₁ : Matrix n n R₁ →L[R] Matrix n n L :=
    ContinuousLinearMap.mapMatrix ⟨(IsScalarTower.toAlgHom R R₁ L).toLinearMap, h₁L⟩
  let φ₂ : Matrix n n R₂ →L[R] Matrix n n L :=
    ContinuousLinearMap.mapMatrix ⟨(IsScalarTower.toAlgHom R R₂ L).toLinearMap, h₂L⟩
  have hφ₁ (X) : φ₁ X = X.map (algebraMap R₁ L) := ContinuousLinearMap.mapMatrix_apply ..
  have hφ₂ (Y) : φ₂ Y = Y.map (algebraMap R₂ L) := ContinuousLinearMap.mapMatrix_apply ..
  -- The map `(X, Y) ↦ X - Y * T` is the difference of `f (X, Y) = X - Y` and
  -- `ε (X, Y) = Y * (T - 1)`. Over the semiring `R`, only linear maps have a negation in Mathlib.
  let f := φ₁.coprod ⟨-φ₂.toLinearMap, φ₂.continuous.neg⟩
  let ε := LinearMap.mulRight R (T - 1) ∘ₗ φ₂.toLinearMap ∘ₗ .snd R (Matrix n n R₁) _
  let S : Set (Matrix n n R₁ × Matrix n n R₂) :=
    {m | (∀ i j, m.1 i j ∈ P₁.ringOfDefinition) ∧ ∀ i j, m.2 i j ∈ P₂.ringOfDefinition}
  have hlift (W : Matrix n n L) (hW : ∀ i j, W i j ∈ H) :
      (W.map p, W.map q) ∈ S ∧ f (W.map p, W.map q) = W := by
    refine ⟨by simpa [S] using ⟨fun i j ↦ hp _ (hW i j), fun i j ↦ hq _ (hW i j)⟩, ?_⟩
    ext i j
    simp [f, hφ₁, hφ₂, ← sub_eq_add_neg, hpq _ (hW i j)]
  obtain ⟨s, x, hs, hx, hfx⟩ := f.toLinearMap.exists_hasSum_sub_apply_eq ε f.continuous
    ((φ₂.continuous.comp continuous_snd).mul continuous_const) (ϖ := ϖ) (S := S)
    (fun s hs ↦ (Prod.tendsto_iff _ _).mpr
      ⟨P₁.isBounded_ringOfDefinition.tendsto_matrix_pow_smul hϖ₁
        fun i j ↦ .of_forall fun k ↦ (hs k).1 i j,
      P₂.isBounded_ringOfDefinition.tendsto_matrix_pow_smul hϖ₂
        fun i j ↦ .of_forall fun k ↦ (hs k).2 i j⟩)
    (fun m hm ↦ by
      let W := v • (φ₂ m.2 * (T - 1))
      have hW : ∀ i j, W i j ∈ H := fun i j ↦ by
        simp only [W, Matrix.smul_apply, smul_eq_mul, hφ₂]
        exact hT _ (fun i j ↦ ⟨_, hm.2 i j, (Matrix.map_apply ..).symm⟩) i j
      refine ⟨(W.map p, W.map q), (hlift W hW).1, ?_⟩
      rw [map_smul, ContinuousLinearMap.coe_coe, (hlift W hW).2]
      rw [← algebraMap_smul L ϖ, smul_smul, hv]
      simp [ε])
    (hlift Z hZ).1
  refine ⟨x.1, x.2, fun i j ↦ ?_, fun i j ↦ ?_, by
    simpa [f, ε, hφ₁, hφ₂, mul_sub, ← sub_eq_add_neg] using hfx.trans (hlift Z hZ).2⟩
  · exact mem_ringOfDefinition_of_hasSum P₁ hϖP₁ (fun k ↦ (hs k).1)
      (hx.map (AddMonoidHom.fst _ _) continuous_fst) i j
  · exact mem_ringOfDefinition_of_hasSum P₂ hϖP₂ (fun k ↦ (hs k).2)
      (hx.map (AddMonoidHom.snd _ _) continuous_snd) i j

variable [IsHuberRing R₁] [IsHuberRing R₂]
  (ho : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2)

omit [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] in
/-- A solution of `1 - B₁ = (1 - B₂) * T` with topologically nilpotent entries of `B₁` and `B₂`
gives a factorization of `T` if `R₁` and `R₂` are Hausdorff. -/
private theorem exists_eq_map_mul_map_of_map_one_sub_eq [T2Space R₁] [T2Space R₂]
    {n : Type*} [Fintype n] [DecidableEq n] {B₁ : Matrix n n R₁} {B₂ : Matrix n n R₂}
    (hB₁ : ∀ i j, IsTopologicallyNilpotent (B₁ i j))
    (hB₂ : ∀ i j, IsTopologicallyNilpotent (B₂ i j)) {T : Matrix n n L}
    (h : (1 - B₁).map (algebraMap R₁ L) = (1 - B₂).map (algebraMap R₂ L) * T) :
    ∃ (U : (Matrix n n R₁)ˣ) (V : (Matrix n n R₂)ˣ),
      T = V.val.map (algebraMap R₂ L) * U.val.map (algebraMap R₁ L) := by
  obtain ⟨V, hV⟩ := isUnit_one_sub_of_isTopologicallyNilpotent_entries hB₂
  refine ⟨(isUnit_one_sub_of_isTopologicallyNilpotent_entries hB₁).unit, V⁻¹, ?_⟩
  rw [IsUnit.unit_spec, h, ← hV, ← mul_assoc, ← Matrix.map_mul]
  simp

section Uniform

variable {ϖ : R} (hϖ₁ : IsTopologicallyNilpotent (algebraMap R R₁ ϖ))
  (hϖ₂ : IsTopologicallyNilpotent (algebraMap R R₂ ϖ)) (hϖ : IsUnit (algebraMap R L ϖ))

include h₁L h₂L ho hϖ₁ hϖ₂ hϖ

/-- **Kedlaya–Liu, Lemma 2.7.2** with open subgroups in place of norms. Suppose that the difference
map `R₁ × R₂ → L` is open and that `ϖ` maps to topologically nilpotent elements of `R₁` and `R₂` and
to a unit of `L`. Then there is a neighbourhood `V` of zero in `L` such that for each square matrix
`T`, of any size, with the entries of `T - 1` in `V`, the equation `1 - B₁ = (1 - B₂) * T` has a
solution in matrices `B₁` over `R₁` and `B₂` over `R₂` with topologically nilpotent entries. -/
theorem _root_.Continuous.exists_mem_nhds_forall_exists_map_one_sub_eq :
    ∃ V ∈ 𝓝 (0 : L), ∀ (n : Type*) [Fintype n] [DecidableEq n] (T : Matrix n n L),
      (∀ i j, (T - 1) i j ∈ V) → ∃ (B₁ : Matrix n n R₁) (B₂ : Matrix n n R₂),
        (∀ i j, IsTopologicallyNilpotent (B₁ i j)) ∧ (∀ i j, IsTopologicallyNilpotent (B₂ i j)) ∧
          (1 - B₁).map (algebraMap R₁ L) = (1 - B₂).map (algebraMap R₂ L) * T := by
  obtain ⟨P₁⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₁)
  obtain ⟨P₂⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₂)
  -- A positive power of `ϖ` maps into both rings of definition.
  obtain ⟨N, ⟨hN₁, hN₂⟩, hN₀⟩ := ((hϖ₁.eventually_mem
    (P₁.isOpen_ringOfDefinition.mem_nhds P₁.ringOfDefinition.zero_mem)).and
      (hϖ₂.eventually_mem (P₂.isOpen_ringOfDefinition.mem_nhds P₂.ringOfDefinition.zero_mem))
        |>.and (eventually_ne_atTop 0)).exists
  replace hϖ₁ := hϖ₁.pow hN₀
  replace hϖ₂ := hϖ₂.pow hN₀
  replace hϖ := hϖ.pow N
  rw [← map_pow] at hN₁ hN₂ hϖ₁ hϖ₂ hϖ
  generalize ϖ ^ N = ϖ at hN₁ hN₂ hϖ₁ hϖ₂ hϖ
  obtain ⟨v, hv⟩ := hϖ.exists_right_inv
  -- The differences of elements of the two rings of definition form an open subgroup of `L`.
  let d : R₁ × R₂ →+ L := (algebraMap R₁ L : R₁ →+ L).coprod (-(algebraMap R₂ L : R₂ →+ L))
  have hd : ⇑d = fun x ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2 := by
    ext
    simp [d, sub_eq_add_neg]
  let H : OpenAddSubgroup L := .map d (hd ▸ ho)
    (.prod ⟨P₁.ringOfDefinition.toAddSubgroup, P₁.isOpen_ringOfDefinition⟩
      ⟨P₂.ringOfDefinition.toAddSubgroup, P₂.isOpen_ringOfDefinition⟩)
  have hH : ∀ z ∈ H, ∃ x ∈ P₁.ringOfDefinition, ∃ y ∈ P₂.ringOfDefinition,
      algebraMap R₁ L x - algebraMap R₂ L y = z := fun z hz ↦ by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := OpenAddSubgroup.mem_map _ _ |>.mp hz
    simp only [← OpenAddSubgroup.mem_toAddSubgroup, OpenAddSubgroup.toAddSubgroup_prod,
      AddSubgroup.mem_prod, Subring.mem_toAddSubgroup] at hxy
    exact ⟨x, hxy.1, y, hxy.2, by simp [hd]⟩
  have hbdd := P₂.isBounded_ringOfDefinition.image_of_isTopologicallyNilpotent_of_isUnit_map hϖ₂
    (by rwa [← IsScalarTower.algebraMap_apply]) h₂L.continuousAt
  obtain ⟨V, hV, hVH⟩ := hbdd.exists_mem_nhds_forall_matrix_mul_mem
    (H.comap (.mulLeft v) (continuous_const_mul v)).mem_nhds_zero
  refine ⟨V, hV, fun n _ _ T hT ↦ ?_⟩
  replace hT (M : Matrix n n L) (hM) (i j) : v * (M * (T - 1)) i j ∈ H :=
    OpenAddSubgroup.mem_comap.mp (hVH M _ hM hT i j)
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_map_sub_map_mul_eq h₁L h₂L P₁ P₂
    hϖ₁ hϖ₂ hN₁ hN₂ hv hH hT (v • (1 - T))
    fun i j ↦ by
      simpa [← mul_neg] using neg_mem (hT 1 (fun i j ↦ by
        rw [Matrix.one_apply]
        split_ifs
        exacts [⟨1, one_mem _, map_one _⟩, ⟨0, zero_mem _, map_zero _⟩]) i j)
  exact ⟨_, _, isTopologicallyNilpotent_smul_apply P₁ hϖ₁ hX,
    isTopologicallyNilpotent_smul_apply P₂ hϖ₂ hY, map_one_sub_smul_eq hv hXY⟩

/-- **Kedlaya–Liu, Lemma 2.7.2** for topological rings. Suppose that the difference map
`R₁ × R₂ → L` is open, that `ϖ` maps to topologically nilpotent elements of `R₁` and `R₂` and to a
unit of `L`, and that `R₁` and `R₂` are Hausdorff. Then there is a neighbourhood `W` of zero in `L`
such that each square matrix `T`, of any size, with the entries of `T - 1` in `W` is the product of
the images of an invertible matrix over `R₂` and an invertible matrix over `R₁`. -/
theorem _root_.Continuous.exists_mem_nhds_forall_exists_eq_map_mul_map [T2Space R₁] [T2Space R₂] :
    ∃ W ∈ 𝓝 (0 : L), ∀ (n : Type*) [Fintype n] [DecidableEq n] (T : Matrix n n L),
      (∀ i j, (T - 1) i j ∈ W) → ∃ (U : (Matrix n n R₁)ˣ) (V : (Matrix n n R₂)ˣ),
        T = V.val.map (algebraMap R₂ L) * U.val.map (algebraMap R₁ L) := by
  obtain ⟨W, hW, hWT⟩ := h₁L.exists_mem_nhds_forall_exists_map_one_sub_eq h₂L ho hϖ₁ hϖ₂ hϖ
  refine ⟨W, hW, fun n _ _ T hT ↦ ?_⟩
  obtain ⟨B₁, B₂, hB₁, hB₂, h⟩ := hWT n T hT
  exact exists_eq_map_mul_map_of_map_one_sub_eq hB₁ hB₂ h

end Uniform

end TauCeti.Huber

namespace Continuous

open TauCeti.Huber

variable {R R₁ R₂ L : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]
  [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
  [UniformSpace R₁] [IsUniformAddGroup R₁] [IsTopologicalRing R₁] [CompleteSpace R₁]
  [IsHuberRing R₁]
  [UniformSpace R₂] [IsUniformAddGroup R₂] [IsTopologicalRing R₂] [CompleteSpace R₂]
  [IsHuberRing R₂] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
  (h₁ : Continuous (algebraMap R R₁)) (h₂ : Continuous (algebraMap R R₂))
  (h₁L : Continuous (algebraMap R₁ L)) (h₂L : Continuous (algebraMap R₂ L))
  (ho : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2)

include h₁ h₂ h₁L h₂L ho

/-- Let `R` be a Tate ring with continuous algebra maps `R → R₁` and `R → R₂`. If the difference map
`R₁ × R₂ → L` is open, then for `T` near the identity `1 - B₁ = (1 - B₂) * T` has a solution in
matrices `B₁` over `R₁` and `B₂` over `R₂` with topologically nilpotent entries. Here `1 - B₁` is
invertible if `R₁` is Hausdorff, and `1 - B₂` if `R₂` is. -/
theorem eventually_exists_map_one_sub_eq (n : Type*) [Fintype n] [DecidableEq n] :
    ∀ᶠ T : Matrix n n L in 𝓝 1, ∃ (B₁ : Matrix n n R₁) (B₂ : Matrix n n R₂),
      (∀ i j, IsTopologicallyNilpotent (B₁ i j)) ∧ (∀ i j, IsTopologicallyNilpotent (B₂ i j)) ∧
        (1 - B₁).map (algebraMap R₁ L) = (1 - B₂).map (algebraMap R₂ L) * T := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  obtain ⟨V, hV, h⟩ := h₁L.exists_mem_nhds_forall_exists_map_one_sub_eq h₂L ho
    (hϖ.map h₁).isTopologicallyNilpotent (hϖ.map h₂).isTopologicallyNilpotent
    (hϖ.isUnit.map (algebraMap R L))
  obtain ⟨O, hOV, hO, h0⟩ := mem_nhds_iff.mp hV
  filter_upwards [(hO.matrix.preimage (continuous_sub_right 1)).mem_nhds
    (by simpa [Set.mem_matrix] using fun _ _ ↦ h0)] with T hT
  exact h n T fun i j ↦ hOV (Set.mem_matrix.mp (Set.mem_preimage.mp hT) i j)

/-- Let `R` be a Tate ring with continuous algebra maps `R → R₁` and `R → R₂`. If the difference map
`R₁ × R₂ → L` is open and `R₁` and `R₂` are Hausdorff, then each matrix over `L` near the identity
is the product of the images of an invertible matrix over `R₂` and an invertible matrix over
`R₁`. -/
theorem eventually_exists_eq_map_mul_map [T2Space R₁] [T2Space R₂]
    (n : Type*) [Fintype n] [DecidableEq n] :
    ∀ᶠ T : Matrix n n L in 𝓝 1, ∃ (U : (Matrix n n R₁)ˣ) (V : (Matrix n n R₂)ˣ),
      T = V.val.map (algebraMap R₂ L) * U.val.map (algebraMap R₁ L) := by
  filter_upwards [eventually_exists_map_one_sub_eq h₁ h₂ h₁L h₂L ho n] with T ⟨B₁, B₂, hB₁, hB₂, h⟩
    using exists_eq_map_mul_map_of_map_one_sub_eq hB₁ hB₂ h

end Continuous
