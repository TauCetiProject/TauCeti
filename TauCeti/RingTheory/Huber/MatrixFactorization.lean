/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.RingTheory.Huber.Matrix
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# Factorization of matrices near the identity over two Huber rings

Let `R` be a Tate ring, `R₁` and `R₂` complete Huber rings, `L` a Hausdorff topological ring, and
`R → R₁ → L`, `R → R₂ → L` continuous maps with the same composite. If the difference map
`R₁ × R₂ → L` is open, then matrices over `L` near the identity factor through the two sides.

## Main results

* `TauCeti.Huber.eventually_exists_map_one_sub_eq`: for each matrix `T` over `L` near the identity,
  `1 - B₁ = (1 - B₂) * T` with topologically nilpotent entries of `B₁` and `B₂`.
* `TauCeti.Huber.eventually_exists_eq_map_mul_map`: if `R₁` and `R₂` are Hausdorff, then `T = V * U`
  with `U` invertible over `R₁` and `V` invertible over `R₂`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 2.7.2 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

open Filter Topology

namespace TauCeti.Huber

variable {R R₁ R₂ L : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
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

/-- The image in `L` of `1 - c • X` for a scalar `c` in `R`. -/
private theorem map_one_sub_smul [Algebra R L] [IsScalarTower R R₁ L] {n : Type*} [DecidableEq n]
    (c : R) (X : Matrix n n R₁) : (1 - algebraMap R R₁ c • X).map (algebraMap R₁ L) =
      1 - algebraMap R L c • X.map (algebraMap R₁ L) := by
  ext
  simp [Matrix.one_apply, apply_ite (algebraMap R₁ L), ← IsScalarTower.algebraMap_apply,
    -algebraMap_smul]

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  [TopologicalSpace R] [UniformSpace R₁] [IsUniformAddGroup R₁] [IsTopologicalRing R₁]
  [CompleteSpace R₁] [UniformSpace R₂] [IsUniformAddGroup R₂] [IsTopologicalRing R₂]
  [CompleteSpace R₂] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
  (h₁ : Continuous (algebraMap R R₁)) (h₂ : Continuous (algebraMap R R₂))
  (h₁L : Continuous (algebraMap R₁ L)) (h₂L : Continuous (algebraMap R₂ L))

include h₁ h₂ h₁L h₂L in
/-- Suppose that each element of `H` is a difference of elements of the rings of definition, and
that `ϖ⁻¹ • (M * (T - 1))` has entries in `H` for each `M` over the image of the second one.
Then each matrix over `H` is `X - Y * T` with `X` and `Y` over the rings of definition. -/
private theorem exists_map_sub_map_mul_eq
    (P₁ : PairOfDefinition R₁) (P₂ : PairOfDefinition R₂) {ϖ : R}
    (hϖ : IsTopologicallyNilpotent ϖ) (hϖ₁ : algebraMap R R₁ ϖ ∈ P₁.ringOfDefinition)
    (hϖ₂ : algebraMap R R₂ ϖ ∈ P₂.ringOfDefinition)
    {v : L} (hv : algebraMap R L ϖ * v = 1)
    {H : AddSubgroup L} (hH : ∀ z ∈ H, ∃ x ∈ P₁.ringOfDefinition, ∃ y ∈ P₂.ringOfDefinition,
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
      ⟨P₁.isBounded_ringOfDefinition.tendsto_matrix_pow_smul
        (hϖ.map h₁) fun k ↦ (hs k).1,
      P₂.isBounded_ringOfDefinition.tendsto_matrix_pow_smul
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
  refine ⟨x.1, x.2, fun i j ↦ ?_, fun i j ↦ ?_, by
    simpa [f, ε, hφ₁, hφ₂, mul_sub] using hfx.trans (hlift Z hZ).2⟩
  · exact mem_ringOfDefinition_of_hasSum P₁ hϖ₁ (fun k ↦ (hs k).1)
      (hx.map (AddMonoidHom.fst _ _) continuous_fst) i j
  · exact mem_ringOfDefinition_of_hasSum P₂ hϖ₂ (fun k ↦ (hs k).2)
      (hx.map (AddMonoidHom.snd _ _) continuous_snd) i j

variable [IsTopologicalRing R] [IsTateRing R] [IsHuberRing R₁] [IsHuberRing R₂]
  (ho : IsOpenMap fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2)

include h₁ h₂ h₁L h₂L ho

/-- **Kedlaya–Liu, Lemma 2.7.2** with open subgroups in place of norms. If the difference map
`R₁ × R₂ → L` is open, then for `T` near the identity `1 - B₁ = (1 - B₂) * T` has a solution in
matrices `B₁` over `R₁` and `B₂` over `R₂` with topologically nilpotent entries. Here `1 - B₁` is
invertible if `R₁` is Hausdorff, and `1 - B₂` if `R₂` is. -/
theorem eventually_exists_map_one_sub_eq
    (n : Type*) [Fintype n] [DecidableEq n] :
    ∀ᶠ T : Matrix n n L in 𝓝 1, ∃ (B₁ : Matrix n n R₁) (B₂ : Matrix n n R₂),
      (∀ i j, IsTopologicallyNilpotent (B₁ i j)) ∧ (∀ i j, IsTopologicallyNilpotent (B₂ i j)) ∧
        (1 - B₁).map (algebraMap R₁ L) = (1 - B₂).map (algebraMap R₂ L) * T := by
  obtain ⟨P₁⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₁)
  obtain ⟨P₂⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R₂)
  obtain ⟨ϖ₀, hϖ₀⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  -- A positive power of the pseudouniformiser maps into both rings of definition.
  obtain ⟨N, ⟨hN₁, hN₂⟩, hN₀⟩ := (((hϖ₀.map h₁).isTopologicallyNilpotent.eventually
    (P₁.isOpen_ringOfDefinition.mem_nhds (zero_mem _))).and
      ((hϖ₀.map h₂).isTopologicallyNilpotent.eventually
        (P₂.isOpen_ringOfDefinition.mem_nhds (zero_mem _))) |>.and (eventually_ne_atTop 0)).exists
  have hϖ : IsPseudoUniformizer (ϖ₀ ^ N) := isPseudoUniformizer_iff.mpr
    ⟨hϖ₀.isUnit.pow N, (isTopologicallyNilpotent_pow_iff hN₀).mpr hϖ₀.isTopologicallyNilpotent⟩
  have hϖ₁ : algebraMap R R₁ (ϖ₀ ^ N) ∈ P₁.ringOfDefinition := by simpa using hN₁
  have hϖ₂ : algebraMap R R₂ (ϖ₀ ^ N) ∈ P₂.ringOfDefinition := by simpa using hN₂
  generalize ϖ₀ ^ N = ϖ at hϖ hϖ₁ hϖ₂
  obtain ⟨v, hv⟩ := (hϖ.isUnit.map (algebraMap R L)).exists_right_inv
  obtain ⟨H, hHo, hH⟩ := exists_isOpen_forall_mem_exists_sub_eq ho
    (A₁ := P₁.ringOfDefinition.toAddSubgroup) (A₂ := P₂.ringOfDefinition.toAddSubgroup)
    P₁.isOpen_ringOfDefinition P₂.isOpen_ringOfDefinition
  have hbdd := P₂.isBounded_ringOfDefinition.image_of_isPseudoUniformizer (hϖ.map h₂)
    h₂L.continuousAt
  filter_upwards [((continuous_id.sub continuous_const).tendsto' 1 0 (sub_self 1)).eventually <|
    hbdd.eventually_forall_matrix_mul_mem (l := n) (n := n) (H := H.comap (.mulLeft v))
      (hHo.preimage (continuous_const_mul v))] with T hT
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_map_sub_map_mul_eq h₁ h₂ h₁L h₂L P₁ P₂
    hϖ.isTopologicallyNilpotent hϖ₁ hϖ₂ hv hH hT (v • (1 - T)) fun i j ↦ by
      simpa [← mul_neg] using H.neg_mem (hT 1 (fun i j ↦ by
        rw [Matrix.one_apply]
        split_ifs
        exacts [⟨1, one_mem _, map_one _⟩, ⟨0, zero_mem _, map_zero _⟩]) i j)
  refine ⟨_, _, isTopologicallyNilpotent_smul_apply P₁ (hϖ.map h₁).isTopologicallyNilpotent hX,
    isTopologicallyNilpotent_smul_apply P₂ (hϖ.map h₂).isTopologicallyNilpotent hY, ?_⟩
  rw [map_one_sub_smul, map_one_sub_smul, sub_mul, one_mul, smul_mul_assoc,
    sub_eq_iff_eq_add.mp hXY, smul_add, smul_smul, hv, one_smul]
  abel

/-- **Kedlaya–Liu, Lemma 2.7.2** for topological rings: if the difference map `R₁ × R₂ → L` is open
and `R₁` and `R₂` are Hausdorff, then each matrix over `L` near the identity is the product of
the images of an invertible matrix over `R₂` and an invertible matrix over `R₁`. -/
theorem eventually_exists_eq_map_mul_map [T2Space R₁] [T2Space R₂]
    (n : Type*) [Fintype n] [DecidableEq n] :
    ∀ᶠ T : Matrix n n L in 𝓝 1, ∃ (U : (Matrix n n R₁)ˣ) (V : (Matrix n n R₂)ˣ),
      T = V.val.map (algebraMap R₂ L) * U.val.map (algebraMap R₁ L) := by
  have := IsHuberRing.nonempty_pairOfDefinition (A := R₁).some.toNonarchimedeanRing
  have := IsHuberRing.nonempty_pairOfDefinition (A := R₂).some.toNonarchimedeanRing
  filter_upwards [eventually_exists_map_one_sub_eq h₁ h₂ h₁L h₂L ho n] with T ⟨B₁, B₂, hB₁, hB₂, h⟩
  obtain ⟨V, hV⟩ := isUnit_one_sub_of_isTopologicallyNilpotent_entries hB₂
  refine ⟨(isUnit_one_sub_of_isTopologicallyNilpotent_entries hB₁).unit, V⁻¹, ?_⟩
  rw [IsUnit.unit_spec, h, ← hV, ← mul_assoc, ← Matrix.map_mul, V.inv_mul]
  simp

end TauCeti.Huber
