/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Derivation
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Derivation
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.RingTheory.LaurentSeries.HahnModuleDerivative

/-!
# The topology of completed Laurent series over the coordinate algebra

Let `A = lim_N A_N` be the coordinate algebra of `ι`-tuples of Laurent series over `k`, and let
`lim_N A_N((t))` be the ring `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries ι k` of
completed Laurent series over `A`. This file gives the latter the inverse limit of the `t`-adic
topologies of the rings `A_N((t))` over the discrete rings `A_N`. A basis of neighbourhoods of zero
is formed by the **lattices**: for `N : ℕ` and `M : ℤ`, the `A`-submodule of the series whose
projection to `A_N((t))` lies in `t^M A_N[[t]]`.

With this topology the completed Laurent series are a complete Hausdorff topological ring, linearly
topologized over `A` and over `k`, and every completed Laurent series is the sum of its terms
`aⱼ tʲ`. The coefficients, the inclusions of the constants `A` and of `k((t))`, the derivative
`d/dt`, the differential operators `∑ xᵢ (d/dt)ⁱ`, the coefficientwise action of a continuous
derivation of `A` and the specialisations along characters of `A` with discrete values are
continuous.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries.lattice`: the lattices.
* The uniform structure on `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries ι k`, an
  instance.

## Main results

The following are in the namespace `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries`, where
the instances for a complete Hausdorff topological ring are given as well.

* `isUniformInducing_proj`: the uniform structure is induced by the projections to the stages.
* `hasBasis_nhds_zero_lattice`: the lattices form a basis of neighbourhoods of zero.
* `hasSum_coeff_smul_single`: a completed Laurent series is the sum of its terms `aⱼ tʲ`.
* `linearMap_ext_of_continuous`: a continuous `A`-linear map to a Hausdorff module is determined
  by its values at the monomials `tʲ`.
* `continuous_proj`, `continuous_coeff`, `continuous_algebraMap`, `continuous_ofLaurentSeries`,
  `continuous_derivative`, `continuous_mapDerivation`, `continuous_mapCoeff`: continuity of the
  projections, of the coefficients, of the constants, of the inclusion of the Laurent series over
  `k`, of the derivative, of the action of a derivation on the coefficients and of the
  specialisations.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), Corollary 1.3.2, for the
  ind-scheme of opers on the punctured disc.
-/

public section

noncomputable section

open Filter HahnSeries Topology
open scoped LaurentSeries

namespace TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι k : Type*} [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "ℱ" => CompletedLaurentSeries ι k

/-! ### The lattices -/

variable (ι k) in
/-- The completed Laurent series whose projection to `A_N((t))` lies in `t^M A_N[[t]]`, that is,
whose coefficients of exponent below `M` vanish in the stage `N`. -/
def lattice (N : ℕ) (M : ℤ) : Submodule 𝒜 ℱ where
  carrier := {x | ∀ j < M, LaurentCoordinateAlgebra.proj N (coeff j x) = 0}
  add_mem' hx hy j hj := by rw [map_add, map_add, hx j hj, hy j hj, add_zero]
  zero_mem' j _ := by rw [map_zero, map_zero]
  smul_mem' a x hx j hj := by rw [map_smul, smul_eq_mul, map_mul, hx j hj, mul_zero]

/-- Membership in a lattice is the vanishing of the lower coefficients in the stage. -/
theorem mem_lattice_iff {N : ℕ} {M : ℤ} {x : ℱ} :
    x ∈ lattice ι k N M ↔ ∀ j < M, LaurentCoordinateAlgebra.proj N (coeff j x) = 0 :=
  Iff.rfl

/-- Membership in a lattice in terms of the projection to the stage. -/
theorem mem_lattice_iff_proj_mem {N : ℕ} {M : ℤ} {x : ℱ} :
    x ∈ lattice ι k N M ↔ proj N x ∈ LaurentSeries.lattice k (Stage ι k N) M := by
  simp only [mem_lattice_iff, LaurentSeries.mem_lattice_iff, proj_coeff]

/-- The lattices shrink as the stage and the exponent grow. -/
theorem lattice_anti {N N' : ℕ} {M M' : ℤ} (hN : N ≤ N') (hM : M ≤ M') :
    lattice ι k N' M' ≤ lattice ι k N M :=
  fun _ hx j hj ↦ proj_eq_zero_of_le hN (hx j (hj.trans_le hM))

/-- The lattices multiply like powers of `t`. -/
theorem mul_mem_lattice {N : ℕ} {M M' : ℤ} {x y : ℱ} (hx : x ∈ lattice ι k N M)
    (hy : y ∈ lattice ι k N M') : x * y ∈ lattice ι k N (M + M') := by
  -- The lattices of `A_N((t))` are the same over the scalars `k` and over the scalars `A_N`.
  rw [mem_lattice_iff_proj_mem, LaurentSeries.mem_lattice_iff,
    ← LaurentSeries.mem_lattice_iff (R := Stage ι k N)] at hx hy ⊢
  rw [map_mul]
  exact LaurentSeries.mul_mem_lattice hx hy

/-- Every completed Laurent series lies in some lattice of every stage. -/
theorem exists_mem_lattice (N : ℕ) (x : ℱ) : ∃ M, x ∈ lattice ι k N M :=
  ⟨(proj N x).order, fun j hj ↦ by rw [proj_coeff, coeff_eq_zero_of_lt_order hj]⟩

/-! ### The topology -/

/-- The inverse-limit uniform structure on completed Laurent series, induced by the projections to
the modules `A_N((t))` of Laurent series over the stages with their `t`-adic uniform structures. -/
instance : UniformSpace ℱ :=
  .comap (fun x (N : ℕ) ↦ HahnModule.of k (proj N x)) inferInstance

variable (ι k) in
/-- **The uniform structure is the inverse limit one**, induced by the family of the projections to
the modules of Laurent series over the stages. In particular a map to the completed Laurent series
is continuous exactly when its composites with all these projections are. -/
theorem isUniformInducing_proj :
    IsUniformInducing fun (x : ℱ) (N : ℕ) ↦ HahnModule.of k (proj N x) :=
  ⟨rfl⟩

variable (ι k) in
/-- The family of all projections, as a linear map to the product of the modules of Laurent series
over the stages. -/
private def toPi : ℱ →ₗ[k] ∀ N : ℕ, HahnModule ℤ k (Stage ι k N) :=
  .pi fun N ↦ (HahnModule.ofLinearEquiv k).toLinearMap ∘ₗ (proj N).toLinearMap

private theorem toPi_apply (x : ℱ) (N : ℕ) : toPi ι k x N = HahnModule.of k (proj N x) := by
  simp [toPi]

variable (ι k) in
private theorem isUniformInducing_toPi : IsUniformInducing (toPi ι k) := by
  rw [show (toPi ι k : ℱ → _) = fun x N ↦ HahnModule.of k (proj N x) from
    funext fun x ↦ funext (toPi_apply x)]
  exact isUniformInducing_proj ι k

instance : IsUniformAddGroup ℱ :=
  (isUniformInducing_toPi ι k).isUniformAddGroup (toPi ι k)

variable (ι k) in
/-- The lattices form a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_lattice :
    (𝓝 (0 : ℱ)).HasBasis (fun _ : ℕ × ℤ ↦ True) fun p ↦ (lattice ι k p.1 p.2 : Set ℱ) := by
  have h : 𝓝 (0 : ℱ) = ⨅ p : ℕ × ℤ, 𝓟 (lattice ι k p.1 p.2 : Set ℱ) := by
    simp_rw [(isUniformInducing_toPi ι k).isInducing.nhds_eq_comap, map_zero, nhds_pi, Filter.pi,
      Pi.zero_apply, (HahnModule.hasBasis_nhds_zero_lattice k _).eq_iInf, comap_iInf,
      comap_principal, iInf_prod]
    simp [Set.preimage, toPi_apply, ← mem_lattice_iff_proj_mem]
  rw [h]
  exact hasBasis_iInf_principal fun p q ↦ ⟨p ⊔ q, lattice_anti le_sup_left le_sup_left,
    lattice_anti le_sup_right le_sup_right⟩

/-- The lattices are open. -/
theorem isOpen_lattice (N : ℕ) (M : ℤ) : IsOpen (lattice ι k N M : Set ℱ) :=
  (lattice ι k N M).toAddSubgroup.isOpen_of_mem_nhds
    ((hasBasis_nhds_zero_lattice ι k).mem_of_mem (i := (N, M)) trivial)

/-- **The expansion of a completed Laurent series**: `x = ∑ⱼ aⱼ tʲ`, where `aⱼ` are the
coefficients of `x`. -/
theorem hasSum_coeff_smul_single (x : ℱ) :
    HasSum (fun j : ℤ ↦ coeff j x • ofLaurentSeries ι k (single j 1)) x := by
  refine ((hasBasis_nhds_zero_lattice ι k).nhds_of_zero x).tendsto_right_iff.2 fun ⟨N, M⟩ _ ↦ ?_
  obtain ⟨a, ha⟩ := exists_mem_lattice N x
  filter_upwards [eventually_ge_atTop (Finset.Ico a M)] with s hs
  refine mem_lattice_iff.2 fun i hi ↦ ?_
  have hsum : coeff i (∑ j ∈ s, coeff j x • ofLaurentSeries ι k (single j 1)) =
      if i ∈ s then coeff i x else 0 := by
    simp [HahnSeries.coeff_single, apply_ite (algebraMap k 𝒜)]
  rw [map_sub, hsum]
  split_ifs with his
  · simp
  · have hia : i < a := lt_of_not_ge fun h ↦ his (hs (Finset.mem_Ico.2 ⟨h, hi⟩))
    rw [zero_sub, map_neg, mem_lattice_iff.1 ha i hia, neg_zero]

/-- A continuous linear map over the coordinate algebra from the completed Laurent series to a
Hausdorff module is determined by its values at the monomials `tʲ`. -/
theorem linearMap_ext_of_continuous {M : Type*} [AddCommMonoid M] [Module 𝒜 M] [TopologicalSpace M]
    [T2Space M] {φ ψ : ℱ →ₗ[𝒜] M} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ j : ℤ, φ (ofLaurentSeries ι k (single j 1)) = ψ (ofLaurentSeries ι k (single j 1))) :
    φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  have hφx := (hasSum_coeff_smul_single x).map φ hφ
  have hψx := (hasSum_coeff_smul_single x).map ψ hψ
  refine hφx.unique (hψx.congr_fun fun j ↦ ?_)
  simp only [Function.comp_apply, map_smul, h]

instance : IsLinearTopology 𝒜 ℱ :=
  .mk_of_hasBasis 𝒜 (hasBasis_nhds_zero_lattice ι k)

instance : IsLinearTopology k ℱ :=
  .mk_of_hasBasis' k (hasBasis_nhds_zero_lattice ι k) fun s r x hx ↦ by
    rw [← algebraMap_smul 𝒜 r x]
    exact s.smul_mem _ hx

instance : T2Space ℱ :=
  .of_injective_continuous (f := toPi ι k)
    (fun x y h ↦ ext_proj fun N ↦ by simpa [toPi_apply] using congr_fun h N)
    (isUniformInducing_toPi ι k).uniformContinuous.continuous

instance : CompleteSpace ℱ := by
  have hrange : Set.range (toPi ι k) = ⋂ N : ℕ, {y | (stageRestrict (ι := ι) (k := k)
      N.le_succ).toLinearMap.hahnModuleMap (y (N + 1)) = y N} := by
    ext y
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ⟨ofProj (fun N ↦ (HahnModule.of k).symm (y N)) fun N ↦ ?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩ N
      rw [toPi_apply, toPi_apply, LinearMap.hahnModuleMap_apply, Equiv.symm_apply_apply,
        ← mapAlgHom_stageRestrict_proj N.le_succ, mapAlgHom_apply]
      ext j
      simp
    · ext j : 2
      rw [← hy N, coeff_mapAlgHom, LinearMap.coeff_hahnModuleMap, AlgHom.toLinearMap_apply]
    · ext N : 1
      rw [toPi_apply, proj_ofProj, Equiv.apply_symm_apply]
  rw [completeSpace_iff_isComplete_range (isUniformInducing_toPi ι k), hrange]
  refine IsClosed.isComplete (isClosed_iInter fun N ↦ isClosed_eq ?_ (continuous_apply N))
  exact (ContinuousLinearMap.continuous _).comp (continuous_apply (N + 1))

instance : IsTopologicalRing ℱ := by
  have hb := hasBasis_nhds_zero_lattice ι k
  have hleft (x : ℱ) : Tendsto (x * ·) (𝓝 0) (𝓝 0) := (hb.tendsto_iff hb).2 fun ⟨N, M⟩ _ ↦ by
    obtain ⟨a, ha⟩ := exists_mem_lattice N x
    exact ⟨(N, M - a), trivial, fun y hy ↦ by simpa using mul_mem_lattice ha hy⟩
  refine .of_addGroup_of_nhds_zero ?_ hleft (by simpa only [mul_comm] using hleft)
  exact ((hb.prod hb).tendsto_iff hb).2 fun ⟨N, M⟩ _ ↦ ⟨((N, M), (N, 0)), ⟨trivial, trivial⟩,
    fun x hx ↦ by simpa [Function.uncurry] using mul_mem_lattice hx.1 hx.2⟩

/-! ### Continuity -/

/-- The projections to the modules of Laurent series over the stages are continuous. -/
@[fun_prop]
theorem continuous_proj (N : ℕ) : Continuous fun x : ℱ ↦ HahnModule.of k (proj N x) :=
  (continuous_apply N).comp (isUniformInducing_proj ι k).uniformContinuous.continuous

/-- **The coefficients are continuous.** -/
@[fun_prop]
theorem continuous_coeff (j : ℤ) : Continuous (coeff (ι := ι) (k := k) j) :=
  continuous_of_continuousAt_zero _ <| by
    rw [ContinuousAt, map_zero]
    exact ((hasBasis_nhds_zero_lattice ι k).tendsto_iff
      LaurentCoordinateAlgebra.hasBasis_nhds_zero).2 fun N _ ↦
        ⟨(N, j + 1), trivial, fun x hx ↦ hx j (lt_add_one j)⟩

variable (ι k) in
/-- The constant series are embedded continuously. -/
@[fun_prop]
theorem continuous_algebraMap : Continuous (algebraMap 𝒜 ℱ) :=
  continuous_of_continuousAt_zero _ <| by
    rw [ContinuousAt, map_zero]
    exact (LaurentCoordinateAlgebra.hasBasis_nhds_zero.tendsto_iff
      (hasBasis_nhds_zero_lattice ι k)).2 fun ⟨N, M⟩ _ ↦ ⟨N, trivial, fun a (ha : _ = 0) j _ ↦ by
        rw [coeff_algebraMap]; split_ifs <;> simp [ha]⟩

variable (ι k) in
/-- The inclusion of the Laurent series over `k` is continuous for their `t`-adic topology. -/
@[fun_prop]
theorem continuous_ofLaurentSeries :
    Continuous fun f : HahnModule ℤ k k ↦ ofLaurentSeries ι k ((HahnModule.of k).symm f) :=
  (isUniformInducing_proj ι k).isInducing.continuous_iff.2 <| continuous_pi fun N ↦
    (Algebra.ofId k (Stage ι k N)).toLinearMap.hahnModuleMap.continuous.congr fun f ↦ by
      ext j : 2
      simp

instance : ContinuousSMul 𝒜 ℱ :=
  continuousSMul_of_algebraMap _ _ (continuous_algebraMap ι k)

instance : UniformContinuousConstSMul k ℱ :=
  uniformContinuousConstSMul_of_continuousConstSMul k ℱ

/-- The derivative lowers the exponent of a lattice by at most one. -/
theorem derivative_mem_lattice {N : ℕ} {M : ℤ} {x : ℱ} (hx : x ∈ lattice ι k N M) :
    derivative ι k x ∈ lattice ι k N (M - 1) :=
  fun j hj ↦ by rw [coeff_derivative, map_zsmul, hx (j + 1) (by omega), smul_zero]

variable (ι k) in
/-- **The derivative is continuous.** -/
@[fun_prop]
theorem continuous_derivative : Continuous (derivative ι k) :=
  (isUniformInducing_proj ι k).isInducing.continuous_iff.2 <| continuous_pi fun N ↦
    ((HahnModule.continuous_derivative k).comp (continuous_proj N)).congr fun x ↦ by
      ext j : 2
      simp

/-- The differential operators `∑ xᵢ (d/dt)ⁱ` act continuously. -/
instance : ContinuousConstSMul ((derivative ι k).restrictScalars k).OperatorRing ℱ where
  continuous_const_smul P := by
    simp only [Derivation.OperatorRing.smul_eq_sum, Derivation.coe_restrictScalars]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_derivative ι k).iterate i)

/-- **The action of a continuous derivation on the coefficients is continuous.** -/
@[fun_prop]
theorem continuous_mapDerivation (δ : Derivation k 𝒜 𝒜) (hδ : Continuous δ) :
    Continuous (mapDerivation δ hδ) :=
  continuous_of_continuousAt_zero _ <| by
    have hb := LaurentCoordinateAlgebra.hasBasis_nhds_zero (ι := ι) (k := k)
    have hδ₀ := hδ.tendsto 0
    rw [map_zero] at hδ₀
    rw [ContinuousAt, map_zero]
    refine ((hasBasis_nhds_zero_lattice ι k).tendsto_iff
      (hasBasis_nhds_zero_lattice ι k)).2 fun ⟨N, M⟩ _ ↦ ?_
    obtain ⟨N', _, hN'⟩ := (hb.tendsto_iff hb).1 hδ₀ N trivial
    exact ⟨(N', M), trivial, fun x hx j hj ↦ by
      rw [coeff_mapDerivation]; exact hN' _ (hx j hj)⟩

/-- Specialisation along a character is continuous for the `t`-adic topology of the target. -/
theorem continuous_mapCoeff {R : Type*} [CommRing R] [Algebra k R] (χ : 𝒜 →ₐ[k] R)
    (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) :
    Continuous fun x : ℱ ↦ HahnModule.of k (mapCoeff χ hχ x) := by
  obtain ⟨N, hN⟩ := id hχ
  refine ((χ.comp (stageLift N)).toLinearMap.hahnModuleMap.continuous.comp
    (continuous_proj N)).congr fun x ↦ ?_
  ext j : 2
  simpa [sub_eq_zero] using
    hN (stageLift N (LaurentCoordinateAlgebra.proj N (coeff j x)) - coeff j x) (by simp)

end TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries
