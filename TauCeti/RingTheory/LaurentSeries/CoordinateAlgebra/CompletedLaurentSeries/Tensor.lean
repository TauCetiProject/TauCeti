/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Topology
public import TauCeti.Topology.Algebra.Module.LinearTopology.ShriekTensorCompletion.Basic
import TauCeti.Algebra.Lie.Current.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Completed Laurent series as a completed tensor product

Let `A = lim_N A_N` be the coordinate algebra of `ι`-tuples of Laurent series over `k`. This file
identifies the ring `lim_N A_N((t))` of completed Laurent series over `A`
(`TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries`), as a topological `k`-module, with the
completed tensor product `k((t)) ⊗^! A` (`TauCeti.ShriekTensorCompletion`), the inverse limit of the
modules `(k((t)) / t^M k[[t]]) ⊗ A_N`. Here `k((t))` has the `t`-adic topology, for which it is the
module `HahnModule ℤ k k`.

The comparison sends `f ⊗ a` to the series with coefficients `a fⱼ`. It is defined on the algebraic
tensor product, where the preimage of the lattice with parameters `N` and `M` is the kernel of the
map to `(k((t)) / t^M k[[t]]) ⊗ (A / ker (A → A_N))`. So the comparison induces the topology of the
algebraic tensor product; its range is dense, and it extends to an equivalence from the completion.
No flatness over `k` enters, since the stages `A_N` are quotients of `A` with a `k`-linear section.

## Main definitions

The following are in the namespace `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries`.

* `ofTensorProduct`: the comparison on the algebraic tensor product.
* `shriekTensorEquiv`: the identification of `k((t)) ⊗^! A` with `lim_N A_N((t))`.

## Main results

* `comap_ofTensorProduct_lattice`: the preimages of the lattices.
* `isDenseInducing_ofTensorProduct`: the comparison is inducing with dense range.

## References

* A. Beilinson, *Remarks on topological algebras*, Mosc. Math. J. 8 (2008), §1.1, for the completed
  tensor product `⊗^!`.
-/

public section

noncomputable section

open HahnSeries TensorProduct Topology UniformSpace
open scoped LaurentSeries TauCeti.ShriekTensorCompletion

namespace TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (ι k : Type*) [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "ℱ" => CompletedLaurentSeries ι k

/-- The comparison `k((t)) ⊗ A → lim_N A_N((t))`, `f ⊗ a ↦ a f`, on the algebraic tensor
product. -/
def ofTensorProduct : HahnModule ℤ k k ⊗[k] 𝒜 →ₗ[k] ℱ :=
  TensorProduct.lift <| (LinearMap.mul k ℱ).compl₁₂
    ((ofLaurentSeries ι k).toLinearMap ∘ₗ (HahnModule.ofLinearEquiv k).symm.toLinearMap)
    (IsScalarTower.toAlgHom k 𝒜 ℱ).toLinearMap

variable {ι k}

/-- The comparison on pure tensors. -/
@[simp]
theorem ofTensorProduct_tmul (f : HahnModule ℤ k k) (a : 𝒜) :
    ofTensorProduct ι k (f ⊗ₜ a) = a • ofLaurentSeries ι k ((HahnModule.of k).symm f) := by
  simp [ofTensorProduct, Algebra.smul_def, mul_comm]

/-- The coefficients of the comparison, in the stages, are the coefficients of the current with
values in the stage. -/
private theorem proj_coeff_ofTensorProduct (N : ℕ) (j : ℤ) (z : HahnModule ℤ k k ⊗[k] 𝒜) :
    LaurentCoordinateAlgebra.proj N (coeff j (ofTensorProduct ι k z)) =
      CurrentAlgebra.coeff k (Stage ι k N) j (TensorProduct.map
        (HahnModule.ofLinearEquiv k).symm.toLinearMap
        (LaurentCoordinateAlgebra.proj N).toLinearMap z) := by
  induction z with
  | tmul f a => simp [mul_comm, Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The preimage of a lattice of the completed Laurent series is the kernel of the map to the tensor
product of the quotients by the lattice `t^M k[[t]]` and the kernel of the projection to the
stage `N`. -/
theorem comap_ofTensorProduct_lattice (N : ℕ) (M : ℤ) :
    ((lattice ι k N M).restrictScalars k).comap (ofTensorProduct ι k) =
      LinearMap.ker (TensorProduct.map (HahnModule.lattice k k M).mkQ
        (LinearMap.ker (LaurentCoordinateAlgebra.proj (ι := ι) (k := k) N).toLinearMap).mkQ) := by
  refine le_antisymm (fun z hz ↦ ?_) (TensorProduct.ker_map_mkQ_le_iff.2
    ⟨fun f hf a ↦ mem_lattice_iff.2 fun j hj ↦ ?_, fun f a ha ↦ mem_lattice_iff.2 fun j _ ↦ ?_⟩)
  · -- Over the stage `N`, `z` is a combination of tensors `f ⊗ a` with `f` in `t^M k[[t]]`.
    let w := TensorProduct.map (HahnModule.ofLinearEquiv k).symm.toLinearMap
      (LaurentCoordinateAlgebra.proj N).toLinearMap z
    have hw : w ∈ CurrentAlgebra.orderSubmodule k (Stage ι k N) M :=
      (CurrentAlgebra.mem_orderSubmodule_iff k _ M w).2 fun j hj ↦ by
        rw [← proj_coeff_ofTensorProduct]
        exact mem_lattice_iff.1 hz j hj
    let G := TensorProduct.map
      ((HahnModule.lattice k k M).mkQ ∘ₗ (HahnModule.ofLinearEquiv k).toLinearMap)
      ((LinearMap.ker (LaurentCoordinateAlgebra.proj (ι := ι) (k := k) N).toLinearMap).mkQ ∘ₗ
        (stageLift N).toLinearMap)
    -- The map to the tensor product of the quotients factors through `w`, by the section
    -- `stageLift N` of the projection to the stage.
    have hG : G w = TensorProduct.map (HahnModule.lattice k k M).mkQ
        (LinearMap.ker (LaurentCoordinateAlgebra.proj (ι := ι) (k := k) N).toLinearMap).mkQ z := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      congr 2
      · ext; simp
      · ext a
        simp [Submodule.Quotient.eq]
    rw [LinearMap.mem_ker, ← hG, ← LinearMap.mem_ker]
    rw [CurrentAlgebra.orderSubmodule_def] at hw
    refine Submodule.span_le.2 ?_ hw
    rintro _ ⟨f, a, hf, rfl⟩
    have : HahnModule.of k f ∈ HahnModule.lattice k k M := by
      simpa [HahnModule.mem_lattice_iff_le_orderTop] using hf
    simp [G, (Submodule.Quotient.mk_eq_zero _).2 this]
  · have := (HahnModule.mem_lattice_iff k k).1 hf j hj
    simp [this]
  · have : LaurentCoordinateAlgebra.proj N a = 0 := LinearMap.mem_ker.1 ha
    simp [this]

variable (ι k) in
/-- **The comparison is inducing with dense range**: the algebraic tensor product `k((t)) ⊗ A` has
the topology induced from the completed Laurent series, and its image is dense there. -/
theorem isDenseInducing_ofTensorProduct : IsDenseInducing (ofTensorProduct ι k) := by
  have hbasis : (𝓝 (0 : HahnModule ℤ k k ⊗[k] 𝒜)).HasBasis (fun _ : ℕ × ℤ ↦ True)
      fun p ↦ ofTensorProduct ι k ⁻¹' (lattice ι k p.1 p.2) := by
    refine (ShriekTensorCompletion.hasBasis_nhds_zero_tensorProduct k _ _).to_hasBasis
      (fun ⟨U, T⟩ ⟨hU, hT⟩ ↦ ?_) fun ⟨N, M⟩ _ ↦ ?_
    · obtain ⟨N, -, hN⟩ :=
        LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_iff.1 (hT.mem_nhds T.zero_mem)
      obtain ⟨M, -, hM⟩ :=
        (HahnModule.hasBasis_nhds_zero_lattice k k).mem_iff.1 (hU.mem_nhds U.zero_mem)
      exact ⟨(N, M), trivial, (comap_ofTensorProduct_lattice N M).trans_le
        (TensorProduct.ker_map_mkQ_mono hM hN)⟩
    · exact ⟨(HahnModule.lattice k k M,
          LinearMap.ker (LaurentCoordinateAlgebra.proj N).toLinearMap),
        ⟨HahnModule.isOpen_lattice k k M, (LinearMap.ker _).toAddSubgroup.isOpen_of_mem_nhds
          (LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_of_mem (i := N) trivial)⟩,
        (comap_ofTensorProduct_lattice N M).ge⟩
  refine ⟨IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 ?_, fun x ↦ ?_⟩
  · exact hbasis.eq_of_same_basis ((hasBasis_nhds_zero_lattice ι k).comap _)
  · refine (mem_closure_iff_nhds_basis ((hasBasis_nhds_zero_lattice ι k).nhds_of_zero x)).2
      fun ⟨N, M⟩ _ ↦ ?_
    obtain ⟨a, ha⟩ := exists_mem_lattice N x
    refine ⟨_, ⟨∑ j ∈ Finset.Ico a M, HahnModule.of k (single j 1) ⊗ₜ coeff j x, rfl⟩, ?_⟩
    have h := LaurentSeries.sub_sum_single_mem_lattice (mem_lattice_iff_proj_mem.1 ha) M
    rw [← neg_mem_iff] at h
    simpa [mem_lattice_iff_proj_mem, proj_smul] using h

variable (ι k) in
/-- **Completed Laurent series over the coordinate algebra `A` are the completed tensor product
`k((t)) ⊗^! A`**, by the continuous extension of `f ⊗ a ↦ a f`. -/
def shriekTensorEquiv : ShriekTensorCompletion k (HahnModule ℤ k k) 𝒜 ≃L[k] ℱ :=
  (ContinuousLinearEquiv.completionOfIsDenseInducing
    ⟨ofTensorProduct ι k, (isDenseInducing_ofTensorProduct ι k).continuous⟩
      (isDenseInducing_ofTensorProduct ι k)).trans (Completion.continuousLinearEquivSelf k ℱ)

/-- On the algebraic tensor product the identification is the comparison `f ⊗ a ↦ a f`. -/
@[simp]
theorem shriekTensorEquiv_coe (z : HahnModule ℤ k k ⊗[k] 𝒜) :
    shriekTensorEquiv ι k z = ofTensorProduct ι k z := by
  simp [shriekTensorEquiv]

/-- The inverse of the identification on the image of the algebraic tensor product. -/
@[simp]
theorem shriekTensorEquiv_symm_ofTensorProduct (z : HahnModule ℤ k k ⊗[k] 𝒜) :
    (shriekTensorEquiv ι k).symm (ofTensorProduct ι k z) = z := by
  rw [ContinuousLinearEquiv.symm_apply_eq, shriekTensorEquiv_coe]

end TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries
