/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Completion
public import TauCeti.RingTheory.IntegralOrder.Ideles.Basic
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
public import TauCeti.RingTheory.IntegralOrder.Toral
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LatticeSupport

/-!
# Transported toral orders

Let `A` be a Dedekind domain with fraction field `F`, let `O` be an order in an `F`-algebra `B`,
and fix an embedding `ι : E → B`. A finite idele `g` of `B` translates the completed orders to
`gᵥ Oᵥ gᵥ⁻¹`. The transported order in `E` imposes all these local conditions simultaneously.
For a quadratic field in a quaternion algebra this is the global order attached to the
translated CM point.

We use the completion model `Aᵥ ⊗[A] E` of `TauCeti.OrderIdeles.FiniteIdeles`, where `Aᵥ`
denotes the completed integers. The intersection is the pullback of the left order of the
idele lattice `I(g)`. Its completion at every place is the specified local toral order.
For an étale rational algebra, applying `TauCeti.IntegralOrder.IsOrder.integralClosureIndex_ne_zero`
from `TauCeti.RingTheory.IntegralOrder.Etale` to `TauCeti.OrderIdeles.isOrder_toralOrder`
gives finite index in the integral closure.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019),
  §2.4.4, Definition 2.6 and the following paragraph.
-/

public section

open TensorProduct IsDedekindDomain Submodule
open scoped Pointwise

namespace TauCeti.OrderIdeles

open IntegralOrder

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  {E B : Type*} [Ring E] [Ring B] [Algebra A E] [Algebra A B]
  (O : Subalgebra A B) (ι : E →ₐ[A] B) (g : FiniteIdeles F O)

/-- The transported toral order `E ∩ ∏ᵥ ιᵥ⁻¹(gᵥ Oᵥ gᵥ⁻¹)` of a finite idele. -/
noncomputable def toralOrder : Subalgebra A E :=
  ⨅ v : HeightOneSpectrum A,
    (((O.baseChange (v.adicCompletionIntegers F)).toralOrder
      (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v)).restrictScalars A).comap
      Algebra.TensorProduct.includeRight

variable {F O ι g}

/-- Membership tests the conjugated image at every finite place. -/
@[simp]
theorem mem_toralOrder_iff {x : E} :
    x ∈ toralOrder F O ι g ↔ ∀ v : HeightOneSpectrum A,
      ↑(g v)⁻¹ * ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] ι x) * ↑(g v) ∈
        O.baseChange (v.adicCompletionIntegers F) := by
  simp [toralOrder]

/-- The underlying lattice is obtained by gluing the local toral orders. -/
theorem toSubmodule_toralOrder :
    (toralOrder F O ι g).toSubmodule =
      glueCompletions F (fun v ↦ ((O.baseChange (v.adicCompletionIntegers F)).toralOrder
        (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v)).toSubmodule) := by
  ext
  simp

/-- Right multiplication by an everywhere integral unit idele preserves the order. -/
theorem toralOrder_mul_of_mem_unitIdeles {u : FiniteIdeles F O} (hu : u ∈ unitIdeles F O) :
    toralOrder F O ι (g * u) = toralOrder F O ι g := by
  rw [mem_unitIdeles] at hu
  unfold toralOrder
  exact iInf_congr fun v ↦ by
    rw [RestrictedProduct.mul_apply,
      Subalgebra.toralOrder_mul_of_mem (hu v).1 (hu v).2]

/-- The identity translate gives the inverse image of the original order. -/
@[simp]
theorem toralOrder_one (hA : ¬IsField A) :
    toralOrder F O ι 1 = O.comap ι := by
  ext x
  rw [Subalgebra.mem_comap, ← Subalgebra.mem_toSubmodule (S := O),
    ← glueCompletions_baseChange (K := F) hA O.toSubmodule]
  simp [← Subalgebra.toSubmodule_baseChange]

variable [Algebra F B] [IsScalarTower A F B]

/-- The transported order consists of the elements whose images preserve the idele
lattice by left multiplication. -/
theorem toralOrder_eq_comap_leftOrder (hO : span F (O : Set B) = ⊤) :
    toralOrder F O ι g = (lattice F O g).leftOrder.comap ι := by
  ext x
  rw [mem_toralOrder_iff, Subalgebra.mem_comap]
  constructor
  · intro hx
    refine mem_leftOrder_iff.mpr fun y hy ↦ mem_lattice_iff.mpr fun v ↦ ?_
    have h := mul_mem (hx v) (mem_lattice_iff.mp hy v)
    simpa [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul] using h
  · intro hx v
    -- Extend the stabilizing action to the completion and test it on the generator gᵥ.
    have h := baseChange_mono (v.adicCompletionIntegers F)
      (le_leftOrder_iff.mp (le_refl (lattice F O g).leftOrder))
    rw [baseChange_mul, baseChange_lattice hO] at h
    have hg : (g v : v.adicCompletionIntegers F ⊗[A] B) ∈
        g v • (O.baseChange (v.adicCompletionIntegers F)).toSubmodule := by
      exact (mem_pointwise_smul_iff_inv_smul_mem (g := g v)).mpr (by simp [Units.smul_def])
    have hm := h (mul_mem_mul (tmul_mem_baseChange_of_mem 1 hx) hg)
    rw [mul_assoc]
    exact (mem_pointwise_smul_iff_inv_smul_mem (g := g v)).mp hm

variable [Algebra F E] [IsScalarTower A F E]

/-- The intersection of the local toral orders is a full order for an embedding. -/
theorem isOrder_toralOrder (hO : IsOrder F O)
    (hι : Function.Injective ι) (g : FiniteIdeles F O) :
    IsOrder F (toralOrder F O ι g) := by
  have : (lattice F O g).IsFullLattice F := by
    by_cases hA : IsField A
    · refine { toIsLattice := IsLattice.of_fg F ?_, span_eq_top := span_lattice hO.span_eq_top g }
      -- Over a field the original order already contains every element of B.
      refine (isOrder_iff_isFullLattice.1 hO).fg.of_le fun x _ ↦ ?_
      obtain ⟨a, ha, hx⟩ := IsLattice.exists_ne_zero_smul_mem F O.toSubmodule hO.span_eq_top x
      obtain ⟨b, hb⟩ := hA.mul_inv_cancel ha
      simpa [smul_smul, mul_comm b a, hb] using O.toSubmodule.smul_mem b hx
    exact isFullLattice_lattice hA hO g
  rw [toralOrder_eq_comap_leftOrder hO.span_eq_top, ← Subalgebra.toralOrder_one]
  exact (lattice F O g).leftOrder_isOrder.toralOrder hι 1

/-- The intersection spans whenever the reference subalgebra spans. -/
theorem span_toralOrder (hO : span F (O : Set B) = ⊤) :
    span F (toralOrder F O ι g : Set E) = ⊤ := by
  obtain ⟨b, hb, hbv⟩ := exists_ne_zero_forall_smul_inv_mem_baseChange hO g⁻¹
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨a, ha, hax⟩ := IsLattice.exists_ne_zero_smul_mem F _ (span_lattice hO g) (ι x)
  have hmem : (b * a) • x ∈ toralOrder F O ι g := by
    refine mem_toralOrder_iff.mpr fun v ↦ ?_
    have h := mul_mem (mem_lattice_iff.mp hax v) (hbv v)
    simpa [mul_smul, tmul_smul, mul_smul_comm, smul_mul_assoc] using h
  rw [← algebraMap_smul F] at hmem
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (mul_ne_zero hb ha)
  exact (smul_mem_iff _ hne).mp (subset_span hmem)

/-- Completing the transported order recovers the prescribed local toral order, as an
equality of subalgebras inside the completed algebra. -/
theorem baseChange_toralOrder (hO : span F (O : Set B) = ⊤) (v : HeightOneSpectrum A) :
    (toralOrder F O ι g).baseChange (v.adicCompletionIntegers F) =
      (O.baseChange (v.adicCompletionIntegers F)).toralOrder
        (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v) := by
  have hs := span_toralOrder (ι := ι) (g := g) hO
  rw [← Subalgebra.coe_toSubmodule, toSubmodule_toralOrder] at hs
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.toSubmodule_baseChange, toSubmodule_toralOrder]
  exact baseChange_glueCompletions hs v

/-- The local toral orders determine the transported order among all subalgebras. -/
theorem eq_toralOrder_iff (hA : ¬IsField A) (hO : span F (O : Set B) = ⊤)
    {Λ : Subalgebra A E} :
    Λ = toralOrder F O ι g ↔ ∀ v : HeightOneSpectrum A,
      Λ.baseChange (v.adicCompletionIntegers F) =
        (O.baseChange (v.adicCompletionIntegers F)).toralOrder
          (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v) := by
  rw [← Subalgebra.toSubmodule_injective.eq_iff,
    eq_iff_forall_baseChange_adicCompletionIntegers_eq F hA]
  simp only [← Subalgebra.toSubmodule_baseChange, baseChange_toralOrder hO,
    Subalgebra.toSubmodule_injective.eq_iff]

variable (ι g) in
/-- Scalar extension of the transported order to the completed integers is canonically
isomorphic to the local toral order. -/
noncomputable def toralOrderTensorEquiv (hO : span F (O : Set B) = ⊤)
    (v : HeightOneSpectrum A) :
    v.adicCompletionIntegers F ⊗[A] toralOrder F O ι g ≃ₐ[v.adicCompletionIntegers F]
      (O.baseChange (v.adicCompletionIntegers F)).toralOrder
        (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v) :=
  (Algebra.TensorProduct.map (AlgHom.id _ _) (toralOrder F O ι g).val).equivOfRangeEq
    (by
      rw [Subalgebra.coe_lTensor_val_eq_lTensor_subtype]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
    (baseChange_toralOrder hO v)

/-- The comparison sends a pure tensor to the same tensor in the ambient algebra. -/
@[simp]
theorem toralOrderTensorEquiv_tmul (hO : span F (O : Set B) = ⊤) (v : HeightOneSpectrum A)
    (a : v.adicCompletionIntegers F) (x : toralOrder F O ι g) :
    (toralOrderTensorEquiv ι g hO v (a ⊗ₜ[A] x) : v.adicCompletionIntegers F ⊗[A] E) =
      a ⊗ₜ[A] (x : E) := by
  unfold toralOrderTensorEquiv
  exact (AlgHom.coe_equivOfRangeEq_apply _ _ _ _).trans (Algebra.TensorProduct.map_tmul _ _ a x)

end TauCeti.OrderIdeles

namespace TauCeti.OrderIdeles

open IntegralOrder

variable {A F E B : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [CommRing E] [Ring B] [Algebra A E] [Algebra A B]
  [Algebra F E] [IsScalarTower A F E] [Algebra F B] [IsScalarTower A F B]
  {O : Subalgebra A B} {ι : E →ₐ[A] B} {g : FiniteIdeles F O}

/-- The transported order is the full integral closure exactly when every local toral
order is the local integral closure. -/
theorem toralOrder_eq_integralClosure_iff (hO : IsOrder F O)
    (hι : Function.Injective ι) :
    toralOrder F O ι g = integralClosure A E ↔ ∀ v : HeightOneSpectrum A,
      (O.baseChange (v.adicCompletionIntegers F)).toralOrder
        (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v) =
      integralClosure (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) := by
  have h := isOrder_toralOrder hO hι g
  by_cases hA : IsField A
  · have : IsEmpty (HeightOneSpectrum A) :=
      ⟨fun v ↦ Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top hA⟩
    refine iff_of_true (le_antisymm h.le_integralClosure ?_) (by simp)
    exact fun x _ ↦ mem_toralOrder_iff.mpr (by simp)
  rw [eq_comm, eq_toralOrder_iff hA hO.span_eq_top]
  exact forall_congr' fun v ↦ by rw [h.baseChange_integralClosure v, eq_comm]

variable [Module.Finite A (integralClosure A E)]

/-- The exceptional places are exactly the primes containing the conductor of the
transported order in the base ring. -/
theorem toralOrder_baseChange_eq_integralClosure_iff (hO : IsOrder F O)
    (hι : Function.Injective ι) (v : HeightOneSpectrum A) :
    (O.baseChange (v.adicCompletionIntegers F)).toralOrder
        (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v) =
      integralClosure (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) ↔
    ¬ (toralOrder F O ι g).toSubmodule.colon (integralClosure A E : Set E) ≤ v.asIdeal := by
  have h := isOrder_toralOrder hO hι g
  rw [← baseChange_toralOrder hO.span_eq_top, ← h.baseChange_integralClosure v]
  rw [le_antisymm_iff, and_iff_right (Subalgebra.baseChange_mono _ h.le_integralClosure)]
  rw [← Subalgebra.toSubmodule.le_iff_le, Subalgebra.toSubmodule_baseChange,
    Subalgebra.toSubmodule_baseChange]
  exact baseChange_adicCompletionIntegers_le_iff_not_colon_le
    (Module.Finite.iff_fg.mp inferInstance) v

/-- Local toral orders for a fixed embedding and a restricted idele are maximal away
from finitely many places. -/
theorem eventually_toralOrder_baseChange_eq_integralClosure (hO : IsOrder F O)
    (hι : Function.Injective ι) (g : FiniteIdeles F O) :
    ∀ᶠ v : HeightOneSpectrum A in Filter.cofinite,
      (O.baseChange (v.adicCompletionIntegers F)).toralOrder
        (Algebra.TensorProduct.map (AlgHom.id _ _) ι) (g v) =
      integralClosure (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) := by
  have hfg : (integralClosure A E).toSubmodule.FG := Module.Finite.iff_fg.mp inferInstance
  filter_upwards [eventually_baseChange_le hfg (N := (toralOrder F O ι g).toSubmodule)
    (span_toralOrder hO.span_eq_top)] with v hv
  exact (toralOrder_baseChange_eq_integralClosure_iff hO hι v).mpr
    ((baseChange_adicCompletionIntegers_le_iff_not_colon_le hfg v).mp hv)

end TauCeti.OrderIdeles
