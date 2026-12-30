/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import TauCeti.Topology.ContinuousMap.LocallyConstant
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Finite-order characters of compact groups

Every continuous character of a profinite group with values in the units of a commutative normed
ring such as `ℂ`, whose norm is homogeneous for integers, has finite order.

Over a T₁ field of characteristic zero containing all roots of unity, finite-order continuous
characters of a compact abelian group span exactly the locally constant functions.
On a profinite abelian group these characters determine continuous linear maps from the
continuous functions into any Hausdorff topological vector space.
The finite Fourier inversion formula used here is `CommGroup.sum_inv_smul_sum_smul`.
-/

public section

namespace ContinuousMonoidHom

/-- **Continuous characters of a profinite group have finite order** if they take values in the
units of a commutative normed ring whose norm is homogeneous under integer scalar multiplication,
as in `ℂ`. For `ℚ_[p]`, whose norm is not, this is false. -/
theorem isOfFinOrder_of_compactSpace_of_totallyDisconnectedSpace {G A : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [NormedCommRing A] [NormSMulClass ℤ A] (χ : G →ₜ* Aˣ) : IsOfFinOrder χ :=
  χ.isOfFinOrder_coe.1 <| MonoidHom.isOfFinOrder_of_isOpen_ker _
    χ.isOpen_ker_of_compactSpace_of_totallyDisconnectedSpace

variable {K : Type*}
  [Field K] [TopologicalSpace K] [IsTopologicalRing K]

/-- A function pulled back from a finite abelian group is a linear combination of
finite-order characters whenever the field contains the roots of unity of the group’s
exponent and the group order is invertible. -/
theorem comp_mem_span_isOfFinOrder {G Q : Type*} [Monoid G]
    [TopologicalSpace G] [CommGroup Q] [Finite Q] [NeZero (Nat.card Q : K)]
    [TopologicalSpace Q] [DiscreteTopology Q] [HasEnoughRootsOfUnity K (Monoid.exponent Q)]
    (π : G →ₜ* Q) (f : Q → K) :
    (⟨f ∘ π, continuous_of_discreteTopology.comp π.continuous⟩ : C(G, K)) ∈
      Submodule.span K ((fun χ : G →ₜ* Kˣ ↦ χ.unitsVal.toContinuousMap) ''
        {χ : G →ₜ* Kˣ | IsOfFinOrder χ}) := by
  classical
  let _ := Fintype.ofFinite Q
  let ψ (χ : Q →* Kˣ) : G →ₜ* Kˣ :=
    ⟨(χ⁻¹).comp π.toMonoidHom, (continuous_of_discreteTopology (f := ⇑(χ⁻¹))).comp π.continuous⟩
  -- Unpack the continuous homomorphism once so that map_pow applies to the inverse character.
  have hψ (χ : Q →* Kˣ) (x : G) : ψ χ x = χ⁻¹ (π x) := by
    exact MonoidHom.comp_apply χ⁻¹ π.toMonoidHom x
  have he (χ : Q →* Kˣ) : IsOfFinOrder (ψ χ) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card Q, Nat.card_pos, ?_⟩
    ext x : 1
    rw [pow_apply, one_apply, hψ, ← map_pow, pow_card_eq_one', map_one]
  have h : (⟨f ∘ π, continuous_of_discreteTopology.comp π.continuous⟩ : C(G, K)) =
      (Nat.card Q : K)⁻¹ • ∑ χ : Q →* Kˣ, (∑ q, (χ q : K) • f q) •
        (ψ χ).unitsVal.toContinuousMap := by
    ext x : 1
    rw [ContinuousMap.coe_mk, Function.comp_apply]
    simp only [smul_apply, sum_apply, coe_toContinuousMap, unitsVal_apply, hψ, inv_apply]
    simpa only [smul_eq_mul, mul_comm] using
      CommGroup.eq_inv_card_smul_sum_inv_smul_sum_smul (K := K) f (π x)
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun χ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ χ, he χ, rfl⟩))

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [CharZero K]

/-- The span of finite-order characters of a compact abelian group is exactly the space
of locally constant functions, viewed inside the continuous functions. -/
theorem span_isOfFinOrder_eq_range_toContinuousMapLinearMap [T1Space K]
    (hK : ∀ n : ℕ, [NeZero n] → HasEnoughRootsOfUnity K n) :
    Submodule.span K ((fun χ : G →ₜ* Kˣ ↦ χ.unitsVal.toContinuousMap) ''
        {χ : G →ₜ* Kˣ | IsOfFinOrder χ}) =
      LinearMap.range (LocallyConstant.toContinuousMapLinearMap K) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨χ, hχ, rfl⟩
    exact ⟨⟨_, (MonoidHom.isLocallyConstant_of_isOpen_ker (χ : G →* Kˣ)
      (χ.isOpen_ker_of_isOfFinOrder (χ.isOfFinOrder_coe.2 hχ))).comp Units.val⟩,
      ContinuousMap.ext fun x ↦ (χ.unitsVal_apply x).symm⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨U, g, hg⟩ := f.isLocallyConstant.exists_comp_quotientMk_eq
    let π : G →ₜ* G ⧸ U.toSubgroup := QuotientTopGroup.mk U.toSubgroup
    have := hK (Monoid.exponent (G ⧸ U.toSubgroup))
    convert π.comp_mem_span_isOfFinOrder g using 1
    ext x
    exact (congrFun hg x).symm

end ContinuousMonoidHom

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]
  {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] [CharZero K]

/-- On a profinite abelian group, agreement on finite-order characters determines a
continuous linear map on the space of continuous functions. -/
theorem ContinuousLinearMap.ext_on_isOfFinOrder {E : Type*} [AddCommMonoid E] [Module K E]
    [TopologicalSpace E] [T2Space E]
    (hK : ∀ n : ℕ, [NeZero n] → HasEnoughRootsOfUnity K n) {L M : C(G, K) →L[K] E}
    (h : ∀ χ : G →ₜ* Kˣ, IsOfFinOrder χ →
      L χ.unitsVal.toContinuousMap = M χ.unitsVal.toContinuousMap) : L = M := by
  have hd : Dense (LinearMap.range (LocallyConstant.toContinuousMapLinearMap K
      (X := G) (Y := K)) : Set C(G, K)) := LocallyConstant.denseRange_toContinuousMap
  rw [← ContinuousMonoidHom.span_isOfFinOrder_eq_range_toContinuousMapLinearMap hK] at hd
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨χ, hχ, rfl⟩
  exact h χ hχ
