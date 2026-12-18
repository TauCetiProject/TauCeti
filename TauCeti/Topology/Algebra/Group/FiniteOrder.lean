/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Finite-order characters of compact abelian groups

Over a characteristic-zero field containing all roots of unity, locally constant functions
on a compact abelian group are linear combinations of finite-order continuous characters.
For Hausdorff coefficients they determine continuous linear forms on a profinite abelian group.
The finite Fourier inversion formula used here is `CommGroup.sum_inv_smul_sum_smul`.
-/

public section

variable {K : Type*}
  [Field K] [TopologicalSpace K] [IsTopologicalRing K]

/-- A function pulled back from a finite abelian group is a linear combination of
finite-order characters whenever the field contains the roots of unity of the group’s
exponent and the group order is invertible. -/
theorem ContinuousMonoidHom.comp_mem_span_isOfFinOrder {G Q : Type*} [Monoid G]
    [TopologicalSpace G] [CommGroup Q] [Finite Q] [NeZero (Nat.card Q : K)]
    [TopologicalSpace Q] [DiscreteTopology Q] [HasEnoughRootsOfUnity K (Monoid.exponent Q)]
    (π : G →ₜ* Q) (f : Q → K) :
    (⟨f ∘ π, continuous_of_discreteTopology.comp π.continuous⟩ : C(G, K)) ∈
      Submodule.span K ((fun χ : G →ₜ* Kˣ ↦
        (⟨fun x ↦ (χ x : K), Units.continuous_val.comp χ.continuous⟩ : C(G, K))) ''
          {χ | IsOfFinOrder χ}) := by
  classical
  let _ := Fintype.ofFinite Q
  let ψ (χ : Q →* Kˣ) : G →ₜ* Kˣ :=
    ⟨(χ⁻¹).comp π.toMonoidHom, (continuous_of_discreteTopology (f := ⇑(χ⁻¹))).comp π.continuous⟩
  let e (χ : Q →* Kˣ) : C(G, K) :=
    ⟨fun x ↦ (ψ χ x : K), Units.continuous_val.comp (ψ χ).continuous⟩
  have he (χ : Q →* Kˣ) : IsOfFinOrder (ψ χ) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card Q, Nat.card_pos, ?_⟩
    ext x : 1
    rw [pow_apply, one_apply]
    exact (map_pow χ⁻¹ (π x) (Nat.card Q)).symm.trans (by rw [pow_card_eq_one', map_one])
  have h : (⟨f ∘ π, continuous_of_discreteTopology.comp π.continuous⟩ : C(G, K)) =
      (Nat.card Q : K)⁻¹ • ∑ χ : Q →* Kˣ, (∑ q, (χ q : K) • f q) • e χ := by
    ext x : 1
    simp only [ContinuousMap.coe_mk, Function.comp_apply, smul_apply, sum_apply]
    simp_rw [smul_eq_mul, mul_comm _ (e _ x)]
    have hi := CommGroup.sum_inv_smul_sum_smul (M := K) f (π x)
    simp only [smul_eq_mul] at hi
    have heq (χ : Q →* Kˣ) : e χ x = ((χ (π x))⁻¹ : Kˣ) := rfl
    simp_rw [heq]
    rw [hi, inv_mul_cancel_left₀ (NeZero.ne _)]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun χ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ χ, he χ, rfl⟩))

namespace TauCeti

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [CharZero K]

/-- The span of finite-order characters of a compact abelian group is exactly the space
of locally constant functions, viewed inside the continuous functions. -/
theorem span_isOfFinOrder_eq_range [T1Space K]
    (hK : ∀ n : ℕ, [NeZero n] → HasEnoughRootsOfUnity K n) :
    Submodule.span K ((fun χ : G →ₜ* Kˣ ↦
      (⟨fun x ↦ (χ x : K), Units.continuous_val.comp χ.continuous⟩ : C(G, K))) ''
        {χ | IsOfFinOrder χ}) = LinearMap.range (LocallyConstant.toContinuousMapLinearMap K) := by
  let _ := hK
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hχ
    have : NeZero n := ⟨hn.ne'⟩
    have hfin : (Set.range χ).Finite := by
      refine (Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity n K))).subset ?_
      rintro _ ⟨x, rfl⟩
      exact (mem_rootsOfUnity n _).mpr (by simpa using DFunLike.congr_fun h x)
    exact ⟨⟨_, (IsLocallyConstant.of_continuous_of_finite_range χ.continuous hfin).comp
      Units.val⟩, rfl⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨U, g, hg⟩ := f.isLocallyConstant.exists_comp_quotientMk_eq
    let π : G →ₜ* G ⧸ U.toSubgroup :=
      ⟨QuotientGroup.mk' U.toSubgroup, QuotientGroup.continuous_mk⟩
    exact (ContinuousMap.ext (congrFun hg) : (⟨g ∘ π,
      continuous_of_discreteTopology.comp π.continuous⟩ : C(G, K)) =
        LocallyConstant.toContinuousMapLinearMap K f) ▸ π.comp_mem_span_isOfFinOrder g

end TauCeti
