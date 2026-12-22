/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Basic
public import TauCeti.Topology.ImplicitAtlas.Sum
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Local orientability of disjoint unions of implicit atlases

Let `𝒜₁` and `𝒜₂` be implicit atlases of the same virtual dimension `d` on `X₁` and `X₂`, and
`𝒜₁.sum 𝒜₂` their disjoint union on `X₁ ⊕ X₂` (`TauCeti.ImplicitAtlas.sum`, Pardon, Lemma 5.2.3).
This file proves that the disjoint union is locally orientable exactly when both atlases are
(`TauCeti.ImplicitAtlas.isLocallyOrientable_sum_iff`). Local orientability is the hypothesis under
which the virtual orientation sheaf, and with it the virtual fundamental class, is defined, so this
is what lets the class of a disjoint union be compared with the classes of its pieces.

At a finite set `I` of indices in `A₁ ⊕ A₂` with left and right parts `I₁` and `I₂`, the thickening
of the disjoint union is `X₁_(I₁)` if `I₂ = ∅`, `X₂_(I₂)` if `I₁ = ∅`, and empty otherwise, with
`Γ_I = Γ₁_(I₁) × Γ₂_(I₂)` acting through `Γ₁_(I₁)` on the first summand and through `Γ₂_(I₂)` on
the second (`TauCeti.ImplicitAtlas.SumThickening`, `TauCeti.ImplicitAtlas.sumAct`). At a point
`x` of the first summand, so that `I₂ = ∅`, the condition of local orientability for an element
`g = (g₁, g₂)` fixing `x` is the condition for `g₁` in `𝒜₁`.

* **On the local orientation line.** The first summand is an open subspace of the thickening
  (`TauCeti.ImplicitAtlas.isOpenEmbedding_sumThickening_inl`), so the local homology of the
  thickening at `x` is that of `X₁_(I₁)` at `x`, and `g` acts on it as `g₁` does
  (`TauCeti.localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding`).
* **On the obstruction space.** The determinant of `g` on `E_I = E₁_(I₁) × E₂_(I₂)` is the product
  of the determinants of `g₁` and of `g₂` (`TauCeti.ImplicitAtlas.det_externalPi_sumElimRep`), and
  the second factor is `1` because `E₂_(I₂)` is the zero space.
* **The expected dimensions** `d + dim E_I` and `d + dim E₁_(I₁)` agree.

Every finite set `I₁` of indices of `𝒜₁` is the left part of `I₁ ⊔ ∅`, and every element of
`Γ₁_(I₁)` is the left part of an element of `Γ_(I₁ ⊔ ∅)`, so the condition for `𝒜₁` at every
point is an instance of the condition for the disjoint union. Symmetrically for `𝒜₂`.

The local homology of the thickenings is taken with integral coefficients `ULift ℤ`, as in
`TauCeti.ImplicitAtlas.IsLocallyOrientable`, in the universe of the thickenings, so the thickenings
of the two atlases are taken in one universe.

## Main results

* `TauCeti.ImplicitAtlas.IsLocallyOrientable.sum`: the disjoint union of locally orientable
  atlases is locally orientable.
* `TauCeti.ImplicitAtlas.IsLocallyOrientable.of_sum_left`,
  `TauCeti.ImplicitAtlas.IsLocallyOrientable.of_sum_right`: if the disjoint union is locally
  orientable, so are the two atlases.
* `TauCeti.ImplicitAtlas.isLocallyOrientable_sum_iff`: the two together.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.1.2 (locally
  orientable implicit atlases) and Lemma 5.2.3 (disjoint unions).
-/

public section

open CategoryTheory Finset

namespace TauCeti.ImplicitAtlas

universe u v w

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₁ : Finset A₁ → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁]
  {T₂ : Finset A₂ → Type w} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂] {d : ℤ}

omit [DecidableEq A₁] [DecidableEq A₂] [∀ a, Finite (Γ₁ a)] [∀ b, Finite (Γ₂ b)] in
/-- At a point `x` of the first summand of the thickening of a disjoint union at `I`, which has no
right indices, an element `g` of `Γ_I` acts on the local orientation line by the sign of its
determinant on `E_I` exactly when its left part `g₁` acts on the local orientation line of
`X₁_(I₁)` at `x` by the sign of its determinant on `E₁_(I₁)`. -/
private theorem localHomologyMap_sumAct_inl_eq_iff {I : Finset (A₁ ⊕ A₂)} (hI : I.toRight = ∅)
    (x : T₁ I.toLeft) (g : (α : I) → Sum.elim Γ₁ Γ₂ α)
    (hg : act₁ I.toLeft ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
      (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).1 x = x)
    (n : ℕ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (sumAct act₁ act₂ I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq
          ((sumAct_inl act₁ act₂ I g ⟨x, hI⟩).trans (congrArg Sum.inl (Subtype.ext hg))))
        n =
      (SignType.sign (LinearMap.det
        (Representation.externalPi (fun α : I ↦ sumElimRep ρ₁ ρ₂ α) g)) : ℤ) • 𝟙 _ ↔
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act₁ I.toLeft
        ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
          (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).1).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun a : I.toLeft ↦ ρ₁ a)
        ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
          (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).1)) : ℤ) • 𝟙 _ := by
  -- `E₂_(I₂)` is the zero space, on which every determinant is `1`.
  have : IsEmpty I.toRight := isEmpty_coe_sort.2 hI
  rw [det_externalPi_sumElimRep,
    LinearMap.det_eq_one_of_subsingleton (M := ∀ b : I.toRight, E₂ b), mul_one]
  exact localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding _
    (isOpenEmbedding_sumThickening_inl hI) x (fun z ↦ sumAct_inl act₁ act₂ I g ⟨z, hI⟩) _ _ n _

omit [DecidableEq A₁] [DecidableEq A₂] [∀ a, Finite (Γ₁ a)] [∀ b, Finite (Γ₂ b)] in
/-- At a point `y` of the second summand of the thickening of a disjoint union at `I`, which has no
left indices, an element `g` of `Γ_I` acts on the local orientation line by the sign of its
determinant on `E_I` exactly when its right part `g₂` acts on the local orientation line of
`X₂_(I₂)` at `y` by the sign of its determinant on `E₂_(I₂)`. -/
private theorem localHomologyMap_sumAct_inr_eq_iff {I : Finset (A₁ ⊕ A₂)} (hI : I.toLeft = ∅)
    (y : T₂ I.toRight) (g : (α : I) → Sum.elim Γ₁ Γ₂ α)
    (hg : act₂ I.toRight ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
      (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).2 y = y)
    (n : ℕ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (sumAct act₁ act₂ I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq
          ((sumAct_inr act₁ act₂ I g ⟨y, hI⟩).trans (congrArg Sum.inr (Subtype.ext hg))))
        n =
      (SignType.sign (LinearMap.det
        (Representation.externalPi (fun α : I ↦ sumElimRep ρ₁ ρ₂ α) g)) : ℤ) • 𝟙 _ ↔
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act₂ I.toRight
        ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
          (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).2).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun b : I.toRight ↦ ρ₂ b)
        ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
          (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).2)) : ℤ) • 𝟙 _ := by
  -- `E₁_(I₁)` is the zero space, on which every determinant is `1`.
  have : IsEmpty I.toLeft := isEmpty_coe_sort.2 hI
  rw [det_externalPi_sumElimRep,
    LinearMap.det_eq_one_of_subsingleton (M := ∀ a : I.toLeft, E₁ a), one_mul]
  exact localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding _
    (isOpenEmbedding_sumThickening_inr hI) y (fun z ↦ sumAct_inr act₁ act₂ I g ⟨z, hI⟩) _ _ n _

variable {𝒜₁ : ImplicitAtlas Γ₁ E₁ ρ₁ T₁ act₁ X₁ d} {𝒜₂ : ImplicitAtlas Γ₂ E₂ ρ₂ T₂ act₂ X₂ d}

/-- **The disjoint union of locally orientable atlases is locally orientable** (Pardon,
Lemma 5.2.3). -/
theorem IsLocallyOrientable.sum (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) :
    (𝒜₁.sum 𝒜₂).IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 fun I x hx hx₀ g hg n hn ↦ ?_
  -- A point of the thickening of the disjoint union lies in one of the two summands.
  obtain ⟨x, hI⟩ | ⟨y, hI⟩ := x
  · rw [toCore_sum, Core.inl_mem_regLocus_sum] at hx
    rw [toCore_sum, Core.inl_mem_kuranishiZeroSet_sum, toLeft_empty] at hx₀
    rw [sum_finrank_sumElim, hI, sum_empty, add_zero] at hn
    have hg₁ := hg
    rw [sumAct_inl, Sum.inl.injEq, Subtype.mk.injEq] at hg₁
    exact (localHomologyMap_sumAct_inl_eq_iff hI x g hg₁ n).2
      (h₁.localHomologyMap_eq hx hx₀ hg₁ hn)
  · rw [toCore_sum, Core.inr_mem_regLocus_sum] at hx
    rw [toCore_sum, Core.inr_mem_kuranishiZeroSet_sum, toRight_empty] at hx₀
    rw [sum_finrank_sumElim, hI, sum_empty, zero_add] at hn
    have hg₂ := hg
    rw [sumAct_inr, Sum.inr.injEq, Subtype.mk.injEq] at hg₂
    exact (localHomologyMap_sumAct_inr_eq_iff hI y g hg₂ n).2
      (h₂.localHomologyMap_eq hx hx₀ hg₂ hn)

/-- If the disjoint union `𝒜₁.sum 𝒜₂` is locally orientable, then so is the first atlas `𝒜₁`. -/
theorem IsLocallyOrientable.of_sum_left (h : (𝒜₁.sum 𝒜₂).IsLocallyOrientable) :
    𝒜₁.IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 fun I₁ x hx hx₀ g₁ hg₁ n hn ↦ ?_
  -- `I₁` is the left part of `I = I₁ ⊔ ∅`, and `g₁` the left part of an element `g` of `Γ_I`.
  obtain ⟨I, rfl, hI⟩ : ∃ I : Finset (A₁ ⊕ A₂), I.toLeft = I₁ ∧ I.toRight = ∅ :=
    ⟨I₁.disjSum ∅, toLeft_disjSum, toRight_disjSum⟩
  obtain ⟨g, rfl⟩ : ∃ g : (α : I) → Sum.elim Γ₁ Γ₂ α,
      ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
        (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).1 = g₁ :=
    ⟨(Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
        (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)).symm (g₁, fun b ↦ (1 : Γ₂ b)),
      by rw [Equiv.apply_symm_apply]⟩
  refine (localHomologyMap_sumAct_inl_eq_iff hI x g hg₁ n).1 (h.localHomologyMap_eq ?_ ?_
    ((sumAct_inl act₁ act₂ I g ⟨x, hI⟩).trans (congrArg Sum.inl (Subtype.ext hg₁))) ?_)
  · rwa [toCore_sum, Core.inl_mem_regLocus_sum]
  · rwa [toCore_sum, Core.inl_mem_kuranishiZeroSet_sum, toLeft_empty]
  · rwa [sum_finrank_sumElim, hI, sum_empty, add_zero]

/-- If the disjoint union `𝒜₁.sum 𝒜₂` is locally orientable, then so is the second atlas `𝒜₂`. -/
theorem IsLocallyOrientable.of_sum_right (h : (𝒜₁.sum 𝒜₂).IsLocallyOrientable) :
    𝒜₂.IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 fun I₂ y hy hy₀ g₂ hg₂ n hn ↦ ?_
  -- `I₂` is the right part of `I = ∅ ⊔ I₂`, and `g₂` the right part of an element `g` of `Γ_I`.
  obtain ⟨I, rfl, hI⟩ : ∃ I : Finset (A₁ ⊕ A₂), I.toRight = I₂ ∧ I.toLeft = ∅ :=
    ⟨(∅ : Finset A₁).disjSum I₂, toRight_disjSum, toLeft_disjSum⟩
  obtain ⟨g, rfl⟩ : ∃ g : (α : I) → Sum.elim Γ₁ Γ₂ α,
      ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
        (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)) g).2 = g₂ :=
    ⟨(Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
        (fun _ ↦ mem_toLeft.symm) (fun _ ↦ mem_toRight.symm)).symm (fun a ↦ (1 : Γ₁ a), g₂),
      by rw [Equiv.apply_symm_apply]⟩
  refine (localHomologyMap_sumAct_inr_eq_iff hI y g hg₂ n).1 (h.localHomologyMap_eq ?_ ?_
    ((sumAct_inr act₁ act₂ I g ⟨y, hI⟩).trans (congrArg Sum.inr (Subtype.ext hg₂))) ?_)
  · rwa [toCore_sum, Core.inr_mem_regLocus_sum]
  · rwa [toCore_sum, Core.inr_mem_kuranishiZeroSet_sum, toRight_empty]
  · rwa [sum_finrank_sumElim, hI, sum_empty, zero_add]

/-- **The disjoint union of implicit atlases is locally orientable exactly when both atlases
are.** For implicit atlases `𝒜₁` and `𝒜₂` of the same virtual dimension, with thickenings in one
universe, the disjoint union `𝒜₁.sum 𝒜₂` on `X₁ ⊕ X₂` is locally orientable if and only if `𝒜₁`
and `𝒜₂` are (Pardon, Lemma 5.2.3). -/
@[simp]
theorem isLocallyOrientable_sum_iff :
    (𝒜₁.sum 𝒜₂).IsLocallyOrientable ↔ 𝒜₁.IsLocallyOrientable ∧ 𝒜₂.IsLocallyOrientable :=
  ⟨fun h ↦ ⟨h.of_sum_left, h.of_sum_right⟩, fun h ↦ h.1.sum h.2⟩

end TauCeti.ImplicitAtlas
