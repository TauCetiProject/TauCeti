/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

/-!
# Transport of period invariants, admissibility, and linear extensions along equivalences

Given a `G`-equivariant `F`-linear equivalence `e : V₁ ≃ₗ[F] V₂` between representations `ρ₁` and
`ρ₂` of a monoid `G` and a period ring `B`, base change `e.toLinearMap.baseChange B` is a
`G`-equivariant `B`-linear equivalence `B ⊗[F] V₁ ≃ₗ[B] B ⊗[F] V₂`. This file transports
eigenvectors of the diagonal `G`-action (such as Hodge–Tate weight vectors), Fontaine's period
invariants `D_B(ρ)`, admissibility (`Function.Bijective (ρ.periodComparison B E)`), linear
extensions `periodLinearExt`, and finite operator sums across `e`.

## Main definitions and results

* `Representation.periodAction_eq_smul_iff_of_equiv`: `1 ⊗ e` preserves and reflects eigenvectors
  `(g ⊗ ρ g) v = c • v` of the diagonal `G`-action.
* `Representation.periodInvariantsEquiv`: the `E`-linear equivalence
  `ρ₁.periodInvariants B E ≃ₗ[E] ρ₂.periodInvariants B E` induced by `1 ⊗ e`, with `@[simp]`
  evaluation `periodInvariantsEquiv_apply_coe` and inverse `periodInvariantsEquiv_symm_apply_coe`.
* `Representation.periodComparison_bijective_iff_of_equiv`: `B`-admissibility is invariant under
  `G`-equivariant linear equivalences.
* `Representation.baseChange_comp_periodLinearExt`: any intertwining map `p : ρ₁.IntertwiningMap ρ₂`
  intertwining `f₁` and `f₂` induces `1 ⊗ p` intertwining the `B`-linear extensions of
  `φ ⊗ f₁` and `φ ⊗ f₂`.
* `Representation.sum_baseChange_comp_periodLinearExt_eq_zero_iff_of_equiv`: transporting a finite
  sum `∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i = 0` along equivariant equivalences `eV : V₁ ≃ₗ[F] V₂`
  and `eW : W₁ ≃ₗ[F] W₂`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B E : Type*) {V₁ V₂ : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂] [Monoid G]
  [MulSemiringAction G B] [SMulCommClass G F B]

section PeriodAction

/-- Base change along a `G`-equivariant linear equivalence `e : V₁ ≃ₗ[F] V₂` preserves and reflects
eigenvectors of the diagonal `G`-action `periodAction B`. -/
theorem periodAction_eq_smul_iff_of_equiv {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (e : V₁ ≃ₗ[F] V₂) (he : ∀ (g : G) (v : V₁), ρ₂ g (e v) = e (ρ₁ g v)) (g : G) (c : B)
    (v : B ⊗[F] V₁) :
    ρ₂.periodAction B g (e.toLinearMap.baseChange B v) = c • e.toLinearMap.baseChange B v ↔
      ρ₁.periodAction B g v = c • v := by
  let p : ρ₁.IntertwiningMap ρ₂ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ e.toLinearMap
      (fun g x ↦ (he g x).symm)
  have hact : ρ₂.periodAction B g (e.toLinearMap.baseChange B v) =
      e.toLinearMap.baseChange B (ρ₁.periodAction B g v) :=
    periodAction_baseChange p g v
  rw [hact, ← map_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg _ h⟩
  have hcancel (z : B ⊗[F] V₁) :
      e.symm.toLinearMap.baseChange B (e.toLinearMap.baseChange B z) = z := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.symm_comp,
      LinearMap.baseChange_id, LinearMap.id_apply]
  simpa only [hcancel] using congrArg (e.symm.toLinearMap.baseChange B) h

end PeriodAction

variable [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- A `G`-equivariant linear equivalence `e : V₁ ≃ₗ[F] V₂` induces an `E`-linear equivalence
between the period invariants `ρ₁.periodInvariants B E` and `ρ₂.periodInvariants B E`. -/
def periodInvariantsEquiv {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (e : V₁ ≃ₗ[F] V₂) (he : ∀ (g : G) (v : V₁), ρ₂ g (e v) = e (ρ₁ g v)) :
    ρ₁.periodInvariants B E ≃ₗ[E] ρ₂.periodInvariants B E :=
  let p : ρ₁.IntertwiningMap ρ₂ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ e.toLinearMap
      (fun g x ↦ (he g x).symm)
  let q : ρ₂.IntertwiningMap ρ₁ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ₂ ρ₁ e.symm.toLinearMap
      (fun g y ↦ e.injective <| by simp [← he g])
  LinearEquiv.ofLinearMap (periodInvariants.map B E p) (periodInvariants.map B E q)
    (by
      rw [← periodInvariants.map_comp]
      have hpq : p.comp q = IntertwiningMap.id ρ₂ := by ext y; simp [p, q]
      rw [hpq, periodInvariants.map_id])
    (by
      rw [← periodInvariants.map_comp]
      have hqp : q.comp p = IntertwiningMap.id ρ₁ := by ext x; simp [p, q]
      rw [hqp, periodInvariants.map_id])

/-- Applying `periodInvariantsEquiv` agrees with `e.toLinearMap.baseChange B` on underlying
elements of `B ⊗[F] V₁`. -/
@[simp]
theorem periodInvariantsEquiv_apply_coe {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (e : V₁ ≃ₗ[F] V₂) (he : ∀ (g : G) (v : V₁), ρ₂ g (e v) = e (ρ₁ g v))
    (x : ρ₁.periodInvariants B E) :
    (periodInvariantsEquiv B E e he x : B ⊗[F] V₂) = e.toLinearMap.baseChange B x := by
  simp [periodInvariantsEquiv, periodInvariants.coe_map]
  rfl

/-- Applying the inverse of `periodInvariantsEquiv` agrees with `e.symm.toLinearMap.baseChange B`
on underlying elements of `B ⊗[F] V₂`. -/
@[simp]
theorem periodInvariantsEquiv_symm_apply_coe {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} (e : V₁ ≃ₗ[F] V₂)
    (he : ∀ (g : G) (v : V₁), ρ₂ g (e v) = e (ρ₁ g v)) (y : ρ₂.periodInvariants B E) :
    ((periodInvariantsEquiv B E e he).symm y : B ⊗[F] V₁) = e.symm.toLinearMap.baseChange B y := by
  simp [periodInvariantsEquiv, periodInvariants.coe_map]
  rfl

/-- Bijectivity (`B`-admissibility) of Fontaine's comparison map is invariant under `G`-equivariant
linear equivalences. -/
theorem periodComparison_bijective_iff_of_equiv {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} (e : V₁ ≃ₗ[F] V₂)
    (he : ∀ (g : G) (v : V₁), ρ₂ g (e v) = e (ρ₁ g v)) :
    Function.Bijective (ρ₁.periodComparison B E) ↔
      Function.Bijective (ρ₂.periodComparison B E) := by
  let p : ρ₁.IntertwiningMap ρ₂ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ e.toLinearMap
      (fun g x ↦ (he g x).symm)
  let q : ρ₂.IntertwiningMap ρ₁ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ₂ ρ₁ e.symm.toLinearMap
      (fun g y ↦ e.injective <| by simp [← he g])
  exact ⟨periodComparison_bijective_of_retract B E p q (by ext y; simp [p, q]),
    periodComparison_bijective_of_retract B E q p (by ext x; simp [p, q])⟩

/-- If an intertwining map `p : ρ₁.IntertwiningMap ρ₂` intertwines `f₁` with `f₂`, then
`p.toLinearMap.baseChange B` intertwines the `B`-linear extensions of `φ ⊗ f₁` and `φ ⊗ f₂`. -/
theorem baseChange_comp_periodLinearExt {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (p : ρ₁.IntertwiningMap ρ₂) (hbij₁ : Function.Bijective (ρ₁.periodComparison B E))
    (hbij₂ : Function.Bijective (ρ₂.periodComparison B E)) (φ : B →ₐ[F] B)
    (f₁ : Module.End F V₁) (f₂ : Module.End F V₂) (hf : ∀ v : V₁, p (f₁ v) = f₂ (p v))
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ x ∈ ρ₁.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₁ x ∈ ρ₁.periodInvariants B E)
    (hmem₂ : ∀ y ∈ ρ₂.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₂ y ∈ ρ₂.periodInvariants B E) :
    p.toLinearMap.baseChange B ∘ₗ
        ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ f₁ hφE hmem₁) =
      ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂) ∘ₗ
        p.toLinearMap.baseChange B := by
  refine ρ₁.comp_periodLinearExt_eq hbij₁ hbij₂
    (fun x ↦ periodInvariants.baseChange_mem p x) fun x ↦ ?_
  rw [periodInvariantsEnd_apply_coe, periodInvariantsEnd_apply_coe]
  dsimp only
  exact TensorProduct.inductionOn x.val (fun b v ↦ by simp [hf v])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

/-- Transporting a vanishing relation for a finite sum `∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` of
linear extensions along a `G`-equivariant linear equivalence `eV : V₁ ≃ₗ[F] V₂` and a linear
equivalence `eW : W₁ ≃ₗ[F] W₂` intertwining `u₁ i` with `u₂ i` and `f₁ i` with `f₂ i`. -/
theorem sum_baseChange_comp_periodLinearExt_eq_zero_iff_of_equiv {W₁ W₂ α : Type*}
    [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (eV : V₁ ≃ₗ[F] V₂) (heV : ∀ (g : G) (v : V₁), ρ₂ g (eV v) = eV (ρ₁ g v))
    (eW : W₁ ≃ₗ[F] W₂)
    (hbij₁ : Function.Bijective (ρ₁.periodComparison B E))
    (hbij₂ : Function.Bijective (ρ₂.periodComparison B E))
    (s : Finset α) (u₁ : α → V₁ →ₗ[F] W₁) (u₂ : α → V₂ →ₗ[F] W₂)
    (hu : ∀ i ∈ s, ∀ v : V₁, eW (u₁ i v) = u₂ i (eV v))
    (φ : α → B →ₐ[F] B) (f₁ : α → Module.End F V₁) (f₂ : α → Module.End F V₂)
    (hf : ∀ i ∈ s, ∀ v : V₁, eV (f₁ i v) = f₂ i (eV v))
    (hφE : ∀ i, ∀ e : E, φ i (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ i, ∀ x ∈ ρ₁.periodInvariants B E,
      TensorProduct.map (φ i).toLinearMap (f₁ i) x ∈ ρ₁.periodInvariants B E)
    (hmem₂ : ∀ i, ∀ y ∈ ρ₂.periodInvariants B E,
      TensorProduct.map (φ i).toLinearMap (f₂ i) y ∈ ρ₂.periodInvariants B E) :
    (∑ i ∈ s, (u₁ i).baseChange B ∘ₗ
        ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i))) =
        0 ↔
      (∑ i ∈ s, (u₂ i).baseChange B ∘ₗ
        ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E (φ i) (f₂ i) (hφE i) (hmem₂ i))) =
        0 := by
  let p : ρ₁.IntertwiningMap ρ₂ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ eV.toLinearMap
      (fun g x ↦ (heV g x).symm)
  let β₁ (i : α) := ρ₁.periodLinearExt B E hbij₁
    (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i))
  let β₂ (i : α) := ρ₂.periodLinearExt B E hbij₂
    (ρ₂.periodInvariantsEnd B E (φ i) (f₂ i) (hφE i) (hmem₂ i))
  have hcomm : eW.toLinearMap.baseChange B ∘ₗ (∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i) =
      (∑ i ∈ s, (u₂ i).baseChange B ∘ₗ β₂ i) ∘ₗ eV.toLinearMap.baseChange B := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hu_bc : eW.toLinearMap.baseChange B ∘ₗ (u₁ i).baseChange B =
        (u₂ i).baseChange B ∘ₗ eV.toLinearMap.baseChange B := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      congr 1; exact LinearMap.ext (hu i hi)
    have hβ : eV.toLinearMap.baseChange B ∘ₗ β₁ i = β₂ i ∘ₗ eV.toLinearMap.baseChange B :=
      baseChange_comp_periodLinearExt B E p hbij₁ hbij₂ (φ i) (f₁ i) (f₂ i)
        (hf i hi) (hφE i) (hmem₁ i) (hmem₂ i)
    have hstep : eW.toLinearMap.baseChange B ∘ₗ ((u₁ i).baseChange B ∘ₗ β₁ i) =
        ((u₂ i).baseChange B ∘ₗ β₂ i) ∘ₗ eV.toLinearMap.baseChange B := by
      rw [← LinearMap.comp_assoc, hu_bc, LinearMap.comp_assoc, hβ, ← LinearMap.comp_assoc]
    exact LinearMap.congr_fun hstep x
  constructor
  · intro h1
    rw [h1, LinearMap.comp_zero] at hcomm
    have hcancelV (y : B ⊗[F] V₂) :
        eV.toLinearMap.baseChange B (eV.symm.toLinearMap.baseChange B y) = y := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.comp_symm,
        LinearMap.baseChange_id, LinearMap.id_apply]
    refine LinearMap.ext fun y ↦ ?_
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, hcancelV] using
      (LinearMap.congr_fun hcomm (eV.symm.toLinearMap.baseChange B y)).symm
  · intro h2
    rw [h2, LinearMap.zero_comp] at hcomm
    have hcancelW (z : B ⊗[F] W₁) :
        eW.symm.toLinearMap.baseChange B (eW.toLinearMap.baseChange B z) = z := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.symm_comp,
        LinearMap.baseChange_id, LinearMap.id_apply]
    refine LinearMap.ext fun x ↦ ?_
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, hcancelW] using
      congrArg (eW.symm.toLinearMap.baseChange B) (LinearMap.congr_fun hcomm x)

end Representation
