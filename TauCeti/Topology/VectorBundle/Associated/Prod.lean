/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.Associated.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Direct sums of associated vector bundles

Let `P → B` be a principal `G`-bundle and let `G` act continuously and linearly on two normed
spaces `F₁` and `F₂`. The bundle associated with the direct sum `F₁ × F₂` of the two
representations is the direct sum of the two associated vector bundles:

`P ×_G (F₁ × F₂) ≅ (P ×_G F₁) ⊕ (P ×_G F₂)`, `[p, (v, w)] ↦ ([p, v], [p, w])`.

The underlying fibre bijections and the homeomorphism of total spaces are
`TauCeti.AssociatedBundle.prodEquiv` and `TauCeti.AssociatedBundle.prodHomeomorph`. This file
records that the fibre maps are continuous linear equivalences
(`TauCeti.AssociatedBundle.prodContinuousLinearEquiv`), so that the comparison is an isomorphism of
vector bundles. Linear invariants of vector bundles, such as Euler classes, of the bundle associated
with a direct sum of representations can then be computed from the summands.

## Main definitions

* `TauCeti.AssociatedBundle.prodContinuousLinearEquiv`: the fibrewise continuous linear
  equivalence `P ×_G (F₁ × F₂) ≃ (P ×_G F₁) × (P ×_G F₂)`.

## Main results

* `TauCeti.AssociatedBundle.prodContinuousLinearEquiv_mk`: `[p, (v, w)] ↦ ([p, v], [p, w])` in
  every principal frame `p`.
* `TauCeti.AssociatedBundle.continuous_prodContinuousLinearEquiv`: the fibre maps are continuous
  on total spaces, into the fibrewise direct sum `(P ×_G F₁) ×ᵇ (P ×_G F₂)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, §10.7.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.AssociatedBundle

variable {𝕜 B G F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [DistribMulAction G F₁] [SMulCommClass G 𝕜 F₁] [ContinuousSMul G F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [DistribMulAction G F₂] [SMulCommClass G 𝕜 F₂] [ContinuousSMul G F₂]

variable (𝕜) in
/-- **The bundle associated with a direct sum is the direct sum of the associated bundles**: the
fibrewise continuous linear equivalence `P ×_G (F₁ × F₂) ≃ (P ×_G F₁) × (P ×_G F₂)`, which reads
`[p, (v, w)] ↦ ([p, v], [p, w])` in every principal frame `p`
(`TauCeti.AssociatedBundle.prodContinuousLinearEquiv_mk`). Its underlying bijection is
`TauCeti.AssociatedBundle.prodEquiv` (`TauCeti.AssociatedBundle.coe_prodContinuousLinearEquiv`). -/
def prodContinuousLinearEquiv (b : B) :
    AssociatedBundle G P (F₁ × F₂) b ≃L[𝕜]
      AssociatedBundle G P F₁ b × AssociatedBundle G P F₂ b :=
  -- Linearity and continuity are read in one frame, where the map is the identity of `F₁ × F₂`.
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  (mkContinuousLinearEquiv 𝕜 G (F := F₁ × F₂) p).symm.trans
    ((mkContinuousLinearEquiv 𝕜 G (F := F₁) p).prodCongr
      (mkContinuousLinearEquiv 𝕜 G (F := F₂) p))

/-- **The direct-sum comparison in a frame**: `[p, (v, w)] ↦ ([p, v], [p, w])` for every point `p`
of the principal fibre. -/
@[simp]
theorem prodContinuousLinearEquiv_mk {b : B} (p : P b) (v : F₁) (w : F₂) :
    prodContinuousLinearEquiv 𝕜 b (mk G p (v, w)) = (mk G p v, mk G p w) := by
  rw [prodContinuousLinearEquiv, ContinuousLinearEquiv.trans_apply,
    mkContinuousLinearEquiv_symm_apply_mk, ContinuousLinearEquiv.prodCongr_apply,
    Prod.smul_fst, Prod.smul_snd, mkContinuousLinearEquiv_apply, mkContinuousLinearEquiv_apply,
    ← mk_smul, ← mk_smul, PrincipalBundle.smul_division]

/-- The fibre maps of the direct-sum comparison are the bijections
`TauCeti.AssociatedBundle.prodEquiv`. -/
theorem coe_prodContinuousLinearEquiv (b : B) :
    ⇑(prodContinuousLinearEquiv 𝕜 (G := G) (P := P) (F₁ := F₁) (F₂ := F₂) b) = prodEquiv b :=
  funext fun x ↦ by
    obtain ⟨p, ⟨v, w⟩, rfl⟩ := exists_mk x
    rw [prodContinuousLinearEquiv_mk, prodEquiv_mk]

/-- **The inverse direct-sum comparison in a frame**: `([p, v], [p, w]) ↦ [p, (v, w)]`. -/
@[simp]
theorem prodContinuousLinearEquiv_symm_mk {b : B} (p : P b) (v : F₁) (w : F₂) :
    (prodContinuousLinearEquiv 𝕜 b).symm (mk G p v, mk G p w) = mk G p (v, w) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, prodContinuousLinearEquiv_mk]

/-- **The direct-sum comparison is continuous** on total spaces: it is the homeomorphism
`TauCeti.AssociatedBundle.prodHomeomorph` onto the fibrewise direct sum. -/
theorem continuous_prodContinuousLinearEquiv :
    Continuous fun v : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)) ↦
      TotalSpace.mk' (F₁ × F₂) (E := AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂)
        v.proj (prodContinuousLinearEquiv 𝕜 v.proj v.snd) :=
  (prodHomeomorph G P F₁ F₂).continuous.congr fun v ↦ by
    rw [coe_prodContinuousLinearEquiv]
    exact prodHomeomorph_apply v.snd

/-- **The inverse direct-sum comparison is continuous** on total spaces. -/
theorem continuous_prodContinuousLinearEquiv_symm :
    Continuous fun v : TotalSpace (F₁ × F₂) (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂) ↦
      TotalSpace.mk' (F₁ × F₂) (E := AssociatedBundle G P (F₁ × F₂))
        v.proj ((prodContinuousLinearEquiv 𝕜 v.proj).symm v.snd) := by
  refine (prodHomeomorph G P F₁ F₂).symm.continuous.congr fun v ↦ ?_
  rw [prodHomeomorph_symm_apply]
  congr 1
  rw [ContinuousLinearEquiv.eq_symm_apply, coe_prodContinuousLinearEquiv, Equiv.apply_symm_apply]

end TauCeti.AssociatedBundle
