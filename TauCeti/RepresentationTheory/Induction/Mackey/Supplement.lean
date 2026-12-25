/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.GroupTheory.Index.Basic

/-!
# Restricting an induced representation to a supplement

Let `H` and `G₁` be subgroups of a group `G` with `G = G₁ H`. Then `G₁` acts transitively on
`G ⧸ H`, so the Mackey decomposition of the restriction to `G₁` of a representation induced from
`H` has a single double coset, and restricting gives the representation induced from
`H₁ = H ∩ G₁`:
`Res_{G₁} Ind_H^G σ ≅ Ind_{H₁}^{G₁} (Res_{H₁} σ)`,
through `⟦g₁ ⊗ w⟧ ↦ ⟦g₁ ⊗ w⟧` (`Representation.nonempty_equiv_ind_comp_subtype_of_mul_eq_univ`).
The statement takes `H₁` to be any subgroup of `G₁` together with its identification with
`H ∩ G₁`, and `σ₁` any representation of `H₁` acting through `σ`. This is the form needed to
compare a representation of `H₁` with an extension of it to `H`.

The two sides have the same dimension, since `[G₁ : H₁] = [G : H]`
(`Subgroup.index_eq_index_of_mul_eq_univ`), so the statement is made for a
finite-dimensional `σ` and a finite-index `H`.

## References

* C. W. Curtis and I. Reiner, *Methods of Representation Theory*, Vol. I, §10.
-/

public section

namespace Representation

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

open scoped Pointwise in
/-- **Restricting an induced representation to a supplement.** Let `G₁` and `H` be subgroups of
`G` with `G = G₁ H`, `H` of finite index, and let `H₁` be a subgroup of `G₁` whose elements are
those of `G₁` lying in `H`. For a finite-dimensional representation `σ` of `H` and a representation
`σ₁` of `H₁` acting as `σ` does, the restriction of `Ind_H^G σ` to `G₁` is equivalent to
`Ind_{H₁}^{G₁} σ₁`. -/
theorem nonempty_equiv_ind_comp_subtype_of_mul_eq_univ {G₁ H : Subgroup G} {H₁ : Subgroup G₁}
    (hG : (G₁ : Set G) * (H : Set G) = Set.univ) (hH₁ : ∀ g : G₁, g ∈ H₁ ↔ (g : G) ∈ H)
    [H.FiniteIndex] [FiniteDimensional k W] (σ : Representation k H W)
    (σ₁ : Representation k H₁ W) (hσ : ∀ h : H₁, σ₁ h = σ ⟨h, (hH₁ h).mp h.property⟩) :
    Nonempty ((ind H₁.subtype σ₁).Equiv ((ind H.subtype σ).comp G₁.subtype)) := by
  have hidx : H₁.index = H.index := Subgroup.index_eq_index_of_mul_eq_univ hG hH₁
  have : H₁.FiniteIndex := ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  -- The map `⟦g₁ ⊗ w⟧ ↦ ⟦g₁ ⊗ w⟧` of the square formed by the inclusions.
  obtain ⟨α, hα⟩ : ∃ α : H₁ →* H, ∀ h : H₁, α h = ⟨h, (hH₁ h).mp h.property⟩ :=
    ⟨(G₁.subtype.comp H₁.subtype).codRestrict H fun h ↦ (hH₁ h).mp h.property, fun _ ↦ rfl⟩
  have hs (h : H₁) : G₁.subtype (H₁.subtype h) = 1 * H.subtype (α h) * 1⁻¹ := by
    rw [hα, one_mul, inv_one, mul_one, Subgroup.subtype_apply, Subgroup.subtype_apply,
      Subgroup.subtype_apply]
  have hσα (h : H₁) : σ₁ h = σ (α h) := by rw [hα, hσ]
  let F := (indMapOfConj α G₁.subtype 1 hs hσα).toLinearMap
  have hF (g₁ : G₁) (w : W) : F (IndV.mk H₁.subtype σ₁ g₁ w) = IndV.mk H.subtype σ g₁ w := by
    rw [IntertwiningMap.toLinearMap_apply, indMapOfConj_mk, inv_one, one_mul,
      Subgroup.subtype_apply]
  -- Every generator `⟦g ⊗ w⟧` is in the range: write `g⁻¹ = g₁ h`, so `⟦g ⊗ w⟧ = ⟦g₁⁻¹ ⊗ h w⟧`.
  have hsurj : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← iSup_range_indV_mk_eq_top]
    refine iSup_le fun g ↦ ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨g₁, hg₁, h, hh, hgh⟩ : g⁻¹ ∈ (G₁ : Set G) * (H : Set G) := hG ▸ Set.mem_univ _
    refine ⟨IndV.mk H₁.subtype σ₁ ⟨g₁, hg₁⟩⁻¹ (σ ⟨h, hh⟩ w), ?_⟩
    rw [hF, indV_mk_apply_eq_ind, ind_mk, ← inv_inv g, ← hgh]
    congr 1
    simp [mul_assoc]
  have hbij : Function.Bijective F := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_indV, finrank_indV, hidx])).mpr hsurj, hsurj⟩
  exact ⟨.mk (LinearEquiv.ofBijective F hbij)
    (indMapOfConj α G₁.subtype 1 hs hσα).isIntertwining'⟩

end Representation
