/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.RepresentationTheory.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Section

/-!
# Compact induction as compactly supported functions on the coset space

Let `H` be a subgroup of a topological group `G` such that `G → G ⧸ H` has a continuous section `s`.
For locally profinite `G` and closed `H` there is one
(`Subgroup.exists_continuous_section_of_weaklyLocallyCompactSpace`). A function `f` on `G` with
`f (h g) = σ(h) f(g)` is determined by the function `q ↦ f (s(q)⁻¹)` on `G ⧸ H`, and for a smooth
representation `σ` of `H` on `V` this identifies `c-Ind_H^G σ` with the locally constant, compactly
supported functions `G ⧸ H → V`. The identification depends on `s` and forgets the action of `G`. It
reduces statements about the module underlying `c-Ind_H^G σ` to statements about test functions.

## Main definitions

* `Representation.compactInductionEquivOfSection`: the linear equivalence from `c-Ind_H^G σ` to the
  locally constant functions `G ⧸ H → V` with compact support, attached to a continuous section.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §1.8, for compact induction.
-/

public section

open Function Set Topology
open TauCeti LocallyConstant QuotientGroup

namespace Representation

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G}

/-- The function on `G` attached to a locally constant function on `G ⧸ H` is locally constant. -/
private theorem isLocallyConstant_sectionOffset_apply (σ : Representation A H V) [IsSmooth σ]
    {s : G ⧸ H → G} (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q)
    (F : compactlySupported A (G ⧸ H) V) :
    IsLocallyConstant fun g : G ↦ σ (sectionOffset s hsec g⁻¹)⁻¹ (F.val (g⁻¹ : G)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h₁ : Continuous fun g : G ↦ (sectionOffset s hsec g⁻¹)⁻¹ :=
    ((continuous_sectionOffset hsec hs.inv).comp continuous_inv).inv
  have h₂ : ∀ᶠ g' : G in 𝓝 g, F.val (g'⁻¹ : G) = F.val (g⁻¹ : G) :=
    (F.val.isLocallyConstant.comp_continuous
      (QuotientGroup.continuous_mk.comp continuous_inv)).eventually_eq g
  have h₃ : ∀ᶠ g' : G in 𝓝 g, σ (sectionOffset s hsec g'⁻¹)⁻¹ (F.val (g⁻¹ : G)) =
      σ (sectionOffset s hsec g⁻¹)⁻¹ (F.val (g⁻¹ : G)) :=
    ((σ.isLocallyConstant_orbit _).comp_continuous h₁).eventually_eq g
  filter_upwards [h₂, h₃] with g' h h'
  rw [h, h']

/-- The function `q ↦ f (s(q)⁻¹)` on `G ⧸ H` attached to a vector `f` of `c-Ind_H^G σ`. -/
private noncomputable def restrictSection (σ : Representation A H V) {s : G ⧸ H → G}
    (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q) (f : σ.compactInduction.toSubmodule) :
    compactlySupported A (G ⧸ H) V :=
  have hf := mem_compactInduction_iff_isLocallyConstant.1 f.property
  ⟨⟨fun q ↦ f.val.val (s q)⁻¹, hf.1.comp_continuous hs.inv⟩, by
    rw [mem_compactlySupported, hasCompactSupport_iff_isCompact_support, coe_mk]
    convert hf.2 using 1
    ext q
    conv_rhs => rw [← hsec q, ← inv_inv (s q), coindSupport_mk_inv_mem_iff]
    rw [mem_support]⟩

private theorem restrictSection_apply (σ : Representation A H V) {s : G ⧸ H → G}
    (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q) (f : σ.compactInduction.toSubmodule)
    (q : G ⧸ H) : (σ.restrictSection hs hsec f).val q = f.val.val (s q)⁻¹ :=
  (rfl)

/-- The vector of `c-Ind_H^G σ` attached to a function `F` on `G ⧸ H`: its value at
`g = h s(g⁻¹ H)⁻¹`, with `h ∈ H`, is `σ(h) F(g⁻¹ H)`. -/
private noncomputable def extendSection (σ : Representation A H V) [IsSmooth σ] {s : G ⧸ H → G}
    (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q) (F : compactlySupported A (G ⧸ H) V) :
    σ.compactInduction.toSubmodule :=
  have hcov : (fun g : G ↦ σ (sectionOffset s hsec g⁻¹)⁻¹ (F.val (g⁻¹ : G))) ∈
      σ.coindV H.subtype := mem_coindV.2 fun h g ↦ by
    have hg : (H.subtype h * g)⁻¹ = g⁻¹ * (h⁻¹ : H) := by
      rw [mul_inv_rev, H.subtype_apply, H.coe_inv]
    rw [hg, sectionOffset_mul, QuotientGroup.mk_mul_of_mem _ (h⁻¹).property, mul_inv_rev, inv_inv,
      map_mul, mul_apply_eq_comp]
  ⟨⟨_, hcov⟩, mem_compactInduction_iff_isLocallyConstant.2 ⟨
    σ.isLocallyConstant_sectionOffset_apply hs hsec F, by
    convert hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 F.property) using 1
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.isOpenQuotientMap_mk_inv.surjective q
    rw [coindSupport_mk_inv_mem_iff, mem_support]
    exact (σ.apply_eq_zero_iff _).not⟩⟩

private theorem extendSection_apply (σ : Representation A H V) [IsSmooth σ] {s : G ⧸ H → G}
    (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q) (F : compactlySupported A (G ⧸ H) V)
    (g : G) : (σ.extendSection hs hsec F).val.val g =
      σ (sectionOffset s hsec g⁻¹)⁻¹ (F.val (g⁻¹ : G)) :=
  (rfl)

/-- **Compact induction in terms of functions on `G ⧸ H`.** A continuous section `s` of `G → G ⧸ H`
identifies the compact induction of a smooth representation `σ` of `H` on `V` with the locally
constant functions `G ⧸ H → V` with compact support: `f` is sent to `q ↦ f (s(q)⁻¹)`. -/
noncomputable def compactInductionEquivOfSection (σ : Representation A H V) [IsSmooth σ]
    {s : G ⧸ H → G} (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q) :
    σ.compactInduction.toSubmodule ≃ₗ[A] compactlySupported A (G ⧸ H) V where
  toFun := σ.restrictSection hs hsec
  map_add' _ _ := compactlySupported.ext fun _ ↦ by simp [restrictSection_apply]
  map_smul' _ _ := compactlySupported.ext fun _ ↦ by simp [restrictSection_apply]
  invFun := σ.extendSection hs hsec
  left_inv f := Subtype.ext <| Subtype.ext <| funext fun g ↦ by
    rw [extendSection_apply, restrictSection_apply, ← mem_coindV.1 f.val.property, H.subtype_apply,
      H.coe_inv, ← mul_inv_rev, mul_sectionOffset, inv_inv]
  right_inv F := compactlySupported.ext fun q ↦ by
    rw [restrictSection_apply, extendSection_apply, inv_inv, sectionOffset_section, inv_one,
      map_one, one_apply_eq_self, hsec]

/-- The function on `G ⧸ H` attached to `f` is `q ↦ f (s(q)⁻¹)`. -/
@[simp]
theorem compactInductionEquivOfSection_apply (σ : Representation A H V) [IsSmooth σ]
    {s : G ⧸ H → G} (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q)
    (f : σ.compactInduction.toSubmodule) (q : G ⧸ H) :
    (σ.compactInductionEquivOfSection hs hsec f).val q = f.val.val (s q)⁻¹ :=
  σ.restrictSection_apply hs hsec f q

/-- The function `f` attached to `F : G ⧸ H → V` is `f g = σ(h) F(g⁻¹ H)`, where `g = h s(g⁻¹ H)⁻¹`
with `h ∈ H`. -/
@[simp]
theorem compactInductionEquivOfSection_symm_apply (σ : Representation A H V) [IsSmooth σ]
    {s : G ⧸ H → G} (hs : Continuous s) (hsec : ∀ q, (s q : G ⧸ H) = q)
    (F : compactlySupported A (G ⧸ H) V) (g : G) :
    ((σ.compactInductionEquivOfSection hs hsec).symm F).val.val g =
      σ (sectionOffset s hsec g⁻¹)⁻¹ (F.val (g⁻¹ : G)) :=
  σ.extendSection_apply hs hsec F g

end Representation
