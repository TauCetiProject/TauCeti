/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Character.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Inflate
public import TauCeti.RepresentationTheory.Subrepresentation.NonzeroTrace
public import TauCeti.RepresentationTheory.WeightSpace

/-!
# Labels of vectors and Hecke operators of inflated characters

For a representation `ρ` of `G`, a subgroup `H` with a homomorphism `red : H →* Q` and a function
`χ` on `Q`, a vector `v` has label `χ` (`Representation.HasLabel`) if the kernel of `red` fixes
`v` and the character sum `∑_x χ(x⁻¹) ρ(h_x) v` over the image of `red` is non-zero, where `h_x`
lifts `x`. By `Representation.apply_eq_apply_of_map_eq`, the sum does not depend on the lifts.

If `red` is surjective onto a finite group and `χ = χ_τ` is the character of a representation `τ`
of `Q`, the Hecke operator of the inflation of `q ↦ χ_τ(q⁻¹)` to `G` has non-zero trace around a
vector with label `χ_τ`, on the fixed vectors of the kernel
(`Representation.HasLabel.hasNonzeroTraceAround`). On the kernel-fixed vectors in a
subrepresentation `W`, a subrepresentation of main's `quotientToKerInvariants`
(`Representation.kerInvariantsInf`), the operator acts as `∑_q χ_τ(q⁻¹) σ(q)` for the action `σ`
of `Q`; its trace is `∑_q χ_τ(q⁻¹) χ_σ(q)`, which is non-zero by
`Representation.sum_character_inv_mul_character_ne_zero`
(`Representation.hasNonzeroTraceAround_heckeOperator_extend`).

In the application, `H` is `GL_n(𝒪_w)` at a split place `w`, `red` is reduction to `GL_n` of the
residue field, and the label is the input of the Shintani lift of eigenforms with a label.

The definition is `New.HasLabel` of `src/Lib/GaloisRep/Main/Defs.lean`, and the trace statement is
adapted from `New.exists_representation_heckeFun_inflateConj` and the trace step of
`New.exists_baseChange_hasLabel` in `src/Lib/GaloisRep/BaseChange/ShintaniLift.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source
works with complex functions on `GL_n` of the residue field and uses `star (χ x)`; here `Q`, `H`
and the field are general and the convention is `χ(x⁻¹)`, that of
`Representation.sum_character_inv_smul_eq_zero_iff`. For characters over `ℂ` the two agree.
-/

public section

namespace Representation

open Function Module

section Label

variable {k G Γ V : Type*} [CommRing k] [Group G] [Group Γ] [AddCommGroup V] [Module k V]

/-- **A label of a vector.** For a representation `ρ` of `G`, a subgroup `K` with a homomorphism
`red : K →* Γ` (in the application, reduction of the integral matrices `GL_n(𝒪_w)` to
`GL_n` of the residue field) and a function `χ` on `Γ`, the vector `v` has label `χ` if the kernel
of `red` fixes `v` and the character sum `∑_x χ(x⁻¹) ρ(g_x) v` over the image of `red` is non-zero,
where `g_x ∈ K` is a chosen lift of `x`. As `v` is fixed by the kernel, the sum does not depend on
the lifts. The convention `χ(x⁻¹)` (instead of the complex conjugate `χ(x)` of the source) is that
of `Representation.sum_character_inv_smul_eq_zero_iff`; for a character over `ℂ` they agree. -/
def HasLabel (ρ : Representation k G V) (K : Subgroup G) (red : K →* Γ) (χ : Γ → k) (v : V) :
    Prop :=
  (∀ g : K, red g = 1 → ρ g v = v) ∧
    ∑ᶠ x : red.range, χ (x : Γ)⁻¹ • ρ (x.property.choose : K) v ≠ 0

theorem hasLabel_iff {ρ : Representation k G V} {K : Subgroup G} {red : K →* Γ} {χ : Γ → k}
    {v : V} : ρ.HasLabel K red χ v ↔ (∀ g : K, red g = 1 → ρ g v = v) ∧
      ∑ᶠ x : red.range, χ (x : Γ)⁻¹ • ρ (x.property.choose : K) v ≠ 0 :=
  Iff.rfl

/-- The sum in a label does not depend on the lifts: for `v` fixed by the kernel of `red`, any
two lifts `g`, `g'` of the same element act in the same way on `v`. -/
theorem apply_eq_apply_of_map_eq {ρ : Representation k G V} {K : Subgroup G} {red : K →* Γ} {v : V}
    (hv : ∀ g : K, red g = 1 → ρ g v = v) {g g' : K} (h : red g = red g') :
    ρ g v = ρ g' v := by
  have h1 : red (g'⁻¹ * g) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  conv_rhs => rw [← hv _ h1, ← mul_apply_eq_comp, ← map_mul]
  simp

end Label

section Trace

variable {k G Q V U : Type*} [Field k] [CharZero k] [Group G] [Group Q]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- The fixed vectors of the kernel of `red : H →* Q` that lie in a subrepresentation `W`, as a
subrepresentation of the action of `Q` on all fixed vectors of the kernel. -/
noncomputable def kerInvariantsInf (ρ : Representation k G V) {H : Subgroup G} (red : H →* Q)
    (hred : Surjective red) (W : Subrepresentation ρ) :
    Subrepresentation (ρ.quotientToKerInvariants red hred) where
  toSubmodule := (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1 ⊓ W.toSubmodule).comap
    (Submodule.subtype _)
  apply_mem_toSubmodule q x hx := by
    obtain ⟨h, rfl⟩ := hred q
    refine ⟨(ρ.quotientToKerInvariants red hred (red h) x).property, ?_⟩
    simp only [Submodule.coe_subtype, quotientToKerInvariants_apply_red]
    exact W.apply_mem_toSubmodule _ hx.2

/-- **A character sum gives a non-zero trace.** Let `red : H →* Q` be surjective onto a finite
group, let `τ` be a representation of `Q`, and let `v` be fixed by the kernel of
`red` with non-zero character sum `∑_q χ_τ(q⁻¹) ρ(h_q) v`, where `h_q` lifts `q`. Then the Hecke
operator of the inflation of `q ↦ χ_τ(q⁻¹)` has non-zero trace around `v` on the kernel-fixed
vectors: on such a subspace it acts as `∑_q χ_τ(q⁻¹) σ(q)` for a representation `σ` of `Q`
containing `v`, whose trace `∑_q χ_τ(q⁻¹) χ_σ(q)` is non-zero by orthogonality. -/
theorem hasNonzeroTraceAround_heckeOperator_extend [Fintype Q] (ρ : Representation k G V)
    {H : Subgroup G} (red : H →* Q) (hred : Surjective red) (τ : Representation k Q U)
    {v : V} (hv : v ∈ weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1)
    (hsum : ∑ q, τ.character q⁻¹ • ρ ((hred q).choose : G) v ≠ 0) :
    ρ.HasNonzeroTraceAround (ρ.heckeOperator (red.ker.map H.subtype)
      (extend H.subtype ((fun q ↦ τ.character q⁻¹) ∘ red) 0))
      (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) v := by
  set Y := weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1
  refine hasNonzeroTraceAround_iff.2 fun W hvW hfin h_maps ↦ ?_
  set W' := ρ.kerInvariantsInf red hred W
  set σ := W'.toRepresentation
  let e : W'.toSubmodule ≃ₗ[k] ↥(Y ⊓ W.toSubmodule) := Submodule.comapSubtypeEquivOfLe inf_le_left
  have hT (x : V) (hx : x ∈ Y) : ρ.heckeOperator (red.ker.map H.subtype)
      (extend H.subtype ((fun q ↦ τ.character q⁻¹) ∘ red) 0) x =
        ∑ q, τ.character q⁻¹ • ρ ((hred q).choose : G) x :=
    ρ.heckeOperator_extend_apply_eq_sum red _ hx (fun q _ ↦ (hred q).choose_spec)
      (fun _ _ ↦ Finset.mem_univ _)
  have hσ (q : Q) (x : W'.toSubmodule) : ((σ q x : Y) : V) = ρ ((hred q).choose : G) x :=
    ρ.quotientToKerInvariants_apply red hred q _ (hred q).choose_spec
  have hrestr : LinearMap.restrict _ h_maps = e.conj (∑ q, τ.character q⁻¹ • σ q) := by
    ext x
    simp only [LinearMap.restrict_apply, hT x x.property.1]
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    -- `e` and `e.symm` do not change the underlying vector.
    change _ = τ.character q⁻¹ • ((σ q (e.symm x) : Y) : V)
    rw [hσ]
    rfl
  have : FiniteDimensional k W'.toSubmodule := Module.Finite.equiv e.symm
  rw [hrestr, LinearMap.trace_conj', map_sum]
  simp_rw [map_smul, smul_eq_mul]
  refine sum_character_inv_mul_character_ne_zero σ τ (v := ⟨⟨v, hv⟩, hv, hvW⟩) fun h ↦ hsum ?_
  have := congrArg (fun x : W'.toSubmodule ↦ ((x : Y) : V)) h
  simpa [hσ] using this

/-- **A label gives a non-zero trace.** If `red : H →* Q` is surjective onto a finite group and `v`
has label `χ_τ` for a representation `τ` of `Q`, then the Hecke operator of the
inflation of `q ↦ χ_τ(q⁻¹)` has non-zero trace around `v` on the fixed vectors of the kernel. -/
theorem HasLabel.hasNonzeroTraceAround [Finite Q] {ρ : Representation k G V} {H : Subgroup G}
    {red : H →* Q} (hred : Surjective red) {τ : Representation k Q U}
    {v : V} (h : ρ.HasLabel H red τ.character v) :
    ρ.HasNonzeroTraceAround (ρ.heckeOperator (red.ker.map H.subtype)
      (extend H.subtype ((fun q ↦ τ.character q⁻¹) ∘ red) 0))
      (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) v := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨hfix, hne⟩ := hasLabel_iff.1 h
  refine hasNonzeroTraceAround_heckeOperator_extend ρ red hred τ ?_ fun h0 ↦ hne ?_
  · refine mem_weightSpace_comp_subgroup_subtype_one_iff.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hfix g hg
  · rw [finsum_eq_sum_of_fintype, ← h0]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun q ↦ MonoidHom.mem_range.2 (hred q)) _ _
      fun x ↦ ?_
    rw [apply_eq_apply_of_map_eq hfix (x.property.choose_spec.trans (hred x).choose_spec.symm)]
    -- `Equiv.subtypeUnivEquiv` sends `x` to its underlying element.
    rfl

end Trace

end Representation
