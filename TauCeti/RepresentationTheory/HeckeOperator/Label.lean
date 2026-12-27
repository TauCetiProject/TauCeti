/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.RepresentationTheory.Character.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Inflate
public import TauCeti.RepresentationTheory.Subrepresentation.NonzeroTrace
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.RepresentationTheory.Coset

/-!
# Labels of vectors and Hecke operators of inflated characters

For a representation `ρ` of `G`, a homomorphism `red : G →* Γ` and a function `χ` on `Γ`, a vector
`v` has label `χ` (`Representation.HasLabel`) if the kernel of `red` fixes `v` and, for some lift
`ℓ : Γ → G` of `red`, the label sum `∑ᶠ x, χ(x⁻¹) • ρ(ℓ x) v` (`Representation.labelSum`) is
non-zero. If `G` is a group and the kernel of `red` fixes `v`, the label sum does not depend on
the lift (`Representation.labelSum_congr_lift`), so any lift may be used
(`Representation.hasLabel_iff`, `Representation.hasLabel_iff_forall`). A
vector with a label is non-zero (`Representation.HasLabel.ne_zero`), and labels pass along injective
intertwiners (`Representation.HasLabel.map`), to scalar multiples by non-zero-divisors
(`Representation.HasLabel.smul`) and along a surjective homomorphism `f : G' →* G`
(`Representation.hasLabel_comp_iff`). For a subgroup `H ≤ G` and `red : H →* Q`, labels are taken
for the restriction `ρ.comp H.subtype`.

Over a field of characteristic zero, if `red : H →* Q` is surjective onto a finite group and
`χ = χ_τ` is the character of a representation `τ` of `Q`, the Hecke operator of the inflation of
`q ↦ χ_τ(q⁻¹)` to `G` has non-zero trace around a vector with label `χ_τ`, on the fixed vectors of
the kernel (`Representation.HasLabel.hasNonzeroTraceAround`). On the kernel-fixed vectors in a
subrepresentation `W` (`Representation.kerInvariantsInf`), the operator acts as
`∑_q χ_τ(q⁻¹) σ(q)` for the action `σ` of `Q` (`Representation.quotientToKerInvariants`); its
trace is `∑_q χ_τ(q⁻¹) χ_σ(q)`, which is non-zero by
`Representation.sum_character_inv_smul_eq_zero_iff`
(`Representation.hasNonzeroTraceAround_heckeOperator_extend`).

In the application, `H` is `GL_n(𝒪_w)` at a split place `w`, `red` is reduction to `GL_n` of the
residue field, and the label is the input of the Shintani lift of eigenforms with a label.

The definition is `New.HasLabel` of `src/Lib/GaloisRep/Main/Defs.lean`, and the trace statement is
adapted from `New.exists_representation_heckeFun_inflateConj` and the trace step of
`New.exists_baseChange_hasLabel` in `src/Lib/GaloisRep/BaseChange/ShintaniLift.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source
works with complex functions on `GL_n` of the residue field and uses `star (χ x)`. Here the groups
are general, labels are defined over any commutative semiring, and the trace statement holds over
any field of characteristic zero. The convention here is `χ(x⁻¹)`, that of
`Representation.sum_character_inv_smul_eq_zero_iff`. For the character of a finite-dimensional
complex representation of a finite group the two conventions agree.
-/

public section

namespace Representation

open Function Module

section Label

variable {k G Γ V : Type*} [CommSemiring k] [Group Γ] [AddCommMonoid V] [Module k V]

section Monoid

variable [Monoid G]

/-- The **label sum** `∑ᶠ x, χ(x⁻¹) • ρ(ℓ x) v` of a vector `v` for a function `χ` on `Γ` and a map
`ℓ : Γ → G`, in the application a lift of a reduction `G →* Γ`. -/
noncomputable def labelSum (ρ : Representation k G V) (χ : Γ → k) (ℓ : Γ → G) (v : V) : V :=
  ∑ᶠ x, χ x⁻¹ • ρ (ℓ x) v

/-- **A label of a vector.** For a representation `ρ` of `G`, a homomorphism `red : G →* Γ` (in the
application, reduction of `GL_n(𝒪_w)` to `GL_n` of the residue field) and a function `χ` on `Γ`,
the vector `v` has label `χ` if the kernel of `red` fixes `v` and, for some lift `ℓ` of `red`, the
label sum `∑ᶠ x, χ(x⁻¹) • ρ(ℓ x) v` is non-zero. If `G` is a group, any lift may then be used
(`Representation.hasLabel_iff`). The convention `χ(x⁻¹)`, instead of `conj (χ x)`, is that of
`Representation.sum_character_inv_smul_eq_zero_iff`; for the character of a finite-dimensional
complex representation of a finite group they agree. -/
def HasLabel (ρ : Representation k G V) (red : G →* Γ) (χ : Γ → k) (v : V) : Prop :=
  (∀ g, red g = 1 → ρ g v = v) ∧ ∃ ℓ : Γ → G, (∀ x, red (ℓ x) = x) ∧ ρ.labelSum χ ℓ v ≠ 0

variable {ρ : Representation k G V} {red : G →* Γ} {χ : Γ → k} {v : V}

/-- The defining formula of `Representation.labelSum`. -/
theorem labelSum_def (ℓ : Γ → G) : ρ.labelSum χ ℓ v = ∑ᶠ x, χ x⁻¹ • ρ (ℓ x) v :=
  (rfl)

/-- Over a finite group, the label sum is a sum over `Finset.univ`. -/
theorem labelSum_eq_sum [Fintype Γ] (ℓ : Γ → G) :
    ρ.labelSum χ ℓ v = ∑ x, χ x⁻¹ • ρ (ℓ x) v :=
  finsum_eq_sum_of_fintype _

/-- A homomorphism along which some vector has a label is surjective. -/
theorem HasLabel.surjective (h : ρ.HasLabel red χ v) : Surjective red :=
  fun x ↦ let ⟨_, ℓ, hℓ, _⟩ := h; ⟨ℓ x, hℓ x⟩

/-- A vector with a label is fixed by the kernel of `red`. -/
theorem HasLabel.apply_eq (h : ρ.HasLabel red χ v) {g : G} (hg : red g = 1) : ρ g v = v :=
  h.1 g hg

/-- The defining property of `Representation.HasLabel`. -/
theorem hasLabel_def : ρ.HasLabel red χ v ↔
    (∀ g, red g = 1 → ρ g v = v) ∧ ∃ ℓ : Γ → G, (∀ x, red (ℓ x) = x) ∧ ρ.labelSum χ ℓ v ≠ 0 :=
  Iff.rfl

/-- A vector with a label is non-zero. -/
theorem HasLabel.ne_zero (h : ρ.HasLabel red χ v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨-, ℓ, -, h⟩ := h
  exact h (by simp [labelSum_def])

/-- Pushing a vector with label `χ` along an injective linear map intertwining `ρ` and `ρ'` gives a
vector with label `χ`. -/
theorem HasLabel.map {V' : Type*} [AddCommMonoid V'] [Module k V'] {ρ' : Representation k G V'}
    (h : ρ.HasLabel red χ v) (L : V →ₗ[k] V') (hL : ∀ g y, L (ρ g y) = ρ' g (L y))
    (hLinj : Injective L) : ρ'.HasLabel red χ (L v) := by
  obtain ⟨hv, ℓ, hℓ, h⟩ := h
  refine ⟨fun g hg ↦ by rw [← hL, hv g hg], ℓ, hℓ, ?_⟩
  rw [labelSum_def] at h ⊢
  have hsum : ∑ᶠ x, χ x⁻¹ • ρ' (ℓ x) (L v) = L (∑ᶠ x, χ x⁻¹ • ρ (ℓ x) v) := by
    simp only [← hL, ← map_smul]
    exact (L.toAddMonoidHom.map_finsum_of_injective hLinj _).symm
  rw [hsum]
  exact (map_ne_zero_iff L hLinj).2 h

/-- A scalar multiple `c • v`, with `c` not a zero divisor on `V`, of a vector with label `χ` has
label `χ`. -/
theorem HasLabel.smul (h : ρ.HasLabel red χ v) {c : k} (hc : IsSMulRegular V c) :
    ρ.HasLabel red χ (c • v) :=
  h.map (c • LinearMap.id) (fun g y ↦ (map_smul (ρ g) c y).symm) fun _ _ h ↦ hc (by simpa using h)

/-- **Change of group.** Along a surjective homomorphism `f : G' →* G`, a vector has label `χ` for
`ρ ∘ f` along `red ∘ f` exactly when it has label `χ` for `ρ` along `red`. -/
theorem hasLabel_comp_iff {G' : Type*} [Monoid G'] {f : G' →* G} (hf : Surjective f) :
    HasLabel (ρ.comp f) (red.comp f) χ v ↔ ρ.HasLabel red χ v := by
  refine ⟨fun ⟨hv, ℓ, hℓ, h⟩ ↦ ⟨fun g hg ↦ ?_, f ∘ ℓ, hℓ, ?_⟩,
    fun ⟨hv, ℓ, hℓ, h⟩ ↦ ⟨fun g hg ↦ hv (f g) hg, surjInv hf ∘ ℓ, fun x ↦ ?_, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := hf g
    exact hv g hg
  · simpa only [labelSum_def, MonoidHom.coe_comp, comp_apply] using h
  · simp only [MonoidHom.coe_comp, comp_apply, surjInv_eq hf, hℓ]
  · simpa only [labelSum_def, MonoidHom.coe_comp, comp_apply, surjInv_eq hf] using h

end Monoid

variable [Group G] {ρ : Representation k G V} {red : G →* Γ} {χ : Γ → k} {v : V}

/-- For `v` fixed by the kernel of `red`, the label sum does not depend on the lift of `red`. -/
theorem labelSum_congr_lift (hv : ∀ g, red g = 1 → ρ g v = v) {ℓ ℓ' : Γ → G}
    (hℓ : ∀ x, red (ℓ x) = x) (hℓ' : ∀ x, red (ℓ' x) = x) :
    ρ.labelSum χ ℓ v = ρ.labelSum χ ℓ' v := by
  refine finsum_congr fun x ↦ congrArg _ ?_
  refine apply_eq_apply_of_quotientGroup_mk_eq ρ (H := red.ker)
    (fun g ↦ hv g (MonoidHom.mem_ker.mp g.property)) ?_
  rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, hℓ, hℓ', inv_mul_cancel]

/-- `v` has label `χ` exactly when the kernel of `red` fixes `v` and the label sum built with a
given lift `ℓ` of `red` is non-zero. -/
theorem hasLabel_iff {ℓ : Γ → G} (hℓ : ∀ x, red (ℓ x) = x) :
    ρ.HasLabel red χ v ↔ (∀ g, red g = 1 → ρ g v = v) ∧ ρ.labelSum χ ℓ v ≠ 0 := by
  refine ⟨fun ⟨hv, ℓ', hℓ', h⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, h⟩ ↦ ⟨hv, ℓ, hℓ, h⟩⟩
  rwa [labelSum_congr_lift hv hℓ hℓ']

/-- For surjective `red`, `v` has label `χ` exactly when the kernel of `red` fixes `v` and the label
sum built with every lift of `red` is non-zero. -/
theorem hasLabel_iff_forall (hred : Surjective red) :
    ρ.HasLabel red χ v ↔
      (∀ g, red g = 1 → ρ g v = v) ∧ ∀ ℓ : Γ → G, (∀ x, red (ℓ x) = x) → ρ.labelSum χ ℓ v ≠ 0 :=
  ⟨fun h ↦ ⟨h.1, fun _ hℓ ↦ ((hasLabel_iff hℓ).1 h).2⟩,
    fun ⟨hv, h⟩ ↦ ⟨hv, _, rightInverse_surjInv hred, h _ (rightInverse_surjInv hred)⟩⟩

end Label

section Trace

variable {k G Q V U : Type*} [Field k] [CharZero k] [Group G] [Group Q]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- **A character sum gives a non-zero trace.** Over a field of characteristic zero, let
`red : H →* Q` with lifts `r q` of every `q` in a finite group `Q`, let `τ` be a representation of
`Q`, and let `v` be fixed by the kernel of `red` with non-zero character sum
`∑_q χ_τ(q⁻¹) ρ(r q) v`. Then the Hecke operator of the inflation of `q ↦ χ_τ(q⁻¹)` has non-zero
trace around `v` on the kernel-fixed vectors. -/
theorem hasNonzeroTraceAround_heckeOperator_extend [Fintype Q] (ρ : Representation k G V)
    {H : Subgroup G} (red : H →* Q) (τ : Representation k Q U) {r : Q → H}
    (hr : ∀ q, red (r q) = q) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1)
    (hsum : ∑ q, τ.character q⁻¹ • ρ (r q) v ≠ 0) :
    ρ.HasNonzeroTraceAround (ρ.heckeOperator (red.ker.map H.subtype)
      (extend H.subtype ((fun q ↦ τ.character q⁻¹) ∘ red) 0))
      (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) v := by
  have hred : Surjective red := fun q ↦ ⟨r q, hr q⟩
  set Y := weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1
  refine hasNonzeroTraceAround_iff.2 fun W hvW hfin h_maps ↦ ?_
  set W' := ρ.kerInvariantsInf red hred W
  set σ := W'.toRepresentation
  let e : W'.toSubmodule ≃ₗ[k] ↥(Y ⊓ W.toSubmodule) :=
    (LinearEquiv.ofEq _ _ (ρ.kerInvariantsInf_toSubmodule red hred W)).trans
      (W.toSubmodule.submoduleOfEquivInf Y)
  have hT (x : V) (hx : x ∈ Y) : ρ.heckeOperator (red.ker.map H.subtype)
      (extend H.subtype ((fun q ↦ τ.character q⁻¹) ∘ red) 0) x =
        ∑ q, τ.character q⁻¹ • ρ (r q) x :=
    ρ.heckeOperator_extend_apply_eq_sum red _ hx (fun q _ ↦ hr q) (fun _ _ ↦ Finset.mem_univ _)
  have hσ (q : Q) (x : W'.toSubmodule) : ((σ q x : Y) : V) = ρ (r q) x := by
    simp only [σ, Subrepresentation.coe_toRepresentation_apply]
    exact ρ.quotientToKerInvariants_apply red hred q _ (hr q)
  -- Both `LinearEquiv.ofEq` and `Submodule.submoduleOfEquivInf` keep the underlying vector; the
  -- latter is defined by its components and has no `_apply` lemma in Mathlib.
  have he (y : W'.toSubmodule) : ((e y : ↥(Y ⊓ W.toSubmodule)) : V) = ((y : Y) : V) :=
    (rfl)
  have he' (z : ↥(Y ⊓ W.toSubmodule)) : (((e.symm z : W'.toSubmodule) : Y) : V) = z := by
    rw [← he, LinearEquiv.apply_symm_apply]
  have hrestr : LinearMap.restrict _ h_maps = e.conj (∑ q, τ.character q⁻¹ • σ q) := by
    ext x
    simp only [LinearMap.restrict_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, he, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul, hσ, he']
    exact hT x x.property.1
  have : FiniteDimensional k W'.toSubmodule := Module.Finite.equiv e.symm
  rw [hrestr, LinearMap.trace_conj', map_sum]
  simp_rw [map_smul, smul_eq_mul]
  refine fun h ↦ hsum ?_
  have h' := LinearMap.congr_fun ((sum_character_inv_smul_eq_zero_iff σ τ).2 h)
    ⟨⟨v, hv⟩, mem_kerInvariantsInf_iff.2 hvW⟩
  simpa [hσ] using congrArg (fun x : W'.toSubmodule ↦ ((x : Y) : V)) h'

/-- **A label gives a non-zero trace.** Over a field of characteristic zero, if `v` has label
`χ_τ` along `red : H →* Q`, for a representation `τ` of a finite group `Q`, then the Hecke operator
of the inflation of `q ↦ χ_τ(q⁻¹)` has non-zero trace around `v` on the fixed vectors of the
kernel. -/
theorem HasLabel.hasNonzeroTraceAround [Finite Q] {ρ : Representation k G V} {H : Subgroup G}
    {red : H →* Q} {τ : Representation k Q U} {v : V}
    (h : HasLabel (ρ.comp H.subtype) red τ.character v) :
    ρ.HasNonzeroTraceAround (ρ.heckeOperator (red.ker.map H.subtype)
      (extend H.subtype ((fun q ↦ τ.character q⁻¹) ∘ red) 0))
      (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) v := by
  have := Fintype.ofFinite Q
  obtain ⟨hfix, ℓ, hℓ, hne⟩ := h
  refine hasNonzeroTraceAround_heckeOperator_extend ρ red τ hℓ ?_ ?_
  · refine mem_weightSpace_comp_subgroup_subtype_one_iff.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hfix g hg
  · simpa [labelSum_eq_sum] using hne

end Trace

end Representation
