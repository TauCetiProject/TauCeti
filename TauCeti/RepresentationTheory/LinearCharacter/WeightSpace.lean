/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.RepresentationTheory.Intertwining

/-!
# Weight spaces of the line of a linear character

The line `Representation.ofLinearCharacter χ` of a linear character `χ : G →* kˣ` has a single
weight: `G` acts through `χ` on every vector of it, and, over a commutative ring without zero
divisors, through a different linear character on no nonzero vector of it.

So in a direct sum of lines of linear characters, the vectors of weight `χ` lie in the summands
whose character is `χ`; such a sum has a nonzero vector of weight `χ` exactly when `χ` is one of
its characters. This is how the cancellation of linear characters from semisimple representations
detects which characters occur.

## Main results

* `Representation.weightSpace_ofLinearCharacter_self`: every vector of the line of `χ` has
  weight `χ`.
* `Representation.weightSpace_ofLinearCharacter_eq_bot`: the line of `ψ` has no nonzero vector on
  which `G` acts through a different linear character.
* `Representation.weightSpace_ofLinearCharacter_eq_bot_iff`: over a domain, the line of `ψ` has no
  nonzero vector of weight `χ` exactly when `ψ ≠ χ`.
* `Representation.weightSpace_directSum_ofLinearCharacter_ne_bot`: a direct sum of lines has a
  nonzero vector of weight each of its characters.
* `Representation.weightSpace_directSum_ofLinearCharacter_eq_bot`: a direct sum of lines has no
  nonzero vector of weight a linear character other than its characters.
* `Representation.weightSpace_prod_ofLinearCharacter_eq_bot_iff`: over a domain, the sum of two
  lines has a nonzero vector of weight `ψ` exactly when `ψ` is one of its two characters.
* `Representation.nonempty_equiv_prod_ofLinearCharacter_iff`: over a domain, two sums of two lines
  are equivalent exactly when their pairs of characters agree up to order.
* `Representation.invariants_ofLinearCharacter_comp_subtype_eq_bot_iff`: over a domain, a subgroup
  has no nonzero invariant vector on the line of `χ` exactly when it is not contained in the
  kernel of `χ`.
* `Representation.finrank_invariants_ofLinearCharacter_comp_subtype`: these invariants have
  dimension one or zero accordingly.
-/

public section

namespace Representation

variable {k G : Type*}

section Monoid

variable [Monoid G]

/-- **The line of `ψ` has no vector of weight `χ ≠ ψ`.** If `ψ` and `χ` are different linear
characters, no nonzero vector of the line of `ψ` is acted on through `χ`. -/
@[simp]
theorem weightSpace_ofLinearCharacter_eq_bot [CommRing k] [NoZeroDivisors k] {ψ χ : G →* kˣ}
    (h : ψ ≠ χ) :
    (ofLinearCharacter ψ).weightSpace ((Units.coeHom k).comp χ) = ⊥ := by
  obtain ⟨g, hg⟩ : ∃ g, (ψ g : k) ≠ χ g := by
    by_contra! H
    exact h (MonoidHom.ext fun g ↦ Units.ext (H g))
  refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot k).mpr ?_
  have hx := mem_weightSpace.mp hx g
  simp only [ofLinearCharacter_apply, MonoidHom.comp_apply, Units.coeHom_apply,
    smul_eq_mul] at hx
  have hx' : x * ((ψ g : k) - χ g) = 0 := by linear_combination hx
  exact (mul_eq_zero.mp hx').resolve_right (sub_ne_zero.mpr hg)

/-- Every vector of the line of `χ` is acted on through `χ`. -/
@[simp]
theorem weightSpace_ofLinearCharacter_self [CommSemiring k] (χ : G →* kˣ) :
    (ofLinearCharacter χ).weightSpace ((Units.coeHom k).comp χ) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_weightSpace.mpr fun g ↦ by
    simp [ofLinearCharacter_apply, mul_comm]

/-- Over a domain, the line of `ψ` has no nonzero vector of weight `χ` exactly when `ψ` and `χ` are
different. -/
@[simp]
theorem weightSpace_ofLinearCharacter_eq_bot_iff [CommRing k] [IsDomain k] {ψ χ : G →* kˣ} :
    (ofLinearCharacter ψ).weightSpace ((Units.coeHom k).comp χ) = ⊥ ↔ ψ ≠ χ := by
  refine ⟨?_, weightSpace_ofLinearCharacter_eq_bot⟩
  rintro h rfl
  rw [weightSpace_ofLinearCharacter_self] at h
  exact top_ne_bot h

/-- In the direct sum of the lines of a family `ψ` of linear characters, `G` acts through each
`ψ i` on some nonzero vector: the vector `1` of the summand of `ψ i`. -/
theorem weightSpace_directSum_ofLinearCharacter_ne_bot [CommSemiring k] [Nontrivial k]
    {ι : Type*} (ψ : ι → G →* kˣ) (i : ι) :
    (directSum fun j ↦ ofLinearCharacter (ψ j)).weightSpace ((Units.coeHom k).comp (ψ i)) ≠ ⊥ := by
  classical
  refine Submodule.ne_bot_iff _ |>.mpr ⟨DirectSum.lof k _ _ i 1,
    (mem_weightSpace_directSum _).mpr fun j ↦ ?_, fun h0 ↦ ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [DirectSum.lof_apply, weightSpace_ofLinearCharacter_self]
      exact Submodule.mem_top
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
      exact Submodule.zero_mem _
  · have h0i := DFunLike.congr_fun h0 i
    rw [DirectSum.lof_apply, DirectSum.zero_apply] at h0i
    exact one_ne_zero h0i

/-- In the direct sum of the lines of a family `ψ` of linear characters, `G` acts through a linear
character `χ` different from every `ψ j` on no nonzero vector. -/
@[simp]
theorem weightSpace_directSum_ofLinearCharacter_eq_bot [CommRing k] [NoZeroDivisors k]
    {ι : Type*} {ψ : ι → G →* kˣ} {χ : G →* kˣ} (h : ∀ j, ψ j ≠ χ) :
    (directSum fun j ↦ ofLinearCharacter (ψ j)).weightSpace ((Units.coeHom k).comp χ) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot k).mpr <| DirectSum.ext fun j ↦ ?_
  have hxj := (mem_weightSpace_directSum _).mp hx j
  rw [weightSpace_ofLinearCharacter_eq_bot (h j)] at hxj
  rw [DirectSum.zero_apply]
  exact (Submodule.mem_bot k).mp hxj

section Prod

variable [CommRing k] [IsDomain k] {χ₁ χ₂ ψ₁ ψ₂ ψ : G →* kˣ}

/-- Over a domain, the sum of the lines of two linear characters has no nonzero vector of weight
`ψ` exactly when `ψ` is neither of the two characters. -/
theorem weightSpace_prod_ofLinearCharacter_eq_bot_iff :
    ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).weightSpace
        ((Units.coeHom k).comp ψ) = ⊥ ↔ χ₁ ≠ ψ ∧ χ₂ ≠ ψ := by
  rw [weightSpace_prod, Submodule.prod_eq_bot_iff, weightSpace_ofLinearCharacter_eq_bot_iff,
    weightSpace_ofLinearCharacter_eq_bot_iff]

/-- **The characters of a sum of two lines are determined up to order.** Over a domain, the sums
of the lines of `χ₁, χ₂` and of `ψ₁, ψ₂` are equivalent exactly when the two pairs of linear
characters agree up to order. -/
@[simp]
theorem nonempty_equiv_prod_ofLinearCharacter_iff :
    Nonempty (((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).Equiv
        ((ofLinearCharacter ψ₁).prod (ofLinearCharacter ψ₂))) ↔
      χ₁ = ψ₁ ∧ χ₂ = ψ₂ ∨ χ₁ = ψ₂ ∧ χ₂ = ψ₁ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, ?_⟩
  · -- The weights of nonzero weight vectors are the same on both sides.
    have h (ψ : G →* kˣ) : (χ₁ ≠ ψ ∧ χ₂ ≠ ψ) ↔ (ψ₁ ≠ ψ ∧ ψ₂ ≠ ψ) := by
      simpa only [weightSpace_prod_ofLinearCharacter_eq_bot_iff] using
        weightSpace_eq_bot_iff_of_equiv e (c := (Units.coeHom k).comp ψ)
    have h₁ := h ψ₁
    have h₂ := h ψ₂
    have h₃ := h χ₁
    have h₄ := h χ₂
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨Equiv.refl _⟩, ⟨Equiv.prodComm _ _⟩]

end Prod

end Monoid

section Invariants

variable [Group G] [CommRing k] [IsDomain k]

/-- Over a domain, a subgroup has no nonzero invariant vector on the line of a linear character
`χ` exactly when it is not contained in the kernel of `χ`. -/
theorem invariants_ofLinearCharacter_comp_subtype_eq_bot_iff (χ : G →* kˣ) {U : Subgroup G} :
    invariants ((ofLinearCharacter χ).comp U.subtype) = ⊥ ↔ ¬ U ≤ χ.ker := by
  refine ⟨fun h hU ↦ ?_, fun hU ↦ ?_⟩
  · rw [invariants_ofLinearCharacter_comp_subtype_eq_top χ hU] at h
    exact top_ne_bot h
  · have hne : χ.comp U.subtype ≠ 1 := fun h ↦
      hU fun g hg ↦ by simpa using DFunLike.congr_fun h ⟨g, hg⟩
    rw [ofLinearCharacter_comp, ← weightSpace_one, ← MonoidHom.comp_one (Units.coeHom k)]
    exact weightSpace_ofLinearCharacter_eq_bot hne

/-- Over a domain, the invariants of a subgroup on the line of a linear character `χ` have
dimension one if the subgroup lies in the kernel of `χ`, and zero otherwise. -/
theorem finrank_invariants_ofLinearCharacter_comp_subtype (χ : G →* kˣ) (U : Subgroup G)
    [Decidable (U ≤ χ.ker)] :
    Module.finrank k (invariants ((ofLinearCharacter χ).comp U.subtype)) =
      if U ≤ χ.ker then 1 else 0 := by
  split_ifs with hU
  · rw [invariants_ofLinearCharacter_comp_subtype_eq_top χ hU, finrank_top, Module.finrank_self]
  · rw [(invariants_ofLinearCharacter_comp_subtype_eq_bot_iff χ).2 hU, finrank_bot]

end Invariants

end Representation
