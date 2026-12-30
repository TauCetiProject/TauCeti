/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# The spherical Hecke character of a linear character

Let `K` be a subgroup of a group `G` and `χ : G →* Aˣ` a linear character. When `χ` is trivial on
`K`, every vector of its line is fixed by `K`, and the algebra of Hecke functions at `K` acts on the
line by the character

  `θ f = ∑ q ∈ G ⧸ K, f q * χ q`,

so that `θ (1_{K g K}) = [K : K ∩ g K g⁻¹] χ g`: all the left cosets of `K` in `K g K` contribute
`χ g`. When `χ` is not trivial on `K` and `A` is a domain, no nonzero vector is fixed, and there is
no such character.

If `G = B K`, then `θ` is also the character by which the Hecke algebra acts on the spherical line
of the coinduction of the restriction of `χ` to `B`. For `G = GL_n` over a nonarchimedean local
field and `B` a Borel subgroup this compares a character of the group with an unramified principal
series.

## Main results

* `Representation.exists_hasSphericalCharacter_ofLinearCharacter_iff`: the line of `χ` has a
  spherical character exactly when `χ` is trivial on `K`.
* `Representation.hasSphericalCharacter_ofLinearCharacter_iff`: the formula for that character.
* `Representation.HasSphericalCharacter.apply_indicatorDoubleCoset_ofLinearCharacter`: its value on
  the indicator of a double coset.
* `Representation.hasSphericalCharacter_ofLinearCharacter_coindHeckeCharacter`: it is the character
  of the coinduction of `χ` restricted to `B`, for `G = B K`.
-/

public section

open TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace Representation

universe u

variable {G : Type u} [Group G] {K : Subgroup G} {A : Type*} [CommSemiring A] {χ : G →* Aˣ}

/-- If `χ` is trivial on `K`, then `K` fixes every vector of the line of `χ`. -/
theorem mem_weightSpace_ofLinearCharacter_comp_subtype (hχ : K ≤ χ.ker) (x : A) :
    x ∈ weightSpace ((ofLinearCharacter χ).comp K.subtype) 1 :=
  mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k hk ↦ by
    simp [MonoidHom.mem_ker.1 (hχ hk)]

/-- The line of `χ` has a nonzero `K`-fixed vector exactly when `χ` is trivial on `K`. -/
theorem nontrivial_weightSpace_ofLinearCharacter_iff [IsCancelMulZero A] [Nontrivial A] :
    Nontrivial (weightSpace ((ofLinearCharacter χ).comp K.subtype) 1) ↔ K ≤ χ.ker := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ⟨⟨0, zero_mem _⟩,
    ⟨1, mem_weightSpace_ofLinearCharacter_comp_subtype h 1⟩, by simp⟩⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Submodule.nontrivial_iff_ne_bot.1 h)
  have hk := mem_weightSpace_comp_subgroup_subtype_one_iff.1 hx k hk
  rw [ofLinearCharacter_apply] at hk
  exact Units.ext ((mul_eq_right₀ hx0).1 hk)

/-- A Hecke function `f` acts on the line of `χ` by the scalar `∑ q ∈ G ⧸ K, f q * χ q`. -/
theorem heckeOp_ofLinearCharacter_apply (f : K.HeckeFunctionAlgebra A) (x : A) :
    (ofLinearCharacter χ).heckeOp K f x = (∑ᶠ q : G ⧸ K, f q.out * χ q.out) * x := by
  rw [heckeOp_def, finsum_mul' _ _ (f.isHeckeFunction.finite_support.subset
    fun q hq ↦ left_ne_zero_of_mul hq)]
  simp [mul_assoc]

/-- **The spherical character of a linear character.** If `χ` is trivial on `K`, the algebra of
Hecke functions acts on the line of `χ` through `θ` exactly when `θ f = ∑ q ∈ G ⧸ K, f q * χ q`. -/
theorem hasSphericalCharacter_ofLinearCharacter_iff [Nontrivial A] (hχ : K ≤ χ.ker)
    {θ : K.HeckeFunctionAlgebra A →ₐ[A] A} :
    (ofLinearCharacter χ).HasSphericalCharacter K θ ↔
      ∀ f : K.HeckeFunctionAlgebra A, θ f = ∑ᶠ q : G ⧸ K, f q.out * χ q.out := by
  have hmem := mem_weightSpace_ofLinearCharacter_comp_subtype hχ
  rw [hasSphericalCharacter_iff]
  refine ⟨fun h f ↦ ?_, fun h ↦ ⟨⟨⟨0, hmem 0⟩, ⟨1, hmem 1⟩, by simp⟩, fun f v _ ↦ ?_⟩⟩
  · simpa [heckeOp_ofLinearCharacter_apply] using (h.2 f 1 (hmem 1)).symm
  · rw [heckeOp_ofLinearCharacter_apply, h, smul_eq_mul]

/-- **A linear character and the coinduction of its restriction.** If `G = B K` and `χ` is trivial
on `K`, the line of `χ` has the same spherical character as the coinduction to `G` of the
restriction of `χ` to `B`. -/
theorem hasSphericalCharacter_ofLinearCharacter_coindHeckeCharacter [Nontrivial A] {B : Subgroup G}
    (hχ : K ≤ χ.ker) (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k) :
    (ofLinearCharacter χ).HasSphericalCharacter K
      ((ofLinearCharacter (χ.comp B.subtype)).coindHeckeCharacter hBK
        fun _ hb ↦ (ofLinearCharacter_apply_eq_one_iff _).2 (hχ hb)) := by
  refine (hasSphericalCharacter_ofLinearCharacter_iff hχ).2 fun f ↦ ?_
  rw [coindHeckeCharacter_eq_finsum]
  refine finsum_congr fun q ↦ congrArg _ ?_
  obtain ⟨b, hb, k, hk, hq⟩ := hBK q.out
  rw [hq, coindSphericalEquiv_symm_apply_mul _ hBK _ 1 ⟨b, hb⟩ hk]
  simp [MonoidHom.mem_ker.1 (hχ hk)]

/-- The line of `χ` has a spherical character at `K` exactly when `χ` is trivial on `K`. -/
theorem exists_hasSphericalCharacter_ofLinearCharacter_iff [IsCancelMulZero A] [Nontrivial A] :
    (∃ θ, (ofLinearCharacter χ).HasSphericalCharacter K θ) ↔ K ≤ χ.ker := by
  refine ⟨fun ⟨θ, h⟩ ↦ nontrivial_weightSpace_ofLinearCharacter_iff.1 h.nontrivial, fun h ↦ ?_⟩
  exact ⟨_, hasSphericalCharacter_ofLinearCharacter_coindHeckeCharacter (B := ⊤) h
    fun g ↦ ⟨g, Subgroup.mem_top g, 1, one_mem K, (mul_one g).symm⟩⟩

/-- On the line of a linear character `χ` trivial on `K`, the double coset operator `[K g K]` has
the eigenvalue `[K : K ∩ g K g⁻¹] χ g`. -/
theorem HasSphericalCharacter.apply_indicatorDoubleCoset_ofLinearCharacter (hχ : K ≤ χ.ker)
    {θ : K.HeckeFunctionAlgebra A →ₐ[A] A}
    (h : (ofLinearCharacter χ).HasSphericalCharacter K θ) (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    θ (indicatorDoubleCoset K A g) = (ConjAct.toConjAct g • K).relIndex K * χ g := by
  have hmem := mem_weightSpace_ofLinearCharacter_comp_subtype hχ
  have hθ := ((hasSphericalCharacter_iff _ _ _).1 h).2 (indicatorDoubleCoset K A g) 1 (hmem 1)
  have hsum := (ofLinearCharacter χ).map_doubleCosetOperator_apply (.id A) (g := g)
    (fun k hk ↦ mem_weightSpace_comp_subgroup_subtype_one_iff.1 (hmem _) k hk) (hmem 1)
  rw [heckeOp_indicatorDoubleCoset] at hθ
  simpa [hθ] using hsum

end Representation
