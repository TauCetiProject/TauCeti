/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Eigenvector
public import TauCeti.RepresentationTheory.Iwahori.Parahoric.Character

import TauCeti.Order.Monotone.FiberCard

/-!
# Pro-`p` Iwahori-fixed vectors from Hall-algebra determinant-character sums

Let `R` be a commutative local ring with finite residue field `k := IsLocalRing.ResidueField R`,
let `n` and `ι` be finite linear orders, let `χ : ι → MulChar k ℂ` be an injective family of
multiplicative characters, and let `m : ι → ℕ` satisfy `∑ a, m a = Fintype.card n`.

Given a complex representation `ρ` of `GL n R` on `V`, a vector `x : V` fixed by the congruence
kernel `ker (GL n R → GL n k)`, and a section `s : GL n k → GL n R` of reduction modulo the
maximal ideal such that the conjugate Hall-algebra determinant-character sum
`∑ g : GL n k, star ((∏ a, rankPart (m a) (χ a).detChar).toClassFunction n g) • ρ (s g) x` is
nonzero, this file combines `TauCeti.existsUnique_monotone_card_fiber`,
`TauCeti.HallAlgebra.exists_parabolic_eigenvector_section`, and the parahoric character descent
lemmas of `TauCeti.RepresentationTheory.Iwahori.Parahoric.Character` to extract:

* a monotone block labelling `b : n → ι` with fiber cardinalities `m a`;
* a nonzero vector `y` in the `GL n R`-span of `x` that is fixed by the pro-`p` Iwahori subgroup
  `TauCeti.iwahoriOne n R`, is an eigenvector for every integral diagonal matrix `diagGL t` with
  eigenvalue `∏ i, χ (b i) (residue R (t i))`, and is scaled by every permutation matrix
  `permutationGL σ` whose permutation preserves the residue-unit diagonal character.

The companion theorem `Representation.exists_iwahoriOne_fixed_of_sum_detChar_ne_zero_comp`
transports this along any homomorphism `f : GL n R →* G` (such as `GL n 𝒪 →* GL n F` for a
valuation ring `𝒪` of a local field `F`).

## Main results

* `Representation.exists_iwahoriOne_fixed_of_sum_detChar_ne_zero`: pro-`p` Iwahori-fixed vector
  with diagonal eigencharacter and permutation scaling from a nonvanishing determinant-character
  sum on `GL n R`.
* `Representation.exists_iwahoriOne_fixed_of_sum_detChar_ne_zero_comp`: version pulled back along
  an arbitrary homomorphism `f : GL n R →* G`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `src/Lib/LocalGL/Iwahori/SortedExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC): the parahoric-extraction step of
  `New.exists_sorted_of_detChar`, generalized from `GL_N(𝒪_F)` to an arbitrary commutative local
  ring `R` with finite residue field.
-/

public section

open Matrix IsLocalRing TauCeti TauCeti.HallAlgebra
open scoped BigOperators

namespace Representation

variable {n ι R V : Type*} [Fintype n] [LinearOrder n] [Fintype ι] [LinearOrder ι]
  [CommRing R] [IsLocalRing R] [Finite (ResidueField R)]
  [Fintype (GL n (ResidueField R))] [AddCommMonoid V] [Module ℂ V]

/-- Nonvanishing of a conjugate Hall-algebra determinant-character sum along a section `s` of
`GL n R → GL n (ResidueField R)` on a congruence-kernel-fixed vector `x` produces a monotone block
labelling `b : n → ι` with fiber cardinalities `m a` and a nonzero pro-`p` Iwahori-fixed vector
`y` in the `GL n R`-span of `x` on which diagonal matrices act by `∏ i, χ (b i) (residue R (t i))`
and every permutation preserving this residue-unit character acts by a scalar. -/
theorem exists_iwahoriOne_fixed_of_sum_detChar_ne_zero (ρ : Representation ℂ (GL n R) V)
    {s : GL n (ResidueField R) → GL n R}
    (hs : ∀ g : GL n (ResidueField R), GeneralLinearGroup.map (residue R) (s g) = g)
    {x : V} (hx : ∀ u ∈ (GeneralLinearGroup.map (residue R) (n := n)).ker, ρ u x = x)
    {χ : ι → MulChar (ResidueField R) ℂ} (hχ : Function.Injective χ)
    {m : ι → ℕ} (hm : ∑ a : ι, m a = Fintype.card n)
    (hne : ∑ g : GL n (ResidueField R),
      star (((∏ a : ι, rankPart (m a) (χ a).detChar).toClassFunction n).val g) • ρ (s g) x ≠ 0) :
    ∃ (b : n → ι) (y : V),
      Monotone b ∧
      (∀ a : ι, Fintype.card {i : n // b i = a} = m a) ∧
      y ∈ Submodule.span ℂ (Set.range fun g : GL n R ↦ ρ g x) ∧
      y ≠ 0 ∧
      (∀ g ∈ iwahoriOne n R, ρ g y = y) ∧
      (∀ t : n → Rˣ,
        ρ (diagGL t) y = (∏ i : n, (χ (b i) (residue R (t i)) : ℂ)) • y) ∧
      (∀ σ : Equiv.Perm n,
        (∀ (i : n) (u : Rˣ), χ (b (σ i)) (residue R u) = χ (b i) (residue R u)) →
        ∃ c : ℂ, ρ (permutationGL σ) y = c • y) := by
  obtain ⟨b, hb, hcard_filter⟩ := (TauCeti.existsUnique_monotone_card_fiber hm).exists
  have hcard (a : ι) : Fintype.card {i : n // b i = a} = m a := by
    rw [Fintype.card_subtype]; exact hcard_filter a
  have hne' : ∑ g : GL n (ResidueField R),
      star (((∏ a : ι, rankPart (Fintype.card {i : n // b i = a})
        (χ a).detChar).toClassFunction n).val g) • ρ (s g) x ≠ 0 := by
    simpa only [hcard] using hne
  obtain ⟨y, hy_mem, hy_ne, hy_par⟩ := exists_parabolic_eigenvector_section
    (GeneralLinearGroup.map (residue R)) hs ρ hx b χ hne'
  let χ' : ι → (ResidueField R)ˣ →* ℂ := fun a ↦ (Units.coeHom ℂ).comp (χ a).toUnitHom
  have hy_par' (g : GL n R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b) :
      ρ g y = BlockTriangularGroup.detProdChar b χ' ⟨_, hg⟩ • y := by
    simpa [χ', BlockTriangularGroup.detProdChar_apply, ← map_prod (Units.coeHom ℂ)]
      using hy_par g hg
  have hχ' : Function.Injective χ' := fun _ _ h ↦
    hχ (MulChar.ext fun z ↦ by simpa [χ'] using congrArg (fun f : _ →* ℂ ↦ f z) h)
  refine ⟨b, y, hb, hcard, hy_mem, hy_ne,
    fun g hg ↦ apply_iwahoriOne_of_parahoric_detProd ρ hb χ' hy_par' hg,
    fun t ↦ by simpa [χ'] using apply_diagGL_of_parahoric_detProd ρ b χ' hy_par' t,
    fun σ hσ ↦ exists_apply_permutationGL_eq_smul_of_forall_comp_residue_eq ρ b hχ' hy_par'
      fun i u ↦ by simpa [χ'] using hσ i u⟩

/-- Pullback of `Representation.exists_iwahoriOne_fixed_of_sum_detChar_ne_zero` along a group
homomorphism `f : GL n R →* G`, producing a nonzero vector `y` in the `G`-span of `x`. -/
theorem exists_iwahoriOne_fixed_of_sum_detChar_ne_zero_comp {G : Type*} [Group G]
    (ρ : Representation ℂ G V) (f : GL n R →* G)
    {s : GL n (ResidueField R) → GL n R}
    (hs : ∀ g : GL n (ResidueField R), GeneralLinearGroup.map (residue R) (s g) = g)
    {x : V} (hx : ∀ u ∈ (GeneralLinearGroup.map (residue R) (n := n)).ker, ρ (f u) x = x)
    {χ : ι → MulChar (ResidueField R) ℂ} (hχ : Function.Injective χ)
    {m : ι → ℕ} (hm : ∑ a : ι, m a = Fintype.card n)
    (hne : ∑ g : GL n (ResidueField R),
      star (((∏ a : ι, rankPart (m a) (χ a).detChar).toClassFunction n).val g) •
        ρ (f (s g)) x ≠ 0) :
    ∃ (b : n → ι) (y : V),
      Monotone b ∧
      (∀ a : ι, Fintype.card {i : n // b i = a} = m a) ∧
      y ∈ Submodule.span ℂ (Set.range fun g : G ↦ ρ g x) ∧
      y ≠ 0 ∧
      (∀ g ∈ iwahoriOne n R, ρ (f g) y = y) ∧
      (∀ t : n → Rˣ,
        ρ (f (diagGL t)) y = (∏ i : n, (χ (b i) (residue R (t i)) : ℂ)) • y) ∧
      (∀ σ : Equiv.Perm n,
        (∀ (i : n) (u : Rˣ), χ (b (σ i)) (residue R u) = χ (b i) (residue R u)) →
        ∃ c : ℂ, ρ (f (permutationGL σ)) y = c • y) := by
  obtain ⟨b, y, hb, hcard, hy_mem, hy_ne, hy_iw, hy_diag, hy_perm⟩ :=
    exists_iwahoriOne_fixed_of_sum_detChar_ne_zero (ρ.comp f) hs hx hχ hm hne
  refine ⟨b, y, hb, hcard, Submodule.span_mono ?_ hy_mem, hy_ne, hy_iw, hy_diag, hy_perm⟩
  rintro _ ⟨g, rfl⟩
  exact ⟨f g, rfl⟩

end Representation
