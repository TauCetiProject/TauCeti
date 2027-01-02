/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.Inertia
import Mathlib.GroupTheory.Complement
import TauCeti.RepresentationTheory.Character.Translation
import TauCeti.RepresentationTheory.CharacterTable.Automorphism
import TauCeti.RepresentationTheory.Induction.Clifford.Equivalence

/-!
# The character form of Clifford's theorem

Let `N` be a normal subgroup of a group `G`, and let `W` be an irreducible finite-dimensional
representation of `G` over any field `k`. By `FDRep.exists_resFDRep_iso_cliffordSum`, the
restriction of `W` to `N` is a direct sum of `e` copies of each conjugate of a simple constituent
`V`, indexed by the left cosets of `inertia V`. Taking characters gives

`W.character n = (e : k) * ∑ g ∈ reps, (conjNormalFDRep g V).character n`

for a finite left transversal `reps` of `inertia V`. The inertia quotient is finite by finite
dimensionality. The character identity alone need not recover the decomposition: in positive
characteristic even a positive number of copies can contribute zero to the character.

## Main results

* `FDRep.clifford_restrict_character`: **Clifford's theorem, character form**. It supplies a
  simple representation `V`, a positive natural coefficient `e` and a finite left transversal
  of `inertia V` satisfying the character identity.
* `TauCeti.exists_restrict_eq_natCast_mul_of_mem_irreducibleCharactersOver`: **the invariant
  case**. An irreducible character of `G` lying over a `G`-invariant irreducible character `θ` of
  `N` restricts to `N` as a positive integral multiple of `θ`.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §49.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

variable {k : Type u} {G : Type v} [Field k] [Group G]
  {N : Subgroup G} [N.Normal]

/-- **Clifford's theorem, character form.** Over any field, the character of the restriction of
an irreducible representation to a normal subgroup is a positive integral multiple of a sum of
characters of conjugates of a simple representation `V`. The finite set `reps` contains exactly
one representative of each left coset of `inertia V`, even when `G` is infinite.

The coefficient `e` need not be nonzero in `k`. For a constituent and its actual multiplicity
in the restriction, use `FDRep.exists_resFDRep_iso_cliffordSum`. -/
theorem _root_.FDRep.clifford_restrict_character (W : FDRep k G) [Simple W] :
    ∃ (V : FDRep k N) (_ : Simple V) (e : ℕ) (reps : Finset G),
      e ≠ 0 ∧
      (∀ g : G, ∃! r, r ∈ reps ∧ g⁻¹ * r ∈ inertia V) ∧
      ∀ n : N, W.character (n : G) =
        (e : k) * ∑ g ∈ reps, (conjNormalFDRep g V).character n := by
  obtain ⟨V, hV, hfinite, e, he, ⟨iso⟩⟩ := W.exists_resFDRep_iso_cliffordSum (N := N)
  let _ : Fintype (G ⧸ inertia V) := Fintype.ofFinite _
  let rep : (G ⧸ inertia V) ↪ G := ⟨Quotient.out, Quotient.out_injective⟩
  refine ⟨V, hV, e, Finset.univ.map rep, he, ?_, fun n ↦ ?_⟩
  · intro g
    have hrep : Subgroup.IsComplement (Finset.univ.map rep : Set G) (inertia V) := by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      exact Subgroup.isComplement_range_left (f := rep) QuotientGroup.out_eq'
    obtain ⟨r, hr, hu⟩ :=
      Subgroup.isComplement_subgroup_right_iff_existsUnique_quotientGroupMk.mp hrep
        (QuotientGroup.mk g)
    refine ⟨r.val, ⟨r.property, QuotientGroup.eq.mp hr.symm⟩, ?_⟩
    rintro s ⟨hs, hgs⟩
    exact congrArg Subtype.val (hu ⟨s, hs⟩ (QuotientGroup.eq.mpr hgs).symm)
  · have h := congrFun (FDRep.char_iso iso) n
    rw [FDRep.character_actionRes, FDRep.character_cliffordSum, finsum_eq_sum_of_fintype] at h
    rw [Finset.sum_map]
    exact h

/-- **Clifford's theorem for an invariant character.** If an irreducible character `θ` of the
normal subgroup `N` is invariant under conjugation by `G`, then every irreducible character `χ` of
`G` lying over `θ` restricts to `N` as a positive integral multiple of `θ`.

Here lying over means that the sum in `TauCeti.irreducibleCharactersOver` is nonzero. This
forces `N` to be finite but does not require `G` to be finite. In positive characteristic the
sum can vanish even for a constituent. -/
theorem exists_restrict_eq_natCast_mul_of_mem_irreducibleCharactersOver
    {θ : N → k} (hθ : θ ∈ irreducibleCharacters k N)
    (hinv : ∀ g : G, θ ∘ MulAut.conjNormal g = θ) {χ : G → k}
    (hχ : χ ∈ irreducibleCharactersOver k N θ) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ n : N, χ n = e * θ n := by
  obtain ⟨hχirr, hsum⟩ := mem_irreducibleCharactersOver.mp hχ
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχirr
  have : Finite N := by
    obtain ⟨_, σ, -, rfl⟩ := mem_irreducibleCharacters_iff.mp hθ
    let τ := Representation.linHom σ (ρ.comp N.subtype)
    have hτ : ∑ᶠ n, τ.character n ≠ 0 := by
      simpa only [τ, Representation.char_linHom, Representation.character_comp,
        Function.comp_apply, Subgroup.subtype_apply, mul_comm] using hsum
    exact τ.finite_of_finite_support_character (hasFiniteSupport_of_finsum_ne_zero hτ)
      fun hzero ↦ hτ (by simp [hzero])
  let _ : Fintype N := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hsum
  obtain ⟨V, _, e, reps, he, hreps, hW⟩ :=
    (FDRep.of ρ).clifford_restrict_character (N := N)
  simp only [FDRep.character_of, char_conjNormalFDRep] at hW
  -- Otherwise all the conjugates of `V` would be orthogonal to `θ`.
  have hVθ : V.character = θ := by
    by_contra hne
    refine hsum ?_
    simp only [hW, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    have h := sum_mul_inv_eq_zero_of_mem_irreducibleCharacters
      ((MulAut.conjNormal g⁻¹).comp_mem_irreducibleCharacters_iff.2
        V.character_mem_irreducibleCharacters) hθ fun h => hne ?_
    · simpa [Finset.mul_sum, mul_assoc] using congrArg ((e : k) * ·) h
    · funext n
      simpa using congrFun (congrArg (· ∘ MulAut.conjNormal g) h) n |>.trans (congrFun (hinv g) n)
  have hinv' (g : G) (n : N) : θ (MulAut.conjNormal g n) = θ n := congrFun (hinv g) n
  obtain ⟨g, ⟨hg, -⟩, -⟩ := hreps 1
  refine ⟨e * reps.card, mul_ne_zero he (Finset.card_ne_zero.mpr ⟨g, hg⟩), fun n ↦ ?_⟩
  simp only [hW n, hVθ, hinv', Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

end TauCeti
