/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.TwistDecomposition.Basic

/-!
# The twist decomposition of a semisimple representation

Let `ρ` be a finite-dimensional representation of a monoid `G` over a field `K` of
characteristic zero, and let `Φ x ∈ G` be elements with degrees `d x`, such as geometric
Frobenius elements at the closed points of a curve over a finite field. Assume that every
irreducible constituent of `ρ` has a twist class. For `q > 1` and `K` algebraically closed, this
holds if each constituent is the twist by a character `χ` with `χ (Φ x) = b ^ d x` of a
representation on which every `Φ x` has as eigenvalues Weil numbers of integer weights
(`Representation.hasTwistClass_charTwist_iff_forall_splits_and_isMixed`). It is a hypothesis on `ρ`:
for `ℓ`-adic local systems on a curve it is a theorem of L. Lafforgue, which is not proved here.

If `ρ` is semisimple, it is then the sum of its components `Representation.twistComponent ρ Φ d c`,
and the sum is direct if the family `Φ` is nonempty. For a general `ρ` the eigenvalues can still be
compared through the semisimplification: if they have the class attached to `c` at one `x`, then they
do at every `x`. In particular, for `q > 1`, if they are Weil numbers of integer weights at one `x`,
then they are at every `x`.

## Main results

* `Representation.iSup_twistComponent_eq_top`: the components of a semisimple representation span.
* `Representation.hasTwistClass_of_forall_mem_roots_charpoly_apply`: the class of the eigenvalues at
  one `x` determines the twist class of `ρ`.
* `Representation.isMixed_apply_of_isMixed_apply`: mixedness at one `x` implies mixedness at all.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Théorème VII.6, Proposition VII.7 and Corollaire VII.8.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Proposition 2.7 and §5.
-/

public section

open Module TauCeti

namespace Representation

variable {K G V X : Type*} [Field K] [Algebra ℚ K] [Monoid G] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] {q : ℝ} {ρ : Representation K G V} {Φ : X → G} {d : X → ℕ+}

/-- **The twist decomposition of a semisimple representation.** If `ρ` is semisimple and each of
its irreducible subrepresentations has a twist class, then the components of `ρ` span the space. If
the family `Φ` is nonempty, the space is then their internal direct sum
(`Representation.isInternal_twistComponent`). -/
theorem iSup_twistComponent_eq_top [ρ.IsSemisimpleRepresentation]
    (h : ∀ τ : Subrepresentation ρ, τ.toRepresentation.IsIrreducible →
      ∃ c : TwistClass K q, τ.toRepresentation.HasTwistClass Φ d c) :
    ⨆ c : TwistClass K q, (ρ.twistComponent Φ d c).toSubmodule = ⊤ := by
  rw [eq_top_iff, ← (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).1 ‹_›]
  refine iSup_le fun ⟨τ, hτ⟩ ↦ ?_
  obtain ⟨c, hc⟩ := h τ (isIrreducible_toRepresentation_of_isAtom hτ)
  exact le_iSup_of_le c
    (Subrepresentation.toSubmodule_le_toSubmodule.2 (le_twistComponent_iff.2 hc))

/-- **The twist class at one place determines the twist class.** Suppose that each irreducible
constituent of `ρ`, that is, each irreducible subrepresentation of the semisimplification of `ρ`,
has a twist class. If at one `x₀` all eigenvalues of `ρ (Φ x₀)` in `K` have the class attached to
`c`, then `ρ` has twist class `c`. The representation `ρ` itself need not be semisimple. -/
theorem hasTwistClass_of_forall_mem_roots_charpoly_apply
    (h : ∀ τ : Subrepresentation ρ.semisimplification, τ.toRepresentation.IsIrreducible →
      ∃ c : TwistClass K q, τ.toRepresentation.HasTwistClass Φ d c)
    {c : TwistClass K q} {x₀ : X} (h₀ : ∀ α ∈ (ρ (Φ x₀)).charpoly.roots,
      TauCeti.HasTwistClass (q ^ (d x₀ : ℕ)) (TwistClass.powHom (d x₀) c) α) :
    ρ.HasTwistClass Φ d c := by
  rw [← hasTwistClass_congr fun x ↦ ρ.charpoly_semisimplification_apply (Φ x),
    ← twistComponent_eq_top_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
    Subrepresentation.toSubmodule_top, ← top_le_iff, ← iSup_twistComponent_eq_top h]
  refine iSup_le fun c' ↦ ?_
  rcases eq_or_ne c' c with rfl | hc
  · exact le_rfl
  -- The eigenvalues at `x₀` have the class attached to `c`, so the other components vanish.
  rw [twistComponent_eq_bot_of_forall_not_hasTwistClass x₀ fun α hα hα' ↦
    hc (TwistClass.powHom_injective (d x₀).ne_zero (hα'.unique (h₀ α ?_))),
    Subrepresentation.toSubmodule_bot]
  · exact bot_le
  · rwa [← ρ.charpoly_semisimplification_apply]

/-- **Mixedness at one place spreads to all places.** Let `q > 1`, and suppose that each irreducible
constituent of `ρ`, that is, each irreducible subrepresentation of the semisimplification of `ρ`,
has a twist class. If `ρ (Φ x₀)` is mixed for one `x₀`, then `ρ (Φ x)` is mixed for every `x`. The
representation `ρ` itself need not be semisimple. -/
theorem isMixed_apply_of_isMixed_apply (hq : 1 < q)
    (h : ∀ τ : Subrepresentation ρ.semisimplification, τ.toRepresentation.IsIrreducible →
      ∃ c : TwistClass K q, τ.toRepresentation.HasTwistClass Φ d c)
    {x₀ : X} (h₀ : IsMixed (q ^ (d x₀ : ℕ)) (ρ (Φ x₀))) (x : X) :
    IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) := by
  refine (hasTwistClass_of_forall_mem_roots_charpoly_apply (x₀ := x₀) h fun α hα ↦ ?_).isMixed hq x
  rw [map_one, TauCeti.hasTwistClass_one_iff (one_lt_pow₀ hq (d x₀).ne_zero)]
  exact h₀.exists_isWeilNumber_of_mem_aroots (L := K) (by simpa using hα)

end Representation
