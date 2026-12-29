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
irreducible constituent of `ρ` has a twist class. This holds, over an algebraically closed field, if
each constituent is the twist by a character `χ` with `χ (Φ x) = b ^ d x` of a representation on
which every `Φ x` has as eigenvalues Weil numbers of integer weights
(`Representation.hasTwistClass_charTwist_iff_forall_isMixed`). It is a hypothesis on `ρ`: for
`ℓ`-adic local systems on a curve it is a theorem of L. Lafforgue, which is not proved here.

If `ρ` is semisimple, it is then the direct sum of its components
`Representation.twistComponent ρ Φ d c`. For a general `ρ` the eigenvalues can still be compared
through the semisimplification: if they are Weil numbers of integer weights at one `x`, then they
are at every `x`.

## Main results

* `Representation.iSup_twistComponent_eq_top`: the components of a semisimple representation span.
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
its irreducible subrepresentations has a twist class, then the components of `ρ` span the space, so
that it is their internal direct sum (`Representation.isInternal_twistComponent`). -/
theorem iSup_twistComponent_eq_top [ρ.IsSemisimpleRepresentation]
    (h : ∀ τ : Subrepresentation ρ, τ.toRepresentation.IsIrreducible →
      ∃ c : TwistClass K q, τ.toRepresentation.HasTwistClass Φ d c) :
    ⨆ c : TwistClass K q, (ρ.twistComponent Φ d c).toSubmodule = ⊤ := by
  rw [eq_top_iff, ← (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).1 ‹_›]
  refine iSup_le fun ⟨τ, hτ⟩ ↦ ?_
  obtain ⟨c, hc⟩ := h τ (isIrreducible_toRepresentation_of_isAtom hτ)
  exact le_iSup_of_le c
    (Subrepresentation.toSubmodule_le_toSubmodule.2 (le_twistComponent_iff.2 hc))

/-- **Mixedness at one place spreads to all places.** Suppose that each irreducible constituent of
`ρ`, that is, each irreducible subrepresentation of the semisimplification of `ρ`, has a twist
class. If `ρ (Φ x₀)` is mixed for one `x₀`, then `ρ (Φ x)` is mixed for every `x`. The
representation `ρ` itself need not be semisimple. -/
theorem isMixed_apply_of_isMixed_apply (hq : 1 < q)
    (h : ∀ τ : Subrepresentation ρ.semisimplification, τ.toRepresentation.IsIrreducible →
      ∃ c : TwistClass K q, τ.toRepresentation.HasTwistClass Φ d c)
    {x₀ : X} (h₀ : IsMixed (q ^ (d x₀ : ℕ)) (ρ (Φ x₀))) (x : X) :
    IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) := by
  rw [← isMixed_iff_of_charpoly_eq (ρ.charpoly_semisimplification_apply _)] at h₀ ⊢
  refine HasTwistClass.isMixed hq (twistComponent_eq_top_iff.1 ?_) x
  rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
    ← top_le_iff, ← iSup_twistComponent_eq_top h]
  refine iSup_le fun c ↦ ?_
  rcases eq_or_ne c 1 with rfl | hc
  · exact le_rfl
  -- The eigenvalues at `x₀` have trivial twist class, so the other components vanish.
  have hbot : ρ.semisimplification.twistComponent Φ d c = ⊥ := by
    refine twistComponent_eq_bot_of_forall_not_hasTwistClass x₀ fun α hα hα' ↦ hc ?_
    have hα₁ := (TauCeti.hasTwistClass_one_iff (one_lt_pow₀ hq (d x₀).ne_zero)).2
      (h₀.exists_isWeilNumber_of_mem_aroots (L := K) (by simpa using hα))
    exact TwistClass.powHom_injective (d x₀).ne_zero ((hα'.unique hα₁).trans (map_one _).symm)
  rw [hbot, Subrepresentation.toSubmodule_bot]
  exact bot_le

end Representation
