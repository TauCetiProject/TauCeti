/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.NoetherNormalization

/-!
# Finite type algebras over a field are generically Cohen–Macaulay

Let `A` be a nonzero finitely generated algebra over a field `k`. Then `A` is Cohen–Macaulay on a
nonempty principal open subset of `Spec A`: there is a non-nilpotent `a ∈ A` such that the
localization `A[1/a]` is a Cohen–Macaulay ring
(`Algebra.FiniteType.exists_isCohenMacaulay_localization_away`).

The proof combines Noether normalization with generic freeness: there are a finite injective
`k`-algebra map `g : k[X₁, …, Xₙ] → A` and a nonzero polynomial `r` such that `A[1/g r]` is a
finite free module over `k[X₁, …, Xₙ][1/r]`
(`Algebra.FiniteType.exists_injective_finite_free_localization_away`). The ring
`k[X₁, …, Xₙ][1/r]` is regular, hence Cohen–Macaulay, and a finite flat algebra over a
Cohen–Macaulay ring is Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay.of_finite_of_flat`), since
its fibres are finite algebras over fields. The element `g r` is not nilpotent because
`A[1/g r]` is nonzero.

Applied to `A[1/b]` for any non-nilpotent `b`, this shows that every nonempty open subset of
`Spec A` contains a nonempty principal open on which `A` is Cohen–Macaulay: the density part of
Stacks, Lemma 10.130.5 (00RI), over a field. The scheme-theoretic form is in
`TauCeti/AlgebraicGeometry/Morphisms/FiniteType/CohenMacaulay.lean`.

## Main results

* `Algebra.FiniteType.exists_isCohenMacaulay_localization_away`: a nonzero finitely generated
  algebra over a field is Cohen–Macaulay after inverting a non-nilpotent element.

## References

* [Stacks Project, Lemma 10.130.5](https://stacks.math.columbia.edu/tag/00RI)
* [Stacks Project, Tag 00OW](https://stacks.math.columbia.edu/tag/00OW) (Noether normalization)
* [Stacks Project, Tag 051R](https://stacks.math.columbia.edu/tag/051R) (generic freeness)
-/

public section

universe u

/-- **Finite type algebras over a field are generically Cohen–Macaulay.** A nonzero finitely
generated algebra `A` over a field `k` becomes a Cohen–Macaulay ring after inverting a suitable
non-nilpotent element, so its Cohen–Macaulay locus contains a nonempty open subset of `Spec A`.
After a Noether normalization `k[X₁, …, Xₙ] → A`, the algebra is finite free over a principal
localization of `k[X₁, …, Xₙ]` by generic freeness, and finite flat algebras over regular rings
are Cohen–Macaulay. Stacks, Lemma 10.130.5 (00RI), over a field. -/
theorem Algebra.FiniteType.exists_isCohenMacaulay_localization_away
    (k : Type u) {A : Type u} [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ a : A, ¬IsNilpotent a ∧ TauCeti.Ring.IsCohenMacaulay (Localization.Away a) := by
  obtain ⟨n, g, -, r, -, hB⟩ :=
    Algebra.FiniteType.exists_injective_finite_free_localization_away k A
  let := g.toRingHom.toAlgebra
  -- `B = A[1/g r]` is finite and free over `k[X₁, …, Xₙ][1/r]`, which is regular.
  let B := Localization (Algebra.algebraMapSubmonoid A (.powers r))
  obtain ⟨_, _, _, _⟩ := hB
  have : TauCeti.Ring.IsCohenMacaulay B := .of_finite_of_flat (R := Localization.Away r)
  -- `g r` is not nilpotent since its image in the nonzero ring `B` is a unit.
  refine ⟨g r, fun ⟨m, hm⟩ ↦ not_isUnit_zero (M₀ := B) ?_, ?_⟩
  · simpa [← map_pow, hm] using (IsLocalization.Away.algebraMap_isUnit (S := B) (g r)).pow m
  · exact (IsLocalization.algEquiv (.powers (g r)) B
      (Localization.Away (g r))).toRingEquiv.isCohenMacaulay
