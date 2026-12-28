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
`k`-algebra map `k[X₁, …, Xₙ] → A` and a nonzero polynomial `r` such that `A[1/r]` is a finite free
module over `k[X₁, …, Xₙ][1/r]`
(`Algebra.FiniteType.exists_injective_finite_free_localizedModule_powers`). The ring
`k[X₁, …, Xₙ][1/r]` is regular, hence Cohen–Macaulay, and a finite flat algebra over a
Cohen–Macaulay ring is Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay.of_finite_of_flat`), since
its fibres are finite algebras over fields. The image `a` of `r` is not nilpotent because the
Noether normalization is injective.

Applied to `A[1/b]` for any non-nilpotent `b`, this shows that every nonempty open subset of
`Spec A` contains a nonempty principal open on which `A` is Cohen–Macaulay: the density part of
Stacks, Lemma 10.130.5 (00RI), over a field. It supplies
the Cohen–Macaulay closed point in a nonempty fibre of a flat morphism locally of finite
presentation that Stacks, Lemma 37.23.6 (0571) slices down to a quasi-finite flat
neighbourhood; the scheme-theoretic form is in
`TauCeti/AlgebraicGeometry/Morphisms/FiniteType/CohenMacaulay.lean`.

## Main results

* `Algebra.FiniteType.exists_isCohenMacaulay_localization_away`: a nonzero finitely generated
  algebra over a field is Cohen–Macaulay after inverting a non-nilpotent element.

## References

* [Stacks Project, Lemma 10.130.5](https://stacks.math.columbia.edu/tag/00RI)
* [Stacks Project, Lemma 37.22.8](https://stacks.math.columbia.edu/tag/045U)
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
  obtain ⟨n, g, -, r, -, hfin, hfree, hloc0⟩ :=
    Algebra.FiniteType.exists_injective_finite_free_localizedModule_powers k A
  let := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) k) A := hfin
  -- `A[1/r]` is finite and free over `k[X₁, …, Xₙ][1/r]`, which is regular.
  let B := Localization (Algebra.algebraMapSubmonoid A (.powers r))
  let l : A →ₗ[MvPolynomial (Fin n) k] B :=
    (IsScalarTower.toAlgHom (MvPolynomial (Fin n) k) A B).toLinearMap
  let e := (IsLocalizedModule.linearEquiv (.powers r)
    (LocalizedModule.mkLinearMap (.powers r) A) l).extendScalarsOfIsLocalization
      (.powers r) (Localization.Away r)
  have : Module.Finite (Localization.Away r) B :=
    Module.Finite.of_isLocalizedModule (.powers r) l
  have : Module.Free (Localization.Away r) B := Module.Free.of_equiv' hfree e
  have : TauCeti.Ring.IsCohenMacaulay B := .of_finite_of_flat (R := Localization.Away r)
  -- `B` is the localization of `A` away from the image of `r`.
  have : IsLocalization.Away (algebraMap (MvPolynomial (Fin n) k) A r) B := by
    simp only [IsLocalization.Away, ← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  refine ⟨algebraMap (MvPolynomial (Fin n) k) A r, fun ⟨m, hm⟩ ↦ hloc0 ⟨_, ⟨m, rfl⟩, ?_⟩, ?_⟩
  · simpa using hm
  · exact (IsLocalization.algEquiv (.powers (algebraMap _ A r)) B
      (Localization.Away (algebraMap _ A r))).toRingEquiv.isCohenMacaulay
