/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.NoetherNormalization

/-!
# Finite type algebras over a field are generically Cohen–Macaulay

Let `A` be a nonzero finitely generated algebra over a field `k`. Then `A` is Cohen–Macaulay on a
nonempty principal open subset of `Spec A`: there is a non-nilpotent `a ∈ A` such that the
localization `A[1/a]` is a Cohen–Macaulay ring
(`Algebra.FiniteType.exists_isCohenMacaulay_localization_away`).

The proof combines Noether normalization with generic freeness: there are an injective
`k`-algebra map `g : k[X₁, …, Xₙ] → A` and a nonzero polynomial `r` such that `A[1/g r]` is a
finite free module over `k[X₁, …, Xₙ][1/r]`
(`Algebra.FiniteType.exists_injective_finite_free_localization_away`). The ring
`k[X₁, …, Xₙ][1/r]` is regular, hence Cohen–Macaulay, and a finite flat algebra over a
Cohen–Macaulay ring is Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay.of_finite_of_flat`), since
its fibres are finite algebras over fields. The element `g r` is not nilpotent because `g` is
injective and `r` is a nonzero element of the reduced ring `k[X₁, …, Xₙ]`.

Applied to `A[1/b]` for any non-nilpotent `b`, this shows that every nonempty open subset of
`Spec A` contains a nonempty principal open on which `A` is Cohen–Macaulay: the density part of
Stacks, Lemma 10.130.5 (00RI), over a field. The scheme-theoretic form is in
`TauCeti/AlgebraicGeometry/Morphisms/FiniteType/CohenMacaulay.lean`.

As `A` is a Jacobson ring, a non-nilpotent element avoids some maximal ideal, so `A` has a closed
point at which it is Cohen–Macaulay
(`Algebra.FiniteType.exists_isMaximal_isCohenMacaulay_localization`). For the fibre ring
`κ(p) ⊗[R] B` of a finitely presented algebra this is the Cohen–Macaulay closed point of the fibre
at which Stacks, Lemma 37.23.6 (0571) slices a flat family down to a quasi-finite one.

## Main results

* `Algebra.FiniteType.exists_isCohenMacaulay_localization_away`: a nonzero finitely generated
  algebra over a field is Cohen–Macaulay after inverting a non-nilpotent element.
* `Algebra.FiniteType.exists_isMaximal_isCohenMacaulay_localization`: it is Cohen–Macaulay at some
  maximal ideal.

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
  obtain ⟨n, g, hg, r, hr, hB⟩ :=
    Algebra.FiniteType.exists_injective_finite_free_localization_away k A
  let := g.toRingHom.toAlgebra
  -- `B = A[1/g r]` is finite and free over `k[X₁, …, Xₙ][1/r]`, which is regular.
  let B := Localization (Algebra.algebraMapSubmonoid A (.powers r))
  obtain ⟨_, _, _, _⟩ := hB
  have : TauCeti.Ring.IsCohenMacaulay B := .of_finite_of_flat (R := Localization.Away r)
  -- `g r` is not nilpotent since `g` is injective and `r ≠ 0` in the reduced ring `k[X₁, …, Xₙ]`.
  refine ⟨g r, fun h ↦ hr ((IsNilpotent.map_iff hg).mp h).eq_zero, ?_⟩
  exact (IsLocalization.algEquiv (.powers (g r)) B
    (Localization.Away (g r))).toRingEquiv.isCohenMacaulay

/-- **A Cohen–Macaulay closed point.** A nonzero finitely generated algebra `A` over a field `k`
has a maximal ideal `m` at which the local ring `A_m` is Cohen–Macaulay. Some non-nilpotent `a`
makes `A[1/a]` Cohen–Macaulay (`Algebra.FiniteType.exists_isCohenMacaulay_localization_away`), and
as `A` is a Jacobson ring, `a` lies outside some maximal ideal `m`; then `A_m` is a localization of
`A[1/a]`. This is the algebraic form of Stacks, Lemma 37.22.8 (045U), over a field. -/
theorem Algebra.FiniteType.exists_isMaximal_isCohenMacaulay_localization
    (k : Type u) {A : Type u} [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ (m : Ideal A) (_ : m.IsMaximal),
      Module.IsCohenMacaulay (Localization.AtPrime m) (Localization.AtPrime m) := by
  obtain ⟨a, ha, hCM⟩ := exists_isCohenMacaulay_localization_away k (A := A)
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  -- As `A` is a Jacobson ring, the non-nilpotent `a` avoids some maximal ideal `m`.
  obtain ⟨m, hm, ham⟩ : ∃ m : Ideal A, m.IsMaximal ∧ a ∉ m := by
    by_contra! h
    refine ha ((Ideal.mem_radical_iff (I := ⊥)).mp ?_ |>.imp fun _ ↦ Ideal.mem_bot.mp)
    rw [← IsJacobsonRing.out this (Ideal.radical_isRadical ⊥)]
    exact Ideal.mem_sInf.mpr fun J hJ ↦ h J hJ.2
  -- `A_m` is the localization of the Cohen–Macaulay ring `A[1/a]` at the prime generated by `m`.
  have hd : Disjoint (Submonoid.powers a : Set A) m :=
    (Ideal.disjoint_powers_iff_notMem a hm.isPrime.isRadical).mpr ham
  let m' := m.map (algebraMap A (Localization.Away a))
  have : m'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ m hm.isPrime hd
  have hm' : m'.comap (algebraMap A (Localization.Away a)) = m :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a)
      hm.isPrime hd
  have : IsLocalization.AtPrime (Localization.AtPrime m') m := by
    have := IsLocalization.isLocalization_atPrime_localization_atPrime (Submonoid.powers a) m'
    convert this; exact hm'.symm
  exact ⟨m, hm, (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m')
    (Localization.AtPrime m)).toRingEquiv.isCohenMacaulay_self_iff.mp
    (hCM.isCohenMacaulay_localization m')⟩
