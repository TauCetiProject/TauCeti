/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Fiber.CohenMacaulay
import TauCeti.RingTheory.CohenMacaulay.FiniteType
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
import TauCeti.RingTheory.QuasiFinite.Fiber

/-!
# Quasi-finite slices of a flat finitely presented algebra over every point of its image

Let `B` be a flat finitely presented `A`-algebra and `p` a prime of `A` in the image of
`Spec B → Spec A`. This file finds a flat finitely presented `A`-algebra `C`, an `A`-algebra map
`B → C` and a prime `Q` of `C` over `p` at which `C` is quasi-finite over `A`
(`Ideal.exists_algHom_quasiFiniteAt_under_eq`). Geometrically, `Spec C → Spec B → Spec A` is a
flat, locally finitely presented morphism, quasi-finite at a point over `p`, which factors through
`Spec B`: the affine form of Stacks, Lemma 37.23.6 (0571).

The fibre ring `κ(p) ⊗[A] B` is a nonzero finitely generated algebra over the field `κ(p)`, so it
has a maximal ideal at which it is Cohen–Macaulay
(`Algebra.FiniteType.exists_isMaximal_isCohenMacaulay_localization`). The prime `q` of `B` below it
is a closed point of its fibre (`Ideal.eq_of_le_of_under_eq_of_isMaximal_fiber`), whose fibre local
ring `B_q ⧸ p B_q` is that Cohen–Macaulay local ring (`Ideal.Fiber.algEquivAux₂`). Slicing `B` at
`q` (`Ideal.exists_algHom_quasiFiniteAt`, Stacks, Lemma 37.23.5 (0570)) gives `C`.

## Main results

* `Ideal.exists_algHom_quasiFiniteAt_under_eq`: a flat finitely presented algebra admits, over
  every prime in its image, a flat finitely presented algebra over it which is quasi-finite at
  some prime over that point.

## References

* [Stacks Project, Lemma 37.23.5](https://stacks.math.columbia.edu/tag/0570)
* [Stacks Project, Lemma 37.23.6](https://stacks.math.columbia.edu/tag/0571)
* [Stacks Project, Lemma 37.22.8](https://stacks.math.columbia.edu/tag/045U)
-/

public section

universe u v

namespace Ideal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- **A quasi-finite slice over every point of the image** (Stacks, Lemma 37.23.6 (0571), on
affine pieces). Let `B` be a flat finitely presented `A`-algebra and `q₀` a prime of `B`. Then
there are a flat finitely presented `A`-algebra `C`, an `A`-algebra map `B → C` and a prime `Q`
of `C` lying over the same prime of `A` as `q₀`, such that `C` is quasi-finite over `A` at `Q`.
The slice is taken at a closed point of the fibre at which the fibre is Cohen–Macaulay, which need
not be `q₀`. -/
@[stacks 0571 "affine form"]
theorem exists_algHom_quasiFiniteAt_under_eq [Module.Flat A B] [Algebra.FinitePresentation A B]
    (q₀ : Ideal B) [q₀.IsPrime] :
    ∃ (C : Type v) (_ : CommRing C) (_ : Algebra A C) (_ : B →ₐ[A] C) (Q : Ideal C)
      (_ : Q.IsPrime), Q.under A = q₀.under A ∧ Module.Flat A C ∧
        Algebra.FinitePresentation A C ∧ Algebra.QuasiFiniteAt A Q := by
  set p := q₀.under A
  -- The fibre ring `κ(p) ⊗[A] B` is nonzero, as `q₀` lies over `p`.
  have : q₀.LiesOver p := ⟨rfl⟩
  obtain ⟨Q₀, hQ₀, -⟩ := exists_isPrime_comap_includeRight_eq p q₀
  have : Nontrivial (p.Fiber B) := PrimeSpectrum.nontrivial ⟨Q₀, hQ₀⟩
  obtain ⟨M, hM, hCM⟩ :=
    Algebra.FiniteType.exists_isMaximal_isCohenMacaulay_localization p.ResidueField (A := p.Fiber B)
  -- The prime `q` of `B` below `M` is a closed point of the fibre over `p`.
  let q : Ideal B := M.comap (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)
  have hq : q.LiesOver p :=
    ((PrimeSpectrum.primesOverOrderIsoFiber A B p).symm ⟨M, hM.isPrime⟩).property.2
  have hqp : q.under A = p := hq.over.symm
  -- Its fibre local ring `B_q ⧸ p B_q` is the Cohen–Macaulay local ring of `κ(p) ⊗[A] B` at `M`.
  have hCM' : Module.IsCohenMacaulay
      (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))
      (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q))) := by
    refine ((Fiber.algEquivAux₂ p M).toRingEquiv.trans
      (quotEquivOfEq ?_)).isCohenMacaulay_self_iff.mp hCM
    rw [map_map, ← IsScalarTower.algebraMap_eq, hqp]
  obtain ⟨C, _, _, φ, Q, _, hQ, -, hflat, hfp, hqf⟩ := exists_algHom_quasiFiniteAt q hCM'
    fun q' _ hle h ↦ eq_of_le_of_under_eq_of_isMaximal_fiber p M rfl hle h
  refine ⟨C, _, _, φ, Q, ‹_›, ?_, hflat, hfp, hqf⟩
  rw [← hqp, ← hQ, under, under, comap_comap, AlgHom.toRingHom_eq_coe, φ.comp_algebraMap]

end Ideal
