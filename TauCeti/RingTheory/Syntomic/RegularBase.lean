/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Syntomic.StandardSyntomic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.Presentation
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness

/-!
# Complete intersections over regular rings are syntomic

Let `R` be a regular ring, and let `A` be an `R`-algebra with a finite presentation by `n + c`
generators and `c` relations. If every fibre of `A` over `R` has dimension at most `n`, then `A` is
flat over `R`, and it is standard syntomic of relative dimension `n`. Thus the number of equations
and an upper bound for the dimension of the fibres are sufficient; flatness is a conclusion.

The proof localizes at a maximal ideal `q` of `A` over `p` in `R`. The prime `p` need not be
maximal. Krull's height theorem and the bound for the fibre give `ht q = ht p + n`. Hence the `c`
relations cut the dimension of the regular local ring of affine space by `c`, and `A_q` is
Cohen–Macaulay. The equality `dim A_q = dim R_p + n` then gives flatness by miracle flatness.

## Main results

* `Algebra.Presentation.isCohenMacaulay_localization_of_ringKrullDim_fiber_le`: the local rings at
  the maximal ideals are Cohen–Macaulay.
* `Algebra.Presentation.flat_of_ringKrullDim_fiber_le`: flatness.
* `Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le`: the
  algebra is standard syntomic.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*,
  arXiv:2009.06708, proof of Theorem 4.1.
* The Stacks Project, Lemma 10.128.1 (00R4).
-/

public section

open IsLocalRing

namespace Algebra.Presentation

variable {n : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι σ : Type*} [Finite ι] [Finite σ] (P : Presentation R A ι σ)

include P

/-- Over a regular ring, the local rings at the maximal ideals of a complete intersection with
fibres of the expected dimension are Cohen–Macaulay. -/
theorem isCohenMacaulay_localization_of_ringKrullDim_fiber_le [IsRegularRing R]
    (hP : Nat.card ι = n + Nat.card σ) (q : Ideal A) [q.IsMaximal]
    (hfib : ringKrullDim ((q.under R).Fiber A) ≤ n) :
    Module.IsCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  have : (q.under P.Ring).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ P.algebraMap_surjective
  have : IsRegularRing P.Ring := inferInstanceAs (IsRegularRing (MvPolynomial ι R))
  have hQ : (q.under P.Ring).height = (q.under R).height + Nat.card ι :=
    (MvPolynomial.height_eq_height_under_add_natCard (R := R) (q.under P.Ring)).trans
      (congrArg (fun I : Ideal R ↦ I.height + (Nat.card ι : ℕ∞))
        (Ideal.under_under (B := P.Ring) q))
  refine P.isCohenMacaulay_localization_of_height_add_natCard_eq q ?_
  rw [P.height_eq_height_under_add_of_isMaximal hP q hfib, hQ, hP, Nat.cast_add, add_assoc]

/-- **Flatness from the dimension of the fibres.** Let `R` be a regular ring, and let `A` be
presented over `R` by `n + c` generators and `c` relations. If every fibre of `A` over `R` has
dimension at most `n`, then `A` is flat over `R`. -/
theorem flat_of_ringKrullDim_fiber_le [IsRegularRing R] (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber A) ≤ n) : Module.Flat R A := by
  have := P.finitePresentation_of_isFinite
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  refine Module.flat_of_isLocalized_maximal A A (fun q _ ↦ Localization.AtPrime q)
    (fun q _ ↦ Algebra.linearMap A (Localization.AtPrime q)) fun q _ ↦ ?_
  let p := q.under R
  have : p.IsPrime := Ideal.IsPrime.under R q
  let B := Localization.AtPrime q
  let T := Localization.AtPrime p
  let : Algebra T B := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap T B) := Localization.isLocalHom_localRingHom p q _ _
  have hm : (maximalIdeal T).map (algebraMap T B) = p.map (algebraMap R B) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hflat : Module.Flat T B := by
    refine TauCeti.Algebra.flat_of_isCohenMacaulay
      (P.isCohenMacaulay_localization_of_ringKrullDim_fiber_le hP q (hfib p)) (le_antisymm
        TauCeti.ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal ?_)
    rw [hm, IsLocalization.AtPrime.ringKrullDim_eq_height q B,
      IsLocalization.AtPrime.ringKrullDim_eq_height p T,
      P.height_eq_height_under_add_of_isMaximal hP q (hfib p), WithBot.coe_add]
    exact add_le_add_right
      ((Ideal.ringKrullDim_localization_quotient_map_le_ringKrullDim_fiber p q).trans (hfib p)) _
  exact (Module.flat_iff_of_isLocalization T p.primeCompl B).mp hflat

/-- **A complete intersection with fibres of the expected dimension is syntomic.** Let `R` be a
regular ring, and let `A` be presented over `R` by `n + c` generators and `c` relations. If every
fibre of `A` over `R` has dimension at most `n`, then `A` is standard syntomic of relative
dimension `n` over `R`. -/
theorem isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le [IsRegularRing R]
    (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber A) ≤ n) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R A := by
  have := P.flat_of_ringKrullDim_fiber_le hP hfib
  refine P.isStandardSyntomicOfRelativeDimension hP fun p _ _ ↦ le_antisymm (hfib p) ?_
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (p.Fiber A)
  have hdim : (P.baseChange p.ResidueField).dimension = n := by
    simp [Algebra.Presentation.dimension, hP]
  have h := (P.baseChange p.ResidueField).dimension_le_height_of_isMaximal m
  rw [hdim] at h
  exact (WithBot.coe_le_coe.mpr h).trans Ideal.height_le_ringKrullDim_of_isPrime

end Algebra.Presentation
