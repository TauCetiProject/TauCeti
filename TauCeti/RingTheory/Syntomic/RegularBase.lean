/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Syntomic.StandardSyntomic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.Quotient
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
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

* `MvPolynomial.height_eq_height_under_add_natCard`: the height of a maximal ideal of `R[X_i]` is
  the height of its contraction to `R` plus the number of variables.
* `Algebra.Presentation.height_eq_height_under_add_of_isMaximal`: the corresponding formula for a
  complete intersection with fibres of the expected dimension.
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

/-- Let `R` be Noetherian. A maximal ideal of `R[X_i]` has height the height of its contraction to
`R` plus the number of variables. The contraction is prime, and it need not be maximal. -/
theorem MvPolynomial.height_eq_height_under_add_natCard {R ι : Type*} [CommRing R]
    [IsNoetherianRing R] [Finite ι] (Q : Ideal (MvPolynomial ι R)) [Q.IsMaximal] :
    Q.height = (Q.under R).height + Nat.card ι := by
  let p := Q.under R
  have : p.IsPrime := Ideal.IsPrime.under R Q
  let L := MvPolynomial ι (Localization.AtPrime p)
  let : Algebra (MvPolynomial ι R) L := MvPolynomial.algebraMvPolynomial
  let M : Submonoid (MvPolynomial ι R) := p.primeCompl.map C
  have : IsLocalization M L := MvPolynomial.isLocalization p.primeCompl _
  have hd : Disjoint (M : Set (MvPolynomial ι R)) Q := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨b, hb, rfl⟩ h
    exact hb h
  let Q' := Q.map (algebraMap _ L)
  have : Q'.IsMaximal := IsLocalization.isMaximal_of_isMaximal_disjoint M L Q hd
  have hQ : Q'.under (MvPolynomial ι R) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint M L inferInstance hd
  have hp : Q'.under (Localization.AtPrime p) = maximalIdeal (Localization.AtPrime p) := by
    refine (IsLocalization.map_under p.primeCompl _ _).symm.trans ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    congr 1
    ext r
    have h : algebraMap (MvPolynomial ι R) L (C r) = C (algebraMap R _ r) :=
      MvPolynomial.map_C _ _
    rw [Ideal.mem_under, Ideal.mem_under, MvPolynomial.algebraMap_eq, ← h, ← Ideal.mem_under, hQ]
    rfl
  have : Q'.LiesOver (maximalIdeal (Localization.AtPrime p)) := ⟨hp.symm⟩
  rw [← IsLocalization.height_map_of_disjoint (S := L) M Q hd,
    MvPolynomial.height_eq_height_add_natCard (maximalIdeal (Localization.AtPrime p)) Q',
    ← Localization.AtPrime.map_eq_maximalIdeal, IsLocalization.height_map_of_disjoint p.primeCompl p
      (Set.disjoint_left.mpr fun _ h h' ↦ h h')]

/-- For a prime `q` over `p`, the closed fibre of the local ring `S_q` has dimension at most the
dimension of the fibre ring over `p`. -/
theorem Ideal.ringKrullDim_localization_quotient_map_le_ringKrullDim_fiber {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] :
    ringKrullDim (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q))) ≤
      ringKrullDim (p.Fiber S) := by
  let B := Localization.AtPrime q
  let I := p.map (algebraMap R S)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mpr (Ideal.over_def q p).le
  have hI : I.map (algebraMap S B) = p.map (algebraMap R B) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let J := p.map (algebraMap R B)
  let g : S ⧸ I →+* B ⧸ J := Ideal.quotientMap J (algebraMap S B)
    (Ideal.map_le_iff_le_comap.mp hI.le)
  let : Algebra (S ⧸ I) (B ⧸ J) := g.toAlgebra
  let q' := q.map (Ideal.Quotient.mk I)
  have hq' : q'.comap (Ideal.Quotient.mk I) = q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left]
    exact hIq
  have : q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have hM : q.primeCompl.map (Ideal.Quotient.mk I) = q'.primeCompl := by
    have h := Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective q'
    simpa only [hq'] using h
  have hloc := IsLocalization.of_surjective (S := B) (S' := B ⧸ J) q.primeCompl
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective (RingHom.ext fun _ ↦ rfl)
    (by rw [Ideal.mk_ker, Ideal.mk_ker, hI])
  rw [hM] at hloc
  have : IsLocalization.AtPrime (B ⧸ J) q' := hloc
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q' (B ⧸ J)]
  exact Ideal.height_map_quotientMk_le_ringKrullDim_fiber p q

namespace Algebra.Presentation

variable {n : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι σ : Type*} [Finite ι] [Finite σ] (P : Presentation R A ι σ)

include P

/-- Let `A` be presented over a Noetherian ring `R` by `n + c` generators and `c` relations. Then
each maximal ideal of `A` has height at least the height of its contraction to `R` plus `n`. -/
theorem height_under_add_le_height_of_isMaximal [IsNoetherianRing R]
    (hP : Nat.card ι = n + Nat.card σ) (q : Ideal A) [q.IsMaximal] :
    (q.under R).height + n ≤ q.height := by
  have hφ := P.algebraMap_surjective
  let φ := algebraMap P.Ring A
  let Q := q.comap φ
  have : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφ
  have hQ : Q.height ≤ (Q.map (Ideal.Quotient.mk (RingHom.ker φ))).height + Nat.card σ := by
    have hle : Set.range P.relation ⊆ Q := by
      rintro _ ⟨i, rfl⟩
      simp [Q, φ, Generators.algebraMap_apply]
    have h := Ideal.height_le_height_add_encard_of_subset _ hle
    rw [P.span_range_relation_eq_ker] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ, ENat.card_eq_coe_natCard])
  have hq : (Q.map (Ideal.Quotient.mk (RingHom.ker φ))).height = q.height := by
    let e := RingHom.quotientKerEquivOfSurjective hφ
    have he : (e : _ →+* A).comp (Ideal.Quotient.mk (RingHom.ker φ)) = φ :=
      RingHom.ext fun x ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hφ x
    rw [← e.height_map, Ideal.map_map, he, Ideal.map_comap_of_surjective φ hφ]
  have hu : Q.under R = q.under R := by
    rw [Ideal.under_def, Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [hq, MvPolynomial.height_eq_height_under_add_natCard (R := R) Q, hu, hP, Nat.cast_add,
    ← add_assoc] at hQ
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp hQ

/-- Let `A` be presented over a Noetherian ring `R` by `n + c` generators and `c` relations, with
fibres of dimension at most `n`. Then each maximal ideal of `A` has height the height of its
contraction to `R` plus `n`. -/
theorem height_eq_height_under_add_of_isMaximal [IsNoetherianRing R]
    (hP : Nat.card ι = n + Nat.card σ) (q : Ideal A) [q.IsMaximal]
    (hfib : ringKrullDim ((q.under R).Fiber A) ≤ n) :
    q.height = (q.under R).height + n := by
  have := P.finitePresentation_of_isFinite
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  refine le_antisymm ?_ (P.height_under_add_le_height_of_isMaximal hP q)
  have h := (Ideal.height_le_height_add_ringKrullDim_fiber (q.under R) q).trans
    (add_le_add_right hfib _)
  exact_mod_cast h

/-- Over a regular ring, the local rings at the maximal ideals of a complete intersection with
fibres of the expected dimension are Cohen–Macaulay. -/
theorem isCohenMacaulay_localization_of_ringKrullDim_fiber_le [IsRegularRing R]
    (hP : Nat.card ι = n + Nat.card σ) (q : Ideal A) [q.IsMaximal]
    (hfib : ringKrullDim ((q.under R).Fiber A) ≤ n) :
    Module.IsCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let φ := algebraMap P.Ring A
  let Q := q.comap φ
  have : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ P.algebraMap_surjective
  let S := Localization.AtPrime Q
  let B := Localization.AtPrime q
  have hT : Q.primeCompl.map φ = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective _ P.algebraMap_surjective q
  have : IsLocalization (Q.primeCompl.map φ) B := by
    rw [hT]
    infer_instance
  let ψ : S →+* B := IsLocalization.map B φ (hT.symm ▸ Q.primeCompl.le_comap_map)
  let : Algebra S B := ψ.toAlgebra
  have hsurj : Function.Surjective (algebraMap S B) :=
    IsLocalization.map_surjective_of_surjective _ _ _ P.algebraMap_surjective
  let rs : List S := Finset.univ.toList.map (algebraMap P.Ring S ∘ P.relation)
  have hker : RingHom.ker (algebraMap S B) = Ideal.ofList rs := by
    rw [show algebraMap S B = ψ from rfl, IsLocalization.ker_map (S := S) B φ hT,
      show RingHom.ker φ = _ from P.span_range_relation_eq_ker.symm, Ideal.map_span]
    congr 1
    ext x
    simp [rs]
  have hu : Q.under R = q.under R := by
    rw [Ideal.under_def, Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  have : IsRegularRing P.Ring := inferInstanceAs (IsRegularRing (MvPolynomial ι R))
  apply Module.IsCohenMacaulay.of_surjective_of_ringKrullDim_add_length_eq
    TauCeti.IsRegularLocalRing.isCohenMacaulay hsurj rs hker
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q B,
    IsLocalization.AtPrime.ringKrullDim_eq_height Q S,
    P.height_eq_height_under_add_of_isMaximal hP q hfib,
    MvPolynomial.height_eq_height_under_add_natCard (R := R) Q, hu, hP]
  simp only [rs, List.length_map, Finset.length_toList, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  push_cast
  rw [add_assoc]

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
