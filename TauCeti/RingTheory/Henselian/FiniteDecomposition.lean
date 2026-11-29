/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Strict

import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# Finite algebras over henselian local rings

The idempotents selecting individual components of the reduced closed fibre lift to a
complete family of orthogonal idempotents of the algebra. The resulting factors are
henselian local, and strictly henselian if the base is strictly henselian. For the zero
algebra the family of factors is empty.

## Main declarations

* TauCeti.HenselianLocalRing.exists_algEquiv_pi_henselianLocalRing gives the product decomposition.
* TauCeti.HenselianLocalRing.exists_algEquiv_pi_strictlyHenselianLocalRing gives the same
  decomposition with strictly henselian factors over a strictly henselian base.

## References

* [Stacks Project, Lemma 59.32.5](https://stacks.math.columbia.edu/tag/03QJ)
-/

public section

open IsLocalRing

namespace TauCeti.HenselianLocalRing

universe u v

variable {R : Type u} [CommRing R]
variable (S : Type v) [CommRing S]

section Henselian

variable [HenselianLocalRing R] [Algebra R S]

private lemma isArtinianRing_quotient_radical [Module.Finite R S] :
    IsArtinianRing (S ⧸ ((maximalIdeal R).map (algebraMap R S)).radical) := by
  let J := (maximalIdeal R).map (algebraMap R S)
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ J) := .of_restrictScalars_finite R _ _
  have : IsArtinianRing (S ⧸ J) := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) _
  exact (Ideal.Quotient.factor_surjective (Ideal.le_radical (I := J))).isArtinianRing

private lemma quotient_complement_mk_apply {e : S} :
    Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton (1 - e)))
  rw [map_sub, map_one] at h
  exact (sub_eq_zero.mp h).symm

private lemma factor_idempotents {I : Ideal S} [HenselianRing S I]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K : ι → Type v} [∀ i, CommRing (K i)] [∀ i, IsDomain (K i)]
    (E : (S ⧸ I) ≃+* ∀ i, K i) (f : ι → S) (hf : CompleteOrthogonalIdempotents f)
    (hE : ∀ i, E (Ideal.Quotient.mk I (f i)) = Pi.single i 1) (i : ι) :
    let T := S ⧸ Ideal.span {1 - f i}
    Nontrivial T ∧ ∀ t : T, IsIdempotentElem t → t = 0 ∨ t = 1 := by
  let T (j : ι) := S ⧸ Ideal.span {1 - f j}
  let q (j : ι) : S →+* T j := Ideal.Quotient.mk _
  let F : S ≃+* ∀ j, T j := RingEquiv.ofBijective (RingHom.pi q) hf.bijective_pi
  let π : S →+* ∀ j, K j := E.toRingHom.comp (Ideal.Quotient.mk I)
  have hπ (j : ι) : π (f j) = Pi.single j 1 := hE j
  have hker (j : ι) : Ideal.span {1 - f j} ≤ RingHom.ker ((Pi.evalRingHom K j).comp π) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [hπ]
  -- The residue-field projection of each coordinate factors through the lifted quotient.
  let ρ (j : ι) : T j →+* K j := Ideal.Quotient.lift _ _ (hker j)
  have hρ (s : S) (j : ι) : ρ j (q j s) = π s j := rfl
  refine ⟨(ρ i).domain_nontrivial, fun t ht ↦ ?_⟩
  -- View a factor idempotent as an idempotent of the whole algebra supported at that coordinate.
  let s := F.symm (Pi.single i t)
  have hs : F s = Pi.single i t := F.apply_symm_apply _
  have hSingle : IsIdempotentElem (Pi.single i t : ∀ j, T j) := by
    rw [IsIdempotentElem, ← Pi.single_mul, ht.eq]
  have hsIdem : IsIdempotentElem s := hSingle.map F.symm
  have hcoord (j : ι) : π s j = ρ j ((Pi.single i t) j) := by
    rw [← hρ, ← hs]
    rfl
  have hother (j : ι) (hji : j ≠ i) : π s j = 0 := by
    rw [hcoord, Pi.single_eq_of_ne hji, map_zero]
  -- Equality in the reduced closed fibre detects equality of these idempotents.
  have hlift (r : S) (hr : IsIdempotentElem r) (h : π s = π r) : s = r :=
    Ideal.injOn_quotient_mk_isIdempotentElem HenselianRing.jac hsIdem hr (E.injective h)
  have hq : q i s = t := by
    change F s i = t
    rw [hs, Pi.single_eq_same]
  have hsi : IsIdempotentElem (π s i) := (hsIdem.map π).map (Pi.evalRingHom K i)
  rcases hsi.eq_zero_or_one with hzero | hone
  · left
    have he : π s = π 0 := by
      ext j
      by_cases hj : j = i
      · subst j
        simpa using hzero
      · simpa using hother j hj
    rw [← hq, hlift _ .zero he, map_zero]
  · right
    have he : π s = π (f i) := by
      rw [hπ]
      ext j
      by_cases hj : j = i
      · subst j
        simpa using hone
      · simpa [Pi.single_eq_of_ne hj] using hother j hj
    rw [← hq, hlift _ (hf.idem i) he]
    exact quotient_complement_mk_apply S

/-- A finite algebra over a henselian local ring is a finite product of henselian local
quotients. The decomposition is an isomorphism of algebras over the original base. -/
@[stacks 03QJ]
theorem exists_algEquiv_pi_henselianLocalRing [Module.Finite R S] :
    ∃ (ι : Type v) (_ : Finite ι) (J : ι → Ideal S),
      (∀ i, HenselianLocalRing (S ⧸ J i)) ∧ Nonempty (S ≃ₐ[R] ∀ i, S ⧸ J i) := by
  classical
  let I := ((maximalIdeal R).map (algebraMap R S)).radical
  have : HenselianRing S I := (Ideal.henselianRing_radical_iff).mpr inferInstance
  have : IsArtinianRing (S ⧸ I) := isArtinianRing_quotient_radical S
  have : IsReduced (S ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 (Ideal.radical_isRadical _)
  let ι := MaximalSpectrum (S ⧸ I)
  let : Fintype ι := Fintype.ofFinite ι
  let K (i : ι) := (S ⧸ I) ⧸ i.asIdeal
  let (i : ι) : Field (K i) := Ideal.Quotient.field i.asIdeal
  let E : (S ⧸ I) ≃+* ∀ i, K i := (IsArtinianRing.equivPi (S ⧸ I)).toRingEquiv
  let e (i : ι) := E.symm (Pi.single i 1)
  have he : CompleteOrthogonalIdempotents e :=
    (CompleteOrthogonalIdempotents.single (R := K)).map E.symm.toRingHom
  obtain ⟨f, ⟨hf, hfe⟩, -⟩ := he.existsUnique_lift_of_henselianRing
  let J (i : ι) : Ideal S := Ideal.span {1 - f i}
  let F : S ≃+* ∀ i, S ⧸ J i := RingEquiv.ofBijective _ hf.bijective_pi
  refine ⟨ι, inferInstance, J, ?_, ⟨{ F with commutes' := fun _ ↦ rfl }⟩⟩
  intro i
  have hE (j : ι) : E (Ideal.Quotient.mk I (f j)) = Pi.single j 1 := by
    rw [hfe, E.apply_symm_apply]
  obtain ⟨hNontriv, hIdem⟩ := factor_idempotents S E f hf hE i
  have : IsLocalRing (S ⧸ J i) :=
    TauCeti.isLocalRing_of_isIntegral_of_forall_isIdempotentElem R (S ⧸ J i) hIdem
  exact TauCeti.HenselianLocalRing.of_isIntegral R (S ⧸ J i)

end Henselian

/-- The factors of a finite algebra over a strictly henselian local ring can be chosen
strictly henselian. -/
theorem exists_algEquiv_pi_strictlyHenselianLocalRing [IsStrictlyHenselianLocalRing R]
    [Algebra R S] [Module.Finite R S] :
    ∃ (ι : Type v) (_ : Finite ι) (J : ι → Ideal S),
      (∀ i, IsStrictlyHenselianLocalRing (S ⧸ J i)) ∧
        Nonempty (S ≃ₐ[R] ∀ i, S ⧸ J i) := by
  obtain ⟨ι, hι, J, hJ, e⟩ := exists_algEquiv_pi_henselianLocalRing (R := R) S
  refine ⟨ι, hι, J, fun i ↦ ?_, e⟩
  have := hJ i
  exact IsStrictlyHenselianLocalRing.of_isIntegral R (S ⧸ J i)

end TauCeti.HenselianLocalRing
