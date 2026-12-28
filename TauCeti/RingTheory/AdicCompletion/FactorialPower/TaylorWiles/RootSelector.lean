/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.FactorialPower.RootSelector
public import TauCeti.RingTheory.AdicCompletion.FactorialPower.TaylorWiles
import Mathlib.Algebra.GroupWithZero.Idempotent
import TauCeti.LinearAlgebra.End.CompositionRange
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Root selectors for Taylor–Wiles projectors

When each Taylor–Wiles polynomial isolates a specified residual eigenvalue, the
Taylor–Wiles projector is the product of the corresponding root selectors. On a
module killed by a power of the coefficient ideal, the residual root condition is
only needed on the support of the module. The image is the simultaneous maximal
generalized eigenspace. These identifications allow repeated unselected
roots and generalized eigenvectors in the selected summand.
-/

public section

open Module Polynomial

namespace Ideal

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R}
  [IsAdicComplete I S] [∀ k, Finite (S ⧸ (I ^ k • (⊤ : Submodule R S)))]
  {Q : Finset ι} {q : ι → R[X]} {V : ι → S} {a : ι → R}

private theorem isIdempotentElem_prod_rootSelector :
    IsIdempotentElem (∏ x ∈ Q, I.rootSelector (V x) (a x)) := by
  rw [isIdempotentElem_iff, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ (isIdempotentElem_rootSelector (V x) (a x)).eq

private theorem quotient_mk_taylorWilesProjector_eq_prod_rootSelector
    (𝔪 : Ideal S) [h𝔪 : 𝔪.IsMaximal]
    (hsimple : ∀ x ∈ Q, IsUnit (algebraMap R S ((q x).eval (a x))))
    (hroot : ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔪) :
    Quotient.mk 𝔪 (I.taylorWilesProjector Q q V) =
      Quotient.mk 𝔪 (∏ x ∈ Q, I.rootSelector (V x) (a x)) := by
  classical
  have hI := IsAdicComplete.map_le_of_isMaximal I 𝔪
  rw [map_prod]
  have hiff := Quotient.mk_taylorWilesProjector_eq_one_iff_of_mem 𝔪 hI a hroot
    fun x hx hm ↦ h𝔪.ne_top (eq_top_of_isUnit_mem _ hm (hsimple x hx))
  by_cases hall : ∀ x ∈ Q, V x - algebraMap R S (a x) ∈ 𝔪
  · rw [hiff.mpr hall]
    exact (Finset.prod_eq_one fun x hx ↦ by
      rw [Quotient.mk_rootSelector 𝔪 hI, ite_eq_left (hall x hx)]).symm
  · have hzero := (IsIdempotentElem.iff_eq_zero_or_one.mp
      ((isIdempotentElem_taylorWilesProjector (I := I)).map (Quotient.mk 𝔪))).resolve_right
        (fun h ↦ hall (hiff.mp h))
    obtain ⟨x, hx, hx'⟩ := not_forall₂.mp hall
    rw [hzero]
    exact (Finset.prod_eq_zero hx (by rw [Quotient.mk_rootSelector 𝔪 hI, ite_eq_right hx'])).symm

/-- If each `q x` takes a unit value at `a x` in `S` and each `V x` satisfies
`(X - C (a x)) * q x` modulo every maximal ideal in the support of `M`, the Taylor–Wiles
projector acts on `M` as the product of the selectors for the specified roots. -/
theorem taylorWilesProjector_smul_eq_prod_rootSelector_smul
    {M : Type*} [AddCommMonoid M] [Module S M]
    (hsimple : ∀ x ∈ Q, IsUnit (algebraMap R S ((q x).eval (a x))))
    (hroot : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal], Nontrivial (LocalizedModule 𝔪.primeCompl M) →
      ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔪)
    (m : M) :
    I.taylorWilesProjector Q q V • m = (∏ x ∈ Q, I.rootSelector (V x) (a x)) • m := by
  refine Module.eq_of_localization_maximal _
    (fun (𝔪 : Ideal S) _ ↦ LocalizedModule.mkLinearMap 𝔪.primeCompl M) _ _ ?_
  intro 𝔪 _
  simp only [LocalizedModule.mkLinearMap_apply, ← LocalizedModule.smul'_mk]
  rcases subsingleton_or_nontrivial (LocalizedModule 𝔪.primeCompl M) with hzero | hnonzero
  · exact Subsingleton.elim _ _
  have hres := quotient_mk_taylorWilesProjector_eq_prod_rootSelector (I := I) 𝔪 hsimple
    (hroot 𝔪 hnonzero)
  have hmem : I.taylorWilesProjector Q q V ∈ 𝔪 ↔
      (∏ x ∈ Q, I.rootSelector (V x) (a x)) ∈ 𝔪 := by
    rw [← Quotient.eq_zero_iff_mem, ← Quotient.eq_zero_iff_mem, hres]
  have hprod : IsIdempotentElem (∏ x ∈ Q, I.rootSelector (V x) (a x)) :=
    isIdempotentElem_prod_rootSelector
  by_cases h : I.taylorWilesProjector Q q V ∈ 𝔪
  · rw [isIdempotentElem_taylorWilesProjector.smul_localizedModule_primeCompl_eq_zero 𝔪 h,
      hprod.smul_localizedModule_primeCompl_eq_zero 𝔪 (hmem.mp h)]
  · rw [isIdempotentElem_taylorWilesProjector.smul_localizedModule_eq_self h,
      hprod.smul_localizedModule_eq_self (hmem.not.mp h)]

/-- If each `V x` satisfies the polynomial `(X - C (a x)) * q x` modulo every maximal
ideal, and `q x` takes a unit value at `a x` in `S`, the Taylor–Wiles projector is the product
of the selectors for the specified roots. -/
theorem taylorWilesProjector_eq_prod_rootSelector
    (hsimple : ∀ x ∈ Q, IsUnit (algebraMap R S ((q x).eval (a x))))
    (hroot : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal], ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔪) :
    I.taylorWilesProjector Q q V = ∏ x ∈ Q, I.rootSelector (V x) (a x) := by
  simpa only [smul_eq_mul, mul_one] using
    taylorWilesProjector_smul_eq_prod_rootSelector_smul (I := I) hsimple
      (fun 𝔪 _ _ ↦ hroot 𝔪) (1 : S)

variable {M : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- On a module killed by a power of `I`, the image of the Taylor–Wiles projector is the
intersection of the maximal generalized eigenspaces for the selected roots. Each `q x` must
take a unit value at `a x` in `S`, and each `V x` must satisfy `(X - C (a x)) * q x` modulo
every maximal ideal where the localized module is nonzero. -/
theorem range_lsmul_taylorWilesProjector
    {k : ℕ} (hM : IsTorsionBySet R M (I ^ k : Ideal R))
    (hsimple : ∀ x ∈ Q, IsUnit (algebraMap R S ((q x).eval (a x))))
    (hroot : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal], Nontrivial (LocalizedModule 𝔪.primeCompl M) →
      ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔪) :
    LinearMap.range (Algebra.lsmul R R M (I.taylorWilesProjector Q q V)) =
      ⨅ x ∈ Q, (Algebra.lsmul R R M (V x)).maxGenEigenspace (a x) := by
  classical
  let e (x : ι) := I.rootSelector (V x) (a x)
  have heq : Algebra.lsmul R R M (I.taylorWilesProjector Q q V) =
      Algebra.lsmul R R M (∏ x ∈ Q, e x) := by
    ext m
    simpa only [Algebra.lsmul_apply, e] using
      taylorWilesProjector_smul_eq_prod_rootSelector_smul (I := I) hsimple hroot m
  rw [heq, ← Q.prod_map_toList e, map_list_prod, List.map_map]
  rw [Q.toList.range_map_prod_eq_iInf_range (Algebra.lsmul R R M ∘ e)
      (List.pairwise_of_forall (fun i j ↦ (Commute.all (e i) (e j)).map (Algebra.lsmul R R M)))
      (fun i _ ↦ (LinearMap.IsIdempotentElem.isCompl
        ((isIdempotentElem_rootSelector (I := I) (V i) (a i)).map (Algebra.lsmul R R M))).symm)]
  simp only [Function.comp_apply, Finset.mem_toList, e, range_lsmul_rootSelector hM]

end Ideal
