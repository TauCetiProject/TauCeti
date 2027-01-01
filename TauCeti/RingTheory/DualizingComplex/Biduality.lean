/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DualizingComplex
public import TauCeti.Algebra.Homology.ModuleCat.PseudoCoherent

import TauCeti.Algebra.Homology.LinearHomComplex.DoubleHom.QuasiIso

/-!
# Biduality for dualizing complexes

Let `A` be a commutative ring and `ω` a dualizing complex for `A` (`TauCeti.DualizingComplex`).
The biduality map `K ⟶ RHom_A(RHom_A(K, ω), ω)` of `TauCeti.derivedBidual` is an isomorphism for
every pseudo-coherent object `K` of `D(A)` (`TauCeti.DualizingComplex.biduality`), that is, for
every `K` represented by a bounded above complex of finite free modules
(`TauCeti.DerivedDeRham.IsPseudoCoherent`). Over a Noetherian ring these are the objects with
bounded above cohomology and finite cohomology modules
(`TauCeti.DualizingComplex.isIso_derivedBidual_app_of_isLE`); in particular biduality holds on
`D^b_Coh(A)`. This is the pseudo-coherent case of Stacks, Lemma 47.15.3 (0A7D), which over a
Noetherian ring is its case `D^-_Coh(A)`; the lemma itself also covers `D^+_Coh(A)` and shows that
the duality functor is an anti-equivalence of `D_Coh(A)`, which is not proved here.

Only two of the three conditions defining a dualizing complex are used: finite injective
dimension and the homothety isomorphism `A ≅ RHom_A(ω, ω)`
(`TauCeti.isIso_derivedBidual_app_of_isPseudoCoherent`); the finiteness of the cohomology of `ω`
is not needed. Represent `ω` by a bounded complex `J` of injectives, which is K-injective and
hence homotopy equivalent to the K-injective replacement of `ω`, and `K` by a bounded above
complex `P` of finite free modules. On these models the biduality map is the signed evaluation
`P ⟶ Hom(Hom(P, J), J)` (`TauCeti.isIso_derivedBidual_app_Qh_iff`), and the homothety is a
quasi-isomorphism `A[0] ⟶ Hom(J, J)`, since biduality holds at `A[0]`
(`TauCeti.isIso_derivedBidual_app_singleFunctor_iff`). The signed evaluation is then a
quasi-isomorphism by `CochainComplex.quasiIso_linearHomComplexEval_of_finite_free`.

## References

* [Stacks Project, Lemma 47.15.3 (0A7D)](https://stacks.math.columbia.edu/tag/0A7D).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Opposite TauCeti.DerivedDeRham

namespace TauCeti

universe v u

variable {A : Type u} [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]

/-- **Biduality for pseudo-coherent objects.** If `ω` has finite injective dimension and its
homothety map `A ⟶ RHom_A(ω, ω)` is an isomorphism, then the biduality map
`K ⟶ RHom_A(RHom_A(K, ω), ω)` is an isomorphism for every pseudo-coherent object `K` of `D(A)`. -/
theorem isIso_derivedBidual_app_of_isPseudoCoherent {ω : DerivedCategory (ModuleCat.{u} A)}
    (hω : ω.HasFiniteInjectiveDimension) (hhom : IsIso (derivedHomothety A ω))
    {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsPseudoCoherent A K) :
    IsIso ((derivedBidual A ω).app K) := by
  obtain ⟨J, a, b, ha, hb, hJ, ⟨e⟩⟩ := (hasFiniteInjectiveDimension_def ω).1 hω
  obtain ⟨P, -, -, hterms, ⟨eP⟩⟩ := (isPseudoCoherent_iff K).1 hK
  -- The bounded complex of injectives `J` is K-injective, so it is homotopy equivalent to the
  -- K-injective replacement of `ω`, on which the biduality map is computed.
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J a
  obtain ⟨g, hg⟩ := CochainComplex.IsKInjective.Q_map_surjective J
    ((kInjectiveReplacement (ModuleCat.{u} A)).obj ω).as
    (e.hom ≫ (QObjKInjectiveReplacementIso ω).inv)
  have : QuasiIso g := by
    rw [← isIso_Q_map_iff_quasiIso, hg]
    infer_instance
  obtain ⟨e', -⟩ := CochainComplex.IsKInjective.exists_homotopyEquiv (𝟙 J) g
  have : IsIso ((HomotopyCategory.quotient _ _).map e'.hom) :=
    (HomotopyCategory.isoOfHomotopyEquiv e').isIso_hom
  -- The homothety of `J` is a quasi-isomorphism, since biduality holds at `A[0]`.
  let e₀ : (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ≅
      Qh.obj ((HomotopyCategory.quotient _ _).obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))) :=
    (singleFunctorIsoCompQ _ 0).app (ModuleCat.of A A) ≪≫ (quotientCompQhIso _).symm.app _
  have hunit : QuasiIso (linearHomComplexUnit A J) := by
    rw [← CochainComplex.quasiIso_linearHomComplexEval_singleFunctor_zero_iff,
      CochainComplex.quasiIso_linearHomComplexEval_iff_of_isIso e'.hom,
      ← isIso_derivedBidual_app_Qh_iff, ← NatTrans.isIso_app_iff_of_iso _ e₀,
      isIso_derivedBidual_app_singleFunctor_iff]
    exact hhom
  let eK : K ≅ Qh.obj ((HomotopyCategory.quotient _ _).obj P) :=
    eP.symm ≪≫ (quotientCompQhIso _).symm.app P
  rw [NatTrans.isIso_app_iff_of_iso _ eK, isIso_derivedBidual_app_Qh_iff,
    ← CochainComplex.quasiIso_linearHomComplexEval_iff_of_isIso e'.hom]
  exact CochainComplex.quasiIso_linearHomComplexEval_of_finite_free hunit a b P hterms

namespace DualizingComplex

variable {ω : DerivedCategory (ModuleCat.{u} A)}

/-- For a dualizing complex `ω`, the biduality map `K ⟶ RHom_A(RHom_A(K, ω), ω)` is an
isomorphism for every pseudo-coherent object `K` of `D(A)`. -/
theorem isIso_derivedBidual_app (h : DualizingComplex A ω) {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : IsPseudoCoherent A K) : IsIso ((derivedBidual A ω).app K) :=
  isIso_derivedBidual_app_of_isPseudoCoherent h.hasFiniteInjectiveDimension
    h.isIso_derivedHomothety hK

/-- **Biduality** (the pseudo-coherent case of Stacks, Lemma 47.15.3 (0A7D)). For a dualizing
complex `ω`, every pseudo-coherent object `K` of `D(A)` is isomorphic to its double dual
`RHom_A(RHom_A(K, ω), ω)`, by the biduality map. -/
def biduality (h : DualizingComplex A ω) {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : IsPseudoCoherent A K) :
    K ≅ (derivedDual A ω).obj (op ((derivedDual A ω).obj (op K))) :=
  have := h.isIso_derivedBidual_app hK
  asIso ((derivedBidual A ω).app K)

/-- The biduality isomorphism is the biduality map. -/
@[simp]
lemma biduality_hom (h : DualizingComplex A ω) {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : IsPseudoCoherent A K) : (h.biduality hK).hom = (derivedBidual A ω).app K :=
  (rfl)

/-- **Biduality over a Noetherian ring.** For a dualizing complex `ω` over a Noetherian ring `A`,
the biduality map `K ⟶ RHom_A(RHom_A(K, ω), ω)` is an isomorphism for every `K` with bounded
above cohomology and finite cohomology modules, in particular for every `K` in `D^b_Coh(A)`. -/
theorem isIso_derivedBidual_app_of_isLE [IsNoetherianRing A] (h : DualizingComplex A ω)
    {K : DerivedCategory (ModuleCat.{u} A)} (b : ℤ) [K.IsLE b]
    (hK : ∀ i, Module.Finite A ((homologyFunctor (ModuleCat.{u} A) i).obj K)) :
    IsIso ((derivedBidual A ω).app K) :=
  h.isIso_derivedBidual_app ((isPseudoCoherent_iff_boundedAbove_finite_homology K).2 ⟨⟨b, ‹_›⟩, hK⟩)

end DualizingComplex

end TauCeti
