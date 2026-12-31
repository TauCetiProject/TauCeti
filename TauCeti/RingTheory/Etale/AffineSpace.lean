/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.FieldTheory.FunctionField.AffineModel.Extension
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Radical.TwoPlaces
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Etale.Connected
import TauCeti.RingTheory.Idempotents.Connected.Components
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.RingTheory.Unramified.AdicCompletion
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# Finite étale covers of affine space

Over an algebraically closed field of characteristic zero, a connected finite étale cover
of the affine line is trivial (SGA 1, Exposé XIII, Corollary 2.12). As in
`TauCeti.RingTheory.Etale.LaurentPolynomial`, we read ramification on the generic fibre.
The two-place Hurwitz theorem forces total ramification above zero, where étaleness
forces the index to be one.

For `bijective_algebraMap_mvPolynomial_of_etale`, pull the cover back along the line from the
origin to the generic point over an algebraic closure of the function field. Even if this
pullback disconnects, splitting on the line gives a section. Its value at zero is rational
over the ground field, so uniqueness of lifts makes the entire section Galois invariant.
Evaluation at one then lands in the function field, and integral closedness puts its image
in the polynomial ring.
-/

public section

open Polynomial
open scoped TensorProduct

namespace TauCeti

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A connected finite étale algebra over the affine line over an algebraically closed
field of characteristic zero is isomorphic to the polynomial ring via its structure map. -/
theorem bijective_algebraMap_polynomial_of_etale (K A : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [CommRing A] [Algebra K[X] A] [Module.Finite K[X] A]
    [Algebra.Etale K[X] A] [ConnectedSpace (PrimeSpectrum A)] :
    Function.Bijective (algebraMap K[X] A) := by
  let F := RatFunc K
  let L := F ⊗[K[X]] A
  have : IsDomain A := Algebra.Etale.isDomain_of_connectedSpace K[X] A
  have : IsIntegrallyClosed A := Algebra.Etale.isIntegrallyClosed_of_connectedSpace K[X] A
  let _ : Field L := (Algebra.Etale.isField_tensorProduct_of_connectedSpace K[X] F A).toField
  have : IsFractionRing A L := Algebra.Etale.isFractionRing_tensorProduct_of_connectedSpace K[X] F A
  have : Algebra.IsIntegral K[X] A := Algebra.IsIntegral.of_finite K[X] A
  have : IsIntegralClosure A K[X] L := IsIntegralClosure.of_isIntegrallyClosed A K[X] L
  have : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain K[X] F L A
  have hunram (P : Place K L) (hP : P.restrict K F ≠ Place.infty K) :
      Place.ramificationIdx F P = 1 := by
    have hA := (P.forall_algebraMap_mem_integers_iff_restrict_ne_infty (A := A)).mpr hP
    rw [Place.ramificationIdx_eq_ramificationIdx_center (R := K[X]) K F P hA]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hex : IsIntegrallyClosedIn K L := isIntegrallyClosedIn_of_isAlgClosed
  have hne := Place.adicOfIrreducible_ne_infty (irreducible_X (R := K))
  obtain ⟨-, Q, -, hQ, -, he, -⟩ :=
    genus_eq_zero_and_unique_places_of_unramified_outside_pair (IsFunctionField.ratFunc K) hex
      (genus_ratFunc K) hne (by simp) (Place.degree_infty K)
      (fun P ↦ Place.isTame_of_charZero K F P) (fun P _ ↦ hunram P)
  have hdeg : Module.finrank F L = 1 :=
    he.symm.trans (hunram Q (((hQ Q).mpr rfl).symm ▸ hne))
  have : Module.Free K[X] A := Module.free_of_finite_type_torsion_free'
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    ((Module.finrank_baseChange (R := F) (S := K[X]) (M' := A)).symm.trans hdeg)

/-- Every finite étale cover of the affine line over an algebraically closed field of
characteristic zero splits, including covers with several connected components. -/
instance IsFiniteEtaleSplit.polynomial (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    IsFiniteEtaleSplit K[X] := by
  refine isFiniteEtaleSplit_iff_exists_section.mpr fun A _ _ _ _ _ ↦ ?_
  have : IsNoetherianRing A := IsNoetherianRing.of_finite K[X] A
  have : Finite (ConnectedComponents (PrimeSpectrum A)) :=
    finite_connectedComponents_of_noetherianSpace
  have : Nontrivial A := (FaithfulSMul.algebraMap_injective K[X] A).nontrivial
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  let I := PrimeSpectrum.connectedComponentsIdeal (ConnectedComponents.mk p)
  have : Module.Finite K[X] (A ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K[X] I).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.Etale K[X] (A ⧸ I) := by
    have heq := (PrimeSpectrum.connectedComponentsIdeal_mk p).trans
      (PrimeSpectrum.connectedComponentIdeal_eq_span p)
    have := Algebra.Etale.quotient_span_singleton (R := K[X])
      (PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent p).one_sub
    exact Algebra.Etale.of_equiv (Ideal.quotientEquivAlgOfEq K[X] heq.symm)
  let e := AlgEquiv.ofBijective (Algebra.ofId K[X] (A ⧸ I))
    (bijective_algebraMap_polynomial_of_etale K (A ⧸ I))
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K[X] I)⟩

/-- A lift of the generic line through the origin is fixed by every automorphism of the
coefficient field over the function field. The value at zero is rational over the ground field,
and formal unramifiedness gives uniqueness from that value. -/
private theorem genericLine_fixed {K F L σ A : Type*} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] [Field L] [Algebra F L] [CommRing A] [Algebra (MvPolynomial σ K) A]
    [Algebra.IsIntegral (MvPolynomial σ K) A] [Algebra.FormallyUnramified (MvPolynomial σ K) A]
    (v : σ → F) (g : A →+* L[X])
    (hg : g.comp (algebraMap (MvPolynomial σ K) A) =
      MvPolynomial.eval₂Hom (C.comp ((algebraMap F L).comp (algebraMap K F)))
        (fun i ↦ C (algebraMap F L (v i)) * X)) (τ : L ≃ₐ[F] L) :
    (mapRingHom τ.toRingHom).comp g = g := by
  let _ : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have hex : IsIntegrallyClosedIn K L := isIntegrallyClosedIn_of_isAlgClosed
  have hzero : (algebraMap K L).comp (MvPolynomial.eval (0 : σ → K)) =
      ((evalRingHom 0).comp g).comp (algebraMap (MvPolynomial σ K) A) := by
    rw [RingHom.comp_assoc, hg]
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [RingHom.algebraMap_toAlgebra]
  let I := RingHom.ker (evalRingHom (0 : L))
  have : IsHausdorff I L[X] := .of_isDomain _ (RingHom.ker_ne_top _)
  refine Algebra.FormallyUnramified.ringHom_ext (R := MvPolynomial σ K) (K := I) ?_ ?_
  · rw [RingHom.comp_assoc, hg]
    apply MvPolynomial.ringHom_ext <;> intro <;> simp
  · intro a
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
      (IsIntegral.map_of_comp_eq _ _ hzero (Algebra.IsIntegral.isIntegral a))
    have hc' : eval 0 (g a) = algebraMap F L (algebraMap K F c) := hc.symm
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    simp [hc']

/-- **Triviality of connected finite étale covers of affine space** over an algebraically
closed field of characteristic zero. The variables may be indexed by any type.
For a nonzero algebra, `connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one`
expresses connectedness as the absence of nontrivial idempotents. -/
theorem bijective_algebraMap_mvPolynomial_of_etale (K σ A : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [CommRing A] [Algebra (MvPolynomial σ K) A] [Module.Finite (MvPolynomial σ K) A]
    [Algebra.Etale (MvPolynomial σ K) A] [ConnectedSpace (PrimeSpectrum A)] :
    Function.Bijective (algebraMap (MvPolynomial σ K) A) := by
  let R := MvPolynomial σ K
  let F := FractionRing R
  let L := AlgebraicClosure F
  have : IsDomain A := Algebra.Etale.isDomain_of_connectedSpace R A
  -- Lift the line t ↦ (t Xᵢ) over the algebraic closure of the function field.
  let v (i : σ) := algebraMap R F (MvPolynomial.X i)
  let line : R →+* L[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap F L).comp (algebraMap K F)))
      (fun i ↦ C (algebraMap F L (v i)) * X)
  let _ := line.toAlgebra
  obtain ⟨g⟩ := IsFiniteEtaleSplit.nonempty_algHom (R := R) L[X] A
  have hg : g.toRingHom.comp (algebraMap R A) = line := g.comp_algebraMap
  let f := (evalRingHom 1).comp g.toRingHom
  have hf : f.comp (algebraMap R A) = (algebraMap F L).comp (algebraMap R F) := by
    dsimp only [f]
    rw [RingHom.comp_assoc, hg]
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [line, R, IsScalarTower.algebraMap_apply K R F]
    · intro i
      simp [line, v]
  let _ := f.toAlgebra
  have : IsScalarTower R A L := .of_algebraMap_eq' hf.symm
  have hinj : Function.Injective (algebraMap R L) :=
    (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  refine ⟨FaithfulSMul.algebraMap_injective R A, ?_⟩
  intro a
  -- Descend the endpoint at t = 1, first to F by Galois invariance and then to R.
  have hmem : f a ∈ Set.range (algebraMap F L) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
    have he : (g a).map τ.toRingHom = g a :=
      DFunLike.congr_fun (genericLine_fixed v g.toRingHom hg τ) a
    simpa [f] using congrArg (eval 1) he
  obtain ⟨x, hx⟩ := hmem
  have hint : IsIntegral R x := by
    rw [← isIntegral_algebraMap_iff (B := L), hx]
    exact (Algebra.IsIntegral.isIntegral (R := R) a).map (IsScalarTower.toAlgHom R A L)
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨r, Algebra.IsAlgebraic.injective_tower_top A hinj
    ((DFunLike.congr_fun hf r).trans hx)⟩

end TauCeti
