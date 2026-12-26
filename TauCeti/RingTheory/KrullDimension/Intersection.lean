/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KrullDimension.Presentation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Data.ENat.Lattice
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Kaehler.Diagonal
import TauCeti.RingTheory.Spectrum.Prime.Irreducible
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.RingTheory.TensorProduct.Quotient
import TauCeti.Topology.Irreducible
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# The affine dimension theorem for intersections

For irreducible closed subsets `Y` and `Z` of affine `n`-space, every irreducible component `C`
of their intersection satisfies `dim Y + dim Z ≤ dim C + n`. Over an algebraically closed
field, the product is irreducible and the diagonal cuts out the intersection by `n` equations.
Over an arbitrary field we lift the component and both factors to an algebraic closure.
Integrality preserves dimensions and flatness lets us choose both lifts through the
given component.

The diagonal equations come from `KaehlerDifferential.ideal_eq_span_of_adjoin_eq_top`.
We apply `TauCeti.ringKrullDim_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range`
in the coordinate ring of the product, whose dimension is given by
`TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType`.

## Main results

* `TauCeti.ringKrullDim_quotient_add_le_of_mem_minimalPrimes_sup` gives the lower bound
  for primes minimal over a sum in any algebra with a finite family of generators.
* `TauCeti.topologicalKrullDim_add_le_of_mem_irreducibleComponents_inter` gives the
  componentwise inequality in affine space.
* `TauCeti.topologicalKrullDim_add_le_of_forall_irreducibleComponents_inter_nonempty`
  bounds the dimension of a possibly reducible closed set by intersecting it with an
  irreducible closed set meeting all of its components.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, Proposition 7.1.
* T. Browning and W. Sawin, *A geometric version of the circle method*, proof of
  Proposition 6.2.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

namespace TauCeti

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Finite ι]

private theorem dim_intersection_of_irreducible_tensorProduct {x : ι → A}
    (hx : Algebra.adjoin k (Set.range x) = ⊤) {I J P : Ideal A}
    [IrreducibleSpace (PrimeSpectrum ((A ⧸ I) ⊗[k] (A ⧸ J)))]
    (hP : P ∈ (I ⊔ J).minimalPrimes) :
    ringKrullDim (A ⧸ I) + ringKrullDim (A ⧸ J) ≤ ringKrullDim (A ⧸ P) + Nat.card ι := by
  have : Algebra.FiniteType k A := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range x, hx⟩⟩
  have : Algebra.FiniteType k (A ⊗[k] A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing (A ⧸ I) := Algebra.FiniteType.isNoetherianRing k _
  -- The product of the two closed sets in the square of Spec A.
  let W := I.map ((includeLeft : A →ₐ[k] A ⊗[k] A) : A →+* A ⊗[k] A) ⊔
    J.map ((includeRight : A →ₐ[k] A ⊗[k] A) : A →+* A ⊗[k] A)
  let e : (A ⧸ I) ⊗[k] (A ⧸ J) ≃ₐ[k] (A ⊗[k] A) ⧸ W := quotientTensorQuotientEquiv I J
  have : IrreducibleSpace (PrimeSpectrum ((A ⊗[k] A) ⧸ W)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).irreducibleSpace_iff.mp inferInstance
  -- Pull P back along multiplication, then pass to the coordinate ring of the product.
  let μ : A ⊗[k] A →+* A := ↑(lmul' k : A ⊗[k] A →ₐ[k] A)
  have hμ : Function.Surjective μ := lmul'_surjective k A
  have hW : W.map μ = I ⊔ J := by
    simp only [W, μ, Ideal.map_sup, Ideal.map_map, ← AlgHom.comp_toRingHom,
      lmul'_comp_includeLeft, lmul'_comp_includeRight, AlgHom.id_toRingHom, Ideal.map_id]
  have h := Ideal.minimalPrimes_comap_of_surjective hμ hP
  rw [← hW, Ideal.comap_map_of_surjective μ hμ, ← RingHom.ker_eq_comap_bot] at h
  have hle : W ≤ P.comap μ := le_sup_left.trans h.le
  have hmin : (P.comap μ).map (Ideal.Quotient.mk W) ∈
      ((RingHom.ker μ).map (Ideal.Quotient.mk W)).minimalPrimes := by
    rw [Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_comm]
    exact Set.mem_image_of_mem _ h
  -- The diagonal equations associated to the given generators cut out the intersection.
  have hker : RingHom.ker μ = Ideal.span (Set.range fun i ↦
      x i ⊗ₜ[k] (1 : A) - 1 ⊗ₜ[k] x i) := by
    simpa only [μ, KaehlerDifferential.ideal, ← Set.range_comp, Function.comp_def] using
      KaehlerDifferential.ideal_eq_span_of_adjoin_eq_top hx
  rw [hker, Ideal.map_span, ← Set.range_comp] at hmin
  have hd := ringKrullDim_le_ringKrullDim_quotient_add_of_mem_minimalPrimes_span_range k hmin
  let eP := RingEquiv.ofBijective (Ideal.quotientMap P μ le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hμ⟩
  have hdim : ringKrullDim (((A ⊗[k] A) ⧸ W) ⧸ (P.comap μ).map (Ideal.Quotient.mk W)) =
      ringKrullDim (A ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv ((DoubleQuot.quotQuotEquivQuotOfLE hle).trans eP)
  rwa [← e.toRingEquiv.ringKrullDim, ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType,
    hdim] at hd

/-- **Affine dimension theorem**, in terms of prime ideals. If `A` is generated by `n`
elements over a field, each component of the intersection of two irreducible closed
subsets of `Spec A` has dimension at least the sum of their dimensions minus `n`. -/
theorem ringKrullDim_quotient_add_le_of_mem_minimalPrimes_sup {x : ι → A}
    (hx : Algebra.adjoin k (Set.range x) = ⊤) {I J P : Ideal A} [I.IsPrime] [J.IsPrime]
    (hP : P ∈ (I ⊔ J).minimalPrimes) :
    ringKrullDim (A ⧸ I) + ringKrullDim (A ⧸ J) ≤ ringKrullDim (A ⧸ P) + Nat.card ι := by
  let L := AlgebraicClosure k
  let B := L ⊗[k] A
  let := rightAlgebra (R := k) (A := L) (B := A)
  have : Module.Flat A B := Module.Flat.of_linearEquiv (commRight k A L).symm.toLinearEquiv
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (includeRight_injective (algebraMap k L).injective)
  have : Algebra.IsIntegral A B := Algebra.IsPushout.isIntegral k A L B
  -- Lift this particular intersection component, then lift both factors through it.
  have : P.IsPrime := hP.isPrime
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := Ideal.nonempty_primesOver (S := B) P
  obtain ⟨I', hI', hi, hiI⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le Q (le_sup_left.trans hP.le)
  obtain ⟨J', hJ', hj, hjJ⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le Q (le_sup_right.trans hP.le)
  have hmin : Q ∈ (I' ⊔ J').minimalPrimes := by
    have hle : (I ⊔ J).map (algebraMap A B) ≤ I' ⊔ J' := by
      rw [Ideal.map_sup]
      exact sup_le_sup (Ideal.map_le_of_le_comap hiI.over.le) (Ideal.map_le_of_le_comap hjJ.over.le)
    exact ⟨⟨hQ, sup_le hI' hJ'⟩, fun _ h ↦
      (Ideal.mem_minimalPrimes_map_of_liesOver hP Q).2 ⟨h.1, hle.trans h.2⟩⟩
  have hx' := adjoin_one_tmul_image_eq_top (A := L) _ hx
  rw [← Set.range_comp] at hx'
  have hd := dim_intersection_of_irreducible_tensorProduct hx' hmin
  rwa [ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A ⧸ I) (S := B ⧸ I'),
    ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A ⧸ J) (S := B ⧸ J'),
    ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A ⧸ P) (S := B ⧸ Q)] at hd

open PrimeSpectrum Topology

variable {Y Z : Set (PrimeSpectrum (MvPolynomial ι k))}

/-- **Affine dimension theorem**. Every irreducible component of the intersection of
two irreducible closed subsets of affine space satisfies the dimension lower bound. -/
theorem topologicalKrullDim_add_le_of_mem_irreducibleComponents_inter
    (hY : IsIrreducible Y) (hYc : IsClosed Y) (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    {C : Set ↥(Y ∩ Z)} (hC : C ∈ irreducibleComponents ↥(Y ∩ Z)) :
    topologicalKrullDim Y + topologicalKrullDim Z ≤ topologicalKrullDim C + Nat.card ι := by
  have he := (hYc.inter hZc).isClosedEmbedding_subtypeVal
  have heq : zeroLocus (↑(vanishingIdeal Y ⊔ vanishingIdeal Z) : Set (MvPolynomial ι k)) =
      Y ∩ Z := by
    rw [zeroLocus_sup, zeroLocus_vanishingIdeal_eq_closure, zeroLocus_vanishingIdeal_eq_closure,
      hYc.closure_eq, hZc.closure_eq]
  have hp := (vanishingIdeal_image_mem_minimalPrimes_iff heq (C := C)).mpr
    (by rwa [(isClosed_of_mem_irreducibleComponents C hC).closure_eq])
  have hcl := he.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC)
  have : (vanishingIdeal Y).IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hY
  have : (vanishingIdeal Z).IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hZ
  have hdim {S : Set (PrimeSpectrum (MvPolynomial ι k))} (hs : IsClosed S) :
      topologicalKrullDim S = ringKrullDim (MvPolynomial ι k ⧸ vanishingIdeal S) := by
    rw [← Ideal.topologicalKrullDim_zeroLocus, zeroLocus_vanishingIdeal_eq_closure, hs.closure_eq]
  rw [hdim hYc, hdim hZc, (he.isEmbedding.homeomorphImage C).isHomeomorph.topologicalKrullDim_eq,
    hdim hcl]
  exact ringKrullDim_quotient_add_le_of_mem_minimalPrimes_sup MvPolynomial.adjoin_range_X hp

/-- If every component of a closed set `Y` meets an irreducible closed set `Z` in affine
space, the dimension inequality holds for the whole intersection. In particular, if
`dim (Y ∩ Z) ≤ 0`, then `dim Y + dim Z` is at most the ambient dimension. -/
theorem topologicalKrullDim_add_le_of_forall_irreducibleComponents_inter_nonempty
    (hYc : IsClosed Y) (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (hmeet : ∀ C ∈ irreducibleComponents Y, (Subtype.val '' C ∩ Z).Nonempty) :
    topologicalKrullDim Y + topologicalKrullDim Z ≤ topologicalKrullDim ↥(Y ∩ Z) + Nat.card ι := by
  -- Bound each component separately. The empty supremum also gives the empty case.
  rw [topologicalKrullDim_eq_iSup_irreducibleComponents, add_comm, WithBot.add_iSup_enat]
  refine iSup_le fun C ↦ ?_
  let W := Subtype.val '' C.val
  have hi : IsIrreducible W := C.property.1.image _ continuous_subtypeVal.continuousOn
  have hc : IsClosed W :=
    hYc.isClosedMap_subtypeVal _ (isClosed_of_mem_irreducibleComponents _ C.property)
  obtain ⟨D, hD⟩ := nonempty_irreducibleComponents_iff.mpr (hmeet _ C.property).to_subtype
  rw [add_comm, (IsEmbedding.subtypeVal.homeomorphImage C.val).isHomeomorph.topologicalKrullDim_eq]
  refine (topologicalKrullDim_add_le_of_mem_irreducibleComponents_inter hi hc hZ hZc hD).trans ?_
  have hsub : W ∩ Z ⊆ Y ∩ Z := Set.inter_subset_inter_left _ (Subtype.coe_image_subset _ _)
  exact add_le_add_left ((topologicalKrullDim_subspace_le _ D).trans
    (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le) _

end TauCeti
