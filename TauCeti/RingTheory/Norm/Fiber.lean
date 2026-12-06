/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Length
public import TauCeti.RingTheory.Norm.FiniteAlgebra

import TauCeti.RingTheory.Norm.NonZeroDivisors
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Specialization of norms in affine fibres

The norm in a finite affine fibre is a product of the norms in the residue fields of the
primes over the base point, weighted by the lengths of the local rings of the fibre. For a
finite free algebra, this is the specialization of the norm in the base ring.

The identification of the fibre residue fields and the specialization formula adapt
AxiomMath/Mordell at revision `5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/AlgebraicGeometry/Norm/FibreValues.lean`, lines 219–299 (Apache 2.0).
-/

public section

open scoped TensorProduct

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- The canonical extension of residue fields at a prime over `p`. -/
noncomputable abbrev primesOverResidueAlgebra (q : p.primesOver S) :
    Algebra p.ResidueField q.val.ResidueField :=
  (Ideal.ResidueField.map p q.val (algebraMap R S) (q.val.over_def p)).toAlgebra

private noncomputable def primesOverResidueFieldHom (q : p.primesOver S) :
    @AlgHom p.ResidueField q.val.ResidueField (p.primesOverFiberPrime q).asIdeal.ResidueField
      _ _ _ (p.primesOverResidueAlgebra q) (IsLocalRing.ResidueField.algebra _) :=
  letI := p.primesOverResidueAlgebra q
  letI : Algebra p.ResidueField (p.primesOverFiberPrime q).asIdeal.ResidueField :=
    IsLocalRing.ResidueField.algebra _
  let g : S →ₐ[R] p.Fiber S := Algebra.TensorProduct.includeRight
  let f := Ideal.ResidueField.map q.val (p.primesOverFiberPrime q).asIdeal g.toRingHom
    (p.comap_includeRight_primesOverFiberPrime q).symm
  have hc : f.comp (algebraMap p.ResidueField q.val.ResidueField) =
      algebraMap p.ResidueField (p.primesOverFiberPrime q).asIdeal.ResidueField := by
    ext r
    simp only [f, RingHom.comp_apply, RingHom.algebraMap_toAlgebra,
      Ideal.ResidueField.map_algebraMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [g.commutes, ← IsScalarTower.algebraMap_apply R (p.Fiber S),
      ← IsScalarTower.algebraMap_apply R p.ResidueField]
  { f with commutes' := DFunLike.congr_fun hc }

private theorem primesOverResidueFieldHom_bijective (q : p.primesOver S) :
    Function.Bijective (p.primesOverResidueFieldHom q) :=
  RingHom.SurjectiveOnStalks.residueFieldMap_bijective
    (RingHom.SurjectiveOnStalks.baseChange' (T := S) (Ideal.surjectiveOnStalks_residueField p))
    _ _ (p.comap_includeRight_primesOverFiberPrime q).symm

/-- The residue field of a point in the affine fibre agrees with that of the corresponding
prime of the source algebra. The equivalence is over the residue field of the base point. -/
noncomputable def primesOverResidueFieldFiberEquiv (q : p.primesOver S) :
    @AlgEquiv p.ResidueField q.val.ResidueField (p.primesOverFiberPrime q).asIdeal.ResidueField
      _ _ _ _ (p.primesOverResidueAlgebra q).toSMul (IsLocalRing.ResidueField.algebra _).toSMul :=
  @AlgEquiv.ofBijective _ _ _ _ _ _ (p.primesOverResidueAlgebra q)
    (IsLocalRing.ResidueField.algebra _) (p.primesOverResidueFieldHom q)
    (p.primesOverResidueFieldHom_bijective q)

/-- The fibre residue-field equivalence is induced by the right inclusion into the tensor
product. -/
theorem primesOverResidueFieldFiberEquiv_apply (q : p.primesOver S) (x : q.val.ResidueField) :
    p.primesOverResidueFieldFiberEquiv q x =
      Ideal.ResidueField.map q.val (p.primesOverFiberPrime q).asIdeal
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom
        (p.comap_includeRight_primesOverFiberPrime q).symm x := by
  unfold primesOverResidueFieldFiberEquiv primesOverResidueFieldHom
  rfl

/-- The fibre residue-field equivalence sends the value of an element to its value after
scalar extension. -/
@[simp]
theorem primesOverResidueFieldFiberEquiv_apply_algebraMap (q : p.primesOver S) (s : S) :
    p.primesOverResidueFieldFiberEquiv q (algebraMap S q.val.ResidueField s) =
      algebraMap (p.Fiber S) (p.primesOverFiberPrime q).asIdeal.ResidueField
        ((1 : p.ResidueField) ⊗ₜ[R] s) := by
  simp only [primesOverResidueFieldFiberEquiv_apply, Ideal.ResidueField.map_algebraMap,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply]

/-- An element is a unit in the affine fibre exactly when it is nonzero at every point
over the base prime. This criterion applies to arbitrary affine fibres. -/
theorem isUnit_one_tmul_iff_forall_notMem (s : S) :
    IsUnit ((1 : p.ResidueField) ⊗ₜ[R] s) ↔ ∀ q : p.primesOver S, s ∉ q.val := by
  let e := PrimeSpectrum.primesOverOrderIsoFiber R S p
  have hmem (P : PrimeSpectrum (p.Fiber S)) :
      (1 : p.ResidueField) ⊗ₜ[R] s ∈ P.asIdeal ↔ s ∈ (e.symm P).val := by
    rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply, Ideal.mem_comap,
      Algebra.TensorProduct.includeRight_apply]
  constructor
  · intro hs q hq
    have hm := (hmem (e q)).mpr (by simpa only [OrderIso.symm_apply_apply] using hq)
    exact (e q).isPrime.ne_top ((e q).asIdeal.eq_top_of_isUnit_mem hm hs)
  · intro h
    by_contra hs
    obtain ⟨P, hP, hm⟩ := exists_max_ideal_of_mem_nonunits hs
    exact h (e.symm ⟨P, hP.isPrime⟩) ((hmem ⟨P, hP.isPrime⟩).mp hm)

/-- When the affine fibre is finite-dimensional, the norm of the image of an element in the
fibre is the product of its residue-field norms weighted by the fibre lengths. -/
theorem norm_fiber_tmul_eq_finprod_norm_pow_length
    [Module.Finite p.ResidueField (p.Fiber S)] (s : S) :
    Algebra.norm p.ResidueField ((1 : p.ResidueField) ⊗ₜ[R] s) =
      ∏ᶠ q : p.primesOver S,
        @Algebra.norm p.ResidueField q.val.ResidueField _ _ (p.primesOverResidueAlgebra q)
          (algebraMap S q.val.ResidueField s) ^ (p.primesOverFiberLength q).toNat := by
  rw [TauCeti.Algebra.norm_eq_finprod_norm_residue_pow_length,
    ← finprod_comp_equiv (PrimeSpectrum.primesOverOrderIsoFiber R S p).toEquiv]
  refine finprod_congr fun q => ?_
  have hprime : (PrimeSpectrum.primesOverOrderIsoFiber R S p).toEquiv q =
      p.primesOverFiberPrime q := (p.primesOverFiberPrime_def q).symm
  rw [hprime, primesOverFiberLength_def]
  have h := @Algebra.norm_eq_of_algEquiv p.ResidueField q.val.ResidueField
    (p.primesOverFiberPrime q).asIdeal.ResidueField _ _ (p.primesOverResidueAlgebra q) _
    (IsLocalRing.ResidueField.algebra _) (p.primesOverResidueFieldFiberEquiv q)
    (algebraMap S q.val.ResidueField s)
  rw [p.primesOverResidueFieldFiberEquiv_apply_algebraMap q s] at h
  exact congrArg (· ^ (Module.length (Localization.AtPrime (p.primesOverFiberPrime q).asIdeal)
    (Localization.AtPrime (p.primesOverFiberPrime q).asIdeal)).toNat) h

/-- For a finite free algebra, the specialization of the base-ring norm at a prime
is the product of the residue-field norms in its fibre with their local lengths. -/
theorem algebraMap_norm_eq_finprod_norm_pow_length [Module.Free R S]
    [Module.Finite R S] (s : S) :
    algebraMap R p.ResidueField (Algebra.norm R s) =
      ∏ᶠ q : p.primesOver S,
        @Algebra.norm p.ResidueField q.val.ResidueField _ _ (p.primesOverResidueAlgebra q)
          (algebraMap S q.val.ResidueField s) ^ (p.primesOverFiberLength q).toNat := by
  rw [← TauCeti.Algebra.norm_baseChange_tmul, norm_fiber_tmul_eq_finprod_norm_pow_length]

/-- The base-ring norm is nonzero at the base prime exactly when the element is nonzero
at every point of the fibre. -/
theorem algebraMap_norm_ne_zero_iff_forall_notMem [Module.Free R S] [Module.Finite R S]
    (s : S) :
    algebraMap R p.ResidueField (Algebra.norm R s) ≠ 0 ↔ ∀ q : p.primesOver S, s ∉ q.val := by
  rw [← TauCeti.Algebra.norm_baseChange_tmul, ← isUnit_iff_ne_zero, Algebra.isUnit_norm_iff,
    p.isUnit_one_tmul_iff_forall_notMem]

end Ideal
