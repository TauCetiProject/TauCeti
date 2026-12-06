/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.ResidueField.FiberLength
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

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- The canonical extension of residue fields at a prime over `p`. -/
noncomputable abbrev primesOverResidueAlgebra (q : p.primesOver S) :
    Algebra p.ResidueField q.val.ResidueField :=
  (Ideal.ResidueField.map p q.val (algebraMap R S) (q.val.over_def p)).toAlgebra

/-- The residue field of a point in the affine fibre agrees with that of the corresponding
prime of the source algebra. The equivalence is over the residue field of the base point. -/
noncomputable def primesOverResidueFieldFiberEquiv (q : p.primesOver S) :
    letI := primesOverResidueAlgebra p q
    let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
    letI : Algebra p.ResidueField P.asIdeal.ResidueField := IsLocalRing.ResidueField.algebra _
    q.val.ResidueField ≃ₐ[p.ResidueField]
      (PrimeSpectrum.primesOverOrderIsoFiber R S p q).asIdeal.ResidueField := by
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
  let g : S →ₐ[R] p.Fiber S := Algebra.TensorProduct.includeRight
  have hP : q.val = P.asIdeal.comap g.toRingHom := by
    change q.val = P.asIdeal.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S)
    simpa only [P, OrderIso.symm_apply_apply] using
      PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply p P
  let f := Ideal.ResidueField.map q.val P.asIdeal g.toRingHom hP
  letI := primesOverResidueAlgebra p q
  letI : Algebra p.ResidueField P.asIdeal.ResidueField := IsLocalRing.ResidueField.algebra _
  have hf : Function.Bijective f :=
    RingHom.SurjectiveOnStalks.residueFieldMap_bijective
      (RingHom.SurjectiveOnStalks.baseChange' (T := S) (Ideal.surjectiveOnStalks_residueField p))
      _ _ hP
  have hc : f.comp (algebraMap p.ResidueField q.val.ResidueField) =
      algebraMap p.ResidueField P.asIdeal.ResidueField := by
    ext r
    simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra,
      Ideal.ResidueField.map_algebraMap, f]
    change algebraMap (p.Fiber S) P.asIdeal.ResidueField (g (algebraMap R S r)) = _
    rw [g.commutes, ← IsScalarTower.algebraMap_apply R (p.Fiber S),
      ← IsScalarTower.algebraMap_apply R p.ResidueField]
  let φ : q.val.ResidueField →ₐ[p.ResidueField] P.asIdeal.ResidueField :=
    { f with commutes' := fun x => DFunLike.congr_fun hc x }
  exact AlgEquiv.ofBijective φ hf

/-- The fibre residue-field equivalence sends the value of an element to its value after
scalar extension. -/
theorem primesOverResidueFieldFiberEquiv_apply_algebraMap (q : p.primesOver S) (s : S) :
    letI := primesOverResidueAlgebra p q
    primesOverResidueFieldFiberEquiv p q (algebraMap S q.val.ResidueField s) =
      algebraMap (p.Fiber S) (PrimeSpectrum.primesOverOrderIsoFiber R S p q).asIdeal.ResidueField
        ((1 : p.ResidueField) ⊗ₜ[R] s) := by
  let := primesOverResidueAlgebra p q
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
  let : Algebra p.ResidueField P.asIdeal.ResidueField := IsLocalRing.ResidueField.algebra _
  unfold primesOverResidueFieldFiberEquiv
  dsimp only [AlgEquiv.ofBijective_apply, AlgHom.coe_mk]
  exact Ideal.ResidueField.map_algebraMap _ _ _ _ s

/-- The norm of the image of an element of a finite algebra in the affine fibre is the
product of its residue-field norms weighted by the fibre lengths. -/
theorem Algebra.norm_fiber_tmul_eq_finprod_norm_pow_length
    [Module.Finite p.ResidueField (p.Fiber S)] (s : S) :
    Algebra.norm p.ResidueField ((1 : p.ResidueField) ⊗ₜ[R] s) =
      ∏ᶠ q : p.primesOver S,
        letI := primesOverResidueAlgebra p q
        Algebra.norm p.ResidueField (algebraMap S q.val.ResidueField s) ^
          (primesOverFiberLength p q).toNat := by
  rw [Algebra.norm_eq_finprod_norm_residue_pow_length,
    ← finprod_comp_equiv (PrimeSpectrum.primesOverOrderIsoFiber R S p).toEquiv]
  refine finprod_congr fun q => ?_
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
  have h := @Algebra.norm_eq_of_algEquiv p.ResidueField q.val.ResidueField P.asIdeal.ResidueField
    _ _ (primesOverResidueAlgebra p q) _ (IsLocalRing.ResidueField.algebra _)
    (primesOverResidueFieldFiberEquiv p q) (algebraMap S q.val.ResidueField s)
  rw [primesOverResidueFieldFiberEquiv_apply_algebraMap p q s] at h
  exact congrArg (· ^ (primesOverFiberLength p q).toNat) h

/-- For a finite free algebra, the specialization of the base-ring norm at a prime
is the product of the residue-field norms in its fibre with their local lengths. -/
theorem Algebra.algebraMap_norm_eq_finprod_norm_pow_length [Module.Free R S]
    [Module.Finite R S] (s : S) :
    algebraMap R p.ResidueField (Algebra.norm R s) =
      ∏ᶠ q : p.primesOver S,
        letI := primesOverResidueAlgebra p q
        Algebra.norm p.ResidueField (algebraMap S q.val.ResidueField s) ^
          (primesOverFiberLength p q).toNat := by
  rw [← Algebra.norm_baseChange_tmul, Algebra.norm_fiber_tmul_eq_finprod_norm_pow_length]

/-- An element is a unit in the affine fibre exactly when it is nonzero at every point
over the base prime. This criterion applies to arbitrary affine fibres. -/
theorem isUnit_fiber_tmul_iff (s : S) :
    IsUnit ((1 : p.ResidueField) ⊗ₜ[R] s) ↔ ∀ q : p.primesOver S, s ∉ q.val := by
  let e := PrimeSpectrum.primesOverOrderIsoFiber R S p
  have hmem (P : PrimeSpectrum (p.Fiber S)) :
      (1 : p.ResidueField) ⊗ₜ[R] s ∈ P.asIdeal ↔ s ∈ (e.symm P).val := by
    rw [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply]
    rfl
  constructor
  · intro hs q hq
    have hm := (hmem (e q)).mpr (by simpa only [OrderIso.symm_apply_apply] using hq)
    exact (e q).isPrime.ne_top ((e q).asIdeal.eq_top_of_isUnit_mem hm hs)
  · intro h
    by_contra hs
    obtain ⟨P, hP, hm⟩ := exists_max_ideal_of_mem_nonunits hs
    exact h (e.symm ⟨P, hP.isPrime⟩) ((hmem ⟨P, hP.isPrime⟩).mp hm)

/-- In a finite affine fibre, the norm is nonzero exactly when the element is a unit there. -/
theorem Algebra.norm_fiber_tmul_ne_zero_iff [Module.Finite p.ResidueField (p.Fiber S)] (s : S) :
    Algebra.norm p.ResidueField ((1 : p.ResidueField) ⊗ₜ[R] s) ≠ 0 ↔
      IsUnit ((1 : p.ResidueField) ⊗ₜ[R] s) := by
  rw [← isUnit_iff_ne_zero, Algebra.isUnit_norm_iff]

/-- The base-ring norm is nonzero at the base prime exactly when the element is nonzero
at every point of the fibre. -/
theorem Algebra.algebraMap_norm_fiber_ne_zero_iff [Module.Free R S] [Module.Finite R S]
    (s : S) :
    algebraMap R p.ResidueField (Algebra.norm R s) ≠ 0 ↔ ∀ q : p.primesOver S, s ∉ q.val := by
  rw [← Algebra.norm_baseChange_tmul, Algebra.norm_fiber_tmul_ne_zero_iff,
    isUnit_fiber_tmul_iff]

end TauCeti
