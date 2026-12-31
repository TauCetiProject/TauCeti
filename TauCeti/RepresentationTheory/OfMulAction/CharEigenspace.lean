/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.OfMulAction.CharTwist

/-!
# Character eigensubmodules of permutation representations

Let a finite group `Γ` act on a type `X`, and let `χ : Γ →* kˣ` be a linear character with values
in a commutative ring `k` without zero divisors. The `χ`-eigensubmodule
`k[X]^χ = {v | g • v = χ(g) v for all g}` of the permutation representation `k[X]` is the space
of invariants of the twist of `k[X]` by `χ⁻¹`
(`Representation.charEigenspace_eq_invariants_charTwist`), so the orbit basis of those invariants
(`TauCeti.twistedInvariantOrbitSumBasis`) is a basis of `k[X]^χ`. Its index set is the set of
orbits on which `χ⁻¹`, equivalently `χ` (`TauCeti.charTrivialOrbits_inv`), is trivial on
stabilizers. Since stabilizers along an orbit are conjugate and `ker χ` is normal, for any group,
an orbit qualifies as soon as the stabilizer of one of its points lies in `ker χ`
(`TauCeti.mem_charTrivialOrbits_iff`).

This file records that basis indexed by `TauCeti.charTrivialOrbits X χ`, the coefficient of an
eigenvector at any point of a qualifying orbit in terms of its coordinate, and the resulting rank
of the `χ`-eigensubmodule of a base-changed permutation lattice. For the Galois group of a Galois
extension of number fields acting on the primes above a set of primes of the base field, the
orbits are the primes below and the stabilizers are their decomposition groups; for a faithful
character the rank therefore counts the primes that split completely. This is the count of the
primes above `p` that split completely in the fixed field of a totally odd character in Gross's
`p`-adic regulator.

## Main results

* `TauCeti.charEigenspaceOfMulActionBasis`: for a finite group and `k` without zero divisors,
  `k[X]^χ` is free on `TauCeti.charTrivialOrbits X χ`, the coordinate at an orbit being the
  coefficient at its chosen representative
  (`TauCeti.charEigenspaceOfMulActionBasis_repr_apply`); its vector at an orbit is the twisted
  orbit sum for `χ⁻¹` at the representative (`TauCeti.coe_charEigenspaceOfMulActionBasis_apply`).
* `TauCeti.coeff_smul_out_eq_mul_repr`: at another point `g • ω.out` of the orbit the coefficient
  is the coordinate times the unit `χ(g⁻¹)`.
* `TauCeti.finrank_charEigenspace_baseChange_ofMulAction`: for a permutation lattice `R[X]` and a
  domain `A`, the rank of `(A ⊗ R[X])^χ` is the number of orbits in `charTrivialOrbits X χ`.
* `TauCeti.charEigenspace_ofMulAction_le_augmentationSubrepresentation`: for a nontrivial `χ`, the
  coefficients of every vector of `k[X]^χ` sum to zero.

## References

* B. H. Gross, *p-adic L-series at s = 0*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Ann. of Math. 188
  (2018), 833–870, §1.
-/

public section

namespace MonoidHom

open Representation MonoidAlgebra

variable {k G : Type*} [CommRing k] [Group G] (χ : G →* kˣ)

/-- The character sum of the identity basis vector generates the corresponding eigensubmodule
of the regular representation, even when the group order is a zero divisor. -/
theorem charEigenspace_leftRegular [Fintype G] :
    (leftRegular k G).charEigenspace χ =
      Submodule.span k {(leftRegular k G).charSum χ (single 1 1)} := by
  refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (charSum_apply_mem _ _ _))
  rw [charEigenspace_eq_invariants_charTwist] at hx
  have h := (TauCeti.mem_invariants_charTwist_ofMulAction_iff χ⁻¹).1 hx
  refine Submodule.mem_span_singleton.mpr ⟨x.coeff 1, ?_⟩
  ext g
  classical
  simpa [charSum_apply, Finsupp.single_apply, mul_comm] using (h g 1).symm

/-- For an infinite group, the regular representation has no nonzero character eigenvectors. -/
theorem charEigenspace_leftRegular_eq_bot [Infinite G] :
    (leftRegular k G).charEigenspace χ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [charEigenspace_eq_invariants_charTwist] at hx
  have h := (TauCeti.mem_invariants_charTwist_ofMulAction_iff χ⁻¹).1 hx
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset x.coeff.support
  rw [Submodule.mem_bot]
  ext g
  simpa [smul_eq_mul, Finsupp.notMem_support_iff.mp ha] using h (g * a⁻¹) a

end MonoidHom

namespace TauCeti

open Representation MonoidAlgebra

/-- **Eigenvectors for a nontrivial character have coefficient sum zero.** Over a ring without
zero divisors, the `χ`-eigensubmodule of the permutation representation `k[X]` lies in the
augmentation subrepresentation as soon as `χ` is nontrivial: the coefficient sum is invariant, and
it is multiplied by `χ(g) ≠ 1`. The monoid and `X` may be infinite. -/
theorem charEigenspace_ofMulAction_le_augmentationSubrepresentation {k M X : Type*} [CommRing k]
    [NoZeroDivisors k] [Monoid M] [MulAction M X] (χ : M →* kˣ) (hχ : χ ≠ 1) :
    (ofMulAction k M X).charEigenspace χ ≤ (augmentationSubrepresentation k M X).toSubmodule := by
  intro v hv
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
  have h := congrArg (MonoidAlgebra.basis X k).sumCoords ((mem_charEigenspace_iff _ χ).1 hv g)
  rw [sumCoords_basis_ofMulAction, map_smul, smul_eq_mul, eq_comm, ← sub_eq_zero,
    ← sub_one_mul] at h
  exact mem_augmentationSubrepresentation_iff.2 <|
    (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun h1 ↦ hg (Units.ext h1))

variable {k Γ X : Type*} [CommRing k] [Group Γ] [MulAction Γ X] (χ : Γ →* kˣ)

variable [Finite Γ] [NoZeroDivisors k]

variable (k Γ X) in
/-- **The eigenvector basis of a permutation representation.** For a finite group `Γ` acting on
`X` and a linear character `χ : Γ →* kˣ` with values in a ring without zero divisors, the
`χ`-eigensubmodule of `k[X]` is free on the orbits on which `χ` is trivial on stabilizers. It is
the orbit basis `TauCeti.twistedInvariantOrbitSumBasis` of the invariants of the twist by `χ⁻¹`,
transported along `Representation.charEigenspace_eq_invariants_charTwist`. The coordinate of an
eigenvector at an orbit `ω` is its coefficient at the chosen representative `ω.out`
(`TauCeti.charEigenspaceOfMulActionBasis_repr_apply`). -/
noncomputable def charEigenspaceOfMulActionBasis :
    Module.Basis (charTrivialOrbits X χ) k ((ofMulAction k Γ X).charEigenspace χ) :=
  ((twistedInvariantOrbitSumBasis fun _ h ↦ isLeftRegular_sub_one_of_ne_one χ⁻¹ h).map
    (LinearEquiv.ofEq _ _ (charEigenspace_eq_invariants_charTwist _ χ).symm)).reindex
      (Set.equivOfEq (charTrivialOrbits_inv X χ))

variable {χ}

/-- The basis vector at an orbit `ω` is the twisted orbit sum for `χ⁻¹` at its representative
`ω.out`: the vector with coefficient `χ(g)⁻¹` at `g • ω.out` and `0` off the orbit. -/
@[simp]
theorem coe_charEigenspaceOfMulActionBasis_apply (ω : charTrivialOrbits X χ) :
    (charEigenspaceOfMulActionBasis k Γ X χ ω : k[X]) = twistedOrbitSum χ⁻¹ ω.val.out := by
  simp [charEigenspaceOfMulActionBasis]

/-- The coordinate of an eigenvector at an orbit is its coefficient at the representative. -/
@[simp]
theorem charEigenspaceOfMulActionBasis_repr_apply (v : (ofMulAction k Γ X).charEigenspace χ)
    (ω : charTrivialOrbits X χ) :
    (charEigenspaceOfMulActionBasis k Γ X χ).repr v ω = (v : k[X]).coeff ω.val.out := by
  simp [charEigenspaceOfMulActionBasis]

/-- The coefficient of an eigenvector at the point `g • ω.out` of an orbit `ω` is `χ(g⁻¹)` times
its coordinate at `ω`. -/
theorem coeff_smul_out_eq_mul_repr (v : (ofMulAction k Γ X).charEigenspace χ)
    (ω : charTrivialOrbits X χ) (g : Γ) :
    (v : k[X]).coeff (g • ω.val.out) =
      (χ g⁻¹ : k) * (charEigenspaceOfMulActionBasis k Γ X χ).repr v ω := by
  have hv : (v : k[X]) ∈ (charTwist χ⁻¹ (ofMulAction k Γ X)).invariants :=
    charEigenspace_eq_invariants_charTwist (ofMulAction k Γ X) χ ▸ v.property
  rw [charEigenspaceOfMulActionBasis_repr_apply,
    (mem_invariants_charTwist_ofMulAction_iff χ⁻¹).1 hv, inv_apply, map_inv]

variable (Γ X) in
/-- **The rank of an eigensubmodule of a base-changed permutation lattice**: for a finite group
`Γ` and an `R`-algebra `A` which is a domain, the `χ`-eigensubmodule of `A ⊗[R] R[X]` has rank the
number of orbits on which `χ` is trivial on stabilizers. For `R = ℤ` this computes the
`χ`-component of a permutation lattice tensored with a field. -/
theorem finrank_charEigenspace_baseChange_ofMulAction (R : Type*) [CommSemiring R] {A : Type*}
    [CommRing A] [IsDomain A] [Algebra R A] (χ : Γ →* Aˣ) :
    Module.finrank A (((ofMulAction R Γ X).baseChange A).charEigenspace χ) =
      Nat.card (charTrivialOrbits X χ) :=
  ((baseChangeOfMulActionEquiv R A Γ X).charEigenspaceEquiv χ).finrank_eq.trans
    (Module.finrank_eq_nat_card_basis (charEigenspaceOfMulActionBasis A Γ X χ))

end TauCeti
