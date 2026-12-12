/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.CentralScalars
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.FiberSubgroup
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.LinearAlgebra.Basis.Pi
import TauCeti.LinearAlgebra.Basis.Semilinear
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Index

/-!
# Polynomial families are free over the invariant families

The polynomial families `(σ → I) → k[σ]`, one polynomial for each colour sequence, are the
underlying module of the polynomial representation of the quiver Hecke algebra on the strands
`σ`. The invariant families `TauCeti.KLR.invariantPolynomialFamilies I σ k` act on them by
multiplication; for `σ = Fin n` they map into the centre of the quiver Hecke algebra
(`TauCeti.KLR.QuiverHeckeAlgebra.polynomialFamilyMap_mem_center`), and the basis theorem
identifies them with that centre. This file proves that, for finitely many strands and over every
commutative ring, the polynomial families form a free module over the invariant families, of rank
`n!` where `n` is the number of strands, whatever the colour type `I`.

Combined with the freeness of the quiver Hecke algebra over its polynomial part, with basis the
crossings along chosen reduced words, this gives the rank `(n!)²` of the quiver Hecke algebra over
its centre.

## Main results

* `TauCeti.KLR.instFreeInvariantPolynomialFamilies`: the polynomial families are free over the
  invariant families.
* `TauCeti.KLR.instFiniteInvariantPolynomialFamilies`: they are finite over them.
* `TauCeti.KLR.finrank_invariantPolynomialFamilies`: over a nonzero ring, the rank is
  `(Nat.card σ)!`.

## Implementation notes

The invariant families are the product, over the orbits `O` of colour sequences, of the
polynomials invariant under the Young subgroup of a representative `O.out`
(`TauCeti.KLR.invariantPolynomialFamiliesEquivPi`). Twisting the value at `O.out ∘ w` by
`rename w`, the polynomial families supported on `O` become the tuples, indexed by `O`, of
polynomials, on which these invariants act diagonally. The polynomials are free over the Young
subgroup invariants of rank the order of the Young subgroup
(`TauCeti.finrank_permInvariants_fiberSubgroup`), so the tuples are free of rank the size of the
orbit times that order, which is `n!` by the orbit-stabilizer theorem. Since this rank does not
depend on the orbit, the bases of the orbits combine to a basis over the product of the rings
(`Module.Basis.piModule`), even when there are infinitely many orbits.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.3 (the centre of `R(ν)` and the freeness of `R(ν)`
  over it).
* R. Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §3.2 (the centre of the quiver Hecke
  algebra).
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial TauCeti.MvPolynomial MulAction Module

variable {I σ : Type*} {k : Type*} [CommRing k]

/-- The orbits of colour sequences under permutation of the positions. -/
local notation "Orbits" => orbitRel.Quotient (Equiv.Perm σ)ᵈᵐᵃ (σ → I)

/-- Every colour sequence is obtained from the representative of its orbit by a permutation of
the positions. -/
private theorem exists_out_comp_eq (j : σ → I) :
    ∃ w : Equiv.Perm σ, (⟦j⟧ : Orbits).out ∘ ⇑w = j := by
  obtain ⟨w, hw⟩ := mem_orbit_domMulAct_iff.mp
    (orbitRel_apply.mp (Quotient.mk_out (s := orbitRel _ _) j))
  exact ⟨w⁻¹, by rw [← hw]; ext a; simp⟩

/-- A permutation taking the representative of the orbit of `j` to `j`. -/
private def outPerm (j : σ → I) : Equiv.Perm σ := (exists_out_comp_eq j).choose

private theorem out_comp_outPerm (j : σ → I) : (⟦j⟧ : Orbits).out ∘ ⇑(outPerm j) = j :=
  (exists_out_comp_eq j).choose_spec

/-- The value of an invariant family at `j` is its component at the orbit of `j`, moved by the
inverse of `outPerm j`. -/
private theorem apply_eq_rename_outPerm (f : invariantPolynomialFamilies I σ k) (j : σ → I) :
    (f : (σ → I) → MvPolynomial σ k) j =
      rename ⇑(outPerm j)⁻¹ (invariantPolynomialFamiliesEquivPi I σ k f ⟦j⟧).val := by
  have h := invariantPolynomialFamiliesEquivPi_symm_apply_out_comp
    (invariantPolynomialFamiliesEquivPi I σ k f) ⟦j⟧ (outPerm j)
  rwa [AlgEquiv.symm_apply_apply, out_comp_outPerm] at h

private theorem mem_orbit_mk (j : σ → I) : j ∈ orbitRel.Quotient.orbit (⟦j⟧ : Orbits) :=
  orbitRel.Quotient.mem_orbit.mpr rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable (I σ k) in
/-- The polynomial families as tuples over the orbits: the value at `j` is moved by `outPerm j`
into the component of the orbit of `j`. The invariant families act on the tuples of each orbit
diagonally through their component at that orbit. -/
private def orbitTuplesEquiv :
    (∀ O : Orbits, O.orbit → MvPolynomial σ k) ≃ₛₗ[
      ((invariantPolynomialFamiliesEquivPi I σ k).toRingEquiv.symm : (∀ O : Orbits,
        permInvariants k (fiberSubgroup O.out)) →+* invariantPolynomialFamilies I σ k)]
      ((σ → I) → MvPolynomial σ k) where
  toFun g j := rename ⇑(outPerm j)⁻¹ (g ⟦j⟧ ⟨j, mem_orbit_mk j⟩)
  invFun f _ j := rename ⇑(outPerm (j : σ → I)) (f j)
  map_add' g g' := by ext1 j; simp only [Pi.add_apply, map_add]
  map_smul' c g := by
    ext1 j
    have h := apply_eq_rename_outPerm ((invariantPolynomialFamiliesEquivPi I σ k).symm c) j
    rw [AlgEquiv.apply_symm_apply] at h
    rw [Pi.smul_apply', Pi.smul_apply]
    simp [Subalgebra.smul_def, h]
  left_inv g := by
    ext1 O
    ext1 ⟨j, hj⟩
    obtain rfl := orbitRel.Quotient.mem_orbit.mp hj
    simp [rename_rename]
  right_inv f := by
    ext1 j
    simp [rename_rename]

/-- Orbit-stabilizer: the size of an orbit times the order of the Young subgroup of its
representative is `n!`. -/
private theorem natCard_orbit_mul_natCard_fiberSubgroup_out [Finite σ] (O : Orbits) :
    Nat.card O.orbit * Nat.card (fiberSubgroup O.out) = (Nat.card σ).factorial := by
  rw [orbitRel.Quotient.orbit_eq_orbit_out O Quotient.out_eq',
    natCard_orbit_mul_natCard_fiberSubgroup]

variable (I σ k) in
/-- Over a nonzero ring, a basis of the polynomial families over the invariant families indexed by
the permutations of the positions. -/
private theorem exists_basis_invariantPolynomialFamilies [Finite σ] [Nontrivial k] :
    Nonempty (Basis (Equiv.Perm σ) (invariantPolynomialFamilies I σ k)
      ((σ → I) → MvPolynomial σ k)) := by
  classical
  -- On each orbit, the tuples of polynomials have the product basis of a basis of the
  -- polynomials over the Young subgroup invariants, of size `n!`.
  have hb (O : Orbits) : Nonempty (Basis (Equiv.Perm σ) (permInvariants k (fiberSubgroup O.out))
      (O.orbit → MvPolynomial σ k)) := by
    have : Finite (Equiv.Perm σ)ᵈᵐᵃ := .of_equiv _ DomMulAct.mk
    have : Finite O.orbit := by
      rw [orbitRel.Quotient.orbit_eq_orbit_out O Quotient.out_eq']
      exact (Finite.finite_mulAction_orbit _).to_subtype
    have := Fintype.ofFinite O.orbit
    let c := Free.chooseBasis (permInvariants k (fiberSubgroup O.out)) (MvPolynomial σ k)
    have hcard : Nat.card (Σ _ : O.orbit, Free.ChooseBasisIndex
        (permInvariants k (fiberSubgroup O.out)) (MvPolynomial σ k)) =
          Nat.card (Equiv.Perm σ) := by
      rw [Nat.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, ← finrank_eq_nat_card_basis c,
        finrank_permInvariants_fiberSubgroup, natCard_orbit_mul_natCard_fiberSubgroup_out,
        Nat.card_perm]
    exact ⟨(Pi.basis fun _ ↦ c).reindex (Finite.card_eq.mp hcard).some⟩
  exact ⟨(Basis.piModule fun O ↦ (hb O).some).mapₛₗ (orbitTuplesEquiv I σ k)⟩

variable (I σ k)

/-- For finitely many strands, the polynomial families are a free module over the invariant
families, over every commutative ring. -/
instance instFreeInvariantPolynomialFamilies [Finite σ] :
    Free (invariantPolynomialFamilies I σ k) ((σ → I) → MvPolynomial σ k) := by
  cases subsingleton_or_nontrivial k
  · exact .of_subsingleton _ _
  · exact .of_basis (exists_basis_invariantPolynomialFamilies I σ k).some

/-- For finitely many strands, the polynomial families are a finite module over the invariant
families, over every commutative ring. -/
instance instFiniteInvariantPolynomialFamilies [Finite σ] :
    Module.Finite (invariantPolynomialFamilies I σ k) ((σ → I) → MvPolynomial σ k) := by
  cases subsingleton_or_nontrivial k
  · exact .of_finite
  · exact .of_basis (exists_basis_invariantPolynomialFamilies I σ k).some

/-- Over a nonzero ring, the polynomial families on `n` strands have rank `n!` over the invariant
families, whenever there is a colour sequence. -/
@[simp]
theorem finrank_invariantPolynomialFamilies [Finite σ] [Nonempty (σ → I)] [Nontrivial k] :
    finrank (invariantPolynomialFamilies I σ k) ((σ → I) → MvPolynomial σ k) =
      (Nat.card σ).factorial := by
  rw [finrank_eq_nat_card_basis (exists_basis_invariantPolynomialFamilies I σ k).some,
    Nat.card_perm]

end TauCeti.KLR
