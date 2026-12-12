/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.Algebra.MvPolynomial.Sum

/-!
# Polynomials over the invariants of a fiber subgroup

For a map `f : σ → β` on a finite set of variables, `TauCeti.fiberSubgroup f` is the Young
subgroup of the permutations of `σ` that move every variable within its fiber. Its invariants
`TauCeti.MvPolynomial.permInvariants R (fiberSubgroup f)` are the polynomials that are symmetric
separately in the variables of each fiber. This file proves that `R[σ]` is a free module of
finite rank over these invariants, over every commutative ring, and that its rank is the order of
the fiber subgroup, that is the product of the factorials of the fiber sizes. For a constant map
this is the freeness of polynomials over symmetric polynomials, with rank `n!`
(`TauCeti.finrank_symmetricSubalgebra_mvPolynomial`).

In the quiver Hecke algebra `R(ν)` on `n` strands, the polynomial families indexed by colour
sequences of content `ν` that are invariant under the symmetric group are, by evaluation at one
sequence `𝐢`, the polynomials invariant under the fiber subgroup of `𝐢 : Fin n → I`. The
freeness proved here is the polynomial input to the freeness of `R(ν)` over its centre and to
the factor `∏ⱼ [νⱼ]!` in its graded rank.

## Main results

* `TauCeti.instFreePermInvariantsFiberSubgroup`: `R[σ]` is free over the fiber
  subgroup invariants.
* `TauCeti.finrank_permInvariants_fiberSubgroup`: its rank is the order of the
  fiber subgroup.
* `TauCeti.finrank_permInvariants_fiberSubgroup_eq_prod`: the rank is the product
  of the factorials of the fiber sizes.

## Implementation notes

The construction splits off one fiber `A` with complement `B`, so that the fiber subgroup is
`Perm A` times the fiber subgroup of `B` (`TauCeti.subtypeCongrEquivFiberSubgroup`). Moving the
variables of `B` into the coefficients, `R[σ] ≅ R[B][A]` (`MvPolynomial.sumComplAlgEquiv`), and
the invariants become the symmetric polynomials in the variables of `A` whose coefficients are
invariant under the fiber subgroup of `B`. The Artin monomials are a basis over the symmetric
polynomials with coefficients in `R[B]` (`TauCeti.artinMonomialBasisOfEquiv`), and a basis of
`R[B]` over its own invariants, applied coefficientwise, refines this to a basis over the
invariants of `σ` (`TauCeti.MvPolynomial.basisMulC`).

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.2 (the Artin basis over symmetric polynomials) and
  §2.3 (the centre of `R(ν)`).
-/

public section

noncomputable section

namespace TauCeti

open _root_.MvPolynomial TauCeti.MvPolynomial Module Equiv

section Split

/-! ### Splitting off one fiber -/

variable {σ β : Type*} (f : σ → β) (y : β) [DecidableEq β]

/-- The fiber subgroup of the restriction of `f` to the complement of the fiber over `y`. -/
private abbrev complFiberSubgroup : Subgroup (Perm {x // ¬f x = y}) :=
  fiberSubgroup fun x : {x // ¬f x = y} => f x

variable {f y}

variable (R : Type*) [CommRing R]

omit [DecidableEq β] in
private theorem mapAlgHom_rename_eq_self {H : Subgroup (Perm {x // ¬f x = y})}
    {g : Perm {x // ¬f x = y}} (hg : g ∈ H)
    {p : MvPolynomial {x // f x = y} (MvPolynomial {x // ¬f x = y} R)}
    (hp : ∀ e, p.coeff e ∈ permInvariants R H) : mapAlgHom (rename g) p = p := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [mapAlgHom_apply, coeff_map]
  exact mem_permInvariants.1 (hp e) g hg

/-- Under `MvPolynomial.sumComplAlgEquiv`, the fiber subgroup invariants are the polynomials
symmetric in the fiber over `y` whose coefficients are invariant under the fiber subgroup of the
complement. -/
private theorem sumComplAlgEquiv_symm_mem_permInvariants_iff
    (p : MvPolynomial {x // f x = y} (MvPolynomial {x // ¬f x = y} R)) :
    (sumComplAlgEquiv R fun x => f x = y).symm p ∈ permInvariants R (fiberSubgroup f) ↔
      p ∈ permInvariants _ ⊤ ∧ ∀ e, p.coeff e ∈ permInvariants R (complFiberSubgroup f y) := by
  set q := (sumComplAlgEquiv R fun x => f x = y).symm p
  have hq : sumComplAlgEquiv R (fun x => f x = y) q = p := AlgEquiv.apply_symm_apply _ p
  have key (gA gB) (hg : Perm.subtypeCongr gA gB ∈ fiberSubgroup f)
      (h : q ∈ permInvariants R (fiberSubgroup f)) :
      rename gA (mapAlgHom (rename gB) p) = p := by
    rw [← hq, ← sumComplAlgEquiv_rename_subtypeCongr, mem_permInvariants.1 h _ hg]
  constructor
  · intro h
    refine ⟨mem_permInvariants.2 fun gA _ => ?_, fun e => mem_permInvariants.2 fun gB hgB => ?_⟩
    · simpa using key gA 1 (subtypeCongr_mem_fiberSubgroup gA (one_mem _)) h
    · simpa [coeff_map] using congrArg (fun r => r.coeff e)
        (key 1 gB (subtypeCongr_mem_fiberSubgroup 1 hgB) h)
  · rintro ⟨hsymm, hcoeff⟩
    refine mem_permInvariants.2 fun g hg => ?_
    obtain ⟨gA, gB, hgB, rfl⟩ := exists_subtypeCongr_eq_of_mem_fiberSubgroup (y := y) hg
    apply (sumComplAlgEquiv R fun x => f x = y).injective
    rw [sumComplAlgEquiv_rename_subtypeCongr, hq, mapAlgHom_rename_eq_self R hgB hcoeff,
      mem_permInvariants.1 hsymm gA (Subgroup.mem_top _)]

private theorem mem_map_sumComplAlgEquiv_iff
    (p : MvPolynomial {x // f x = y} (MvPolynomial {x // ¬f x = y} R)) :
    p ∈ (permInvariants R (fiberSubgroup f)).map
        (sumComplAlgEquiv R fun x => f x = y).toAlgHom ↔
      p ∈ permInvariants _ ⊤ ∧ ∀ e, p.coeff e ∈ permInvariants R (complFiberSubgroup f y) := by
  rw [← sumComplAlgEquiv_symm_mem_permInvariants_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · exact fun h => ⟨_, h, by simp⟩

end Split

section Main

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable (R : Type*) [CommRing R]

/-- A basis of `R[σ]` over the fiber subgroup invariants, indexed by a type whose cardinality is
the order of the fiber subgroup. -/
private theorem exists_basis_permInvariants_fiberSubgroup {β : Type*} (n : ℕ) :
    ∀ {σ : Type*} [Finite σ], Nat.card σ = n → ∀ f : σ → β,
      ∃ (κ : Type) (_ : Fintype κ), Fintype.card κ = Nat.card (fiberSubgroup f) ∧
        Nonempty (Basis κ (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ _ hn f
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨x⟩⟩
  · -- No variables: the invariants are everything, and the Artin basis has one vector.
    have htop : fiberSubgroup f = ⊤ := eq_top_iff.2 fun g _ => by
      rw [Subsingleton.elim g 1]
      exact one_mem _
    refine ⟨ArtinExponent 0, inferInstance, by simp [htop], ⟨?_⟩⟩
    rw [htop, permInvariants_top]
    exact artinMonomialBasisOfEquiv R 0 (Equiv.equivOfIsEmpty _ _)
  · -- Split off the fiber `A` of `x`; its complement `B` has fewer variables.
    let A := {z // f z = f x}
    let B := {z // ¬f z = f x}
    let S := MvPolynomial B R
    obtain ⟨κ, _, hκ, ⟨c⟩⟩ := ih _ (hn ▸ Finite.card_subtype_lt (not_not.2 rfl)) rfl
      (fun z : B => f z)
    let bA : Basis (ArtinExponent (Nat.card A)) (permInvariants S ⊤) (MvPolynomial A S) :=
      (artinMonomialBasisOfEquiv S _ (Finite.equivFin A).symm).mapCoeffs
        (Subalgebra.equivOfEq _ _ permInvariants_top.symm).toRingEquiv
        (fun _ _ => by simp [Subalgebra.smul_def])
    let b := basisMulC c bA (mem_map_sumComplAlgEquiv_iff R)
    refine ⟨κ × ArtinExponent (Nat.card A), inferInstance, ?_,
      ⟨b.mapₛₗ ((permInvariants R (fiberSubgroup f)).equivMapSemilinear
        (sumComplAlgEquiv R fun z => f z = f x)).symm⟩⟩
    rw [Fintype.card_prod, card_artinExponent, hκ, natCard_fiberSubgroup_eq_factorial_mul f (f x),
      mul_comm]

variable {σ β : Type*} [Finite σ] (f : σ → β)

/-- Polynomials form a free module over the invariants of a fiber subgroup. -/
instance instFreePermInvariantsFiberSubgroup :
    Module.Free (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R) := by
  obtain ⟨κ, _, -, ⟨b⟩⟩ := exists_basis_permInvariants_fiberSubgroup R _ rfl f
  exact .of_basis b

/-- Polynomials are a finite module over the invariants of a fiber subgroup. -/
instance instFinitePermInvariantsFiberSubgroup :
    Module.Finite (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R) := by
  obtain ⟨κ, _, -, ⟨b⟩⟩ := exists_basis_permInvariants_fiberSubgroup R _ rfl f
  exact .of_basis b

/-- Over a nonzero ring, the rank of the polynomials over the invariants of a fiber subgroup is
the order of the fiber subgroup. -/
@[simp]
theorem finrank_permInvariants_fiberSubgroup [Nontrivial R] :
    finrank (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R) =
      Nat.card (fiberSubgroup f) := by
  obtain ⟨κ, _, hκ, ⟨b⟩⟩ := exists_basis_permInvariants_fiberSubgroup R _ rfl f
  rw [finrank_eq_card_basis b, hκ]

open Finset in
omit [Finite σ] in
/-- Over a nonzero ring, the rank of the polynomials over the invariants of a fiber subgroup is
the product of the factorials of the fiber sizes. -/
theorem finrank_permInvariants_fiberSubgroup_eq_prod [Fintype σ] [Fintype β] [DecidableEq β]
    [Nontrivial R] :
    finrank (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R) =
      ∏ i, (#{a | f a = i}).factorial := by
  rw [finrank_permInvariants_fiberSubgroup, natCard_fiberSubgroup]

end Main

end TauCeti
