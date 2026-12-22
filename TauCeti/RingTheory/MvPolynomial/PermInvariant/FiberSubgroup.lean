/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.Algebra.MvPolynomial.Sum

/-!
# Polynomials over the invariants of a fiber subgroup

For a map `f : σ → β` on a finite set of variables, `TauCeti.fiberSubgroup f` is the Young
subgroup of the permutations of `σ` that move every variable within its fiber. Its invariants
`TauCeti.MvPolynomial.permInvariants R (fiberSubgroup f)` are the polynomials that are symmetric
separately in the variables of each fiber. This file proves that `R[σ]` is a free module of
finite type over these invariants, over every commutative ring. Over a nonzero ring its rank is
the order of the fiber subgroup, that is the product of the factorials of the fiber sizes. For a
constant map this is the freeness of polynomials over symmetric polynomials, with rank `n!`
over a nonzero ring
(`TauCeti.finrank_symmetricSubalgebra_mvPolynomial`).

In the quiver Hecke algebra `R(ν)` on `n` strands, the polynomial families indexed by colour
sequences of content `ν` that are invariant under the symmetric group are, by evaluation at one
sequence `𝐢`, the polynomials invariant under the fiber subgroup of `𝐢 : Fin n → I`. The
freeness proved here is the polynomial input to the freeness of `R(ν)` over its centre and to
the factor `∏ⱼ [νⱼ]!` in its graded rank.

## Main results

* `TauCeti.instFreePermInvariantsFiberSubgroup`: `R[σ]` is free over the fiber
  subgroup invariants.
* `TauCeti.finrank_permInvariants_fiberSubgroup`: over a nonzero ring its rank is the order
  of the fiber subgroup.
* `TauCeti.finrank_permInvariants_fiberSubgroup_eq_prod`: over a nonzero ring the rank is
  the product of the factorials of the fiber sizes.
* `TauCeti.exists_basis_permInvariants_fiberSubgroup_eq_prod_X_pow`: there is a basis of
  monomials whose generating function of fiber-weighted degrees is the product over the fibers
  of the sums `∑ₐ t ^ |a|` over their Artin exponents. Over a nonzero ring this is the graded rank.

## Implementation notes

The construction splits off one fiber `A` with complement `B`, so that the fiber subgroup is
`Perm A` times the fiber subgroup of `B` (`TauCeti.subtypeCongrEquivFiberSubgroup`). Moving the
variables of `B` into the coefficients, `R[σ] ≅ R[B][A]` (`MvPolynomial.sumComplAlgEquiv`), and
the invariants become the symmetric polynomials in the variables of `A` whose coefficients are
invariant under the fiber subgroup of `B`. The Artin monomials are a basis over the symmetric
polynomials with coefficients in `R[B]` (`TauCeti.artinMonomialBasisOfEquiv`), and a basis of
`R[B]` over its own invariants, applied coefficientwise, refines this to a basis over the
invariants of `σ` (`TauCeti.MvPolynomial.basisMulC`). Both bases consist of monomials, so the
refined one does too, and its exponents on the fiber `A` are the Artin exponents.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.2 (the Artin basis over symmetric polynomials) and
  §2.3 (the centre of `R(ν)`).
-/

public section

noncomputable section

universe u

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

/-- The generating function of the fiber-weighted degrees of the Artin exponents for an empty
fiber is `1`. -/
private theorem sum_artinExponent_zero {S : Type*} [CommSemiring S] (t : S) {m : ℕ} (hm : m = 0) :
    ∑ a : ArtinExponent m, t ^ ∑ i, (a i : ℕ) = 1 := by
  subst hm
  simp [ArtinExponent]

/-- Combining the Artin exponents of one fiber with the complement multiplies their
fiber-weighted generating functions. -/
private theorem sum_fiberWeight_split {σ β κ : Type*} [Fintype σ] [Fintype β] [Fintype κ]
    [DecidableEq β] (f : σ → β) (x : σ)
    (eA : {z // f z = f x} ≃ Fin (Nat.card {z // f z = f x}))
    (eB : κ → {z // ¬f z = f x} → ℕ) {S : Type*} [CommSemiring S] (t : β → S)
    (hgen : ∑ k, ∏ z : {z // ¬f z = f x}, t (f z) ^ eB k z =
      ∏ y, ∑ a : ArtinExponent (Nat.card {z : {z // ¬f z = f x} // f z = y}),
        t y ^ ∑ i, (a i : ℕ)) :
    ∑ k : κ × ArtinExponent (Nat.card {z // f z = f x}),
      ∏ s, t (f s) ^ (if h : f s = f x then (k.2 (eA ⟨s, h⟩) : ℕ) else eB k.1 ⟨s, h⟩) =
        ∏ y, ∑ a : ArtinExponent (Nat.card {s // f s = y}), t y ^ ∑ i, (a i : ℕ) := by
  let A := {z // f z = f x}
  let B := {z // ¬f z = f x}
  have hA (k : κ) (a : ArtinExponent (Nat.card A)) :
      ∏ s, t (f s) ^ (if h : f s = f x then (a (eA ⟨s, h⟩) : ℕ) else eB k ⟨s, h⟩) =
        t (f x) ^ (∑ i, (a i : ℕ)) * ∏ z : B, t (f z) ^ eB k z := by
    simp only [pow_dite, Fintype.prod_dite]
    rw [Fintype.prod_equiv eA _ (fun i => t (f x) ^ (a i : ℕ)) fun z => by rw [z.property],
      Finset.prod_pow_eq_pow_sum]
  have hB (y : β) (hy : y ≠ f x) : Nat.card {z : B // f z = y} = Nat.card {s // f s = y} :=
    Nat.card_congr <| Equiv.subtypeSubtypeEquivSubtype (p := fun z => ¬f z = f x)
      (q := fun z => f z = y) fun h h' => hy (h ▸ h')
  have hB₀ : Nat.card {z : B // f z = f x} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun z => z.val.property z.property⟩
  simp only [Fintype.sum_prod_type, hA, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hgen]
  rw [Fintype.prod_eq_mul_prod_compl (f x), Fintype.prod_eq_mul_prod_compl (f x),
    sum_artinExponent_zero _ hB₀, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [hB y (Finset.mem_compl.1 hy ∘ Finset.mem_singleton.2)]

/-- A basis of `R[σ]` over the fiber subgroup invariants, indexed by a type whose cardinality is
the order of the fiber subgroup, whose vectors are monomials `∏ₛ Xₛ ^ e k s` and whose
fiber-weighted degree generating function is the product of the Artin-exponent sums. -/
private theorem exists_basis_permInvariants_fiberSubgroup_of_card_eq {β : Type*} (n : ℕ) :
    ∀ {σ : Type*} [Fintype σ], Fintype.card σ = n → ∀ f : σ → β,
      ∃ (κ : Type) (_ : Fintype κ)
        (b : Basis κ (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R))
        (e : κ → σ → ℕ), Fintype.card κ = Nat.card (fiberSubgroup f) ∧
        (∀ k, (b k : MvPolynomial σ R) = ∏ s, X s ^ e k s) ∧
        ∀ [Fintype β] (S : Type u) [CommSemiring S] (t : β → S),
          ∑ k, ∏ s, t (f s) ^ e k s =
            ∏ y, ∑ a : ArtinExponent (Nat.card {s // f s = y}), t y ^ ∑ i, (a i : ℕ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ _ hn f
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨x⟩⟩
  · -- No variables: the invariants are everything, and `1` is a basis.
    have hgroup : fiberSubgroup f = ⊥ := Subsingleton.elim _ _
    have htop (p : MvPolynomial σ R) : p ∈ permInvariants R (fiberSubgroup f) :=
      by simp [hgroup]
    let eq : permInvariants R (fiberSubgroup f) ≃ₗ[permInvariants R (fiberSubgroup f)]
        MvPolynomial σ R :=
      .ofBijective (Algebra.linearMap _ _)
        ⟨fun p q h => Subtype.ext (by
          simpa only [Algebra.linearMap_apply, Subalgebra.algebraMap_apply] using h),
          fun p => ⟨⟨p, htop p⟩, by simp only [Algebra.linearMap_apply,
            Subalgebra.algebraMap_apply]⟩⟩
    refine ⟨Unit, inferInstance, (Basis.singleton Unit _).map eq, fun _ _ => 0, ?_, fun _ => ?_,
      fun _ _ t => ?_⟩
    · simp [hgroup]
    · simp only [eq, Basis.map_apply, Basis.singleton_apply]
      exact (LinearEquiv.ofBijective_apply _ _).trans (by simp)
    · simp
  · -- Split off the fiber `A` of `x`; its complement `B` has fewer variables.
    let A := {z // f z = f x}
    let B := {z // ¬f z = f x}
    let S := MvPolynomial B R
    let eA := Finite.equivFin A
    obtain ⟨κ, _, c, eB, hκ, hc, hgen⟩ :=
      ih _ (hn ▸ Fintype.card_subtype_lt (p := fun z => ¬f z = f x) (not_not.2 rfl)) rfl
        (fun z : B => f z)
    let bA : Basis (ArtinExponent (Nat.card A)) (permInvariants S ⊤) (MvPolynomial A S) :=
      (artinMonomialBasisOfEquiv S _ eA.symm).mapCoeffs
        (Subalgebra.equivOfEq _ _ permInvariants_top.symm).toRingEquiv
        (fun _ _ => by simp [Subalgebra.smul_def])
    let b := basisMulC c bA (mem_map_sumComplAlgEquiv_iff R)
    refine ⟨κ × ArtinExponent (Nat.card A), inferInstance,
      b.mapₛₗ ((permInvariants R (fiberSubgroup f)).equivMapSemilinear
        (sumComplAlgEquiv R fun z => f z = f x)).symm,
      fun k s => if h : f s = f x then (k.2 (eA ⟨s, h⟩) : ℕ) else eB k.1 ⟨s, h⟩, ?_,
      fun k => ?_, fun T _ t => ?_⟩
    · -- Cardinality: multiply the sizes of the complement basis and the Artin basis.
      rw [Fintype.card_prod, card_artinExponent, hκ,
        natCard_fiberSubgroup_eq_factorial_mul f (f x), mul_comm]
    · -- Vectors: transport the product of the Artin monomial and the complement monomial.
      simp only [pow_dite, Fintype.prod_dite]
      rw [Fintype.prod_equiv eA _ (fun i => X (eA.symm i : σ) ^ (k.2 i : ℕ))
        fun z => by rw [Equiv.symm_apply_apply]]
      simp only [b, bA, Basis.mapₛₗ_apply, Subalgebra.equivMapSemilinear_symm_apply,
        basisMulC_apply, Basis.mapCoeffs_apply, artinMonomialBasisOfEquiv_apply, hc, map_mul,
        map_prod, map_pow, sumComplAlgEquiv_symm_X (R := R) (p := fun z => f z = f x),
        sumComplAlgEquiv_symm_C_X (R := R) (p := fun z => f z = f x)]
      rw [mul_comm]
    · -- Generating function: apply the fiber-splitting identity to the induction hypothesis.
      exact sum_fiberWeight_split f x eA eB t (hgen T t)

variable {σ β : Type*} [Finite σ] (f : σ → β)

omit [Finite σ] in
/-- **Graded rank of polynomials over the invariants of a fiber subgroup.** `R[σ]` has a basis
over the fiber subgroup invariants consisting of monomials `∏ₛ Xₛ ^ e k s`: for any weights
`t y`, attached to all the variables of the fiber over `y`, the weights `∏ₛ t (f s) ^ e k s` of
the basis monomials sum to `∏_y ∑ₐ t y ^ |a|`, the sum over the Artin exponents `a` of the fiber
over `y`. When the variables over `y` have degree `c y`, the basis monomials are homogeneous,
and for `t y = q ^ c y` and nonzero `R` the left side is the graded rank of `R[σ]` over the
invariants. -/
theorem exists_basis_permInvariants_fiberSubgroup_eq_prod_X_pow [Fintype σ] [Fintype β] :
    ∃ (κ : Type) (_ : Fintype κ)
      (b : Basis κ (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R))
      (e : κ → σ → ℕ), (∀ k, (b k : MvPolynomial σ R) = ∏ s, X s ^ e k s) ∧
      ∀ (S : Type u) [CommSemiring S] (t : β → S),
        ∑ k, ∏ s, t (f s) ^ e k s =
          ∏ y, ∑ a : ArtinExponent (Nat.card {s // f s = y}), t y ^ ∑ i, (a i : ℕ) := by
  obtain ⟨κ, _, b, e, -, hb, hgen⟩ :=
    exists_basis_permInvariants_fiberSubgroup_of_card_eq.{u} R _ rfl f
  exact ⟨κ, inferInstance, b, e, hb, fun S _ t => hgen S t⟩

/-- Polynomials form a free module over the invariants of a fiber subgroup. -/
instance instFreePermInvariantsFiberSubgroup :
    Module.Free (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R) := by
  have := Fintype.ofFinite σ
  obtain ⟨κ, _, b, -⟩ := exists_basis_permInvariants_fiberSubgroup_of_card_eq.{0} R _ rfl f
  exact .of_basis b

/-- Polynomials are a finite module over the invariants of a fiber subgroup. -/
instance instFinitePermInvariantsFiberSubgroup :
    Module.Finite (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R) := by
  have := Fintype.ofFinite σ
  obtain ⟨κ, _, b, -⟩ := exists_basis_permInvariants_fiberSubgroup_of_card_eq.{0} R _ rfl f
  exact .of_basis b

/-- Over a nonzero ring, the rank of the polynomials over the invariants of a fiber subgroup is
the order of the fiber subgroup. -/
@[simp]
theorem finrank_permInvariants_fiberSubgroup [Nontrivial R] :
    finrank (permInvariants R (fiberSubgroup f)) (MvPolynomial σ R) =
      Nat.card (fiberSubgroup f) := by
  have := Fintype.ofFinite σ
  obtain ⟨κ, _, b, -, hκ, -⟩ := exists_basis_permInvariants_fiberSubgroup_of_card_eq.{0} R _ rfl f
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
