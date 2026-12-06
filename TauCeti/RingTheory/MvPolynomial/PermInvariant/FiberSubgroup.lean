/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
import Mathlib.Data.Finite.Perm
import TauCeti.Algebra.Algebra.Subalgebra.Basic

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

The construction splits off one fiber `A` with complement `B`. Moving the variables of `B` into the
coefficients, `R[σ] ≅ R[B][A]`, and the invariants become the symmetric polynomials in the
variables of `A` whose coefficients are invariant under the fiber subgroup of `B`. The Artin
monomials are a basis over the symmetric polynomials with coefficients in `R[B]`
(`TauCeti.artinMonomialBasisOfEquiv`), and a basis of `R[B]` over its own invariants, applied
coefficientwise, refines this to a basis over the invariants of `σ`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.2 (the Artin basis over symmetric polynomials) and
  §2.3 (the centre of `R(ν)`).
-/

public section

noncomputable section

namespace TauCeti

open _root_.MvPolynomial TauCeti.MvPolynomial Module Equiv

section CoefficientTower

/-! ### Refining a basis coefficientwise -/

variable {R S σ ι κ : Type*} [CommRing R] [CommRing S] [Algebra R S] {T : Subalgebra R S}

/-- The polynomial whose coefficients are the `j`-th coordinates, in the basis `c`, of the
coefficients of `p`. -/
private def coordPoly (c : Basis κ T S) (j : κ) (p : MvPolynomial σ S) : MvPolynomial σ S :=
  ∑ e ∈ p.support, monomial e (c.repr (p.coeff e) j : S)

private theorem coeff_coordPoly (c : Basis κ T S) (j : κ) (p : MvPolynomial σ S)
    (e : σ →₀ ℕ) : (coordPoly c j p).coeff e = c.repr (p.coeff e) j := by
  classical
  simp only [coordPoly, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq,
    ite_not]
  split_ifs with h <;> simp [h]

private theorem sum_C_mul_coordPoly [Fintype κ] (c : Basis κ T S) (p : MvPolynomial σ S) :
    ∑ j, C (c j) * coordPoly c j p = p := by
  ext e
  simp only [coeff_sum, coeff_C_mul, coeff_coordPoly]
  conv_rhs => rw [← c.sum_repr (p.coeff e)]
  simp [Subalgebra.smul_def, mul_comm]

private theorem coordPoly_mem_permInvariants (c : Basis κ T S) (j : κ)
    {H : Subgroup (Perm σ)} {p : MvPolynomial σ S} (hp : p ∈ permInvariants S H) :
    coordPoly c j p ∈ permInvariants S H := by
  rw [mem_permInvariants_iff_forall_coeff_mapDomain] at hp ⊢
  intro g hg e
  rw [coeff_coordPoly, coeff_coordPoly, hp g hg e]

variable [Finite ι] [Finite κ] (c : Basis κ T S) {H : Subgroup (Perm σ)}
  (b : Basis ι (permInvariants S H) (MvPolynomial σ S)) {K : Subalgebra R (MvPolynomial σ S)}
  (hK : ∀ p, p ∈ K ↔ p ∈ permInvariants S H ∧ ∀ e, p.coeff e ∈ T)

include hK in
private theorem linearIndependent_mul_C :
    LinearIndependent K fun x : ι × κ => C (c x.snd) * b x.fst := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hC (j : κ) : C (c j) ∈ permInvariants S H := (permInvariants S H).algebraMap_mem (c j)
  have hg (g : K) : (g : MvPolynomial σ S) ∈ permInvariants S H := ((hK _).1 g.property).1
  rw [Fintype.linearIndependent_iff]
  intro g hsum x
  -- Group the terms by the first index and use the independence of `b`.
  let s (i : ι) : permInvariants S H :=
    ⟨∑ j, C (c j) * (g (i, j) : MvPolynomial σ S), sum_mem fun j _ => mul_mem (hC j) (hg _)⟩
  have hs : ∑ i, s i • b i = 0 := by
    rw [← hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [s, Subalgebra.smul_def, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs0 : (s x.fst : MvPolynomial σ S) = 0 :=
    congrArg Subtype.val (Fintype.linearIndependent_iff.1 b.linearIndependent s hs x.fst)
  -- Compare coefficients and use the independence of `c`.
  refine Subtype.ext (MvPolynomial.ext _ _ fun e => ?_)
  have he : ∑ j, (⟨(g (x.fst, j) : MvPolynomial σ S).coeff e,
      ((hK _).1 (g _).property).2 e⟩ : T) • c j = 0 := by
    have := congrArg (fun q : MvPolynomial σ S => q.coeff e) hs0
    simp only [s, coeff_sum, coeff_C_mul] at this
    simpa [Subalgebra.smul_def, mul_comm] using this
  simpa using
    congrArg Subtype.val (Fintype.linearIndependent_iff.1 c.linearIndependent _ he x.snd)

include hK in
private theorem top_le_span_mul_C :
    ⊤ ≤ Submodule.span K (Set.range fun x : ι × κ => C (c x.snd) * b x.fst) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  intro p _
  rw [← b.sum_repr p]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, ← sum_C_mul_coordPoly c (b.repr p i : MvPolynomial σ S),
    Finset.sum_mul]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hk : coordPoly c j (b.repr p i : MvPolynomial σ S) ∈ K :=
    (hK _).2 ⟨coordPoly_mem_permInvariants c j (b.repr p i).property, fun e => by
      rw [coeff_coordPoly]
      exact SetLike.coe_mem _⟩
  have : C (c j) * coordPoly c j (b.repr p i : MvPolynomial σ S) * b i =
      (⟨_, hk⟩ : K) • (C (c j) * b i) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- Refine a basis over `H`-invariants by a basis `c` of the coefficient ring over `T`: the
products `C (c j) * b i` form a basis over the `H`-invariant polynomials with coefficients
in `T`. -/
private def basisMulC : Basis (ι × κ) K (MvPolynomial σ S) :=
  Basis.mk (linearIndependent_mul_C c b hK) (top_le_span_mul_C c b hK)

end CoefficientTower

section Split

/-! ### Splitting off one fiber -/

variable {σ β : Type*} (f : σ → β) (y : β) [DecidableEq β]

/-- The fiber subgroup of the restriction of `f` to the complement of the fiber over `y`. -/
private abbrev complFiberSubgroup : Subgroup (Perm {x // ¬f x = y}) :=
  fiberSubgroup fun x : {x // ¬f x = y} => f x

variable {f y}

private theorem subtypeCongr_mem_fiberSubgroup (gA : Perm {x // f x = y})
    {gB : Perm {x // ¬f x = y}} (hgB : gB ∈ complFiberSubgroup f y) :
    Perm.subtypeCongr gA gB ∈ fiberSubgroup f := by
  rw [mem_fiberSubgroup]
  intro x
  by_cases h : f x = y
  · simp only [Perm.subtypeCongr.apply, h, dite_true]
    exact (gA ⟨x, h⟩).property
  · simp only [Perm.subtypeCongr.apply, h, dite_false]
    exact mem_fiberSubgroup.1 hgB ⟨x, h⟩

private theorem exists_subtypeCongr_eq {g : Perm σ} (hg : g ∈ fiberSubgroup f) :
    ∃ gA : Perm {x // f x = y}, ∃ gB ∈ complFiberSubgroup f y, Perm.subtypeCongr gA gB = g := by
  have hp (x : σ) : f (g x) = y ↔ f x = y := by rw [mem_fiberSubgroup.1 hg x]
  refine ⟨g.subtypePerm hp, g.subtypePerm fun x => not_congr (hp x),
    mem_fiberSubgroup.2 fun x => mem_fiberSubgroup.1 hg x, ?_⟩
  ext x
  by_cases h : f x = y <;> simp [h]

variable (f y) in
/-- A fiber-preserving permutation is a permutation of the fiber over `y` together with a
fiber-preserving permutation of its complement. -/
private def prodEquivFiberSubgroup :
    Perm {x // f x = y} × complFiberSubgroup f y ≃ fiberSubgroup f :=
  Equiv.ofBijective
    (fun g => ⟨Perm.subtypeCongr g.fst g.snd,
      subtypeCongr_mem_fiberSubgroup g.fst g.snd.property⟩)
    ⟨fun g h hgh => by
      have := Perm.subtypeCongrHom_injective (fun x => f x = y)
        (a₁ := (g.fst, g.snd)) (a₂ := (h.fst, h.snd)) (congrArg Subtype.val hgh)
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.left (Subtype.ext this.right),
    fun g => by
      obtain ⟨gA, gB, hgB, h⟩ := exists_subtypeCongr_eq (y := y) g.property
      exact ⟨(gA, ⟨gB, hgB⟩), Subtype.ext h⟩⟩

omit [DecidableEq β] in
private theorem natCard_fiberSubgroup_eq_mul [Finite σ] :
    Nat.card (fiberSubgroup f) =
      (Nat.card {x // f x = y}).factorial * Nat.card (complFiberSubgroup f y) := by
  classical
  rw [← Nat.card_congr (prodEquivFiberSubgroup f y), Nat.card_prod, Nat.card_perm]

variable (R : Type*) [CommRing R]

variable (f y) in
/-- Moving the variables outside the fiber over `y` into the coefficients. -/
private def splitEquiv :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial {x // f x = y} (MvPolynomial {x // ¬f x = y} R) :=
  (renameEquiv R (Equiv.sumCompl fun x => f x = y).symm).trans (sumAlgEquiv R _ _)

private theorem splitEquiv_X_of_eq {x : σ} (h : f x = y) :
    splitEquiv f y R (X x) = X ⟨x, h⟩ := by
  simp only [splitEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x => f x = y) h, sumAlgEquiv_X_inl]

private theorem splitEquiv_X_of_ne {x : σ} (h : ¬f x = y) :
    splitEquiv f y R (X x) = C (X ⟨x, h⟩) := by
  simp only [splitEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x => f x = y) h, sumAlgEquiv_X_inr]

/-- Renaming by a split permutation acts on the fiber variables by renaming and on the
coefficients by renaming. -/
private theorem splitEquiv_rename_subtypeCongr (gA : Perm {x // f x = y})
    (gB : Perm {x // ¬f x = y}) (q : MvPolynomial σ R) :
    splitEquiv f y R (rename (Perm.subtypeCongr gA gB) q) =
      rename gA (mapAlgHom (rename gB) (splitEquiv f y R q)) := by
  have : (splitEquiv f y R).toAlgHom.comp (rename (Perm.subtypeCongr gA gB)) =
      ((rename gA).restrictScalars R).comp
        ((mapAlgHom (rename gB)).comp (splitEquiv f y R).toAlgHom) := by
    refine algHom_ext fun x => ?_
    by_cases h : f x = y
    · have h' : f (Perm.subtypeCongr gA gB x) = y := by
        simp only [Perm.subtypeCongr.apply, h, dite_true]
        exact (gA ⟨x, h⟩).property
      have hx : (⟨_, h'⟩ : {x // f x = y}) = gA ⟨x, h⟩ :=
        Subtype.ext (by simp [h])
      simp [splitEquiv_X_of_eq R h, splitEquiv_X_of_eq R h', hx]
    · have h' : ¬f (Perm.subtypeCongr gA gB x) = y := by
        simp only [Perm.subtypeCongr.apply, h, dite_false]
        exact (gB ⟨x, h⟩).property
      have hx : (⟨_, h'⟩ : {x // ¬f x = y}) = gB ⟨x, h⟩ :=
        Subtype.ext (by simp [h])
      simp [splitEquiv_X_of_ne R h, splitEquiv_X_of_ne R h', hx]
  exact congr($this q)

omit [DecidableEq β] in
private theorem mapAlgHom_rename_eq_self {H : Subgroup (Perm {x // ¬f x = y})}
    {g : Perm {x // ¬f x = y}} (hg : g ∈ H)
    {p : MvPolynomial {x // f x = y} (MvPolynomial {x // ¬f x = y} R)}
    (hp : ∀ e, p.coeff e ∈ permInvariants R H) : mapAlgHom (rename g) p = p := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [mapAlgHom_apply, coeff_map]
  exact mem_permInvariants.1 (hp e) g hg

/-- Under `splitEquiv`, the fiber subgroup invariants are the polynomials symmetric in the
fiber over `y` whose coefficients are invariant under the fiber subgroup of the complement. -/
private theorem splitEquiv_symm_mem_permInvariants_iff
    (p : MvPolynomial {x // f x = y} (MvPolynomial {x // ¬f x = y} R)) :
    (splitEquiv f y R).symm p ∈ permInvariants R (fiberSubgroup f) ↔
      p ∈ permInvariants _ ⊤ ∧ ∀ e, p.coeff e ∈ permInvariants R (complFiberSubgroup f y) := by
  set q := (splitEquiv f y R).symm p
  have hq : splitEquiv f y R q = p := (splitEquiv f y R).apply_symm_apply p
  have key (gA gB) (hg : Perm.subtypeCongr gA gB ∈ fiberSubgroup f)
      (h : q ∈ permInvariants R (fiberSubgroup f)) :
      rename gA (mapAlgHom (rename gB) p) = p := by
    rw [← hq, ← splitEquiv_rename_subtypeCongr, mem_permInvariants.1 h _ hg]
  constructor
  · intro h
    refine ⟨mem_permInvariants.2 fun gA _ => ?_, fun e => mem_permInvariants.2 fun gB hgB => ?_⟩
    · simpa using key gA 1 (subtypeCongr_mem_fiberSubgroup gA (one_mem _)) h
    · simpa [coeff_map] using congrArg (fun r => r.coeff e)
        (key 1 gB (subtypeCongr_mem_fiberSubgroup 1 hgB) h)
  · rintro ⟨hsymm, hcoeff⟩
    refine mem_permInvariants.2 fun g hg => ?_
    obtain ⟨gA, gB, hgB, rfl⟩ := exists_subtypeCongr_eq (y := y) hg
    apply (splitEquiv f y R).injective
    rw [splitEquiv_rename_subtypeCongr, hq, mapAlgHom_rename_eq_self R hgB hcoeff,
      mem_permInvariants.1 hsymm gA (Subgroup.mem_top _)]

private theorem mem_map_splitEquiv_iff
    (p : MvPolynomial {x // f x = y} (MvPolynomial {x // ¬f x = y} R)) :
    p ∈ (permInvariants R (fiberSubgroup f)).map (splitEquiv f y R).toAlgHom ↔
      p ∈ permInvariants _ ⊤ ∧ ∀ e, p.coeff e ∈ permInvariants R (complFiberSubgroup f y) := by
  rw [← splitEquiv_symm_mem_permInvariants_iff]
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
    let b := basisMulC c bA (mem_map_splitEquiv_iff R)
    refine ⟨ArtinExponent (Nat.card A) × κ, inferInstance, ?_,
      ⟨b.mapₛₗ ((permInvariants R (fiberSubgroup f)).equivMapSemilinear
        (splitEquiv f (f x) R)).symm⟩⟩
    rw [Fintype.card_prod, card_artinExponent, hκ,
      natCard_fiberSubgroup_eq_mul (f := f) (y := f x)]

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
