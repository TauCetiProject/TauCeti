/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.CentralScalars
public import TauCeti.RepresentationTheory.KLR.Sequence
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.FiberSubgroup
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Invariants of fixed-content polynomial families

The polynomial module of a fixed-content quiver Hecke algebra consists of one polynomial
summand for each sequence in `TauCeti.KLR.Seq ν`. Its invariant families are those fixed by
simultaneous permutation of the variables and the sequence labels.

Evaluation at any sequence identifies these invariants with the polynomials invariant under
its Young subgroup. The polynomial module is finite free over this invariant algebra, of rank
`ν.degree!` over a nonzero coefficient ring. It has a basis of monomials, each in a single
summand, whose generating function of colour-weighted degrees per sequence is the product of the
q-factorials of the colour multiplicities. This is the polynomial factor in the freeness of
the quiver Hecke algebra over its centre and in its graded rank. Colours may be infinite, and
the coefficient ring may have zero divisors.

The construction reuses `TauCeti.KLR.evalFiberInvariants_surjective` for arbitrary polynomial
families and `TauCeti.finrank_permInvariants_fiberSubgroup` for Young-subgroup invariants.

## Implementation notes

The component twisting and orbit–stabilizer freeness argument specialize the all-sequence
construction in `TauCeti/RepresentationTheory/KLR/Polynomial/InvariantFree.lean`, in particular
its private `orbitTuplesEquiv` construction, to the single orbit of sequences of content `ν`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial TauCeti.MvPolynomial Module BraidGroup

universe u

variable {I k : Type*} {ν : I →₀ ℕ}

section Semiring

variable [CommSemiring k]

/-- Families of polynomials of content `ν` invariant under simultaneous permutation of strand
variables and colour sequences. -/
def contentPolynomialInvariants (ν : I →₀ ℕ) (k : Type*) [CommSemiring k] :
    Subalgebra k (Seq ν → MvPolynomial (Fin ν.degree) k) where
  carrier := {f | ∀ (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν),
    f (w • i) = rename w (f i)}
  algebraMap_mem' r := by simp
  add_mem' hf hg := by intro w i; simp [hf w i, hg w i]
  mul_mem' hf hg := by intro w i; simp [hf w i, hg w i]

/-- The defining invariance equation for fixed-content polynomial families. -/
@[simp]
theorem mem_contentPolynomialInvariants {f : Seq ν → MvPolynomial (Fin ν.degree) k} :
    f ∈ contentPolynomialInvariants ν k ↔
      ∀ (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν), f (w • i) = rename w (f i) := Iff.rfl

/-- Invariance of fixed-content families can be tested on adjacent strand exchanges. -/
theorem mem_contentPolynomialInvariants_iff_adjacent
    {f : Seq ν → MvPolynomial (Fin ν.degree) k} :
    f ∈ contentPolynomialInvariants ν k ↔
      ∀ (r : Fin (ν.degree - 1)) (i : Seq ν),
        f (transposition r • i) = rename (transposition r) (f i) :=
  TauCeti.MvPolynomial.family_equivariant_iff_adjacent

/-- Restrict an invariant family on all colour sequences to the sequences of content `ν`. -/
def restrictInvariantPolynomialFamilies : invariantPolynomialFamilies I (Fin ν.degree) k →ₐ[k]
    contentPolynomialInvariants ν k :=
  (AlgHom.pi fun i : Seq ν ↦
    (Pi.evalAlgHom k (fun _ : Fin ν.degree → I ↦ MvPolynomial (Fin ν.degree) k)
      (i : Fin ν.degree → I)).comp
        (invariantPolynomialFamilies I (Fin ν.degree) k).val).codRestrict _ fun f ↦ by
      intro w i
      exact (mem_invariantPolynomialFamilies.mp f.property) w i

/-- Restriction evaluates the original family at the underlying colour sequence. -/
@[simp]
theorem restrictInvariantPolynomialFamilies_apply
    (f : invariantPolynomialFamilies I (Fin ν.degree) k) (i : Seq ν) :
    (restrictInvariantPolynomialFamilies f : Seq ν → MvPolynomial (Fin ν.degree) k) i =
      (f : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) i := (rfl)

/-- Restriction precomposes the underlying polynomial family with the sequence coercion. -/
@[simp]
theorem val_restrictInvariantPolynomialFamilies
    (f : invariantPolynomialFamilies I (Fin ν.degree) k) :
    (restrictInvariantPolynomialFamilies f).val = fun i : Seq ν => f.val i := (rfl)

/-- The invariant algebra of fixed-content polynomial families is the Young-subgroup invariant
algebra at any chosen sequence. The equivalence evaluates the family at that sequence. -/
def contentPolynomialInvariantsEquiv (i : Seq ν) : contentPolynomialInvariants ν k ≃ₐ[k]
    permInvariants k (fiberSubgroup i) := by
  let ev : contentPolynomialInvariants ν k →ₐ[k] permInvariants k (fiberSubgroup i) :=
    ((Pi.evalAlgHom k (fun _ : Seq ν ↦ MvPolynomial (Fin ν.degree) k) i).comp
      (contentPolynomialInvariants ν k).val).codRestrict _ fun f ↦ by
        rw [mem_permInvariants]
        intro w hw
        have hi : w • i = i := (Seq.smul_eq_self_iff w i).mpr (mem_fiberSubgroup.mp hw)
        exact ((mem_contentPolynomialInvariants.mp f.property) w i).symm.trans
          (congrArg (fun j ↦ f.val j) hi)
  refine AlgEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    funext j
    obtain ⟨w, rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin ν.degree)) i j
    rw [(mem_contentPolynomialInvariants.mp f.property) w i,
      (mem_contentPolynomialInvariants.mp g.property) w i]
    exact congrArg (rename w) (congrArg Subtype.val h)
  · intro p
    obtain ⟨f, hf⟩ := evalFiberInvariants_surjective (k := k) (i : Fin ν.degree → I) p
    refine ⟨restrictInvariantPolynomialFamilies f, Subtype.ext ?_⟩
    simpa [ev] using congrArg Subtype.val hf

/-- The invariant-algebra equivalence evaluates at its chosen sequence. -/
@[simp]
theorem coe_contentPolynomialInvariantsEquiv_apply (i : Seq ν)
    (f : contentPolynomialInvariants ν k) :
    (contentPolynomialInvariantsEquiv i f : MvPolynomial (Fin ν.degree) k) = f.val i := (rfl)

/-- At the chosen sequence, the inverse invariant-algebra equivalence returns the input
polynomial. -/
@[simp]
theorem contentPolynomialInvariantsEquiv_symm_apply_self (i : Seq ν)
    (p : permInvariants k (fiberSubgroup i)) :
    ((contentPolynomialInvariantsEquiv i).symm p).val i = p.val := by
  simpa only [coe_contentPolynomialInvariantsEquiv_apply] using
    congrArg Subtype.val ((contentPolynomialInvariantsEquiv i).apply_symm_apply p)

/-- Every invariant family of fixed content is the restriction of an invariant family on all
colour sequences. -/
theorem restrictInvariantPolynomialFamilies_surjective :
    Function.Surjective (restrictInvariantPolynomialFamilies (ν := ν) (k := k)) := by
  let i : Seq ν := Classical.choice inferInstance
  intro g
  obtain ⟨f, hf⟩ := evalFiberInvariants_surjective (i : Fin ν.degree → I)
    (contentPolynomialInvariantsEquiv i g)
  refine ⟨f, (contentPolynomialInvariantsEquiv i).injective (Subtype.ext ?_)⟩
  simpa only [coe_evalFiberInvariants_apply, coe_contentPolynomialInvariantsEquiv_apply,
    restrictInvariantPolynomialFamilies_apply] using congrArg Subtype.val hf

/-- The family extending a Young-subgroup invariant polynomial is computed by permuting its
variables along any permutation taking the chosen sequence to the requested sequence. -/
@[simp]
theorem contentPolynomialInvariantsEquiv_symm_apply_smul (i : Seq ν)
    (p : permInvariants k (fiberSubgroup i)) (w : Equiv.Perm (Fin ν.degree)) :
    ((contentPolynomialInvariantsEquiv i).symm p).val (w • i) = rename w p.val := by
  rw [(mem_contentPolynomialInvariants.mp
    ((contentPolynomialInvariantsEquiv i).symm p).property) w i]
  rw [contentPolynomialInvariantsEquiv_symm_apply_self]

end Semiring

section Freeness

variable [CommRing k]

/-- A permutation from a fixed sequence to another sequence of the same content. -/
private def toSequence (i j : Seq ν) : Equiv.Perm (Fin ν.degree) :=
  (MulAction.exists_smul_eq (Equiv.Perm (Fin ν.degree)) i j).choose

private theorem toSequence_smul (i j : Seq ν) : toSequence i j • i = j :=
  (MulAction.exists_smul_eq (Equiv.Perm (Fin ν.degree)) i j).choose_spec

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Moving every polynomial component back to a chosen sequence makes the invariant scalars
act diagonally through the Young-subgroup invariant algebra at that sequence. -/
private def contentPolynomialEquiv (i : Seq ν) :
    (Seq ν → MvPolynomial (Fin ν.degree) k) ≃ₛₗ[
      ((contentPolynomialInvariantsEquiv (k := k) i).toRingEquiv :
        contentPolynomialInvariants ν k →+* permInvariants k (fiberSubgroup i))]
      (Seq ν → MvPolynomial (Fin ν.degree) k) where
  toAddEquiv := (AlgEquiv.piCongrRight fun j : Seq ν ↦
    MvPolynomial.renameEquiv k (toSequence i j).symm).toAddEquiv
  map_smul' c f := by
    ext j
    have hc : c.val j = rename (toSequence i j) (c.val i) := by
      simpa only [toSequence_smul] using
        (mem_contentPolynomialInvariants.mp c.property) (toSequence i j) i
    simp [Subalgebra.smul_def, hc, rename_rename]

private theorem contentPolynomialEquiv_symm_apply (i : Seq ν)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (j : Seq ν) :
    (contentPolynomialEquiv i).symm f j = rename (toSequence i j) (f j) := (rfl)

variable (ν k)

/-- Fixed-content polynomial families form a free module over their invariant algebra. -/
instance instFreeContentPolynomialInvariants :
    Free (contentPolynomialInvariants ν k) (Seq ν → MvPolynomial (Fin ν.degree) k) := by
  let i : Seq ν := Classical.choice inferInstance
  exact Free.of_equiv (contentPolynomialEquiv (k := k) i).symm

/-- Fixed-content polynomial families are finite over their invariant algebra. -/
instance instFiniteContentPolynomialInvariants :
    Module.Finite (contentPolynomialInvariants ν k) (Seq ν → MvPolynomial (Fin ν.degree) k) := by
  let i : Seq ν := Classical.choice inferInstance
  exact Module.Finite.of_surjective (contentPolynomialEquiv (k := k) i).symm.toLinearMap
    (contentPolynomialEquiv i).symm.surjective

variable {ν k}

/-- Over a nonzero ring, the polynomial module of content `ν` has rank `ν.degree!` over the
invariant polynomial families. -/
@[simp]
theorem finrank_contentPolynomialInvariants [Nontrivial k] :
    finrank (contentPolynomialInvariants ν k) (Seq ν → MvPolynomial (Fin ν.degree) k) =
      ν.degree.factorial := by
  let i : Seq ν := Classical.choice inferInstance
  rw [(contentPolynomialEquiv (k := k) i).finrank_eqₛₗ, finrank_pi_fintype]
  simp only [finrank_permInvariants_fiberSubgroup, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card]
  classical
  let e : MulAction.stabilizer (Equiv.Perm (Fin ν.degree)) i ≃ fiberSubgroup i :=
    Equiv.subtypeEquivRight fun w ↦ by
      rw [MulAction.mem_stabilizer_iff, mem_fiberSubgroup, Seq.smul_eq_self_iff]
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (Fin ν.degree)) i
  rw [MulAction.orbit_eq_univ] at h
  simp only [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.Set.univ (Seq ν)),
    Nat.card_perm, Nat.card_fin] at h
  rwa [Nat.card_congr e] at h

variable (ν k) in
/-- **Graded rank of the fixed-content polynomial families over the invariant families.** The
polynomial module `Pol(ν) = ⊕_(j ∈ Seq ν) k[y₁, …, yₙ] e(j)` has a basis over the invariant
families consisting of monomials `y ^ e(j, c)` placed in a single summand `j`. For weights `t`
attached to the colours, the weights `∏ r, t (j r) ^ e(j, c) r` of the basis monomials of the
summand `j` sum to `∏_y [ν y]_(t y)!`, the product of the q-factorials of the colour
multiplicities. When the variable `y_r` of the summand `j` has degree `2 d_(j r)`, the basis
monomials are homogeneous, and for `t y = q ^ (2 d_y)` the right side, summed over `j`, is the
graded rank of `Pol(ν)` over the invariant families. -/
theorem exists_basis_contentPolynomialInvariants_eq_single_prod_X_pow [DecidableEq I] :
    ∃ (κ : Type) (_ : Fintype κ)
      (b : Basis (Seq ν × κ) (contentPolynomialInvariants ν k)
        (Seq ν → MvPolynomial (Fin ν.degree) k))
      (e : Seq ν × κ → Fin ν.degree → ℕ),
      (∀ x, b x = Pi.single x.1 (∏ r, X r ^ e x r)) ∧
      ∀ (S : Type u) [CommSemiring S] (t : I → S) (j : Seq ν),
        ∑ c, ∏ r, t (j r) ^ e (j, c) r = ν.prod fun y m => qFactorial (t y) m := by
  let i : Seq ν := Classical.choice inferInstance
  -- The colours of `i`, valued in the finite support of `ν`.
  let i' : Fin ν.degree → ν.support := fun r => ⟨i r, i.apply_mem_support r⟩
  obtain ⟨κ, _, b₀, e₀, hb₀, hgen⟩ := exists_basis_permInvariants_fiberSubgroup_eq_prod_X_pow.{u}
    k i'
  have hG : permInvariants k (fiberSubgroup i') =
      permInvariants k (fiberSubgroup (i : Fin ν.degree → I)) :=
    congrArg (permInvariants k) (fiberSubgroup_comp_of_injective Subtype.val_injective i').symm
  let b₁ := b₀.mapCoeffs (Subalgebra.equivOfEq _ _ hG).toRingEquiv fun _ _ => by
    simp [Subalgebra.smul_def]
  let b := ((Pi.basis fun _ : Seq ν => b₁).mapₛₗ (contentPolynomialEquiv i).symm).reindex
    (Equiv.sigmaEquivProd _ _)
  refine ⟨κ, inferInstance, b, fun x r => e₀ x.2 ((toSequence i x.1).symm r), fun x => ?_,
    fun S _ t j => ?_⟩
  · obtain ⟨j₀, c⟩ := x
    simp only [b, Basis.reindex_apply, Basis.mapₛₗ_apply, Pi.basis_apply,
      Equiv.sigmaEquivProd_symm_apply]
    change (fun j => rename (R := k) (toSequence i j)
      ((Pi.single j₀ (b₁ c) : Seq ν → MvPolynomial (Fin ν.degree) k) j)) = _
    funext j
    rw [Pi.apply_single (fun j => rename (R := k) (toSequence i j)) (fun _ => map_zero _)]
    congr 1
    rw [show b₁ c = b₀ c from b₀.mapCoeffs_apply _ _ c, hb₀, map_prod]
    conv_rhs => rw [← Equiv.prod_comp (toSequence i j₀)]
    simp
  · -- Reindex the strands along a permutation taking `i` to `j`.
    have hj (c : κ) : ∏ r, t (j r) ^ e₀ c ((toSequence i j).symm r) =
        ∏ s, t (i' s) ^ e₀ c s := by
      rw [← Equiv.prod_comp (toSequence i j)]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hjr : j ((toSequence i j) s) = i s := by
        simpa using (congrArg (fun l : Seq ν => l (toSequence i j s)) (toSequence_smul i j)).symm
      simp [hjr, i']
    simp only [hj, hgen S fun y => t y, sum_pow_sum_artinExponent]
    rw [Finsupp.prod, ← Finset.prod_coe_sort ν.support]
    refine Finset.prod_congr rfl fun y _ => congrArg _ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← i.card_filter_apply_eq y]
    simp [i', Subtype.ext_iff]

end Freeness

end TauCeti.KLR
