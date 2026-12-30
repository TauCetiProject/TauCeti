/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
public import TauCeti.RingTheory.MvPolynomial.Initial.Ideal
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Initial.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Initial.StandardMonomials
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import TauCeti.RingTheory.PowerSeries.InvOneSubPow
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Bézout's theorem for `n` equations in `n` unknowns

Let `k` be a field and `f₁, …, fₙ` polynomials in `n` variables, of total degrees `d₁, …, dₙ`. The
*leading form* of `fᵢ` is its homogeneous component of degree `dᵢ`. If the leading forms generate an
ideal with finite-dimensional quotient, then `k[x₁, …, xₙ] ⧸ (f₁, …, fₙ)` is finite-dimensional, of
dimension `d₁ ⋯ dₙ` (`TauCeti.MvPolynomial.finrank_quotient_eq_prod_totalDegree`). Over an
algebraically closed field this counts the common zeros of the `fᵢ` with multiplicity, and over any
extension field it bounds their number.

The hypothesis says that the system has no solutions at infinity, and it cannot be dropped: `xy - 1`
and `xy + y - 2` have the single common zero `(1, 1)`, not four, and both leading forms are `xy`.
Zero polynomials and constants are allowed: with a nonzero constant among the `fᵢ` both sides are
`0`, and a zero polynomial among them is excluded by the hypothesis unless another is a nonzero
constant. For `n = 0` both sides are `1`.

The variables and the equations are indexed by finite types `σ` and `ι` of the same cardinality.

## Main results

* `TauCeti.MvPolynomial.hilbertFunction_span_range_eq_coeff`: the Hilbert function of the quotient
  by `n` forms of degrees `dᵢ`, when it is finite-dimensional, is the coefficient sequence of
  `∏ᵢ (∑_{0 ≤ j < dᵢ} Xʲ)`.
  A degree-zero generator gives an empty sum.
* `TauCeti.MvPolynomial.exists_isHomogeneous_and_eq_sum_mul_of_moduleFinite_quotient`:
  over a commutative ring, forms above the degree bound have homogeneous cofactors.
* `TauCeti.MvPolynomial.finrank_quotient_eq_prod_of_isHomogeneous`: such a quotient has dimension
  `∏ᵢ dᵢ`.
* `TauCeti.MvPolynomial.weightInitialIdeal_span_range_eq`: if the leading forms of the `fᵢ` have a
  finite-dimensional quotient, they generate the ideal of leading forms of `(f₁, …, fₙ)`.
* `TauCeti.MvPolynomial.finrank_quotient_eq_prod_totalDegree`: Bézout's theorem.
* `TauCeti.MvPolynomial.finsum_mem_pointMultiplicity_eq_prod_totalDegree`: over an algebraically
  closed field the multiplicities of the common zeros add up to `∏ᵢ dᵢ`.
* `TauCeti.MvPolynomial.finite_zeroLocus_and_ncard_le_prod_totalDegree`: over any extension field
  there are at most `∏ᵢ dᵢ` common zeros.

## Implementation notes

When all the degrees are positive, the leading forms are a regular sequence
(`TauCeti.MvPolynomial.isRegular_of_finite_quotient`), which gives their Hilbert function.
Regularity also shows that they generate the ideal of all leading forms of `(f₁, …, fₙ)`
(`RingTheory.Sequence.IsWeaklyRegular.weightInitialIdeal_ofList`, for the weight `1`). If some
degree is zero, the hypothesis forces one of the `fᵢ` to be a nonzero constant; both ideals are then
the unit ideal, and this case is handled separately. In both cases passing to the ideal of leading
forms does not change the dimension of the quotient (`Ideal.finrank_quotient_weightInitialIdeal`).

## References

* D. Cox, J. Little, D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Springer GTM 185, 2005,
  Chapter 3, Theorem (5.5), p. 115 (Bézout's dimension formula).
* I. Peeva, *Graded Syzygies*, Exercise 16.4 (Hilbert series of a complete intersection).

For homogeneous cofactor extraction, compare B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), `exists_isHomogeneous_eq_sum_mul_of_mem_span`.
Here we specialize the weighted component lemma after establishing ideal membership by
Hilbert function vanishing over residue fields and Nakayama's lemma.
-/

public section

open MvPolynomial

namespace TauCeti.MvPolynomial

variable {k σ ι : Type*} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : ι → MvPolynomial σ k} {d : ι → ℕ}

/-- If the Hilbert function of the quotient by forms of degrees `dᵢ` is the coefficient sequence of
`∏ᵢ (∑_{0 ≤ j < dᵢ} Xʲ)`, the dimension of the quotient is `∏ᵢ dᵢ`. -/
private theorem finrank_quotient_eq_prod_of_hilbertFunction_eq [Finite σ] [Fintype ι]
    (hg : ∀ i, (g i).IsHomogeneous (d i))
    (h : ∀ s, ((Ideal.span (Set.range g)).hilbertFunction s : ℤ) =
      (∏ i, ∑ j ∈ Finset.range (d i), Polynomial.X ^ j : Polynomial ℤ).coeff s) :
    Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) = ∏ i, d i := by
  have hhom : (Ideal.span (Set.range g)).IsHomogeneous (homogeneousSubmodule σ k) :=
    Ideal.homogeneous_span _ _ (Set.forall_mem_range.mpr fun i ↦
      ⟨d i, (mem_homogeneousSubmodule _ _).mpr (hg i)⟩)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum, ← Nat.cast_prod] using
    hhom.finrank_quotient_eq_eval_one h

variable [Fintype σ] [Fintype ι]

/-- The Hilbert function of a complete intersection of forms of positive degree. -/
private theorem hilbertFunction_span_range_eq_coeff_of_pos
    (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] (s : ℕ) :
    ((Ideal.span (Set.range g)).hilbertFunction s : ℤ) =
      (∏ i, ∑ j ∈ Finset.range (d i), Polynomial.X ^ j : Polynomial ℤ).coeff s := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  -- The Hilbert series of the quotient is `(1 - X)⁻ⁿ ∏ᵢ (1 - X ^ dᵢ)`.
  have h := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    (homogeneousSubmodule σ k) (List.ofFn fun i ↦ (g (e i), d (e i)))
    (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact (mem_homogeneousSubmodule _ _).mpr (hg (e i)))
    (by
      rw [List.map_ofFn]
      exact (isRegular_ofFn_of_finite_quotient e (fun i ↦ ⟨d i, hd i, hg i⟩)
        hcard.le).toIsWeaklyRegular)
  have hspan : Ideal.ofList ((List.ofFn fun i ↦ (g (e i), d (e i))).map Prod.fst) =
      Ideal.span (Set.range g) := by
    rw [List.map_ofFn, Ideal.ofList_ofFn]
    exact congrArg _ (EquivLike.range_comp g e)
  rw [hspan, List.map_ofFn, List.prod_ofFn] at h
  simp only [Function.comp_def, TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at h
  rw [PowerSeries.mk_multichoose_eq_invOneSubPow,
    Equiv.prod_comp e fun i ↦ (1 - PowerSeries.X ^ d i : PowerSeries ℤ)] at h
  -- Cancel `(1 - X)ⁿ`, using that there are as many forms as variables.
  rw [TauCeti.prod_one_sub_pow, Finset.card_univ, hcard, ← mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, one_mul] at h
  have hs := congrArg (PowerSeries.coeff s) h
  rw [PowerSeries.coeff_mk, ← Ideal.hilbertFunction_def] at hs
  rw [hs, ← Polynomial.coeff_coe, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_prod, map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X]

/-- Forms, as many as there are variables, with a finite-dimensional quotient: either one of them
is a nonzero constant, or all their degrees are positive. -/
private theorem exists_degree_eq_zero_and_ne_zero_or_forall_pos
    (hcard : Fintype.card ι = Fintype.card σ) (hg : ∀ i, (g i).IsHomogeneous (d i))
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    (∃ i, d i = 0 ∧ g i ≠ 0) ∨ ∀ i, 0 < d i := by
  classical
  by_contra! h
  obtain ⟨h0, i₀, hi₀⟩ := h
  -- A form of degree zero then vanishes, so it is also a form of degree one and of degree two;
  -- the two choices give different products of degrees for the same quotient.
  have key (c : ℕ) (hc : 0 < c) :
      Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) =
        ∏ i, if d i = 0 then c else d i := by
    have hg' (i : ι) : (g i).IsHomogeneous (if d i = 0 then c else d i) := by
      split_ifs with hi
      · exact h0 i hi ▸ isHomogeneous_zero σ k c
      · exact hg i
    refine finrank_quotient_eq_prod_of_hilbertFunction_eq hg'
      (hilbertFunction_span_range_eq_coeff_of_pos hcard hg' fun i ↦ ?_)
    split_ifs with hi
    · exact hc
    · exact Nat.pos_of_ne_zero hi
  refine ((key 1 one_pos).symm.trans (key 2 two_pos)).not_lt
    (Finset.prod_lt_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩)
  · split_ifs <;> omega
  · split_ifs <;> omega
  · simp [Nat.le_zero.mp hi₀]

/-- **The Hilbert function of a complete intersection.** Let `gᵢ` be forms of degrees `dᵢ` over a
field, as many as there are variables, whose quotient is finite-dimensional. The dimension of the
degree-`s` part of the quotient is the coefficient of `Xˢ` in
`∏ᵢ (∑_{0 ≤ j < dᵢ} Xʲ)`. -/
theorem hilbertFunction_span_range_eq_coeff (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i))
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] (s : ℕ) :
    ((Ideal.span (Set.range g)).hilbertFunction s : ℤ) =
      (∏ i, ∑ j ∈ Finset.range (d i), Polynomial.X ^ j : Polynomial ℤ).coeff s := by
  obtain ⟨i, hi, hi0⟩ | hd := exists_degree_eq_zero_and_ne_zero_or_forall_pos hcard hg
  · rw [(hi ▸ hg i : (g i).IsHomogeneous 0).eq_top_of_mem hi0
        (Ideal.subset_span (Set.mem_range_self i)),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp
  · exact hilbertFunction_span_range_eq_coeff_of_pos hcard hg hd s

section Cofactors

variable {R : Type*} [CommRing R] {G : ι → MvPolynomial σ R}

-- Reduce the generators modulo a maximal ideal and apply the field formula.
private theorem map_mem_span_of_degree_bound (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (G i).IsHomogeneous (d i))
    [Module.Finite R (MvPolynomial σ R ⧸ Ideal.span (Set.range G))]
    {s : ℕ} (hs : ∑ i, (d i - 1) < s) (m : Ideal R) [m.IsMaximal]
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous s) :
    map (Ideal.Quotient.mk m) p ∈ (Ideal.span (Set.range G)).map (map (Ideal.Quotient.mk m)) := by
  let := Ideal.Quotient.field m
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ (R ⧸ m) :=
    mapAlgHom (Ideal.Quotient.mkₐ R m)
  let I := Ideal.span (Set.range G)
  let J := I.map (map (Ideal.Quotient.mk m))
  have : Module.Finite R (MvPolynomial σ (R ⧸ m) ⧸ J) :=
    Module.Finite.of_surjective (Ideal.quotientMapₐ J φ (Ideal.le_comap_map (I := I))).toLinearMap
      (Ideal.quotientMap_surjective (f := φ.toRingHom) (H := Ideal.le_comap_map)
        (map_surjective _ (Ideal.Quotient.mk_surjective (I := m))))
  have hfin := Module.Finite.of_restrictScalars_finite R (R ⧸ m) (MvPolynomial σ (R ⧸ m) ⧸ J)
  unfold J I at hfin
  rw [Ideal.map_span, ← Set.range_comp] at hfin ⊢
  have hdeg : (∏ i, ∑ j ∈ Finset.range (d i), Polynomial.X ^ j : Polynomial ℤ).natDegree < s :=
    (Polynomial.natDegree_prod_le _ _).trans_lt <| (Finset.sum_le_sum fun i _ ↦
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (Polynomial.natDegree_X_pow_le j).trans (Nat.le_sub_one_of_lt (Finset.mem_range.1 hj)))
      |>.trans_lt hs
  have hH := hilbertFunction_span_range_eq_coeff (g := map (Ideal.Quotient.mk m) ∘ G) hcard
    (fun i ↦ (hg i).map (Ideal.Quotient.mk m)) s
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, Nat.cast_eq_zero,
    Ideal.hilbertFunction_eq_zero_iff] at hH
  exact hH _ ((mem_homogeneousSubmodule _ _).mpr (hp.map _))

-- The colon ideal annihilates the degree-s quotient. If it were proper, reduction modulo
-- a maximal ideal containing it would contradict Nakayama's lemma.
private theorem homogeneousSubmodule_le_span_of_degree_bound
    (hcard : Fintype.card ι = Fintype.card σ) (hg : ∀ i, (G i).IsHomogeneous (d i))
    [Module.Finite R (MvPolynomial σ R ⧸ Ideal.span (Set.range G))]
    {s : ℕ} (hs : ∑ i, (d i - 1) < s) :
    homogeneousSubmodule σ R s ≤ (Ideal.span (Set.range G)).restrictScalars R := by
  rw [← Submodule.colon_eq_top_iff_le]
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hred : homogeneousSubmodule σ R s ≤
      (Ideal.span (Set.range G)).restrictScalars R ⊔ m • homogeneousSubmodule σ R s := by
    intro p hp
    have hp' := (mem_homogeneousSubmodule _ _).mp hp
    obtain ⟨q, hq, he⟩ := (Ideal.mem_map_iff_of_surjective _
      (map_surjective _ (Ideal.Quotient.mk_surjective (I := m)))).mp
        (map_mem_span_of_degree_bound hcard hg hs m hp')
    have hdiff : p - q ∈ m • (⊤ : Submodule R (MvPolynomial σ R)) := by
      have hk : p - q ∈ RingHom.ker (map (Ideal.Quotient.mk m)) := by
        rw [RingHom.mem_ker, map_sub, he, sub_self]
      rw [ker_map, Ideal.mk_ker] at hk
      rw [Ideal.smul_top_eq_map]
      exact hk
    have hpart : homogeneousComponent s (p - q) ∈ m • homogeneousSubmodule σ R s := by
      refine Submodule.smul_induction_on hdiff ?_ ?_
      · intro r hr x _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem _ _)
      · intro x y hx hy
        rw [map_add]
        exact add_mem hx hy
    refine Submodule.mem_sup.mpr ⟨homogeneousComponent s q, ?_, _, hpart, ?_⟩
    · exact homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _
        (Set.forall_mem_range.mpr fun i ↦ ⟨d i, (mem_homogeneousSubmodule _ _).mpr (hg i)⟩)) hq s
    · rw [map_sub, homogeneousComponent_eq_self hp', add_sub_cancel]
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (homogeneousSubmodule_fg σ R s) le_rfl hred
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by
    simpa using m.sub_mem (hle (Submodule.mem_colon_iff_le.mpr hr')) hr))

/-- Let there be as many forms `G i` as variables, with quotient finite as an `R`-module.
Every form of degree `s > ∑ᵢ (dᵢ - 1)` is a sum of the generators times homogeneous cofactors
of degrees `s - dᵢ`. Subtraction is truncated in ℕ, so a degree-zero generator contributes zero
to the bound. -/
theorem exists_isHomogeneous_and_eq_sum_mul_of_moduleFinite_quotient
    (hcard : Fintype.card ι = Fintype.card σ) (hg : ∀ i, (G i).IsHomogeneous (d i))
    [Module.Finite R (MvPolynomial σ R ⧸ Ideal.span (Set.range G))]
    {f : MvPolynomial σ R} {s : ℕ} (hs : ∑ i, (d i - 1) < s) (hf : f.IsHomogeneous s) :
    ∃ p : ι → MvPolynomial σ R, (∀ i, (p i).IsHomogeneous (s - d i)) ∧ f = ∑ i, G i * p i := by
  have hmem : f ∈ Ideal.span (Set.range G) :=
    homogeneousSubmodule_le_span_of_degree_bound hcard hg hs ((mem_homogeneousSubmodule _ _).mpr hf)
  obtain ⟨p, he, hd⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
    (w := (1 : σ → ℕ)) hg hmem s
  refine ⟨p, fun i x hx ↦ Nat.eq_sub_of_add_eq (hd i x (mem_support_iff.mpr hx)), ?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at he
  rw [← homogeneousComponent_eq_self hf, homogeneousComponent, ← he]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end Cofactors

/-- **Bézout's theorem for forms.** Let `gᵢ` be forms of degrees `dᵢ` over a field, as many as there
are variables, whose quotient is finite-dimensional. The dimension of the quotient is `∏ᵢ dᵢ`. -/
theorem finrank_quotient_eq_prod_of_isHomogeneous (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i))
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) = ∏ i, d i :=
  finrank_quotient_eq_prod_of_hilbertFunction_eq hg (hilbertFunction_span_range_eq_coeff hcard hg)

variable {f : ι → MvPolynomial σ k}

/-- Let `fᵢ` be polynomials over a field, as many as there are variables, whose leading forms have
a finite-dimensional quotient. The leading forms generate the ideal of leading forms of the ideal
generated by the `fᵢ`. -/
theorem weightInitialIdeal_span_range_eq (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    (Ideal.span (Set.range f)).weightInitialIdeal (1 : σ → ℕ) =
      Ideal.span (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)) := by
  have hg (i : ι) : (homogeneousComponent (f i).totalDegree (f i)).IsHomogeneous
      (f i).totalDegree := homogeneousComponent_isHomogeneous _ _
  obtain ⟨i, hi, hi0⟩ | hd := exists_degree_eq_zero_and_ne_zero_or_forall_pos hcard hg
  · -- Some `f i` is a nonzero constant, and both ideals are the unit ideal.
    rw [((totalDegree_zero_iff_isHomogeneous σ).mp hi).eq_top_of_mem
        (fun h ↦ hi0 (by rw [h, map_zero])) (Ideal.subset_span (Set.mem_range_self i)),
      (hi ▸ hg i : (homogeneousComponent (f i).totalDegree (f i)).IsHomogeneous 0).eq_top_of_mem
        hi0 (Ideal.subset_span (Set.mem_range_self i))]
    simp
  · -- Otherwise the leading forms are a regular sequence.
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hmap : (List.ofFn (f ∘ e)).map (weightInitialForm (1 : σ → ℕ)) =
        List.ofFn ((fun i ↦ homogeneousComponent (f i).totalDegree (f i)) ∘ e) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i ↦ weightInitialForm_one_weight _)
    have hreg := (isRegular_ofFn_of_finite_quotient e (fun i ↦ ⟨_, hd i, hg i⟩)
      hcard.le).toIsWeaklyRegular
    rw [← hmap] at hreg
    have h := hreg.weightInitialIdeal_ofList
    rwa [hmap, Ideal.ofList_ofFn, Ideal.ofList_ofFn, EquivLike.range_comp,
      EquivLike.range_comp] at h

/-- **Bézout's theorem for `n` equations in `n` unknowns.** Let `fᵢ` be polynomials over a field, as
many as there are variables, whose leading forms have a finite-dimensional quotient. The quotient by
the `fᵢ` is finite-dimensional, and its dimension is the product of the total degrees. -/
theorem finrank_quotient_eq_prod_totalDegree (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ∧
      Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) =
        ∏ i, (f i).totalDegree := by
  have h := weightInitialIdeal_span_range_eq hcard hlead
  constructor
  · rwa [← Ideal.finite_quotient_weightInitialIdeal_iff (w := (1 : σ → ℕ)), h]
  · rw [← Ideal.finrank_quotient_weightInitialIdeal _ (1 : σ → ℕ), h]
    exact finrank_quotient_eq_prod_of_isHomogeneous hcard fun i ↦
      homogeneousComponent_isHomogeneous _ _

/-- **Bézout's theorem, counting points with multiplicity.** Over an algebraically closed field, let
`fᵢ` be polynomials, as many as there are variables, whose leading forms have a finite-dimensional
quotient. The multiplicities of the common zeros of the `fᵢ` add up to the product of the total
degrees. -/
theorem finsum_mem_pointMultiplicity_eq_prod_totalDegree [IsAlgClosed k]
    (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    ∑ᶠ a ∈ zeroLocus k (Ideal.span (Set.range f)),
        pointMultiplicity (Ideal.span (Set.range f)) a = ∏ i, (f i).totalDegree := by
  obtain ⟨_, h⟩ := finrank_quotient_eq_prod_totalDegree hcard hlead
  rw [finsum_mem_pointMultiplicity_eq_finrank, h]

/-- **The Bézout bound.** Let `fᵢ` be polynomials over a field, as many as there are variables,
whose leading forms have a finite-dimensional quotient. Over every extension field the `fᵢ` have
finitely many common zeros, at most the product of the total degrees. -/
theorem finite_zeroLocus_and_ncard_le_prod_totalDegree (K : Type*) [Field K] [Algebra k K]
    (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    (zeroLocus K (Ideal.span (Set.range f))).Finite ∧
      (zeroLocus K (Ideal.span (Set.range f))).ncard ≤ ∏ i, (f i).totalDegree := by
  obtain ⟨_, h⟩ := finrank_quotient_eq_prod_totalDegree hcard hlead
  refine ⟨Ideal.finite_zeroLocus K _, ?_⟩
  rw [← h, ← Nat.card_coe_set_eq, Nat.card_congr (Ideal.zeroLocusEquivAlgHom _)]
  exact card_algHom_le_finrank k _ K

end TauCeti.MvPolynomial
