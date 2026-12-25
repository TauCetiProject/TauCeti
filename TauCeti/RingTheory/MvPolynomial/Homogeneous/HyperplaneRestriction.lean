/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Expansion
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.Basic
import TauCeti.Combinatorics.Enumerative.Macaulay.Operators
import TauCeti.LinearAlgebra.End.GenericRank
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Green's hyperplane restriction theorem

Let `I` be a homogeneous ideal of the polynomial ring `k[X_i : i ∈ σ]` in finitely many variables
over an infinite field, and let `d ≥ 1`. For a general linear form `ℓ = ∑ᵢ cᵢ Xᵢ`, that is, for all
coefficient vectors `c` off a hypersurface `F = 0`, the Hilbert function of the restriction to the
hyperplane `ℓ = 0` satisfies

`H(I + (ℓ); d) ≤ H(I; d)_⟨d⟩`,

where `a ↦ a_⟨d⟩` is the lower Macaulay operator `Nat.macaulayLower d`, which lowers by one the top
entries of the Macaulay expansion of `a` in degree `d`.

"General" is expressed with Tau Ceti's polynomial Zariski topology on `σ → k`: over any field the
set of `c` for which `H(I + (ℓ); d)` is at most a given number is open.

The field has to be infinite for the theorem to produce a linear form. For `k = 𝔽₂`,
`I = (xy(x + y))` and `d = 3`, one has `H(I; 3) = 3` and `3_⟨3⟩ = 0`, but every linear form over
`𝔽₂` divides `xy(x + y)` or vanishes, and none satisfies the bound.

## Main results

* `Ideal.IsHomogeneous.isOpen_polynomialTopology_hilbertFunction_sup_linearForm_le`: the condition
  `H(I + (ℓ); d) ≤ m` on the coefficients of `ℓ` is Zariski open, over any field.
* `Ideal.IsHomogeneous.exists_hilbertFunction_sup_linearForm_le`: **Green's hyperplane restriction
  theorem**.

## Implementation notes

The proof is an induction on `d` and on `H(I; 1)`. The latter takes the place of the number of
variables: adding to `I` a linear form outside `I` lowers it, so no change of coordinates is needed.
For the inductive step let `ℓ` and `ℓ'` be general and `b = H(I + (ℓ); d)`, the least possible
value. Multiplication by `ℓ'` gives

`b = H(I + (ℓ) + (ℓ'); d) + H((I + (ℓ)) : ℓ'; d - 1)`.

The first term is at most `b_⟨d⟩` by the induction on `H(I; 1)`. The second is at most
`H((I : ℓ') + (ℓ); d - 1)`, hence, by the induction on `d`, at most `c_⟨d - 1⟩` with
`c = H((I : ℓ'); d - 1) = H(I; d) - H(I + (ℓ'); d) ≤ H(I; d) - b`. So
`b - b_⟨d⟩ ≤ (H(I; d) - b)_⟨d - 1⟩`, and `Nat.le_macaulayLower_add` gives `b ≤ H(I; d)_⟨d⟩`.

## References

* M. Green, *Restrictions of linear series to hyperplanes, and some results of Macaulay and
  Gotzmann*, Lecture Notes in Math. 1389 (1989), 76–86.
* C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*,
  arXiv:math/9504203v1 (1995), Theorem 2.2. The proof here follows the one given there, with the
  induction on the number of variables replaced as described above.
-/

public section

open MvPolynomial Module TauCeti Topology

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal

variable {σ k : Type*} [Fintype σ] [Field k]

/-- The linear form with a given coefficient vector, as a linear map. -/
private noncomputable def linForm : (σ → k) →ₗ[k] MvPolynomial σ k :=
  Fintype.linearCombination k X

private theorem linForm_eq_sum (c : σ → k) : linForm c = ∑ i, C (c i) * X i := by
  simp [linForm, Fintype.linearCombination_apply, smul_eq_C_mul]

private theorem isHomogeneous_linForm (c : σ → k) : (linForm c).IsHomogeneous 1 := by
  simpa [linForm, Fintype.linearCombination_apply] using
    sum_smul_X_pow_mem_homogeneousSubmodule c 1

private theorem IsHomogeneous.sup_linForm {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (c : σ → k) :
    (I ⊔ span {linForm c}).IsHomogeneous (homogeneousSubmodule σ k) :=
  hI.sup (homogeneous_span _ _ fun _ hx ↦ ⟨1, hx ▸ isHomogeneous_linForm c⟩)

/-- For fixed `I` and `s`, the values `H((I : ℓ); s)` are the ranks of a linear family of linear
maps, namely of the multiplications by `ℓ` from the forms of degree `s` to `k[X] ⧸ I` in degree
`1 + s`. -/
private theorem exists_finrank_range_eq_hilbertFunction_colon (I : Ideal (MvPolynomial σ k))
    (s : ℕ) :
    ∃ φ : (σ → k) →ₗ[k] homogeneousSubmodule σ k s →ₗ[k]
        GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I (1 + s),
      ∀ c, finrank k (LinearMap.range (φ c)) = (I.colon {linForm c}).hilbertFunction s := by
  let μ (c : σ → k) (p : homogeneousSubmodule σ k s) :
      GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I (1 + s) :=
    ⟨Ideal.Quotient.mkₐ k I (linForm c * p),
      GradedAlgebra.mk_mem_quotientPiece _ I ((isHomogeneous_linForm c).mul p.property)⟩
  refine ⟨LinearMap.mk₂ k μ
    (fun _ _ _ ↦ Subtype.ext <| by simp only [μ, map_add, add_mul, Submodule.coe_add])
    (fun _ _ _ ↦ Subtype.ext <| by simp only [μ, map_smul, smul_mul_assoc, Submodule.coe_smul])
    (fun _ _ _ ↦ Subtype.ext <| by simp only [μ, map_add, mul_add, Submodule.coe_add])
    (fun _ _ _ ↦ Subtype.ext <| by simp only [μ, map_smul, mul_smul_comm, Submodule.coe_smul]),
    fun c ↦ ?_⟩
  rw [hilbertFunction_def, (Submodule.equivMapOfInjective _
    (ColonQuotient.mulColon_injective k I (linForm c)) _).finrank_eq,
    ← Submodule.finrank_map_subtype_eq]
  -- Both sides are now the dimension of the space of classes `ℓ * p`, `p` a form of degree `s`.
  refine congrArg (fun U : Submodule k (MvPolynomial σ k ⧸ I) ↦ finrank k U) ?_
  rw [GradedAlgebra.quotientPiece_def _ (I.colon {linForm c}), ← Submodule.map_comp,
    ← LinearMap.range_comp, ← LinearMap.range_domRestrict]
  congr 1
  ext p
  simp [μ]

/-- The condition `H(I + (ℓ); d) ≤ m` on `ℓ` is Zariski open: in positive degree it bounds from
below the rank of multiplication by `ℓ`. -/
private theorem IsHomogeneous.isOpen_hilbertFunction_sup_linForm_le
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (d m : ℕ) :
    IsOpen[polynomialTopology σ k]
      {c | (I ⊔ span {linForm c}).hilbertFunction d ≤ m} := by
  let := polynomialTopology σ k
  rcases d with _ | s
  · simp_rw [fun c ↦ hI.hilbertFunction_sup_span_singleton_of_lt (isHomogeneous_linForm c) one_pos]
    exact isOpen_const
  · obtain ⟨φ, hφ⟩ := exists_finrank_range_eq_hilbertFunction_colon I s
    have h := φ.isOpen_modulePolynomialTopology_le_finrank_range (I.hilbertFunction (s + 1) - m)
    rw [modulePolynomialTopology_pi] at h
    convert h using 3 with c
    have := hI.hilbertFunction_sup_span_singleton_add (isHomogeneous_linForm c) s
    rw [hφ, add_comm s 1]
    omega

/-- **The Hilbert function of a hyperplane restriction is upper semicontinuous.** For a homogeneous
ideal `I` over any field, the condition `H(I + (∑ᵢ cᵢ Xᵢ); d) ≤ m` on the coefficient vector `c` is
open in the polynomial Zariski topology. -/
theorem IsHomogeneous.isOpen_polynomialTopology_hilbertFunction_sup_linearForm_le
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (d m : ℕ) :
    IsOpen[polynomialTopology σ k]
      {c | (I ⊔ span {∑ i, C (c i) * X i}).hilbertFunction d ≤ m} := by
  simpa only [linForm_eq_sum] using hI.isOpen_hilbertFunction_sup_linForm_le d m

/-- If not every linear form lies in `I`, then adding a suitable one lowers `H(I; 1)`. -/
private theorem IsHomogeneous.exists_hilbertFunction_one_sup_linForm_lt
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (h : I.hilbertFunction 1 ≠ 0) :
    ∃ c, (I ⊔ span {linForm c}).hilbertFunction 1 < I.hilbertFunction 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, (X i : MvPolynomial σ k) ∉ I := by
    by_contra! hX
    refine h (hilbertFunction_eq_zero_iff.2 fun p hp ↦ ?_)
    rw [homogeneousSubmodule_one_eq_span_X] at hp
    exact (Submodule.span_le (p := I.restrictScalars k)).2 (Set.range_subset_iff.2 hX) hp
  have hc : linForm (Pi.single i 1 : σ → k) = X i := by simp [linForm]
  refine ⟨Pi.single i 1, ?_⟩
  have hadd := hI.hilbertFunction_sup_span_singleton_add (isHomogeneous_X k i) 0
  have hcolon : (I.colon {(X i : MvPolynomial σ k)}).hilbertFunction 0 ≠ 0 := fun h0 ↦ hi <| by
    simpa using hilbertFunction_eq_zero_iff.1 h0 1 (isHomogeneous_one σ k)
  rw [add_zero] at hadd
  rw [hc]
  omega

/-- The numerical part of the inductive step, for two linear forms `ℓ` and `ℓ'` satisfying the
conditions which hold for general ones. -/
private theorem IsHomogeneous.hilbertFunction_sup_linForm_le_of_general
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) {d : ℕ}
    {c c' : σ → k}
    (hmin : (I ⊔ span {linForm c}).hilbertFunction (d + 1) ≤
      (I ⊔ span {linForm c'}).hilbertFunction (d + 1))
    (htwo : (I ⊔ span {linForm c'} ⊔ span {linForm c}).hilbertFunction (d + 1) ≤
      Nat.macaulayLower (d + 1) ((I ⊔ span {linForm c}).hilbertFunction (d + 1)))
    (hcolon : (I.colon {linForm c'} ⊔ span {linForm c}).hilbertFunction d ≤
      Nat.macaulayLower d ((I.colon {linForm c'}).hilbertFunction d)) :
    (I ⊔ span {linForm c}).hilbertFunction (d + 1) ≤
      Nat.macaulayLower (d + 1) (I.hilbertFunction (d + 1)) := by
  have hI' := hI.hilbertFunction_sup_span_singleton_add (isHomogeneous_linForm c') d
  have hJ := (hI.sup_linForm c).hilbertFunction_sup_span_singleton_add (isHomogeneous_linForm c') d
  rw [add_comm 1 d] at hI' hJ
  rw [sup_right_comm] at htwo
  -- `(I : ℓ') + (ℓ) ⊆ (I + (ℓ)) : ℓ'`
  have hle : I.colon {linForm c'} ⊔ span {linForm c} ≤
      (I ⊔ span {linForm c}).colon {linForm c'} := by
    refine sup_le (Submodule.colon_mono le_sup_left subset_rfl) ?_
    rw [span_singleton_le_iff_mem, Submodule.mem_colon_singleton]
    exact Ideal.mul_mem_right _ _ (mem_sup_right (mem_span_singleton_self _))
  have hanti := hilbertFunction_antitone d hle
  have hlow := Nat.macaulayLower_monotone d (a := (I.colon {linForm c'}).hilbertFunction d)
    (b := I.hilbertFunction (d + 1) - (I ⊔ span {linForm c}).hilbertFunction (d + 1)) (by omega)
  dsimp only at hanti
  have hstep := Nat.le_macaulayLower_add (d := d)
    (a := (I ⊔ span {linForm c}).hilbertFunction (d + 1))
    (c := I.hilbertFunction (d + 1) - (I ⊔ span {linForm c}).hilbertFunction (d + 1)) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at hstep

/-- Green's bound holds for some linear form. -/
private theorem IsHomogeneous.exists_hilbertFunction_sup_linForm_le [Infinite k] (d : ℕ) :
    ∀ {I : Ideal (MvPolynomial σ k)}, I.IsHomogeneous (homogeneousSubmodule σ k) →
      ∃ c, (I ⊔ span {linForm c}).hilbertFunction (d + 1) ≤
        Nat.macaulayLower (d + 1) (I.hilbertFunction (d + 1)) := by
  let := polynomialTopology σ k
  have := irreducibleSpace_polynomialTopology (σ := σ) (R := k)
  -- If all linear forms lie in `I`, then both sides vanish.
  have hzero (e : ℕ) {I : Ideal (MvPolynomial σ k)} (h : I.hilbertFunction 1 = 0) :
      (I ⊔ span {linForm 0}).hilbertFunction (e + 1) ≤
        Nat.macaulayLower (e + 1) (I.hilbertFunction (e + 1)) :=
    ((hilbertFunction_antitone (e + 1) le_sup_left).trans_eq
      (hilbertFunction_eq_zero_of_le h (Nat.le_add_left 1 e))).trans (Nat.zero_le _)
  induction d with
  | zero =>
    intro I hI
    by_cases h : I.hilbertFunction 1 = 0
    · exact ⟨0, hzero 0 h⟩
    · obtain ⟨c, hc⟩ := hI.exists_hilbertFunction_one_sup_linForm_lt h
      exact ⟨c, by simpa using Nat.le_sub_one_of_lt hc⟩
  | succ d ihd =>
    intro I hI
    induction hr : I.hilbertFunction 1 using Nat.strong_induction_on generalizing I with
    | _ r ihr =>
    by_cases h : I.hilbertFunction 1 = 0
    · exact ⟨0, hzero (d + 1) h⟩
    -- `ℓ₀` attains the least value of `H(I + (ℓ); d + 2)`, and so do general linear forms.
    let f (c : σ → k) : ℕ := (I ⊔ span {linForm c}).hilbertFunction (d + 1 + 1)
    obtain ⟨c₀, hmin⟩ : ∃ c₀, ∀ c, f c₀ ≤ f c := ⟨Function.argmin f, fun c ↦ Function.argmin_le f c⟩
    have hopen := hI.isOpen_hilbertFunction_sup_linForm_le (d + 1 + 1) (f c₀)
    -- Take such a form `ℓ₁` outside `I`; the induction on `H(I; 1)` applies to `I + (ℓ₁)` and
    -- gives `ℓ'`, and the induction on the degree applies to `I : ℓ'`.
    obtain ⟨c₁, hc₁, hlt⟩ := nonempty_preirreducible_inter hopen
      (hI.isOpen_hilbertFunction_sup_linForm_le 1 (I.hilbertFunction 1 - 1))
      ⟨c₀, Set.mem_ofPred.2 le_rfl⟩
      ((hI.exists_hilbertFunction_one_sup_linForm_lt h).imp fun _ ↦ Nat.le_sub_one_of_lt)
    rw [Set.mem_ofPred_eq] at hc₁ hlt
    obtain ⟨c', hc'⟩ := ihr _ (by omega) (hI.sup_linForm c₁) rfl
    have hcolon := hI.colon_singleton ⟨1, isHomogeneous_linForm c'⟩
    -- For fixed `ℓ'`, a general `ℓ` satisfies all the conditions at once.
    obtain ⟨c, ⟨hc, htwo⟩, hthree⟩ := nonempty_preirreducible_inter
      (hopen.inter ((hI.sup_linForm c').isOpen_hilbertFunction_sup_linForm_le (d + 1 + 1)
        ((I ⊔ span {linForm c'} ⊔ span {linForm c₁}).hilbertFunction (d + 1 + 1))))
      (hcolon.isOpen_hilbertFunction_sup_linForm_le (d + 1) _) ⟨c₁, hc₁, Set.mem_ofPred.2 le_rfl⟩
      (ihd hcolon)
    rw [Set.mem_ofPred_eq] at hc htwo
    refine ⟨c, hI.hilbertFunction_sup_linForm_le_of_general (hc.trans (hmin c')) ?_ hthree⟩
    rw [sup_right_comm] at hc'
    exact htwo.trans (hc'.trans (Nat.macaulayLower_monotone _ (hc₁.trans (hmin c))))

/-- **Green's hyperplane restriction theorem.** Let `I` be a homogeneous ideal of a polynomial ring
in finitely many variables over an infinite field and `d ≥ 1`. There is a nonzero polynomial `F`
such that every linear form `ℓ = ∑ᵢ cᵢ Xᵢ` with `F(c) ≠ 0` satisfies
`H(I + (ℓ); d) ≤ H(I; d)_⟨d⟩`, where `a ↦ a_⟨d⟩` is the lower Macaulay operator. -/
theorem IsHomogeneous.exists_hilbertFunction_sup_linearForm_le [Infinite k]
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) {d : ℕ}
    (hd : 0 < d) :
    ∃ F : MvPolynomial σ k, F ≠ 0 ∧ ∀ c : σ → k, eval c F ≠ 0 →
      (I ⊔ span {∑ i, C (c i) * X i}).hilbertFunction d ≤
        Nat.macaulayLower d (I.hilbertFunction d) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨c, hc⟩ := hI.exists_hilbertFunction_sup_linForm_le d
  rw [linForm_eq_sum] at hc
  obtain ⟨F, hF, hsub⟩ := isOpen_polynomialTopology_iff.1
    (hI.isOpen_polynomialTopology_hilbertFunction_sup_linearForm_le (d + 1) _) c hc
  exact ⟨F, fun h ↦ hF (by simp [h]), fun _ hx ↦ hsub hx⟩

end Ideal
