/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
import TauCeti.RingTheory.GradedAlgebra.DirectSum
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The elementary, complete and power-sum symmetric functions, and the fundamental theorem

The classical families of symmetric polynomials are stable under setting a variable to zero, so
they define symmetric functions: the elementary symmetric function `e_n`, the complete homogeneous
symmetric function `h_n`, and, for `n ≠ 0`, the power sum `p_n`. There is no stable zeroth power
sum: the zeroth power sum in `d` variables is the number `d`, which depends on the alphabet.

The main result is the **fundamental theorem of symmetric functions**: the elementary symmetric
functions `e₁, e₂, …` are algebraically independent generators of the ring `Λ_R` of symmetric
functions over a commutative ring. In finitely many variables this is Mathlib's
`MvPolynomial.esymmAlgEquiv`.

## Main definitions

* `TauCeti.stableEsymm R n`, `TauCeti.stableHsymm R n`: the symmetric functions `e_n` and `h_n`.
* `TauCeti.stablePsum R hn`: the power sum symmetric function `p_n`, for `hn : n ≠ 0`.
* `TauCeti.stablePsumPart R μ`: the power-sum product symmetric function `p_μ` of a partition `μ`.
* `TauCeti.SymmetricFunction.psumOrZero R n`: the power sum `p_n` in `Λ_R` for `n ≠ 0`, and `0` for
  `n = 0`.
* `TauCeti.SymmetricFunction.esymmAlgHom R`: the algebra homomorphism `R[X₀, X₁, …] → Λ_R` sending
  `X r` to `e_(r + 1)`.
* `TauCeti.SymmetricFunction.esymmAlgEquiv R`: this homomorphism as an algebra equivalence.

## Main results

* `TauCeti.stableSchur_ones`, `TauCeti.stableSchur_indiscrete`: `s_{(1ⁿ)} = e_n` and
  `s_{(n)} = h_n`.
* `TauCeti.stablePsum_one_eq_stableEsymm`: `p₁ = e₁`.
* `TauCeti.aeval_snoc_zero_esymm`: setting the last variable to `0` turns `e_d` in `n + 1`
  variables into `e_d` in `n` variables.
* `TauCeti.stableSymmetricMul_stablePsumPart`: `p_μ p_ν = p_ρ` when the parts of `ρ` are those of
  `μ` together with those of `ν`.
* `TauCeti.SymmetricFunction.of_stablePsumPart`: `p_μ = p_(μ₁) p_(μ₂) ⋯` in `Λ_R`;
  `TauCeti.SymmetricFunction.map_of_stablePsumPart` gives the value of a multiplicative map
  on `p_μ`, and `TauCeti.SymmetricFunction.of_stablePsumPart_eq_prod_map_psumOrZero` writes `p_μ`
  as a product over the parts of `μ` without positivity proofs.
* `TauCeti.SymmetricFunction.of_stablePsumPart_mem_adjoin`: `p_μ` lies in the subalgebra generated
  by the power sums of a set of degrees containing the parts of `μ`.
* `TauCeti.SymmetricFunction.psum_eq_specialization_psumOrZero_add`: the power sum `p_r` in `d`
  variables is the specialization of `p_r` for `r ≥ 1`, and `d` for `r = 0`.
* `TauCeti.SymmetricFunction.sum_X_pow_eq_specialization_psumOrZero`: `∑ᵢ Xᵢ ^ r` is the
  specialization of `p_r` for `r ≠ 0`.
* `TauCeti.SymmetricFunction.aeval_esymmAlgEquiv_symm`,
  `TauCeti.SymmetricFunction.eval₂_esymmAlgEquiv_symm`: substituting the elementary symmetric
  functions of `d` values into the polynomial representing a symmetric function `x` evaluates the
  specialization of `x` to `d` variables.
* `TauCeti.SymmetricFunction.eq_of_forall_aeval_esymm`: a polynomial is determined by its values
  at the elementary symmetric polynomials in every finite number of variables.
* `TauCeti.SymmetricFunction.algHom_ext`: algebra homomorphisms out of `Λ_R` are determined by
  their values on the elementary symmetric functions.
* `TauCeti.SymmetricFunction.isWeightedHomogeneous_esymmAlgEquiv_symm_of`: the polynomial in the
  elementary symmetric functions representing a symmetric function of degree `n` has weighted
  degree `n` for the weight `X r ↦ r + 1`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: (2.4) for the free generation of `Λ` by the `e_r`, and the definitions of `h_r`
  and `p_r`; Section 3 for `s_{(1ⁿ)} = e_n` and `s_{(n)} = h_n`.
-/

public section

namespace TauCeti

open MvPolynomial _root_.DirectSum

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The elementary symmetric function** `e_n`, the Schur function of the one-column partition
`(1ⁿ)`. -/
noncomputable def stableEsymm (n : ℕ) : stableSymmetricSubmodule R n :=
  stableSchur R (Nat.Partition.ones n)

/-- The elementary symmetric function `e_n`, read in `d` variables, is the elementary symmetric
polynomial. -/
@[simp]
theorem coe_stableSymmetricProj_stableEsymm (n d : ℕ) :
    (stableSymmetricProj R n d (stableEsymm R n) : MvPolynomial (Fin d) R) = esymm (Fin d) R n := by
  rw [stableEsymm, coe_stableSymmetricProj_stableSchur, schurPoly_ones]

/-- **Stability of the elementary symmetric polynomials**: setting the last of `n + 1` variables to
`0` turns `e_d` in `n + 1` variables into `e_d` in `n` variables.

Not a `simp` lemma, for the reason recorded at `TauCeti.aeval_snoc_zero_stableSymmetricProj`. -/
theorem aeval_snoc_zero_esymm (n d : ℕ) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0) (esymm (Fin (n + 1)) R d) =
      esymm (Fin n) R d := by
  simpa using aeval_snoc_zero_stableSymmetricProj n (stableEsymm R d)

/-- `e_0` is the unit of the symmetric functions. -/
@[simp]
theorem stableEsymm_zero : stableEsymm R 0 = stableSymmetricOne R :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- **The Schur function of the one-column partition `(1ⁿ)` is the elementary symmetric function
`e_n`.** -/
@[simp]
theorem stableSchur_ones (n : ℕ) : stableSchur R (Nat.Partition.ones n) = stableEsymm R n :=
  (rfl)

/-- **The complete homogeneous symmetric function** `h_n`. -/
noncomputable def stableHsymm (n : ℕ) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨hsymm (Fin d) R n,
      mem_symmetricHomogeneousSubmodule.mpr ⟨hsymm_isSymmetric _ _ _, isHomogeneous_hsymm n⟩⟩,
    mem_stableSymmetricSubmodule.mpr fun d => aeval_snoc_zero_hsymm d n⟩

/-- The complete homogeneous symmetric function `h_n`, read in `d` variables, is the complete
homogeneous symmetric polynomial. -/
@[simp]
theorem coe_stableSymmetricProj_stableHsymm (n d : ℕ) :
    (stableSymmetricProj R n d (stableHsymm R n) : MvPolynomial (Fin d) R) = hsymm (Fin d) R n := by
  rw [stableHsymm, stableSymmetricProj_mk]

/-- `h_0` is the unit of the symmetric functions. -/
@[simp]
theorem stableHsymm_zero : stableHsymm R 0 = stableSymmetricOne R :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- **The Schur function of the one-row partition `(n)` is the complete homogeneous symmetric
function `h_n`.** -/
@[simp]
theorem stableSchur_indiscrete (n : ℕ) :
    stableSchur R (_root_.Nat.Partition.indiscrete n) = stableHsymm R n :=
  stableSymmetricSubmodule_ext fun _ => Subtype.ext <| by simp

/-- **The power sum symmetric function** `p_n`, for `n ≠ 0`. There is no stable `p_0`: the zeroth
power sum in `d` variables is `d`. -/
noncomputable def stablePsum {n : ℕ} (hn : n ≠ 0) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨psum (Fin d) R n,
      mem_symmetricHomogeneousSubmodule.mpr ⟨psum_isSymmetric _ _ _, isHomogeneous_psum R n⟩⟩,
    mem_stableSymmetricSubmodule.mpr fun d => aeval_snoc_zero_psum d hn⟩

/-- The power sum symmetric function `p_n`, read in `d` variables, is the power sum polynomial. -/
@[simp]
theorem coe_stableSymmetricProj_stablePsum {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    (stableSymmetricProj R n d (stablePsum R hn) : MvPolynomial (Fin d) R) = psum (Fin d) R n := by
  rw [stablePsum, stableSymmetricProj_mk]

/-- **`p_1 = h_1`**: both are the sum of the variables. -/
theorem stablePsum_one : stablePsum R one_ne_zero = stableHsymm R 1 :=
  stableSymmetricSubmodule_ext fun _ => Subtype.ext <| by simp [psum_one, hsymm_one]

/-- **`p₁ = e₁`**: both are the sum of the variables. -/
theorem stablePsum_one_eq_stableEsymm : stablePsum R one_ne_zero = stableEsymm R 1 :=
  stableSymmetricSubmodule_ext fun _ => Subtype.ext <| by simp [psum_one, esymm_one]

/-- **The power-sum product symmetric function** `p_μ = p_(μ₁) p_(μ₂) ⋯` of a partition `μ` of
`n`: the compatible family of the power-sum products `MvPolynomial.psumPart`. Unlike the zeroth
power sum it is stable for every partition, since the parts of a partition are positive. -/
noncomputable def stablePsumPart {n : ℕ} (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨psumPart (Fin d) R μ, psumPart_mem_symmetricHomogeneousSubmodule R μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => by
      simp only [psumPart, map_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun i hi =>
        aeval_snoc_zero_psum d (μ.parts_pos hi).ne')⟩

/-- The power-sum product symmetric function `p_μ`, read in `d` variables, is the power-sum product
polynomial. -/
@[simp]
theorem coe_stableSymmetricProj_stablePsumPart {n : ℕ} (μ : n.Partition) (d : ℕ) :
    (stableSymmetricProj R n d (stablePsumPart R μ) : MvPolynomial (Fin d) R) =
      psumPart (Fin d) R μ := by
  rw [stablePsumPart, stableSymmetricProj_mk]

/-- **The product of two power-sum products** is the power-sum product of the union of their
partitions: `p_μ p_ν = p_ρ` whenever the parts of `ρ` are those of `μ` together with those of
`ν`. -/
theorem stableSymmetricMul_stablePsumPart {m n : ℕ} {μ : m.Partition} {ν : n.Partition}
    {ρ : (m + n).Partition} (h : ρ.parts = μ.parts + ν.parts) :
    stableSymmetricMul R m n (stablePsumPart R μ) (stablePsumPart R ν) = stablePsumPart R ρ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [psumPart, h, Multiset.prod_add]

/-- The power-sum product of the (unique, empty) partition of `0` is the unit of the symmetric
functions. -/
theorem stablePsumPart_zero (μ : Nat.Partition 0) : stablePsumPart R μ = stableSymmetricOne R := by
  rw [Subsingleton.elim μ (.indiscrete 0)]
  exact stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- The power-sum product of the one-row partition `(n)` is the power sum `p_n`. -/
theorem stablePsumPart_indiscrete {n : ℕ} (hn : n ≠ 0) :
    stablePsumPart R (Nat.Partition.indiscrete n) = stablePsum R hn :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [hn]

namespace SymmetricFunction

/-- **The power-sum product symmetric function is the product of the power sums of its parts**:
`p_μ = p_(μ₁) p_(μ₂) ⋯` in the ring of symmetric functions. -/
theorem of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    DirectSum.of _ n (stablePsumPart R μ) =
      (μ.parts.pmap (fun i hi => DirectSum.of _ i (stablePsum R (Nat.pos_iff_ne_zero.mp hi)))
        fun _ hi => μ.parts_pos hi).prod := by
  refine ext_specialization fun d => ?_
  rw [specialization_of, coe_stableSymmetricProj_stablePsumPart, map_multiset_prod,
    Multiset.map_pmap]
  simp only [specialization_of, coe_stableSymmetricProj_stablePsum, Multiset.pmap_eq_map, psumPart]

/-- **A multiplicative map is determined on `p_μ` by its values on the power sums**: if `φ` sends
`p_i` to `a i` for every `i ≠ 0`, then it sends `p_μ` to the product of the `a i` over the parts `i`
of `μ`. -/
theorem map_of_stablePsumPart {A F : Type*} [CommMonoid A] [FunLike F (SymmetricFunction R) A]
    [MonoidHomClass F (SymmetricFunction R) A] (φ : F) {a : ℕ → A}
    (h : ∀ {i : ℕ} (hi : i ≠ 0), φ (DirectSum.of _ i (stablePsum R hi)) = a i)
    {n : ℕ} (μ : n.Partition) :
    φ (DirectSum.of _ n (stablePsumPart R μ)) = (μ.parts.map a).prod := by
  rw [of_stablePsumPart, map_multiset_prod, Multiset.map_pmap]
  simp only [h, Multiset.pmap_eq_map]

/-- The power sum `p_n` as a symmetric function for `n ≠ 0`, and `0` for `n = 0` in place of the
zeroth power sum, which is not stable. Sums and generating series indexed by all of `ℕ` use it. -/
noncomputable def psumOrZero (n : ℕ) : SymmetricFunction R :=
  if hn : n = 0 then 0 else DirectSum.of _ n (stablePsum R hn)

/-- `TauCeti.SymmetricFunction.psumOrZero` vanishes at `0`. -/
@[simp]
theorem psumOrZero_zero : psumOrZero R 0 = 0 :=
  dite_eq_left rfl

/-- `TauCeti.SymmetricFunction.psumOrZero` is the power sum `p_n` for `n ≠ 0`. -/
@[simp]
theorem psumOrZero_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    psumOrZero R n = DirectSum.of _ n (stablePsum R hn) :=
  dite_eq_right hn

/-- The power-sum product symmetric function `p_μ` is the product of `p_i` over the parts `i` of
`μ`, with `p_i` written as `TauCeti.SymmetricFunction.psumOrZero R i`, which needs no proof that
`i ≠ 0`. -/
theorem of_stablePsumPart_eq_prod_map_psumOrZero {n : ℕ} (μ : n.Partition) :
    DirectSum.of _ n (stablePsumPart R μ) = (μ.parts.map (psumOrZero R)).prod :=
  map_of_stablePsumPart R (MonoidHom.id _) (fun hi => (psumOrZero_of_ne_zero R hi).symm) μ

/-- A product of power sums `p_μ` lies in the subalgebra generated by the power sums of a set of
degrees that contains all parts of `μ`. -/
theorem of_stablePsumPart_mem_adjoin {S : Set ℕ} {n : ℕ} {μ : n.Partition}
    (h : ∀ i ∈ μ.parts, i ∈ S) :
    DirectSum.of _ n (stablePsumPart R μ) ∈ Algebra.adjoin R (psumOrZero R '' S) := by
  rw [of_stablePsumPart]
  refine Subalgebra.multiset_prod_mem _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_pmap.mp hx
  exact Algebra.subset_adjoin ⟨i, h i hi, psumOrZero_of_ne_zero R (μ.parts_pos hi).ne'⟩

/-- **The power sums in `d` variables are specializations**: `p_r(X) = p_r(X₀, …, X_(d-1))` for
`r ≥ 1`. For `r = 0` the left side is the zeroth power sum `d`, whereas
`TauCeti.SymmetricFunction.psumOrZero R 0 = 0`. -/
theorem psum_eq_specialization_psumOrZero_add (d r : ℕ) :
    psum (Fin d) R r =
      specialization R d (psumOrZero R r) + if r = 0 then (d : MvPolynomial (Fin d) R) else 0 := by
  obtain rfl | hr := eq_or_ne r 0
  · simp [psum]
  · simp [hr]

/-- **The power sums of positive degree in `d` variables are specializations**:
`∑ᵢ Xᵢ ^ r = p_r(X₀, …, X_(d-1))` for `r ≠ 0`. -/
theorem sum_X_pow_eq_specialization_psumOrZero {d r : ℕ} (hr : r ≠ 0) :
    ∑ i : Fin d, (X i ^ r : MvPolynomial (Fin d) R) = specialization R d (psumOrZero R r) := by
  simp [hr, psum]

/-- `e_0` is the unit of the ring of symmetric functions. -/
theorem of_stableEsymm_zero : DirectSum.of _ 0 (stableEsymm R 0) = (1 : SymmetricFunction R) := by
  rw [stableEsymm_zero, of_stableSymmetricOne]

/-- `h_0` is the unit of the ring of symmetric functions. -/
theorem of_stableHsymm_zero : DirectSum.of _ 0 (stableHsymm R 0) = (1 : SymmetricFunction R) := by
  rw [stableHsymm_zero, of_stableSymmetricOne]

/-- The algebra homomorphism from polynomials in countably many variables to the symmetric functions
sending the variable `X r` to the elementary symmetric function `e_(r + 1)`. -/
noncomputable def esymmAlgHom : MvPolynomial ℕ R →ₐ[R] SymmetricFunction R :=
  aeval fun r => DirectSum.of _ (r + 1) (stableEsymm R (r + 1))

/-- The variable `X r` is sent to the elementary symmetric function `e_(r + 1)`. -/
@[simp]
theorem esymmAlgHom_X (r : ℕ) :
    esymmAlgHom R (X r) = DirectSum.of _ (r + 1) (stableEsymm R (r + 1)) :=
  aeval_X _ _

/-- In `d` variables, `TauCeti.SymmetricFunction.esymmAlgHom` substitutes the elementary symmetric
polynomials. -/
theorem specialization_esymmAlgHom (d : ℕ) (p : MvPolynomial ℕ R) :
    specialization R d (esymmAlgHom R p) = aeval (fun r => esymm (Fin d) R (r + 1)) p := by
  have h : (specialization R d).comp (esymmAlgHom R) = aeval fun r => esymm (Fin d) R (r + 1) :=
    MvPolynomial.algHom_ext fun r => by simp
  exact DFunLike.congr_fun h p

/-- The image of `TauCeti.SymmetricFunction.esymmAlgHom` contains the homogeneous components of its
elements. -/
private theorem of_esymmAlgHom_apply_mem_range (p : MvPolynomial ℕ R) (n : ℕ) :
    DirectSum.of _ n (esymmAlgHom R p n) ∈ (esymmAlgHom R).range := by
  classical
  -- `esymmAlgHom R` is the substitution `X r ↦ e_(r + 1)`, which is graded
  refine (AlgHom.mem_range _).mpr ⟨weightedHomogeneousComponent (· + 1) n p, ?_⟩
  rw [esymmAlgHom, MvPolynomial.aeval_weightedHomogeneousComponent
    (summand R fun n => stableSymmetricSubmodule R n) (fun r => of_mem_summand (r + 1) _),
    coe_decompose_summand]

end SymmetricFunction

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- The Schur coordinates of the elementary symmetric function: `e_n = s_(1ⁿ)` is the basis
vector of index `(1ⁿ)`. -/
@[simp]
theorem stableSchurBasis_repr_stableEsymm (n : ℕ) :
    (stableSchurBasis R n).repr (stableEsymm R n) = Finsupp.single (Nat.Partition.ones n) 1 := by
  rw [← stableSchur_ones, stableSchurBasis_repr_stableSchur]

/-- The Schur coordinates of the complete homogeneous symmetric function: `h_n = s_(n)` is the
basis vector of index `(n)`. -/
@[simp]
theorem stableSchurBasis_repr_stableHsymm (n : ℕ) :
    (stableSchurBasis R n).repr (stableHsymm R n) =
      Finsupp.single (Nat.Partition.indiscrete n) 1 := by
  rw [← stableSchur_indiscrete, stableSchurBasis_repr_stableSchur]

namespace SymmetricFunction

/-- **The elementary symmetric functions are algebraically independent.** -/
theorem esymmAlgHom_injective : Function.Injective (esymmAlgHom R) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  obtain ⟨N, hN⟩ : ∃ N, ∀ r ∈ p.vars, r < N :=
    ⟨p.vars.sup id + 1, fun r hr => Nat.lt_succ_of_le (Finset.le_sup (f := id) hr)⟩
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p (Fin.val : Fin N → ℕ)
    Fin.val_injective fun r hr => ⟨⟨r, hN r hr⟩, rfl⟩
  have hq := congrArg (specialization R N) hp
  rw [specialization_esymmAlgHom, aeval_rename, map_zero] at hq
  have : q = 0 := MvPolynomial.esymmAlgHom_injective R (σ := Fin N) (by simp)
    (Subtype.ext <| (esymmAlgHom_apply _).trans <| hq.trans <| by simp)
  rw [this, map_zero]

variable {R} in
/-- **A polynomial in the elementary symmetric functions is determined by its values at the
elementary symmetric polynomials**: two polynomials that agree after substituting `e₁, e₂, …` in
`d` variables for `X 0, X 1, …`, for every `d`, are equal. -/
theorem eq_of_forall_aeval_esymm {p q : MvPolynomial ℕ R}
    (h : ∀ d, aeval (fun r => esymm (Fin d) R (r + 1)) p =
      aeval (fun r => esymm (Fin d) R (r + 1)) q) : p = q :=
  esymmAlgHom_injective R <| ext_specialization fun d => by
    rw [specialization_esymmAlgHom, specialization_esymmAlgHom, h]

/-- A symmetric function of degree `n` is a polynomial in the elementary symmetric functions. -/
private theorem of_mem_range_esymmAlgHom {n : ℕ} (f : stableSymmetricSubmodule R n) :
    DirectSum.of _ n f ∈ (esymmAlgHom R).range := by
  have hf := mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n n f).property
  obtain ⟨q, hq⟩ :=
    MvPolynomial.esymmAlgHom_surjective R (σ := Fin n) (n := n) (by simp) ⟨_, hf.1⟩
  have hx :
      specialization R n (esymmAlgHom R (rename Fin.val q)) = stableSymmetricProj R n n f := by
    rw [specialization_esymmAlgHom, aeval_rename, ← congrArg Subtype.val hq]
    exact (esymmAlgHom_apply _).symm
  have hfx : esymmAlgHom R (rename Fin.val q) n = f := by
    refine stableSymmetricProj_injective le_rfl (Subtype.ext ?_)
    rw [← homogeneousComponent_specialization, hx, homogeneousComponent_of_mem hf.2,
      ite_eq_left rfl]
  rw [← hfx]
  exact of_esymmAlgHom_apply_mem_range R _ n

/-- **The elementary symmetric functions generate the symmetric functions.** -/
theorem esymmAlgHom_surjective : Function.Surjective (esymmAlgHom R) := by
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n f => exact of_mem_range_esymmAlgHom R f
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩

/-- **The fundamental theorem of symmetric functions**: the ring of symmetric functions over a
commutative ring `R` is the polynomial ring over `R` on the elementary symmetric functions
`e₁, e₂, …`, the variable `X r` representing `e_(r + 1)`. -/
noncomputable def esymmAlgEquiv : MvPolynomial ℕ R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofBijective (esymmAlgHom R) ⟨esymmAlgHom_injective R, esymmAlgHom_surjective R⟩

/-- The fundamental equivalence is `TauCeti.SymmetricFunction.esymmAlgHom`. -/
@[simp]
theorem esymmAlgEquiv_apply (p : MvPolynomial ℕ R) : esymmAlgEquiv R p = esymmAlgHom R p :=
  (rfl)

/-- The elementary symmetric function `e_(r + 1)` corresponds to the variable `X r`. -/
@[simp]
theorem esymmAlgEquiv_symm_of_stableEsymm (r : ℕ) :
    (esymmAlgEquiv R).symm (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) = X r := by
  rw [AlgEquiv.symm_apply_eq, esymmAlgEquiv_apply, esymmAlgHom_X]

/-- The inverse of the fundamental equivalence sends a symmetric function of degree `n` to a
polynomial of weighted degree `n`, for the weight `X r ↦ r + 1`. -/
theorem isWeightedHomogeneous_esymmAlgEquiv_symm_of {n : ℕ} (f : stableSymmetricSubmodule R n) :
    IsWeightedHomogeneous (· + 1) ((esymmAlgEquiv R).symm (DirectSum.of _ n f)) n := by
  have hinj := esymmAlgHom_injective R
  have h : esymmAlgHom R ((esymmAlgEquiv R).symm (DirectSum.of _ n f)) ∈
      summand R (fun n => stableSymmetricSubmodule R n) n := by
    rw [← esymmAlgEquiv_apply, AlgEquiv.apply_symm_apply]
    exact of_mem_summand (M := fun n => stableSymmetricSubmodule R n) n f
  -- `esymmAlgHom R` is the substitution `X r ↦ e_(r + 1)`, and `e_(r + 1)` has degree `r + 1`
  rw [esymmAlgHom] at hinj h
  exact isWeightedHomogeneous_of_aeval_mem (summand R fun n => stableSymmetricSubmodule R n)
    (fun r => of_mem_summand (r + 1) _) hinj h

/-- In `d` variables, the polynomial in the elementary symmetric functions representing a symmetric
function `x` becomes the specialization of `x` when the elementary symmetric polynomials are
substituted. -/
theorem aeval_esymmAlgEquiv_symm (d : ℕ) (x : SymmetricFunction R) :
    aeval (fun r => esymm (Fin d) R (r + 1)) ((esymmAlgEquiv R).symm x) = specialization R d x := by
  rw [← specialization_esymmAlgHom, ← esymmAlgEquiv_apply, AlgEquiv.apply_symm_apply]

variable {R} in
/-- **Evaluating the polynomial representing a symmetric function**: at the elementary symmetric
functions `e₁(f), e₂(f), …` of values `f₁, …, f_d` in a commutative ring, the polynomial in the
elementary symmetric functions representing `x` takes the value of the specialization of `x` to
`d` variables at `f`. -/
theorem eval₂_esymmAlgEquiv_symm {S : Type*} [CommRing S] (φ : R →+* S) {d : ℕ} (f : Fin d → S)
    (x : SymmetricFunction R) :
    eval₂ φ (fun r => (Finset.univ.val.map f).esymm (r + 1)) ((esymmAlgEquiv R).symm x) =
      eval₂ φ f (specialization R d x) := by
  rw [← aeval_esymmAlgEquiv_symm, ← coe_eval₂Hom φ f, map_aeval, algebraMap_eq,
    show (eval₂Hom φ f).comp C = φ from RingHom.ext (eval₂Hom_C φ f), coe_eval₂Hom]
  congr 1
  funext r
  rw [Finset.esymm_map_val, esymm, map_sum]
  simp [map_prod]

variable {R} in
/-- **Algebra homomorphisms out of the symmetric functions are determined by their values on the
elementary symmetric functions** `e₁, e₂, …`. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : SymmetricFunction R →ₐ[R] A}
    (h : ∀ n, f (DirectSum.of _ (n + 1) (stableEsymm R (n + 1))) =
      g (DirectSum.of _ (n + 1) (stableEsymm R (n + 1)))) : f = g := by
  have hfg : f.comp (esymmAlgEquiv R).toAlgHom = g.comp (esymmAlgEquiv R).toAlgHom :=
    MvPolynomial.algHom_ext fun r => by simpa using h r
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := (esymmAlgEquiv R).surjective x
  exact DFunLike.congr_fun hfg p

end SymmetricFunction

end CommRing

end TauCeti
