/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Order.Sum.Fin
import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# The bialgebra of quasisymmetric functions

The ring `QSym_R` of quasisymmetric functions over a commutative semiring `R` is a bialgebra. Its
comultiplication cuts compositions: for `α = (a_0, …, a_(k-1))`,

`Δ M_α = ∑_(i = 0)^k M_((a_0, …, a_(i-1))) ⊗ M_((a_i, …, a_(k-1)))`,

and its counit takes the constant term. Equivalently, the comultiplication splits an alphabet into
an initial and a final segment: specializing the two tensor factors of `Δ(x)` to the alphabets
`Fin d` and `Fin e` gives `x` in the `d + e` variables of the first alphabet followed by the second
(`TauCeti.QuasisymmetricFunction.splitSpecialization_comul`). These split specializations jointly
determine an element of `QSym_R ⊗ QSym_R`, because their coefficients are its coordinates in the
basis `M_α ⊗ M_β`. Since splitting an alphabet is a ring homomorphism, so is `Δ`; coassociativity
and the counit laws are read off from the cuts of a composition.

On the fundamental quasisymmetric functions, `Δ F_α = ∑ F_β ⊗ F_γ` over the pairs `(β, γ)` whose
concatenation `β · γ` or near-concatenation `β ⊙ γ` is `α`. There is one such pair for each
`j = 0, …, n`, obtained by cutting `α` at `j`.

The comultiplication preserves degree, and every quasisymmetric function of degree `0` is a scalar:
`QSym_R` is a connected graded bialgebra for its grading by the summands
`DirectSum.summand R (fun n => TauCeti.stableQuasisymmetricSubmodule R n)`.

Because `Δ` splits the alphabet, the convolution product of the evaluations at two families `a` and
`b` is the evaluation at the concatenated family `(a, b)`, and the specialization to `d + e`
variables is the convolution product of the specializations to the first `d` and to the last `e`
variables.

For symmetric functions the order of the two segments is irrelevant and `Δ` is the comultiplication
of `Λ_R`: over a commutative ring the inclusion `ι : Λ_R → QSym_R` is a morphism of bialgebras.

## Main definitions

* `TauCeti.QuasisymmetricFunction.instBialgebra`: the bialgebra structure on `QSym_R`.
* `TauCeti.QuasisymmetricFunction.splitSpecialization R d e`: the specialization of
  `QSym_R ⊗ QSym_R` to the two alphabets `Fin d` and `Fin e`.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunctionBialgHom R`: the inclusion `ι` as a morphism of
  bialgebras.

## Main results

* `TauCeti.QuasisymmetricFunction.comul_of_stableMonomialQuasisymmetric`: the coproduct of `M_α`.
* `TauCeti.QuasisymmetricFunction.comul_of_stableFundamentalQuasisymmetric`: the coproduct of `F_α`.
* `TauCeti.QuasisymmetricFunction.C_counit`, `TauCeti.QuasisymmetricFunction.counit_of_ne_zero`: the
  counit is the specialization to the empty alphabet, and vanishes in positive degree.
* `TauCeti.QuasisymmetricFunction.splitSpecialization_comul`: the comultiplication splits the
  alphabet.
* `TauCeti.QuasisymmetricFunction.coeff_splitSpecialization`,
  `TauCeti.QuasisymmetricFunction.ext_splitSpecialization`: the coefficients of the split
  specializations, which determine an element of `QSym_R ⊗ QSym_R`.
* `TauCeti.QuasisymmetricFunction.toConv_eval_elim0`,
  `TauCeti.QuasisymmetricFunction.toConv_eval_mul_toConv_eval`,
  `TauCeti.QuasisymmetricFunction.toConv_specialization_add`: evaluations and specializations under
  the convolution product.
* `TauCeti.QuasisymmetricFunction.isHomogeneous_comul`,
  `TauCeti.QuasisymmetricFunction.algebraMap_summand_zero_surjective`: `QSym_R` is a connected
  graded bialgebra.
* `TauCeti.SymmetricFunction.comul_toQuasisymmetricFunction`,
  `TauCeti.SymmetricFunction.counit_toQuasisymmetricFunction`: `ι` commutes with the
  comultiplications and the counits.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* C. Malvenuto and C. Reutenauer, *Duality between quasi-symmetric functions and the Solomon
  descent algebra*, J. Algebra 177 (1995), 967–982.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Proposition 5.1.7 for the bialgebra
  `QSym` and the coproduct of `M_α`, and Proposition 5.2.15 for the coproduct of `F_α`.

The statements follow those for the symmetric functions in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra` and, for the grading,
`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GradedBialgebra`. The statements and proofs on
evaluations and convolution follow `TauCeti.SymmetricFunction.toConv_eval_elim0`,
`TauCeti.SymmetricFunction.toConv_eval_mul_toConv_eval` and
`TauCeti.SymmetricFunction.toConv_specialization_add`.
-/

public section

open Finset MvPolynomial TensorProduct

namespace TauCeti

namespace QuasisymmetricFunction

section CommSemiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-! ### Two alphabets -/

/-- **The specialization of `QSym_R ⊗ QSym_R` to two disjoint alphabets**: the first tensor factor
is specialized to the alphabet `Fin d` and the second to `Fin e`, both read in the polynomials on
`Fin d ⊕ Fin e`. -/
noncomputable def splitSpecialization (d e : ℕ) :
    QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R →ₐ[R] MvPolynomial (Fin d ⊕ Fin e) R :=
  Algebra.TensorProduct.productMap ((rename Sum.inl).comp (specialization R d))
    ((rename Sum.inr).comp (specialization R e))

/-- The split specialization of a pure tensor `x ⊗ y` is the product of `x` in the first alphabet
and `y` in the second. -/
@[simp]
theorem splitSpecialization_tmul (d e : ℕ) (x y : QuasisymmetricFunction R) :
    splitSpecialization R d e (x ⊗ₜ y) =
      rename Sum.inl (specialization R d x) * rename Sum.inr (specialization R e y) := by
  simp [splitSpecialization]

variable {R}

/-- **The coefficients of a split specialization are monomial coordinates**: the coefficient of
`x^s y^t` in the specialization of `z` to the alphabets `Fin d` and `Fin e` is the coordinate of `z`
in the basis `M_α ⊗ M_β` of `QSym_R ⊗ QSym_R`, for `α` and `β` the compositions of the nonzero
exponents of `s` and of `t`, read in the order of the variables. -/
theorem coeff_splitSpecialization {d e : ℕ}
    (z : QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R) (s : Fin d →₀ ℕ)
    (t : Fin e →₀ ℕ) :
    (splitSpecialization R d e z).coeff (s.sumElim t) =
      ((monomialBasis R).tensorProduct (monomialBasis R)).repr z
        (⟨s.degree, Composition.ofFinsupp s rfl⟩, ⟨t.degree, Composition.ofFinsupp t rfl⟩) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [splitSpecialization_tmul, coeff_sumElim_rename_inl_mul_rename_inr, coeff_specialization,
      coeff_specialization, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  | add z z' hz hz' =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply, hz, hz']

/-- **The split specializations determine an element of `QSym_R ⊗ QSym_R`**: two elements agreeing
on the alphabets `Fin d ⊕ Fin d` for every `d` are equal. -/
theorem ext_splitSpecialization {x y : QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R}
    (h : ∀ d, splitSpecialization R d d x = splitSpecialization R d d y) : x = y := by
  refine ((monomialBasis R).tensorProduct (monomialBasis R)).repr.injective
    (Finsupp.ext fun ⟨⟨m, α⟩, ⟨n, β⟩⟩ => ?_)
  -- Realize `α` and `β` as the compositions of monomials in a large enough alphabet.
  obtain ⟨d, hα, hβ⟩ : ∃ d, α.length ≤ d ∧ β.length ≤ d :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨s, rfl, rfl⟩ : ∃ (s : Fin d →₀ ℕ) (hs : s.degree = m), Composition.ofFinsupp s hs = α :=
    ⟨_, α.degree_sum_single_blocksFun _, α.ofFinsupp_sum_single (Fin.strictMono_castLE hα)⟩
  obtain ⟨t, rfl, rfl⟩ : ∃ (t : Fin d →₀ ℕ) (ht : t.degree = n), Composition.ofFinsupp t ht = β :=
    ⟨_, β.degree_sum_single_blocksFun _, β.ofFinsupp_sum_single (Fin.strictMono_castLE hβ)⟩
  rw [← coeff_splitSpecialization, ← coeff_splitSpecialization, h]

/-! ### The comultiplication and the counit -/

variable (R) in
/-- The comultiplication `Δ M_α = ∑ᵢ M_(a_0, …, a_(i-1)) ⊗ M_(a_i, …, a_(k-1))` and the counit of
the quasisymmetric functions, the specialization to the empty alphabet. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (QuasisymmetricFunction R) where
  comul := (monomialBasis R).constr ℕ fun α => ∑ i ∈ range (α.2.length + 1),
    DirectSum.of _ _ (stableMonomialQuasisymmetric R (α.2.take i)) ⊗ₜ[R]
      DirectSum.of _ _ (stableMonomialQuasisymmetric R (α.2.drop i))
  counit := ((isEmptyAlgEquiv R (Fin 0)).toAlgHom.comp (specialization R 0)).toLinearMap

/-- **The coproduct of a monomial quasisymmetric function** is the sum over the ways to cut its
composition in two: for `α = (a_0, …, a_(k-1))`,
`Δ M_α = ∑_(i = 0)^k M_((a_0, …, a_(i-1))) ⊗ M_((a_i, …, a_(k-1)))`. -/
@[simp]
theorem comul_of_stableMonomialQuasisymmetric (α : Composition n) :
    Coalgebra.comul (R := R) (A := QuasisymmetricFunction R)
        (DirectSum.of _ n (stableMonomialQuasisymmetric R α)) =
      ∑ i ∈ range (α.length + 1),
        (DirectSum.of _ _ (stableMonomialQuasisymmetric R (α.take i)) :
            QuasisymmetricFunction R) ⊗ₜ[R]
          (DirectSum.of _ _ (stableMonomialQuasisymmetric R (α.drop i)) :
            QuasisymmetricFunction R) := by
  rw [← monomialBasis_apply ⟨n, α⟩]
  exact (monomialBasis R).constr_basis ℕ _ _

/-- **The counit is the specialization to the empty alphabet**: as a constant polynomial in no
variables, the counit of `x` is `x` specialized to `Fin 0`. -/
theorem C_counit (x : QuasisymmetricFunction R) :
    C (Coalgebra.counit (R := R) x) = specialization R 0 x := by
  rw [← isEmptyAlgEquiv_symm_apply (R := R) (σ := Fin 0)]
  exact (isEmptyAlgEquiv R (Fin 0)).symm_apply_apply _

/-- **The counit vanishes in positive degree.** -/
@[simp]
theorem counit_of_ne_zero (hn : n ≠ 0) (f : stableQuasisymmetricSubmodule R n) :
    Coalgebra.counit (R := R) (A := QuasisymmetricFunction R) (DirectSum.of _ n f) = 0 := by
  refine C_injective (Fin 0) R ?_
  rw [C_counit, specialization_of, C_0, eq_C_of_isEmpty (stableQuasisymmetricProj R n 0 f),
    (isHomogeneous_stableQuasisymmetricProj 0 f).coeff_eq_zero (by simpa using hn.symm), C_0]

/-- **The comultiplication splits the alphabet** into an initial and a final segment: specializing
the two tensor factors of `Δ(x)` to the alphabets `Fin d` and `Fin e` gives `x` specialized to the
alphabet `Fin (d + e)`, with its first `d` letters read in `Fin d` and its last `e` in `Fin e`. -/
theorem splitSpecialization_comul (d e : ℕ) (x : QuasisymmetricFunction R) :
    splitSpecialization R d e (Coalgebra.comul x) =
      rename finSumFinEquiv.symm (specialization R (d + e) x) := by
  have h : (splitSpecialization R d e).toLinearMap ∘ₗ Coalgebra.comul =
      ((rename finSumFinEquiv.symm).comp (specialization R (d + e))).toLinearMap := by
    refine (monomialBasis R).ext fun ⟨n, α⟩ => ?_
    have he : ⇑finSumFinEquiv.symm = ofLex ∘ (OrderIso.finSumFinLex d e).symm :=
      funext fun i => by simp
    simp only [monomialBasis_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, comul_of_stableMonomialQuasisymmetric, map_sum, splitSpecialization_tmul,
      specialization_of, stableQuasisymmetricProj_stableMonomialQuasisymmetric]
    rw [he, ← rename_rename, rename_monomialQuasisymmetric_orderIso, monomialQuasisymmetric_sumLex]
    simp [rename_rename, Function.comp_def]
  exact DFunLike.congr_fun h x

/-! ### The coalgebra and bialgebra laws -/

/-- `M_α`, as an element of `QSym_R`, depends only on the blocks of `α`. -/
private theorem of_stableMonomialQuasisymmetric_congr {m : ℕ} {α : Composition m}
    {β : Composition n} (h : α.blocks = β.blocks) :
    (DirectSum.of _ m (stableMonomialQuasisymmetric R α) : QuasisymmetricFunction R) =
      DirectSum.of _ n (stableMonomialQuasisymmetric R β) := by
  have h' : (⟨m, α⟩ : Σ n, Composition n) = ⟨n, β⟩ := Composition.sigma_eq_iff_blocks_eq.mpr h
  rw [← monomialBasis_apply ⟨m, α⟩, h', monomialBasis_apply]

/-- `M_α` is `1` when `α` has no blocks, in whichever form its degree `0` is given. -/
private theorem of_stableMonomialQuasisymmetric_of_blocks_eq_nil {α : Composition n}
    (h : α.blocks = []) :
    (DirectSum.of _ n (stableMonomialQuasisymmetric R α) : QuasisymmetricFunction R) = 1 :=
  (of_stableMonomialQuasisymmetric_congr (β := Composition.ones 0) (by simp [h])).trans
    (of_stableMonomialQuasisymmetric_zero _)

/-- The counit of `1` is `1`, stated before the bialgebra structure is available. -/
private theorem counit_one_aux :
    Coalgebra.counit (R := R) (1 : QuasisymmetricFunction R) = 1 :=
  C_injective (Fin 0) R (by rw [C_counit, map_one, map_one])

/-- The counit of `M_α` vanishes unless `α` is the empty composition. -/
private theorem counit_of_stableMonomialQuasisymmetric_of_blocks_ne_nil {α : Composition n}
    (h : α.blocks ≠ []) :
    Coalgebra.counit (R := R) (A := QuasisymmetricFunction R)
      (DirectSum.of _ n (stableMonomialQuasisymmetric R α)) = 0 :=
  counit_of_ne_zero (fun hn => h (α.blocks_eq_nil.mpr hn)) _

/-- Cutting a composition in three can be done from either side. -/
private theorem coassoc_aux :
    (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := QuasisymmetricFunction R)).rTensor _ ∘ₗ Coalgebra.comul =
      (Coalgebra.comul (R := R) (A := QuasisymmetricFunction R)).lTensor _ ∘ₗ Coalgebra.comul := by
  refine (monomialBasis R).ext fun ⟨n, α⟩ => ?_
  simp only [LinearMap.comp_apply, monomialBasis_apply, comul_of_stableMonomialQuasisymmetric,
    map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_range, Composition.length_take, Composition.length_drop] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_range, Composition.length_take, Composition.length_drop] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_range, Composition.length_take] at h
    simp only [Nat.add_sub_cancel' (show j ≤ i by omega)]
  · rintro ⟨i, j⟩ -
    simp only [Nat.add_sub_cancel_left]
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_range, Composition.length_take] at h
    have hji : j ≤ i := by omega
    refine congrArg₂ _ (of_stableMonomialQuasisymmetric_congr ?_) (congrArg₂ _
      (of_stableMonomialQuasisymmetric_congr ?_) (of_stableMonomialQuasisymmetric_congr ?_))
    · simp [List.take_take, hji]
    · simp [List.drop_take]
    · simp [List.drop_drop, Nat.add_sub_cancel' hji]

/-- The counit on the first piece picks out the cut of a composition before its first block. -/
private theorem rTensor_counit_comp_comul_aux :
    (Coalgebra.counit (R := R) (A := QuasisymmetricFunction R)).rTensor _ ∘ₗ Coalgebra.comul =
      TensorProduct.mk R R _ 1 := by
  refine (monomialBasis R).ext fun ⟨n, α⟩ => ?_
  simp only [LinearMap.comp_apply, monomialBasis_apply, comul_of_stableMonomialQuasisymmetric,
    map_sum, LinearMap.rTensor_tmul, TensorProduct.mk_apply]
  rw [sum_eq_single_of_mem 0 (by simp) fun i hi hi0 => ?_,
    of_stableMonomialQuasisymmetric_of_blocks_eq_nil (α := α.take 0) (by simp), counit_one_aux,
    of_stableMonomialQuasisymmetric_congr (α := α.drop 0) (β := α) (by simp)]
  rw [counit_of_stableMonomialQuasisymmetric_of_blocks_ne_nil, TensorProduct.zero_tmul]
  rw [mem_range] at hi
  exact List.ne_nil_of_length_pos (by rw [Composition.blocks_length, α.length_take]; omega)

/-- The counit on the second piece picks out the cut of a composition after its last block. -/
private theorem lTensor_counit_comp_comul_aux :
    (Coalgebra.counit (R := R) (A := QuasisymmetricFunction R)).lTensor _ ∘ₗ Coalgebra.comul =
      (TensorProduct.mk R _ R).flip 1 := by
  refine (monomialBasis R).ext fun ⟨n, α⟩ => ?_
  simp only [LinearMap.comp_apply, monomialBasis_apply, comul_of_stableMonomialQuasisymmetric,
    map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [sum_eq_single_of_mem α.length (by simp) fun i hi hi0 => ?_,
    of_stableMonomialQuasisymmetric_of_blocks_eq_nil (α := α.drop α.length)
      (by simp [← Composition.blocks_length]), counit_one_aux,
    of_stableMonomialQuasisymmetric_congr (α := α.take α.length) (β := α)
      (by simp [← Composition.blocks_length])]
  rw [counit_of_stableMonomialQuasisymmetric_of_blocks_ne_nil, TensorProduct.tmul_zero]
  rw [mem_range] at hi
  exact List.ne_nil_of_length_pos (by rw [Composition.blocks_length, α.length_drop]; omega)

variable (R) in
/-- **The coalgebra of quasisymmetric functions**, with `Δ M_α` the sum of the `M_β ⊗ M_γ` over the
ways to cut `α` into `β` followed by `γ`. -/
noncomputable instance instCoalgebra : Coalgebra R (QuasisymmetricFunction R) where
  coassoc := by exact coassoc_aux
  rTensor_counit_comp_comul := by exact rTensor_counit_comp_comul_aux
  lTensor_counit_comp_comul := by exact lTensor_counit_comp_comul_aux

variable (R) in
/-- **The bialgebra of quasisymmetric functions**: the comultiplication and the counit, which split
and empty the alphabet, are algebra homomorphisms. -/
noncomputable instance instBialgebra : Bialgebra R (QuasisymmetricFunction R) :=
  .mk' R (QuasisymmetricFunction R) (by exact counit_one_aux)
    (fun {x y} => C_injective (Fin 0) R (by simp only [C_counit, map_mul]))
    (ext_splitSpecialization fun d => by simp only [splitSpecialization_comul, map_one])
    (fun {x y} => ext_splitSpecialization fun d => by
      simp only [splitSpecialization_comul, map_mul])

/-! ### Evaluations and convolution -/

section Convolution

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- **The evaluation at the empty family is the identity of the convolution monoid**: it is the
counit. -/
@[simp]
theorem toConv_eval_elim0 : WithConv.toConv (eval R (Fin.elim0 : Fin 0 → A)) = 1 :=
  WithConv.ext <| AlgHom.ext fun x => by
    rw [WithConv.ofConv_toConv, eval_apply, ← C_counit, aeval_C, AlgHom.convOne_apply]

/-- **The convolution of two evaluations is the evaluation at the concatenated family**:
`eval_a ∗ eval_b = eval_(a, b)`, since the comultiplication splits the alphabet. -/
theorem toConv_eval_mul_toConv_eval {d e : ℕ} (a : Fin d → A) (b : Fin e → A) :
    WithConv.toConv (eval R a) * WithConv.toConv (eval R b) =
      WithConv.toConv (eval R (Fin.append a b)) := by
  refine WithConv.ext <| AlgHom.ext fun x => ?_
  have hsplit : (aeval (Sum.elim a b)).comp (splitSpecialization R d e) =
      Algebra.TensorProduct.lift (eval R a) (eval R b) fun _ _ => .all _ _ :=
    Algebra.TensorProduct.ext' fun x y => by
      simp [eval_apply, aeval_rename, Function.comp_def]
  have happend : Sum.elim a b ∘ finSumFinEquiv.symm = Fin.append a b :=
    funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i
  rw [AlgHom.convMul_apply, ← hsplit, AlgHom.comp_apply, splitSpecialization_comul,
    WithConv.ofConv_toConv, eval_apply, aeval_rename, happend]

variable (R) in
/-- **The specializations split along the alphabet**: the specialization to `d + e` variables is the
convolution product of the specializations to the first `d` and to the last `e` variables. -/
theorem toConv_specialization_add (d e : ℕ) :
    WithConv.toConv (specialization R (d + e)) =
      WithConv.toConv ((rename (Fin.castAdd e)).comp (specialization R d)) *
        WithConv.toConv ((rename (Fin.natAdd d)).comp (specialization R e)) := by
  have h {k l : ℕ} (g : Fin k → Fin l) :
      (rename g).comp (specialization R k) = eval R (X ∘ g : Fin k → MvPolynomial (Fin l) R) := by
    refine AlgHom.ext fun x => ?_
    rw [AlgHom.comp_apply, eval_apply, rename_eq_aeval]
  rw [h, h, toConv_eval_mul_toConv_eval]
  congr 1
  refine AlgHom.ext fun x => ?_
  rw [eval_apply, show Fin.append (X ∘ Fin.castAdd e) (X ∘ Fin.natAdd d) = X from
    Fin.append_castAdd_natAdd, aeval_X_left_apply]

end Convolution

/-! ### The coproduct of the fundamental quasisymmetric functions -/

/-- The coproduct of `M_α` as a sum over the boundaries `j` of `α`, at which `α` is cut into a
composition of `j` and a composition of `n - j`. -/
private theorem comul_of_stableMonomialQuasisymmetric_eq_sum_boundaries (α : Composition n) :
    Coalgebra.comul (R := R) (A := QuasisymmetricFunction R)
        (DirectSum.of _ n (stableMonomialQuasisymmetric R α)) =
      ∑ j ∈ α.boundaries,
        (DirectSum.of _ _ (stableMonomialQuasisymmetric R
            (α.cast (Nat.add_sub_of_le j.is_le).symm).restrictLeft) :
          QuasisymmetricFunction R) ⊗ₜ[R]
        (DirectSum.of _ _ (stableMonomialQuasisymmetric R
            (α.cast (Nat.add_sub_of_le j.is_le).symm).restrictRight) :
          QuasisymmetricFunction R) := by
  rw [comul_of_stableMonomialQuasisymmetric, sum_range, Composition.boundaries, sum_map]
  refine sum_congr rfl fun i _ => ?_
  have h := α.take_append_drop i
  congr 3
  · exact (Composition.restrictLeft_append _ _).symm.trans (congrArg Composition.restrictLeft h)
  · exact (Composition.restrictRight_append _ _).symm.trans (congrArg Composition.restrictRight h)

/-- The terms of `Δ F_α = ∑_β Δ M_β`, over the refinements `β` of `α`, in which `β` is cut at `m`
add up to `F_(α') ⊗ F_(α'')`, for `α'` and `α''` the pieces of `α` cut at `m`. -/
private theorem sum_tmul_of_stableMonomialQuasisymmetric {m k : ℕ} (α : Composition n)
    (h : n = m + k) (j : Fin (n + 1)) (hj : (j : ℕ) = m) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ j ∈ β.boundaries,
        (DirectSum.of _ _ (stableMonomialQuasisymmetric R (β.cast h).restrictLeft) :
            QuasisymmetricFunction R) ⊗ₜ[R]
          (DirectSum.of _ _ (stableMonomialQuasisymmetric R (β.cast h).restrictRight) :
            QuasisymmetricFunction R) =
      (DirectSum.of _ _ (stableFundamentalQuasisymmetric R (α.cast h).restrictLeft) :
          QuasisymmetricFunction R) ⊗ₜ[R]
        (DirectSum.of _ _ (stableFundamentalQuasisymmetric R (α.cast h).restrictRight) :
          QuasisymmetricFunction R) := by
  subst h
  have hj' : j = ⟨m, by omega⟩ := Fin.ext hj
  simp only [Composition.cast_rfl, hj']
  rw [Composition.sum_subset_boundaries_and_mem]
  simp only [Composition.restrictLeft_append, Composition.restrictRight_append,
    stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric, map_sum,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact sum_comm

/-- **The coproduct of a fundamental quasisymmetric function**: `Δ F_α = ∑_(j = 0)^n F_β ⊗ F_γ`,
where `β` and `γ` are the compositions of `j` and of `n - j` into which `α` is cut at `j`. These are
the pairs with `β · γ = α`, when `j` is a boundary of `α`
(`Composition.restrictLeft_append_restrictRight`), or `β ⊙ γ = α`, when `j` lies inside a block,
which is then cut in two (`Composition.restrictLeft_nearAppend_restrictRight`). -/
theorem comul_of_stableFundamentalQuasisymmetric (α : Composition n) :
    Coalgebra.comul (R := R) (A := QuasisymmetricFunction R)
        (DirectSum.of _ n (stableFundamentalQuasisymmetric R α)) =
      ∑ j : Fin (n + 1),
        (DirectSum.of _ _ (stableFundamentalQuasisymmetric R
            (α.cast (Nat.add_sub_of_le j.is_le).symm).restrictLeft) :
          QuasisymmetricFunction R) ⊗ₜ[R]
        (DirectSum.of _ _ (stableFundamentalQuasisymmetric R
            (α.cast (Nat.add_sub_of_le j.is_le).symm).restrictRight) :
          QuasisymmetricFunction R) := by
  rw [stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric, map_sum, map_sum]
  simp_rw [comul_of_stableMonomialQuasisymmetric_eq_sum_boundaries]
  rw [sum_comm' (t' := univ)
    (s' := fun j => univ.filter fun β => α.boundaries ⊆ β.boundaries ∧ j ∈ β.boundaries)
    (by simp)]
  -- The terms with a fixed cut `j` add up to `F_β ⊗ F_γ`.
  exact sum_congr rfl fun j _ => sum_tmul_of_stableMonomialQuasisymmetric α _ j rfl

/-! ### The grading -/

open _root_.DirectSum

variable (R) in
/-- **The comultiplication of the quasisymmetric functions preserves degree**: it sends `QSymⁿ` to
the sum of the `QSymⁱ ⊗ QSymʲ` with `i + j = n`. -/
theorem isHomogeneous_comul :
    LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := QuasisymmetricFunction R))
      (summand R fun n => stableQuasisymmetricSubmodule R n)
      ((InternalGrading.ofDecomposition
          (summand R fun n => stableQuasisymmetricSubmodule R n)).tensorProduct
        (InternalGrading.ofDecomposition
          (summand R fun n => stableQuasisymmetricSubmodule R n))).piece 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun n x hx => ?_
  rw [add_zero]
  rw [summand_def, ← Submodule.map_top, ← (stableMonomialQuasisymmetricBasis R n).span_eq,
    Submodule.map_span] at hx
  refine (Submodule.span_le (p := Submodule.comap (Coalgebra.comul (R := R)) _)).mpr ?_ hx
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, stableMonomialQuasisymmetricBasis_apply, lof_eq_of,
    comul_of_stableMonomialQuasisymmetric]
  refine sum_mem fun i _ => ?_
  -- The cut of `α` after `i` parts has sizes `sizeUpTo i` and `n - sizeUpTo i`.
  have h := InternalGrading.tmul_mem_tensorProduct_ofDecomposition
    (summand R fun n => stableQuasisymmetricSubmodule R n)
    (summand R fun n => stableQuasisymmetricSubmodule R n)
    (of_mem_summand (R := R) (M := fun n => stableQuasisymmetricSubmodule R n) _
      (stableMonomialQuasisymmetric R (α.take i)))
    (of_mem_summand (R := R) (M := fun n => stableQuasisymmetricSubmodule R n) _
      (stableMonomialQuasisymmetric R (α.drop i)))
  rwa [Nat.add_sub_cancel' (α.sizeUpTo_le i)] at h

variable (R) in
/-- **The quasisymmetric functions are connected**: every quasisymmetric function of degree `0` is
a scalar. -/
theorem algebraMap_summand_zero_surjective :
    Function.Surjective
      (algebraMap R (summand R (fun n => stableQuasisymmetricSubmodule R n) 0)) := by
  rintro ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := mem_summand.mp hx
  -- In degree `0` every monomial quasisymmetric function is `1`.
  have h : (DirectSum.of _ 0 f : QuasisymmetricFunction R) =
      algebraMap R _ (∑ α, (stableMonomialQuasisymmetricBasis R 0).repr f α) := by
    conv_lhs => rw [← (stableMonomialQuasisymmetricBasis R 0).sum_repr f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [of_smul, stableMonomialQuasisymmetricBasis_apply, of_stableMonomialQuasisymmetric_zero,
      Algebra.algebraMap_eq_smul_one]
  exact ⟨_, Subtype.ext ((SetLike.GradeZero.coe_algebraMap _ _).trans h.symm)⟩

end CommSemiring

end QuasisymmetricFunction

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- Reading the two tensor factors as quasisymmetric functions does not change their split
specializations. -/
private theorem splitSpecialization_map_toQuasisymmetricFunction (d e : ℕ)
    (z : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    QuasisymmetricFunction.splitSpecialization R d e
        (Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R) z) =
      splitSpecialization R d e z := by
  have h : (QuasisymmetricFunction.splitSpecialization R d e).comp
      (Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)) =
        splitSpecialization R d e :=
    Algebra.TensorProduct.ext' fun x y => by simp
  exact DFunLike.congr_fun h z

/-- **The inclusion `ι : Λ_R → QSym_R` commutes with the comultiplication.** -/
@[simp]
theorem comul_toQuasisymmetricFunction (x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (toQuasisymmetricFunction R x) =
      Algebra.TensorProduct.map (toQuasisymmetricFunction R) (toQuasisymmetricFunction R)
        (Coalgebra.comul (R := R) x) :=
  QuasisymmetricFunction.ext_splitSpecialization fun d => by
    rw [QuasisymmetricFunction.splitSpecialization_comul, specialization_toQuasisymmetricFunction,
      splitSpecialization_map_toQuasisymmetricFunction, splitSpecialization_comul]

/-- **The inclusion `ι : Λ_R → QSym_R` commutes with the counit.** -/
@[simp]
theorem counit_toQuasisymmetricFunction (x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (toQuasisymmetricFunction R x) = Coalgebra.counit (R := R) x :=
  C_injective (Fin 0) R (by
    rw [C_counit, QuasisymmetricFunction.C_counit, specialization_toQuasisymmetricFunction])

/-- **The inclusion `ι : Λ_R → QSym_R` as a morphism of bialgebras.** -/
noncomputable def toQuasisymmetricFunctionBialgHom :
    SymmetricFunction R →ₐc[R] QuasisymmetricFunction R :=
  BialgHom.ofAlgHom (toQuasisymmetricFunction R)
    (AlgHom.ext fun x => counit_toQuasisymmetricFunction R x)
    (AlgHom.ext fun x => (comul_toQuasisymmetricFunction R x).symm)

/-- The bialgebra morphism `TauCeti.SymmetricFunction.toQuasisymmetricFunctionBialgHom` is the
inclusion `ι`. -/
@[simp]
theorem toQuasisymmetricFunctionBialgHom_apply (x : SymmetricFunction R) :
    toQuasisymmetricFunctionBialgHom R x = toQuasisymmetricFunction R x :=
  (rfl)

/-- The algebra homomorphism underlying
`TauCeti.SymmetricFunction.toQuasisymmetricFunctionBialgHom` is the inclusion `ι`. -/
@[simp]
theorem toQuasisymmetricFunctionBialgHom_toAlgHom :
    (toQuasisymmetricFunctionBialgHom R : SymmetricFunction R →ₐ[R] QuasisymmetricFunction R) =
      toQuasisymmetricFunction R :=
  AlgHom.ext (toQuasisymmetricFunctionBialgHom_apply R)

end SymmetricFunction

end TauCeti
