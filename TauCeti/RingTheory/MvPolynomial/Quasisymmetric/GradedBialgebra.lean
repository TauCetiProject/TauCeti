/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.TwistByDegree
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial
import TauCeti.Algebra.Coalgebra.Convolution.MvPolynomial
import TauCeti.Algebra.Coalgebra.Graded.Convolution
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Quasisymmetric polynomials from characters of connected graded bialgebras

Let `B` be a bialgebra over a commutative semiring `R`, graded by submodules `𝒜 n` for `n : ℕ`, and
let `ζ : B →ₐ[R] R` be a character. For a composition `α = (a_0, …, a_(k-1))` let `ζ_α : B → R` be
the composite of the iterated comultiplication `B → B^(⊗k)`, the projection to
`𝒜 a_0 ⊗ ⋯ ⊗ 𝒜 a_(k-1)` and `ζ^(⊗k)`. In terms of the convolution product of linear functionals on
`B`, it is the product of the functionals `ζ ∘ π_(a_i)` in the order of the parts, where `π_a` is
the projection to degree `a`; this is the definition used here (`AlgHom.compositionFunctional`).

For each `d` the character defines an algebra map
`Ψ_d : B →ₐ[R] MvPolynomial (Fin d) R` (`AlgHom.toQuasisymmetricPolynomial`), the ordered
convolution product over the letters `x_0, …, x_(d-1)` of the twisted characters
`b ↦ ∑ₙ ζ(bₙ) x_iⁿ`, where `bₙ` is the component of `b` of degree `n`. The comultiplication need not
be cocommutative, so the order of the letters matters.

Suppose that the comultiplication preserves degree and that `B` is connected, that is, every element
of degree `0` is a scalar. Then for `b` of degree `n`

`Ψ_d(b) = ∑_(α ⊨ n) ζ_α(b) M_α(x_0, …, x_(d-1))`,

with `M_α` the monomial quasisymmetric polynomial. Hence `Ψ_d(b)` is a homogeneous quasisymmetric
polynomial of degree `n`, setting the last variable to zero turns `Ψ_(d+1)` into `Ψ_d`, and
substituting `1, 0, …, 0` for the variables recovers `ζ`. The comultiplication of `B` corresponds to
splitting the alphabet `x_0, …, x_(d+e-1)` into its first `d` and its last `e` letters. The `Ψ_d`
are the only family of algebra maps that preserve degree, are compatible with splitting off the last
letter, and recover `ζ` when the only letter of the one-letter alphabet is set to `1`.

This is the universal property of the quasisymmetric functions among connected graded bialgebras
with a character, stated in the finite alphabets `Fin d`. Neither commutativity nor cocommutativity
of `B` is assumed, nor is any finiteness or freeness of the `𝒜 n`.

## Main definitions

* `AlgHom.compositionFunctional ζ 𝒜 α`: the functional `ζ_α`.
* `AlgHom.toQuasisymmetricPolynomial ζ 𝒜 d`: the algebra map `Ψ_d`.

## Main results

* `AlgHom.toConv_toQuasisymmetricPolynomial_add`: `Ψ_(d+e)` is the convolution product of `Ψ_d` in
  the first `d` letters and `Ψ_e` in the last `e` letters.
* `AlgHom.toQuasisymmetricPolynomial_of_mem`: the expansion `Ψ_d(b) = ∑_(α ⊨ n) ζ_α(b) M_α`.
* `AlgHom.isQuasisymmetric_toQuasisymmetricPolynomial`: `Ψ_d(b)` is quasisymmetric.
* `AlgHom.aeval_snoc_zero_toQuasisymmetricPolynomial`: setting the last variable to zero turns
  `Ψ_(d+1)` into `Ψ_d`.
* `AlgHom.aeval_single_toQuasisymmetricPolynomial`: at `1, 0, …, 0` the map `Ψ_(d+1)` takes the
  values of `ζ`.
* `AlgHom.eq_toQuasisymmetricPolynomial`: the uniqueness of the family `Ψ_d`.

## References

* M. Aguiar, N. Bergeron, F. Sottile, *Combinatorial Hopf algebras and generalized Dehn–Sommerville
  relations*, Compos. Math. 142 (2006), Theorem 4.1, over a field and for finite-dimensional
  homogeneous components.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Theorem 7.1.3, over a
  commutative ring.
-/

public section

open Coalgebra Finsupp MvPolynomial TauCeti WithConv

open scoped TensorProduct

namespace AlgHom

variable {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B] (ζ : B →ₐ[R] R)
  (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜]

/-! ### The functionals `ζ_α` -/

/-- The **functional `ζ_α` of a character `ζ` and a composition `α = (a_0, …, a_(k-1))`**: the
convolution product `(ζ ∘ π_(a_0)) * ⋯ * (ζ ∘ π_(a_(k-1)))`, where `π_a` is the projection of the
graded bialgebra `B` to its component of degree `a`. Equivalently, it is the iterated
comultiplication `B → B^(⊗k)` followed by `(ζ ∘ π_(a_0)) ⊗ ⋯ ⊗ (ζ ∘ π_(a_(k-1)))`. -/
noncomputable def compositionFunctional {n : ℕ} (α : Composition n) : B →ₗ[R] R :=
  (α.blocks.map fun a => toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 a)).prod.ofConv

/-- The functional `ζ_α` as an ordered convolution product over the parts of `α`. -/
theorem toConv_compositionFunctional {n : ℕ} (α : Composition n) :
    toConv (ζ.compositionFunctional 𝒜 α) =
      (α.blocks.map fun a => toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 a)).prod :=
  (rfl)

/-- The functional of the empty composition is the identity of the convolution product. -/
@[simp]
theorem toConv_compositionFunctional_of_composition_zero (α : Composition 0) :
    toConv (ζ.compositionFunctional 𝒜 α) = 1 := by
  simp [toConv_compositionFunctional, α.blocks_eq_nil.mpr rfl]

/-- The functional of the composition `(n)` with one part is `ζ` on the component of degree `n`. -/
@[simp]
theorem compositionFunctional_single {n : ℕ} (hn : 0 < n) :
    ζ.compositionFunctional 𝒜 (.single n hn) = ζ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 n := by
  simp [compositionFunctional]

/-- **Concatenating compositions multiplies the functionals**: `ζ_(α·β) = ζ_α * ζ_β` for the
convolution product. -/
theorem toConv_compositionFunctional_append {m n : ℕ} (α : Composition m) (β : Composition n) :
    toConv (ζ.compositionFunctional 𝒜 (α.append β)) =
      toConv (ζ.compositionFunctional 𝒜 α) * toConv (ζ.compositionFunctional 𝒜 β) := by
  simp [toConv_compositionFunctional, Composition.append]

/-! ### The maps `Ψ_d` to polynomials -/

/-- The **algebra map `Ψ_d` from a graded bialgebra to the polynomials in `d` variables defined by a
character `ζ`**: the convolution product, in the order of the letters `x_0, …, x_(d-1)`, of the
algebra maps `b ↦ ∑ₙ ζ(bₙ) x_iⁿ`, where `bₙ` is the component of `b` of degree `n`.

When `B` is connected and its comultiplication preserves degree, its values are quasisymmetric
(`AlgHom.isQuasisymmetric_toQuasisymmetricPolynomial`), with the expansion
`AlgHom.toQuasisymmetricPolynomial_of_mem` in the monomial quasisymmetric polynomials. -/
noncomputable def toQuasisymmetricPolynomial (d : ℕ) : B →ₐ[R] MvPolynomial (Fin d) R :=
  (List.ofFn fun i : Fin d =>
    toConv (((Algebra.ofId R (MvPolynomial (Fin d) R)).comp ζ).twistByDegree 𝒜 (X i))).prod.ofConv

/-- **Evaluating `Ψ_d`**: substituting elements `a_0, …, a_(d-1)` of a commutative algebra for the
variables gives the ordered convolution product of the twists `b ↦ ∑ₙ ζ(bₙ) a_iⁿ`. -/
theorem toConv_aeval_comp_toQuasisymmetricPolynomial {A : Type*} [CommSemiring A] [Algebra R A]
    {d : ℕ} (a : Fin d → A) :
    toConv ((aeval a).comp (ζ.toQuasisymmetricPolynomial 𝒜 d)) =
      (List.ofFn fun i => toConv (((Algebra.ofId R A).comp ζ).twistByDegree 𝒜 (a i))).prod := by
  have h (l : List (Fin d)) : toConv ((aeval a).comp ((l.map fun i =>
      toConv (((Algebra.ofId R (MvPolynomial (Fin d) R)).comp ζ).twistByDegree 𝒜
        (X i))).prod.ofConv)) =
      (l.map fun i => toConv (((Algebra.ofId R A).comp ζ).twistByDegree 𝒜 (a i))).prod := by
    induction l with
    | nil => ext b; simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, AlgHom.comp_convMul_distrib, toConv_ofConv, ih,
        comp_twistByDegree, aeval_X]
      rw [← AlgHom.comp_assoc, Subsingleton.elim ((aeval a).comp (Algebra.ofId R _))]
  rw [toQuasisymmetricPolynomial, List.ofFn_eq_map, h, List.ofFn_eq_map]

/-- In one variable, `Ψ_1` is the twisted character `b ↦ ∑ₙ ζ(bₙ) x_0ⁿ`. -/
theorem toQuasisymmetricPolynomial_one :
    ζ.toQuasisymmetricPolynomial 𝒜 1 =
      ((Algebra.ofId R (MvPolynomial (Fin 1) R)).comp ζ).twistByDegree 𝒜 (X 0) := by
  simp [toQuasisymmetricPolynomial]

/-- In the empty alphabet, `Ψ_0` is the counit. -/
@[simp]
theorem toQuasisymmetricPolynomial_zero_apply (b : B) :
    ζ.toQuasisymmetricPolynomial 𝒜 0 b = C (counit (R := R) b) := by
  simp [toQuasisymmetricPolynomial]

/-- **Splitting the alphabet corresponds to the comultiplication**: `Ψ_(d+e)` is the convolution
product of `Ψ_d` in the first `d` letters and `Ψ_e` in the last `e` letters. -/
theorem toConv_toQuasisymmetricPolynomial_add (d e : ℕ) :
    toConv (ζ.toQuasisymmetricPolynomial 𝒜 (d + e)) =
      toConv ((rename (Fin.castAdd e)).comp (ζ.toQuasisymmetricPolynomial 𝒜 d)) *
        toConv ((rename (Fin.natAdd d)).comp (ζ.toQuasisymmetricPolynomial 𝒜 e)) := by
  have h := ζ.toConv_aeval_comp_toQuasisymmetricPolynomial 𝒜
    (X : Fin (d + e) → MvPolynomial (Fin (d + e)) R)
  rw [aeval_X_left, AlgHom.id_comp] at h
  rw [h, rename_eq_aeval, rename_eq_aeval, toConv_aeval_comp_toQuasisymmetricPolynomial,
    toConv_aeval_comp_toQuasisymmetricPolynomial, ← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  ext1 i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The coefficients in the one-letter case: the twist of `ζ` by the letter `x_i` sends `b` to
`∑ₙ ζ(bₙ) x_iⁿ`. -/
private theorem coeff_twistByDegree_X {σ : Type*} [DecidableEq σ] (i : σ) (t : σ →₀ ℕ) (b : B) :
    (((Algebra.ofId R (MvPolynomial σ R)).comp ζ).twistByDegree 𝒜 (X i) b).coeff t =
      if t = single i (t i) then ζ (GradedAlgebra.proj 𝒜 (t i) b) else 0 := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous n b =>
    have hb : ((Algebra.ofId R (MvPolynomial σ R)).comp ζ).twistByDegree 𝒜 (X i) b =
        monomial (single i n) (ζ b) := by
      refine (twistByDegree_of_mem _ (X i) b.property).trans ?_
      simp [Algebra.ofId_apply, algebraMap_eq, C_mul_X_pow_eq_monomial]
    rw [hb, coeff_monomial]
    by_cases ht : t = single i (t i)
    · by_cases hn : t i = n
      · rw [hn] at ht ⊢
        rw [GradedAlgebra.proj_of_mem_same b.property]
        simp [← ht]
      · rw [GradedAlgebra.proj_of_mem_ne b.property (Ne.symm hn), map_zero, ite_self,
          ite_eq_right fun h => hn (by rw [← h, single_eq_same])]
    · rw [ite_eq_right ht, ite_eq_right fun h => ht (by rw [← h, single_eq_same])]
  | add b c hb hc =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hb, hc]
    split_ifs <;> simp

/-- **The coefficients of `Ψ_d`**: the coefficient of `Ψ_d(b)` at `∏ x_i ^ (t i)` is the value at
`b` of the convolution product `(ζ ∘ π_(t 0)) * ⋯ * (ζ ∘ π_(t (d-1)))`, where `π_a` is the
projection to degree `a`. -/
theorem coeff_toQuasisymmetricPolynomial {d : ℕ} (b : B) (t : Fin d →₀ ℕ) :
    (ζ.toQuasisymmetricPolynomial 𝒜 d b).coeff t =
      (List.ofFn fun i => toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 (t i))).prod b := by
  -- Pass from algebra maps to linear maps, whose convolution products we know the coefficients of.
  let toLin : WithConv (B →ₐ[R] MvPolynomial (Fin d) R) →*
      WithConv (B →ₗ[R] MvPolynomial (Fin d) R) :=
    { toFun f := toConv f.ofConv.toLinearMap
      map_one' := toLinearMap_convOne
      map_mul' := toLinearMap_convMul }
  let f (i : Fin d) : WithConv (B →ₐ[R] MvPolynomial (Fin d) R) :=
    toConv (((Algebra.ofId R (MvPolynomial (Fin d) R)).comp ζ).twistByDegree 𝒜 (X i))
  have h : toLin (List.ofFn f).prod = ((List.finRange d).map (toLin ∘ f)).prod := by
    rw [map_list_prod, List.map_ofFn, List.ofFn_eq_map]
  refine (congrArg (fun g => (g b).coeff t) h).trans ?_
  rw [LinearMap.coeff_list_prod_map_convMul_apply
    (u := fun _ n => toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 n))
    (fun i t b => ζ.coeff_twistByDegree_X 𝒜 i t b) (List.nodup_finRange d),
    ite_eq_left (by simp [List.toFinset_finRange]), List.ofFn_eq_map]

/-! ### Connected graded bialgebras -/

section Connected

variable {𝒜}
  (hΔ : LinearMap.IsHomogeneous (comul (R := R) (A := B)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)
  (h₀ : Function.Surjective (algebraMap R (𝒜 0)))

include hΔ

/-- If the comultiplication preserves degree, the functional `ζ_α` of a composition `α` of `n`
vanishes on the elements of degree `m ≠ n`. -/
theorem compositionFunctional_apply_eq_zero {m n : ℕ} (hmn : m ≠ n) (α : Composition n) {b : B}
    (hb : b ∈ 𝒜 m) : ζ.compositionFunctional 𝒜 α b = 0 :=
  LinearMap.list_prod_map_convMul_apply_eq_zero hΔ (d := id)
    (fun a _ m (hm : m ≠ a) x hx => by
      rw [ofConv_toConv, LinearMap.comp_apply, GradedAlgebra.proj_of_mem_ne hx hm, map_zero])
    (by simpa [α.blocks_sum] using hmn) hb

include h₀

/-- On a connected graded bialgebra, a character restricted to degree `0` is the counit. -/
private theorem toConv_comp_proj_zero :
    toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 0) = 1 := by
  ext b
  rw [LinearMap.convOne_apply, Algebra.algebraMap_self_apply, ofConv_toConv, LinearMap.comp_apply]
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous n b =>
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨r, rfl⟩ := h₀ b
      rw [GradedAlgebra.proj_of_mem_same (SetLike.coe_mem _), SetLike.GradeZero.coe_algebraMap]
      simp
    · rw [GradedAlgebra.proj_of_mem_ne b.property hn, map_zero,
        counit_eq_zero_of_mem_of_ne_zero hΔ hn b.property]
  | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]

/-- **The coefficients of `Ψ_d` are the values of the functionals `ζ_α`.** If the comultiplication
of `B` preserves degree and every element of degree `0` is a scalar, the coefficient of `Ψ_d(b)` at
an exponent vector `t` is `ζ_α(b)`, for `α` the composition formed by the nonzero exponents of `t`
in the order of the letters. -/
theorem coeff_toQuasisymmetricPolynomial_eq_compositionFunctional {d n : ℕ} (b : B)
    (t : Fin d →₀ ℕ) (ht : t.degree = n) :
    (ζ.toQuasisymmetricPolynomial 𝒜 d b).coeff t =
      ζ.compositionFunctional 𝒜 (.ofFinsupp t ht) b := by
  classical
  let F (i : Fin d) : WithConv (B →ₗ[R] R) := toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 (t i))
  have hF (i : Fin d) (hi : F i ≠ 1) : t i ≠ 0 := fun h => hi <| by
    simp only [F, h, toConv_comp_proj_zero ζ hΔ h₀]
  -- The letters of `t` in increasing order are those of `Fin d` with a nonzero exponent.
  have hsort : t.support.sort (· ≤ ·) = (List.finRange d).filter (t · ≠ 0) := by
    rw [← (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange d).filter _)).mpr
      ((List.sortedLT_finRange d).sortedLE.pairwise.filter _)]
    congr 1
    ext i
    simp
  -- A letter with exponent `0` contributes the factor `ζ ∘ π₀ = 1`.
  have hprod : ((t.support.sort (· ≤ ·)).map F).prod = ((List.finRange d).map F).prod := by
    rw [hsort, ← List.prod_filter_bne_one, ← List.prod_filter_bne_one ((List.finRange d).map F),
      List.filter_map, List.filter_map, List.filter_filter]
    congr 2
    refine List.filter_congr fun i _ => ?_
    simpa using hF i
  rw [coeff_toQuasisymmetricPolynomial, List.ofFn_eq_map, ← hprod, compositionFunctional,
    Composition.ofFinsupp_blocks, List.map_map]
  -- The two sides differ only by applying a functional directly or through `ofConv`.
  rfl

/-- **The expansion of `Ψ_d` in the monomial quasisymmetric polynomials.** If the comultiplication
of `B` preserves degree and every element of degree `0` is a scalar, then
`Ψ_d(b) = ∑_(α ⊨ n) ζ_α(b) M_α` for `b` of degree `n`. -/
theorem toQuasisymmetricPolynomial_of_mem (d : ℕ) {n : ℕ} {b : B} (hb : b ∈ 𝒜 n) :
    ζ.toQuasisymmetricPolynomial 𝒜 d b =
      ∑ α : Composition n, ζ.compositionFunctional 𝒜 α b • monomialQuasisymmetric (Fin d) R α := by
  classical
  ext t
  rw [ζ.coeff_toQuasisymmetricPolynomial_eq_compositionFunctional hΔ h₀ b t rfl]
  simp only [coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases ht : t.degree = n
  · subst ht
    simp [coeff_monomialQuasisymmetric_eq_ite_ofFinsupp _ t rfl]
  · rw [ζ.compositionFunctional_apply_eq_zero hΔ (Ne.symm ht) _ hb]
    exact (Finset.sum_eq_zero fun α _ => by
      rw [(isHomogeneous_monomialQuasisymmetric α).coeff_eq_zero ht, mul_zero]).symm

/-- **`Ψ_d` preserves degree**, if the comultiplication of `B` preserves degree and every element of
degree `0` is a scalar. -/
theorem isHomogeneous_toQuasisymmetricPolynomial (d : ℕ) {n : ℕ} {b : B} (hb : b ∈ 𝒜 n) :
    (ζ.toQuasisymmetricPolynomial 𝒜 d b).IsHomogeneous n := by
  rw [ζ.toQuasisymmetricPolynomial_of_mem hΔ h₀ d hb]
  exact IsHomogeneous.sum _ _ _ fun α _ =>
    (homogeneousSubmodule (Fin d) R n).smul_mem _ (isHomogeneous_monomialQuasisymmetric α)

/-- **The values of `Ψ_d` are quasisymmetric**, if the comultiplication of `B` preserves degree and
every element of degree `0` is a scalar. -/
theorem isQuasisymmetric_toQuasisymmetricPolynomial (d : ℕ) (b : B) :
    (ζ.toQuasisymmetricPolynomial 𝒜 d b).IsQuasisymmetric := by
  rw [← mem_quasisymmetricSubalgebra]
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous b =>
    rw [ζ.toQuasisymmetricPolynomial_of_mem hΔ h₀ d b.property]
    exact sum_mem fun α _ => (quasisymmetricSubalgebra (Fin d) R).smul_mem
      ((mem_quasisymmetricSubalgebra _).mpr (isQuasisymmetric_monomialQuasisymmetric α)) _
  | add b c hb hc => simpa using add_mem hb hc

/-- **Setting the last variable to zero turns `Ψ_(d+1)` into `Ψ_d`**, if the comultiplication of `B`
preserves degree and every element of degree `0` is a scalar. -/
theorem aeval_snoc_zero_toQuasisymmetricPolynomial (d : ℕ) (b : B) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (ζ.toQuasisymmetricPolynomial 𝒜 (d + 1) b) =
      ζ.toQuasisymmetricPolynomial 𝒜 d b := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous b =>
    simp [ζ.toQuasisymmetricPolynomial_of_mem hΔ h₀ _ b.property]
  | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]

/-- On a connected graded bialgebra, the twist of a character by `0` is the identity of the
convolution product. -/
private theorem toConv_twistByDegree_zero {A : Type*} [CommSemiring A] [Algebra R A] :
    toConv (((Algebra.ofId R A).comp ζ).twistByDegree 𝒜 0) = 1 := by
  ext b
  have h := congrArg (fun f => f b) (ζ.toConv_comp_proj_zero hΔ h₀)
  simp only [LinearMap.comp_apply, GradedAlgebra.proj_apply, AlgHom.toLinearMap_apply,
    LinearMap.convOne_apply, Algebra.algebraMap_self_apply] at h
  simp [h, Algebra.ofId_apply]

/-- **`Ψ` recovers the character**: substituting `1` for the first variable and `0` for the others
in `Ψ_(d+1)(b)` gives `ζ(b)`, if the comultiplication of `B` preserves degree and every element of
degree `0` is a scalar. -/
theorem aeval_single_toQuasisymmetricPolynomial (d : ℕ) (b : B) :
    aeval (Pi.single 0 1 : Fin (d + 1) → R) (ζ.toQuasisymmetricPolynomial 𝒜 (d + 1) b) = ζ b := by
  have h := ζ.toConv_aeval_comp_toQuasisymmetricPolynomial 𝒜 (Pi.single 0 1 : Fin (d + 1) → R)
  simp only [List.ofFn_succ, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _),
    twistByDegree_one, toConv_twistByDegree_zero ζ hΔ h₀, List.ofFn_const, List.prod_cons,
    List.prod_replicate, one_pow, mul_one] at h
  rw [Algebra.ofId_self, AlgHom.id_comp] at h
  exact DFunLike.congr_fun (toConv_injective h) b

/-- **Uniqueness of the maps `Ψ_d`.** Let the comultiplication of `B` preserve degree and let every
element of degree `0` be a scalar. Let `Φ d : B →ₐ[R] MvPolynomial (Fin d) R` be algebra maps, for
all `d`, such that

* `Φ d` sends elements of degree `n` to homogeneous polynomials of degree `n`;
* `Φ (d + 1)` is the convolution product of `Φ d` in the first `d` letters and `Φ 1` in the last
  letter;
* setting the only variable to `1` in `Φ 1` gives `ζ`.

Then `Φ d = Ψ_d` for all `d`. -/
theorem eq_toQuasisymmetricPolynomial (Φ : ∀ d, B →ₐ[R] MvPolynomial (Fin d) R)
    (hhom : ∀ d n, ∀ b ∈ 𝒜 n, (Φ d b).IsHomogeneous n)
    (hsplit : ∀ d, toConv (Φ (d + 1)) =
      toConv ((rename (Fin.castAdd 1)).comp (Φ d)) * toConv ((rename (Fin.natAdd d)).comp (Φ 1)))
    (hζ : ∀ b, aeval (1 : Fin 1 → R) (Φ 1 b) = ζ b) (d : ℕ) :
    Φ d = ζ.toQuasisymmetricPolynomial 𝒜 d := by
  have h1 : Φ 1 = ζ.toQuasisymmetricPolynomial 𝒜 1 := by
    ext1 b
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous b =>
      -- Both sides are the monomial `ζ(b) x₀ⁿ`, for `n` the degree of `b`.
      have h := hζ b
      rw [(hhom 1 _ b b.property).eq_monomial_single_default] at h ⊢
      rw [toQuasisymmetricPolynomial_one, twistByDegree_of_mem _ _ b.property, AlgHom.comp_apply,
        ← h]
      simp [Algebra.ofId_apply, algebraMap_eq, aeval_monomial, C_mul_X_pow_eq_monomial]
    | add b c hb hc => rw [map_add, map_add, hb, hc]
  induction d with
  | zero =>
    ext1 b
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous n b =>
      rcases eq_or_ne n 0 with rfl | hn
      · obtain ⟨r, rfl⟩ := h₀ b
        rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes, AlgHom.commutes]
      · -- In the empty alphabet a homogeneous polynomial of positive degree vanishes.
        have h0 {p : MvPolynomial (Fin 0) R} (hp : p.IsHomogeneous n) : p = 0 := by
          ext t
          rw [Subsingleton.elim t 0, hp.coeff_eq_zero (by simpa using hn.symm),
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        rw [h0 (hhom 0 n b b.property),
          h0 (ζ.isHomogeneous_toQuasisymmetricPolynomial hΔ h₀ 0 b.property)]
    | add b c hb hc => rw [map_add, map_add, hb, hc]
  | succ d ih =>
    exact toConv_injective (by rw [hsplit, ih, h1, toConv_toQuasisymmetricPolynomial_add])

end Connected

end AlgHom
