/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Free
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.LinearAlgebra.Matrix.Module
import TauCeti.LinearAlgebra.Matrix.BlockSucc
import TauCeti.LinearAlgebra.Matrix.LastRowTransvection
import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.GenericShear
import TauCeti.RingTheory.MvPolynomial.Line.Restriction
import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Linear Noether normalization

Over an arbitrary field, Mathlib's `exists_finite_inj_algHom_of_fg` proves Noether normalization via
Nagata's nonlinear exponential shears `Xⱼ ↦ Xⱼ + X₀ ^ (r ^ j)`. Over an *infinite* field `k`, the
normalizing parameters can be chosen to be `k`-linear combinations of any prescribed finite family
of generators `x : ι → A` of a nontrivial `k`-algebra `A` (`TauCeti.exists_linear_normalization`),
and for `x : Fin n → A` as the first `d` entries of an invertible linear change of coordinates
`M *ᵥ x` (`TauCeti.exists_linear_normalization_units`), where `d` is the Krull dimension of `A`.

The inductive elimination step holds over any commutative ring `R`: if `p(x₀, …, xᵣ) = 0` for a
polynomial `p` whose top homogeneous part evaluates at `i.insertNth 1 a` to a unit of `R`, then
after setting `zⱼ = x_{i.succAbove j} - aⱼ • xᵢ`, the eliminated element `xᵢ` and hence all `xₖ`
are integral over the image of `R[Z₀, …, Zᵣ₋₁]` (`TauCeti.isIntegralElem_aeval_shear_self`,
`TauCeti.isIntegralElem_aeval_shear`), and integrality and module-finiteness descend from
`MvPolynomial.aeval x` to `MvPolynomial.aeval z` (`TauCeti.isIntegral_aeval_shear`,
`TauCeti.finite_aeval_shear`). Over an infinite field `k`,
`TauCeti.exists_eval_insertNth_homogeneousComponent_ne_zero` supplies such a shear direction `a` for
any nonzero polynomial relation among the `xⱼ`.

Because the normalizing parameters `yᵢ = ∑ⱼ Cᵢⱼ • xⱼ` are `k`-linear combinations of the `xⱼ`,
their matrix `C` automatically has `k`-linearly independent rows
(`AlgebraicIndependent.linearIndependent_row`), and the `yᵢ` remain inside any `k`-submodule
containing the `xⱼ` (such as a fixed homogeneous component of a graded algebra). Moreover, a single
normalizing matrix `C` remains valid after extending scalars along any flat algebra map to a field
`K` (in particular, any field extension `K / k`;
`TauCeti.linear_normalization_tensorProduct_field`).

For an arbitrary field, Noether normalization followed by generic freeness supplies a
nonzero principal localization on which the finite algebra is free
(`Algebra.FiniteType.exists_injective_finite_free_localizedModule_powers`,
`Algebra.FiniteType.exists_injective_finite_free_localization_away`).

If the algebra `A` is a domain, it is torsion-free over the polynomial ring `k[X₀, …, Xₙ₋₁]` of a
Noether normalization. For a commutative `k`-algebra `Ω`, the base change `Ω ⊗[k] A` is then finite
and torsion-free over `Ω[X₀, …, Xₙ₋₁]`
(`Algebra.FiniteType.exists_finite_isTorsionFree_mvPolynomial_of_isPushout`).

## Main results

* `TauCeti.isIntegralElem_aeval_shear_self`, `TauCeti.isIntegralElem_aeval_shear`,
  `TauCeti.isIntegral_aeval_shear`, `TauCeti.finite_aeval_shear`: shear elimination and descent of
  integrality and module-finiteness over a commutative ring.
* `TauCeti.exists_linear_normalization_units_of_finite`,
  `TauCeti.exists_linear_normalization_units`: invertible linear change of coordinates whose first
  `d` entries normalize `A`.
* `TauCeti.exists_linear_normalization_of_finite`: linear Noether normalization for a nontrivial
  `k`-algebra module-finite over `MvPolynomial ι k` via a finite family `x : ι → A`.
* `TauCeti.exists_linear_normalization`: linear Noether normalization in prescribed finite algebra
  generators `x : ι → A` over an infinite field `k`.
* `TauCeti.linear_normalization_tensorProduct_field`: persistence of the normalizing matrix `C`
  under flat base change to a field.
* `TauCeti.exists_finite_aeval_sum_algebraMap_smul`: over the fraction field of `R`, a linear
  normalization can be rescaled to have coefficients in `R`.
* `Algebra.FiniteType.exists_finite_isTorsionFree_mvPolynomial_of_isPushout`: for a domain of finite
  type over a field, the base change of a Noether normalization is finite and torsion-free.

## References

* J. S. Milne, *Algebraic Geometry*, Lemma 2.43, Theorem 2.44, Theorem 2.45, Lemma 2.46, and
  Remark 2.47.
* J. S. Milne, *A Primer of Commutative Algebra*, Theorem 8.3 and Remark 8.4.
* [Stacks Project, Tag 00OW](https://stacks.math.columbia.edu/tag/00OW)
* [Stacks Project, Tag 051R](https://stacks.math.columbia.edu/tag/051R)
* [Stacks Project, Tag 00OY](https://stacks.math.columbia.edu/tag/00OY)
-/

public section

open scoped TensorProduct
open MvPolynomial Matrix

namespace TauCeti

section Shear

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r : ℕ}

/-- **Shear integrality over a commutative ring.** If `p(x) = 0` for `x : Fin (r + 1) → A` and the
top homogeneous component of `p` evaluates at `i.insertNth 1 a` to a unit of `R`, then `x i` is
integral over `R[Z₀, …, Zᵣ₋₁]` acting via `Zⱼ ↦ x (i.succAbove j) - a j • x i`. -/
theorem isIntegralElem_aeval_shear_self {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p))) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom.IsIntegralElem (x i) := by
  let u : Rˣ := hu.unit
  let q : Polynomial (MvPolynomial (Fin r) R) :=
    Polynomial.C (C (↑u⁻¹ : R)) * shearToPolynomial i a p
  have hmonic : q.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one p.totalDegree
      ((Polynomial.natDegree_C_mul_le _ _).trans (p.natDegree_shearToPolynomial_le i a)) ?_
    rw [Polynomial.coeff_C_mul, p.coeff_shearToPolynomial_totalDegree i a, ← hu.unit_spec,
      ← map_mul, Units.inv_mul, map_one]
  refine ⟨q, hmonic, ?_⟩
  dsimp only [q]
  rw [Polynomial.eval₂_mul, AlgHom.toRingHom_eq_coe, p.eval₂_aeval_shearToPolynomial i a _ (x i)]
  have hpt : (i.insertNth (x i) fun j ↦ x (i.succAbove j) - a j • x i + a j • x i) = x := by
    funext k
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp
  rw [hpt, hp, mul_zero]

/-- Under the hypotheses of `isIntegralElem_aeval_shear_self`, every coordinate `x k` is integral
over `R[Z₀, …, Zᵣ₋₁]` acting via `Zⱼ ↦ x (i.succAbove j) - a j • x i`. -/
theorem isIntegralElem_aeval_shear {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)))
    (k : Fin (r + 1)) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom.IsIntegralElem (x k) := by
  set f := (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom
  refine Fin.succAboveCases i (isIntegralElem_aeval_shear_self hp hu) (fun j ↦ ?_) k
  have hz : f.IsIntegralElem (x (i.succAbove j) - a j • x i) := by
    simpa [f] using RingHom.isIntegralElem_map f (x := X j)
  have ha : f.IsIntegralElem (a j • x i) := by
    have hc : f.IsIntegralElem (algebraMap R A (a j)) := by
      simpa [f] using RingHom.isIntegralElem_map f (x := C (a j))
    simpa [Algebra.smul_def] using
      RingHom.IsIntegralElem.mul f hc (isIntegralElem_aeval_shear_self hp hu)
  simpa using RingHom.IsIntegralElem.add f hz ha

/-- **Descent of integrality along a good shear.** If `A` is integral over `R[x₀, …, xᵣ]` and `x`
satisfies a relation `p(x) = 0` whose top homogeneous part is a unit in direction `i.insertNth 1 a`,
then `A` is integral over `R[x (i.succAbove 0) - a 0 • x i, …]`. -/
theorem isIntegral_aeval_shear {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)))
    (hx : (aeval (R := R) x).toRingHom.IsIntegral) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom.IsIntegral := by
  algebraize [(aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).toRingHom,
    (aeval (R := R) x).toRingHom]
  have hrange : ∀ q : MvPolynomial (Fin (r + 1)) R,
      IsIntegral (MvPolynomial (Fin r) R) (algebraMap (MvPolynomial (Fin (r + 1)) R) A q) := by
    intro q
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc : aeval x (C c) = algebraMap (MvPolynomial (Fin r) R) A (C c) := by
        simp [RingHom.algebraMap_toAlgebra]
      rw [hc]
      exact isIntegral_algebraMap
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add]
      exact h₁.add h₂
    | mul_X q₁ k h₁ =>
      rw [map_mul, aeval_X]
      exact h₁.mul (isIntegralElem_aeval_shear hp hu k)
  exact fun t ↦ isIntegral_trans_common hrange (hx t)

/-- **Descent of module-finiteness along a good shear.** Under the hypotheses of
`isIntegral_aeval_shear`, if `MvPolynomial.aeval x` is module-finite, then so is the sheared map
`MvPolynomial.aeval (fun j ↦ x (i.succAbove j) - a j • x i)`. -/
theorem finite_aeval_shear {x : Fin (r + 1) → A} {p : MvPolynomial (Fin (r + 1)) R}
    {i : Fin (r + 1)} {a : Fin r → R} (hp : aeval x p = 0)
    (hu : IsUnit (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)))
    (hx : (aeval (R := R) x).Finite) :
    (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).Finite := by
  have hint := isIntegral_aeval_shear hp hu hx.to_isIntegral
  have hftA : (algebraMap R A).FiniteType := by
    rw [← (aeval (R := R) x).comp_algebraMap]
    exact hx.to_finiteType.comp (RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType R (MvPolynomial (Fin (r + 1)) R)))
  rw [← (aeval (R := R) fun j ↦ x (i.succAbove j) - a j • x i).comp_algebraMap] at hftA
  exact hint.to_finite (RingHom.FiniteType.of_comp_finiteType hftA)

end Shear

section InfiniteField

variable {k A : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A]

/-- **Invertible-coordinate linear Noether normalization (module-finite form).** Let `k` be an
infinite field and `A` be a nontrivial `k`-algebra that is module-finite over `k[x₀, …, xₙ₋₁]`.
Then there exist `d ≤ n` and an invertible matrix `M : (Matrix (Fin n) (Fin n) k)ˣ` such that the
first `d` entries of `M *ᵥ x` are algebraically independent over `k`, make `A` a finite module over
`k[X₀, …, X_{d-1}]`, and witness `ringKrullDim A = d`. -/
theorem exists_linear_normalization_units_of_finite [Nontrivial A] {n : ℕ} (x : Fin n → A)
    (hx : (aeval (R := k) x).Finite) :
    ∃ (d : ℕ) (hd : d ≤ n) (M : (Matrix (Fin n) (Fin n) k)ˣ),
      let y : Fin d → A := fun i ↦ ∑ j, (M : Matrix (Fin n) (Fin n) k) (Fin.castLE hd i) j • x j
      AlgebraicIndependent k y ∧ (aeval (R := k) y).Finite ∧ ringKrullDim A = d := by
  -- When `w` is already algebraically independent, `M = 1` witnesses normalization with `d = m`.
  have hid {m : ℕ} (w : Fin m → A) (hw : (aeval (R := k) w).Finite)
      (hind : AlgebraicIndependent k w) :
      ∃ (d : ℕ) (hd : d ≤ m) (M : (Matrix (Fin m) (Fin m) k)ˣ),
        let y : Fin d → A := fun i ↦ ∑ j, (M : Matrix (Fin m) (Fin m) k) (Fin.castLE hd i) j • w j
        AlgebraicIndependent k y ∧ (aeval (R := k) y).Finite ∧ ringKrullDim A = d := by
    refine ⟨m, le_rfl, 1, ?_⟩
    have hy : (fun i : Fin m ↦ ∑ j : Fin m,
        ((1 : (Matrix (Fin m) (Fin m) k)ˣ) : Matrix (Fin m) (Fin m) k)
          (Fin.castLE le_rfl i) j • w j) = w := by
      open scoped Matrix.Module in
      simpa only [Fin.castLE_rfl, id_eq, Units.val_one, ← Matrix.Module.smul_def] using
        one_smul (Matrix (Fin m) (Fin m) k) w
    rw [hy]
    exact ⟨hind, hw, by
      simpa using ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
        (aeval (R := k) w).toRingHom (algebraicIndependent_iff_injective_aeval.mp hind)
        hw.to_isIntegral⟩
  induction n with
  | zero =>
    exact hid x hx (algebraicIndependent_empty_type_iff.mpr (algebraMap k A).injective)
  | succ r ih =>
    by_cases hind : AlgebraicIndependent k x
    · exact hid x hx hind
    · -- Eliminate `x (Fin.last r)` by a generic shear `zⱼ = xⱼ - aⱼ • xᵣ` and lift `M'` by block
      -- extension times the transpose last-row transvection.
      rw [_root_.algebraicIndependent_iff] at hind
      push Not at hind
      obtain ⟨p, hp0, hp⟩ := hind
      obtain ⟨a, ha⟩ := exists_eval_insertNth_homogeneousComponent_ne_zero hp (Fin.last r)
      let z : Fin r → A := fun j ↦ x j.castSucc - a j • x (Fin.last r)
      have hz : (aeval (R := k) z).Finite := by
        simpa only [z, Fin.succAbove_last] using finite_aeval_shear hp0 ha.isUnit hx
      obtain ⟨d, hd, M', hy_ind, hy_fin, hdim⟩ := ih z hz
      let S : (Matrix (Fin (r + 1)) (Fin (r + 1)) k)ˣ :=
        ((lastRowTransvection r (-a)).isUnit_transpose.mpr (isUnit_lastRowTransvection (-a))).unit
      let U : (Matrix (Fin (r + 1)) (Fin (r + 1)) k)ˣ :=
        Units.map (Matrix.blockSuccMonoidHom k r) M' * S
      refine ⟨d, Nat.le_succ_of_le hd, U, ?_⟩
      have hy_eq : (fun i : Fin d ↦ ∑ m : Fin (r + 1),
          (U : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
            (Fin.castLE (Nat.le_succ_of_le hd) i) m • x m) =
          fun i : Fin d ↦
            ∑ l : Fin r, (M' : Matrix (Fin r) (Fin r) k) (Fin.castLE hd i) l • z l := by
        funext i
        have hcast : Fin.castLE (Nat.le_succ_of_le hd) i = (Fin.castLE hd i).castSucc := by
          ext; simp
        have hU_val : (U : Matrix (Fin (r + 1)) (Fin (r + 1)) k) =
            Matrix.blockSucc M'.val * (lastRowTransvection r (-a))ᵀ := by
          simp [U, S]
        rw [hcast, hU_val, sum_mul_transpose_lastRowTransvection_smul]
        simp only [Matrix.blockSucc_castSucc_castSucc, Matrix.blockSucc_castSucc_last,
          Pi.neg_apply, neg_smul, zero_smul, add_zero, z, sub_eq_add_neg]
      rw [hy_eq]
      exact ⟨hy_ind, hy_fin, hdim⟩

/-- **Invertible-coordinate linear Noether normalization.** Over an infinite field `k`, for any
nontrivial `k`-algebra `A` generated by `x : Fin n → A`, there exist `d ≤ n` and an invertible
matrix `M : (Matrix (Fin n) (Fin n) k)ˣ` whose first `d` transformed coordinates normalize `A`,
while the full transformed tuple `M *ᵥ x` generates `A`. -/
theorem exists_linear_normalization_units [Nontrivial A] {n : ℕ} (x : Fin n → A)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    ∃ (d : ℕ) (hd : d ≤ n) (M : (Matrix (Fin n) (Fin n) k)ˣ),
      let z : Fin n → A := fun i ↦ ∑ j, (M : Matrix (Fin n) (Fin n) k) i j • x j
      let y : Fin d → A := fun i ↦ z (Fin.castLE hd i)
      Algebra.adjoin k (Set.range z) = ⊤ ∧
        AlgebraicIndependent k y ∧ (aeval (R := k) y).Finite ∧ ringKrullDim A = d := by
  have hsurj : Function.Surjective (aeval (R := k) x) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hx]
  obtain ⟨d, hd, M, hy_ind, hy_fin, hdim⟩ :=
    exists_linear_normalization_units_of_finite x (RingHom.Finite.of_surjective _ hsurj)
  refine ⟨d, hd, M, ?_, hy_ind, hy_fin, hdim⟩
  rw [eq_top_iff, ← hx]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨l, rfl⟩
  have hinv : x l = ∑ i : Fin n, M⁻¹.val l i • (∑ j : Fin n, M.val i j • x j) := by
    open scoped Matrix.Module in
    simpa only [Units.smul_def, Matrix.Module.smul_apply] using
      congr_fun (inv_smul_smul M x).symm l
  rw [hinv]
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ (M⁻¹.val l i)
  exact Algebra.subset_adjoin ⟨i, rfl⟩

/-- **Linear Noether normalization (module-finite form).** Let `k` be an infinite field and `A` be
a nontrivial `k`-algebra that is module-finite over `MvPolynomial ι k` via `x : ι → A` for a finite
index type `ι`. Then there exist `d ≤ Fintype.card ι` and a matrix `C : Matrix (Fin d) ι k` such
that `yᵢ = ∑ⱼ Cᵢⱼ • xⱼ` is algebraically independent over `k`, makes `A` module-finite over
`k[X₀, …, X_{d-1}]`, and satisfies `ringKrullDim A = d`. -/
theorem exists_linear_normalization_of_finite [Nontrivial A] {ι : Type*} [Fintype ι]
    (x : ι → A) (hx : (aeval (R := k) x).Finite) :
    ∃ (d : ℕ) (_ : d ≤ Fintype.card ι) (C : Matrix (Fin d) ι k),
      let y : Fin d → A := fun i ↦ ∑ j, C i j • x j
      AlgebraicIndependent k y ∧ (aeval (R := k) y).Finite ∧ ringKrullDim A = d := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨d, hd, M, hy_ind, hy_fin, hdim⟩ :=
    exists_linear_normalization_units_of_finite (x ∘ e)
      (hx.aeval_comp_of_surjective e.surjective)
  refine ⟨d, hd, (M : Matrix _ _ k).submatrix (Fin.castLE hd) e.symm, ?_⟩
  have hy : (fun i : Fin d ↦
      ∑ j : ι, (M : Matrix _ _ k).submatrix (Fin.castLE hd) e.symm i j • x j) =
      fun i : Fin d ↦
        ∑ j : Fin (Fintype.card ι), (M : Matrix _ _ k) (Fin.castLE hd i) j • x (e j) := by
    funext i
    simpa [Function.comp_apply] using
      (e.symm.sum_comp fun j ↦ (M : Matrix _ _ k) (Fin.castLE hd i) j • x (e j))
  dsimp only
  rw [hy]
  exact ⟨hy_ind, hy_fin, hdim⟩

/-- **Linear Noether normalization in prescribed generators.** Let `k` be an infinite field and `A`
be a nontrivial `k`-algebra generated by a finite family `x : ι → A`. Then there exist
`d ≤ Fintype.card ι` and a matrix `C : Matrix (Fin d) ι k` such that the `k`-linear combinations
`yᵢ = ∑ⱼ Cᵢⱼ • xⱼ` are algebraically independent over `k`, make `A` module-finite over
`k[X₀, …, X_{d-1}]` via `Xᵢ ↦ yᵢ`, and satisfy `ringKrullDim A = d`. -/
theorem exists_linear_normalization [Nontrivial A] {ι : Type*} [Fintype ι]
    (x : ι → A) (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    ∃ (d : ℕ) (_ : d ≤ Fintype.card ι) (C : Matrix (Fin d) ι k),
      let y : Fin d → A := fun i ↦ ∑ j, C i j • x j
      AlgebraicIndependent k y ∧ (aeval (R := k) y).Finite ∧ ringKrullDim A = d := by
  have hsurj : Function.Surjective (aeval (R := k) x) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hx]
  exact exists_linear_normalization_of_finite x (RingHom.Finite.of_surjective _ hsurj)

end InfiniteField

section BaseChange

/-- **Flat-field base-change stability of linear Noether normalization.** Over any commutative ring
`k` and any flat `k`-algebra `K` that is a field (in particular, any field extension `K / k`), a
matrix `C : Matrix ι κ k` whose linear combinations normalize a `k`-algebra `A` continues to
normalize `K ⊗[k] A` with Krull dimension `Nat.card ι`. -/
theorem linear_normalization_tensorProduct_field {ι κ k A : Type*} [Finite ι] [Fintype κ]
    (K : Type*) [CommRing k] [Field K] [Algebra k K] [Module.Flat k K] [CommRing A] [Algebra k A]
    {C : Matrix ι κ k} {x : κ → A}
    (hy_ind : AlgebraicIndependent k fun i ↦ ∑ j, C i j • x j)
    (hy_fin : (aeval (R := k) fun i ↦ ∑ j, C i j • x j).Finite) :
    let yK : ι → K ⊗[k] A := fun i ↦ ∑ j, C i j • ((1 : K) ⊗ₜ[k] x j)
    AlgebraicIndependent K yK ∧ (aeval (R := K) yK).Finite ∧
      ringKrullDim (K ⊗[k] A) = Nat.card ι := by
  have heq : (fun i ↦ ∑ j, C i j • ((1 : K) ⊗ₜ[k] x j)) =
      fun i ↦ (1 : K) ⊗ₜ[k] (∑ j, C i j • x j) := by
    funext i
    simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  have hindK : AlgebraicIndependent K (fun i ↦ ∑ j, C i j • ((1 : K) ⊗ₜ[k] x j)) := by
    rw [heq]
    exact hy_ind.one_tmul K
  have hfinK : (aeval (R := K) fun i ↦ ∑ j, C i j • ((1 : K) ⊗ₜ[k] x j)).Finite := by
    rw [heq]
    exact finite_aeval_one_tmul K hy_fin
  exact ⟨hindK, hfinK, ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
    (aeval (R := K) fun i ↦ ∑ j, C i j • ((1 : K) ⊗ₜ[k] x j)).toRingHom
    (algebraicIndependent_iff_injective_aeval.mp hindK) hfinK.to_isIntegral⟩

end BaseChange

section FractionRing

/-- **Clearing denominators in a linear normalization.** Let `K` be the fraction field of `R`. If
the `K`-linear combinations `yᵢ = ∑ⱼ Cᵢⱼ • xⱼ` make a `K`-algebra `A` module-finite over
`K[X₀, …, X_{e-1}]`, then so do suitable combinations with coefficients in `R`: rescaling all
`yᵢ` by a common denominator of the entries of `C` keeps module-finiteness. -/
theorem exists_finite_aeval_sum_algebraMap_smul {R K A ι : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra K A] [Fintype ι] {e : ℕ}
    (x : ι → A) (C : Matrix (Fin e) ι K) (hC : (aeval (R := K) fun i ↦ ∑ j, C i j • x j).Finite) :
    ∃ M : Matrix (Fin e) ι R,
      (aeval (R := K) fun i ↦ ∑ j, algebraMap R K (M i j) • x j).Finite := by
  obtain ⟨b, m, hm⟩ := IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors R) C
  replace hm (i) (j) : algebraMap R K (m i j) = (b : R) • C i j := congrFun (congrFun hm i) j
  have hb0 : algebraMap R K b ≠ 0 := (IsLocalization.map_units K b).ne_zero
  refine ⟨m, AlgHom.Finite.of_comp_finite (f := aeval fun i ↦ (algebraMap R K b)⁻¹ • X i) ?_⟩
  convert hC using 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X, map_smul, Finset.smul_sum, smul_smul, hm,
    Algebra.smul_def (b : R), inv_mul_cancel_left₀ hb0]

end FractionRing

end TauCeti

/-- Noether normalization can be chosen with a nonzero polynomial whose localization
makes the finite algebra free. Its image generates a submonoid avoiding zero. -/
theorem Algebra.FiniteType.exists_injective_finite_free_localizedModule_powers
    (k A : Type*) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] A), Function.Injective g ∧
      ∃ r : MvPolynomial (Fin n) k, r ≠ 0 ∧
        letI := g.toRingHom.toAlgebra
        Module.Finite (MvPolynomial (Fin n) k) A ∧
        Module.Free (Localization.Away r) (LocalizedModule (.powers r) A) ∧
        (0 : A) ∉ Algebra.algebraMapSubmonoid A (.powers r) := by
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) k) A := hfin
  have : Module.FinitePresentation (MvPolynomial (Fin n) k) A :=
    Module.finitePresentation_of_finite _ _
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors (MvPolynomial (Fin n) k))
    (LocalizedModule.mkLinearMap (nonZeroDivisors (MvPolynomial (Fin n) k)) A)
    (FractionRing (MvPolynomial (Fin n) k))
  have hr : r ≠ 0 := nonZeroDivisors.ne_zero hr
  refine ⟨n, g, hg, r, hr, hfin, hfree, ?_⟩
  rintro ⟨_, ⟨m, rfl⟩, hp⟩
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    map_eq_zero_iff g hg] at hp
  exact pow_ne_zero m hr hp

/-- **Generic freeness after Noether normalization, as a localization.** A nonzero finitely
generated algebra `A` over a field `k` has an injective `k`-algebra map `g : k[X₁, …, Xₙ] → A`
and a nonzero polynomial `r` such that the localization `B` of `A` away from `g r` is nonzero,
finite and free over `k[X₁, …, Xₙ][1/r]`.
This repackages `Algebra.FiniteType.exists_injective_finite_free_localizedModule_powers` with `B`
a ring rather than a localized module; the argument is extracted from the proof of
`AlgebraicGeometry.Scheme.Hom.exists_isOpenImmersion_isFinite_flat_surjective_localizationAway_mvPolynomial`.
-/
theorem Algebra.FiniteType.exists_injective_finite_free_localization_away
    (k A : Type*) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] A), Function.Injective g ∧
      ∃ r : MvPolynomial (Fin n) k, r ≠ 0 ∧
        letI := g.toRingHom.toAlgebra
        Nontrivial (Localization (Algebra.algebraMapSubmonoid A (.powers r))) ∧
        Module.Finite (Localization.Away r)
          (Localization (Algebra.algebraMapSubmonoid A (.powers r))) ∧
        Module.Free (Localization.Away r)
          (Localization (Algebra.algebraMapSubmonoid A (.powers r))) ∧
        IsLocalization.Away (g r) (Localization (Algebra.algebraMapSubmonoid A (.powers r))) := by
  obtain ⟨n, g, hg, r, hr, hfin, hfree, hloc0⟩ :=
    exists_injective_finite_free_localizedModule_powers k A
  let := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) k) A := hfin
  let B := Localization (Algebra.algebraMapSubmonoid A (.powers r))
  let l : A →ₗ[MvPolynomial (Fin n) k] B :=
    (IsScalarTower.toAlgHom (MvPolynomial (Fin n) k) A B).toLinearMap
  let e := (IsLocalizedModule.linearEquiv (.powers r)
    (LocalizedModule.mkLinearMap (.powers r) A) l).extendScalarsOfIsLocalization
      (.powers r) (Localization.Away r)
  refine ⟨n, g, hg, r, hr, (IsLocalization.toLocalizationMap _ B).nontrivial hloc0,
    Module.Finite.of_isLocalizedModule (.powers r) l, Module.Free.of_equiv' hfree e, ?_⟩
  -- `g r` is `algebraMap _ A r` for the algebra structure `g.toRingHom.toAlgebra`.
  change IsLocalization.Away (algebraMap (MvPolynomial (Fin n) k) A r) B
  simp only [IsLocalization.Away, ← Algebra.algebraMapSubmonoid_powers]
  infer_instance

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- **Base change of a Noether normalization.** Let `A` be a domain of finite type over a field `K`,
let `Ω` be a commutative `K`-algebra and `R = Ω ⊗[K] A`. There is a Noether normalization
`g : K[X₀, …, Xₙ₋₁] → A` such that `R` is finite and torsion-free over `Ω[X₀, …, Xₙ₋₁]` by the
homomorphism `f` that sends every variable `Xᵢ` to the image of `g Xᵢ`. -/
theorem Algebra.FiniteType.exists_finite_isTorsionFree_mvPolynomial_of_isPushout
    (K Ω A R : Type*) [Field K] [CommRing Ω] [Algebra K Ω] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] [Algebra Ω R] [Algebra A R]
    [IsScalarTower K Ω R] [IsScalarTower K A R] [Algebra.IsPushout K Ω A R] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A) (f : MvPolynomial (Fin n) Ω →ₐ[Ω] R),
      Function.Injective g ∧ g.Finite ∧ f.Finite ∧ (∀ i, f (X i) = algebraMap A R (g (X i))) ∧
      letI := f.toAlgebra
      Module.IsTorsionFree (MvPolynomial (Fin n) Ω) R := by
  obtain ⟨n, g, hg, hgf⟩ := exists_finite_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  let P' := MvPolynomial (Fin n) Ω
  let : Algebra P A := g.toAlgebra
  have : IsScalarTower K P A := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  let f : P' →ₐ[Ω] R := aeval fun i ↦ algebraMap A R (g (X i))
  let : Algebra P' R := f.toAlgebra
  have : IsScalarTower Ω P' R := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let : Algebra P R := ((algebraMap A R).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A R := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K P R := .to₁₂₄ K P A R
  have hP : (IsScalarTower.toAlgHom K P R) =
      (f.restrictScalars K).comp (IsScalarTower.toAlgHom K P P') :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp [f, P, P', RingHom.algebraMap_toAlgebra]
  have : IsScalarTower P P' R := .of_algebraMap_eq fun p ↦ congr($hP p)
  have : IsScalarTower K P' R := .to₁₃₄ K Ω P' R
  have : Algebra.IsPushout K A Ω R := .symm inferInstance
  have : Algebra.IsPushout P A P' R := (Algebra.IsPushout.comp_iff K P Ω P').1 this
  have : Module.Finite P A := RingHom.finite_algebraMap.1 hgf
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hg
  have : Module.Flat P P' :=
    .isBaseChange K P Ω P' (Algebra.IsPushout.out (R := K) (S := P) (R' := Ω) (S' := P'))
  have := Module.IsTorsionFree.tensorProduct_of_flat P P' A
  have : Algebra.IsPushout P P' A R := .symm inferInstance
  let e := Algebra.IsPushout.equiv P P' A R
  exact ⟨n, g, f, hg, hgf, RingHom.finite_algebraMap.2 (.of_isPushout P A P' R),
    fun i ↦ by simp [f], e.symm.injective.moduleIsTorsionFree _ (map_smul e.symm)⟩
