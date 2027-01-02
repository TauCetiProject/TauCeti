/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Basis.Diagonal

/-!
# The `μ_n`-coaction on the affine root chart and the action comparison

For a commutative ring `A`, an element `f ∈ A` and `n ∈ ℕ`, write `B = A[t]/(tⁿ - f)` for the
affine root chart and `H = A[h]/(hⁿ - 1)` for the coordinate ring of the group scheme `μ_n` of
`n`th roots of unity (`H` is `B` at `f = 1`). The group scheme `μ_n` acts on `Spec B` by scaling
the root, `ζ • t = ζ t`. In coordinates this action is the `A`-algebra map
`δ : B → H ⊗[A] B` with `δ(t) = h ⊗ t` (`TauCeti.rootChartCoaction`), and the action comparison
`μ_n ×_A Spec B → Spec B ×_A Spec B`, `(ζ, x) ↦ (ζ x, x)`, has coordinate ring map
`Θ : B ⊗[A] B → H ⊗[A] B`, `b ⊗ c ↦ δ(b) (1 ⊗ c)` (`TauCeti.rootChartComparison`).

The main results are the sharp criteria for `Θ` to be injective, surjective or bijective, over an
arbitrary commutative ring `A`, for arbitrary `f` and positive `n`; no reducedness of `A` and no
invertibility of `n` in `A` is assumed. In the monomial bases, `Θ(tⁱ ⊗ tʲ)` is
`f ^ ((i + j) / n) • (hⁱ ⊗ t^((i + j) % n))`, so `Θ` permutes the basis up to the weights `1`
(when `i + j < n`) and `f` (when `n ≤ i + j`). The weight `f` occurs exactly when `n ≥ 2`, so
`Θ` is injective if and only if `n = 1` or multiplication by `f` on `A` is injective, and
surjective if and only if `n = 1` or `f` is a unit. For instance over `A = ℤ` with `n = 2` and
`f = 2`, the comparison is injective but not surjective.

The second group of results computes the invariants of the coaction: for `n ≠ 0` an element `b`
of `B` satisfies `δ(b) = 1 ⊗ b` exactly when it is a constant from `A`, again over an arbitrary
commutative ring `A`, for arbitrary `f`, and with `n` possibly divisible by a residue
characteristic. In the monomial bases `δ(tⁱ) = hⁱ ⊗ tⁱ`, so the coefficient of `tⁱ` in `b` is read
off at the coordinate `(i, i)` of `δ(b)` and at `(0, i)` of `1 ⊗ b`.

Finally, for `n ∣ N` there is a divisibility transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)`,
`tₙ ↦ t_N ^ (N / n)` (`TauCeti.rootChartTransition`), the chart map of the transition from `N`th
roots of `f` to `n`th roots, which raises a root to its `(N / n)`th power. These transitions
compose, are the identity for `n = N ≠ 0`, and are injective for `N ≠ 0`: in the monomial bases
they send `tⁱ` to the basis vector `t_N ^ (i (N / n))`.

## Main definitions

* `TauCeti.rootChart`: the affine root chart `A[t]/(tⁿ - f)`.
* `TauCeti.rootChartCoaction`: the coaction `δ : B → H ⊗[A] B`, `t ↦ h ⊗ t`.
* `TauCeti.rootChartComparison`: the action comparison `Θ : B ⊗[A] B → H ⊗[A] B`.
* `TauCeti.rootChartInvariantEquiv`: for `n ≠ 0`, the isomorphism of `A` with the invariant
  subalgebra, the equalizer of `δ` and `b ↦ 1 ⊗ b`.
* `TauCeti.rootChartTransition`: for `n ∣ N`, the transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)`,
  `tₙ ↦ t_N ^ (N / n)`.

## Main results

* `TauCeti.rootChartComparison_root_pow_tmul_root_pow`: the weighted permutation formula
  `Θ(tⁱ ⊗ tʲ) = f ^ ((i + j) / n) • (hⁱ ⊗ t^((i + j) % n))`.
* `TauCeti.rootChartComparison_basis_tensorProduct`: the same formula in the monomial bases,
  exhibiting `Θ` as diagonal against a cyclically reindexed target basis.
* `TauCeti.rootChartComparison_injective_iff`: for `n ≠ 0`, `Θ` is injective if and only if
  `n = 1` or `f` is left regular.
* `TauCeti.rootChartComparison_surjective_iff`: for `n ≠ 0`, `Θ` is surjective if and only if
  `n = 1` or `f` is a unit.
* `TauCeti.rootChartComparison_bijective_iff`: for `n ≠ 0`, `Θ` is bijective if and only if
  `n = 1` or `f` is a unit.
* `TauCeti.rootChartCoaction_repr`: the coordinate of `δ(b)` at `(r, s)` is the coefficient of
  `tˢ` in `b` when `r = s`, and `0` otherwise.
* `TauCeti.rootChartCoaction_eq_includeRight_iff_repr`: `δ(b) = 1 ⊗ b` if and only if every
  coefficient of `b` at a positive power of `t` vanishes.
* `TauCeti.rootChartCoaction_eq_includeRight_iff`: for `n ≠ 0`, `δ(b) = 1 ⊗ b` if and only if `b`
  is a constant from `A`.
* `TauCeti.equalizer_rootChartCoaction_includeRight`: for `n ≠ 0`, the invariant subalgebra is
  `⊥`.
* `TauCeti.rootChartTransition_comp_rootChartTransition`, `TauCeti.rootChartTransition_self`:
  the transitions form a directed system.
* `TauCeti.rootChartTransition_injective`: for `N ≠ 0`, the transition `A[t]/(tⁿ - f) →
  A[t]/(t^N - f)` is injective.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the character grading
  of the root chart, whose degree-zero part is the coefficient ring, and the divisibility
  transitions of the root charts.
* The Stacks Project, Lemma 59.28.3 (Tag 040N): the finite free cover `A[t]/(tⁿ - f)` of
  `Spec A` for a unit `f` and its `μ_n`-action.
-/

public section

open Polynomial TensorProduct

namespace TauCeti

/-- The affine root chart `A[t]/(tⁿ - f)`, for a commutative ring `A`, an arbitrary `f ∈ A` and
`n ∈ ℕ`. At `f = 1` it is `A[h]/(hⁿ - 1)`, the coordinate ring of `μ_n`. -/
abbrev rootChart (A : Type*) [CommRing A] (f : A) (n : ℕ) :=
  AdjoinRoot (X ^ n - C f : A[X])

/-- If the root chart of degree greater than one is reduced, then `f ≠ 0`, since
otherwise the adjoined root would be a nonzero nilpotent. -/
theorem ne_zero_of_isReduced_rootChart {A : Type*} [CommRing A] [Nontrivial A] {f : A}
    {n : ℕ} [IsReduced (rootChart A f n)] (hn : 1 < n) : f ≠ 0 := by
  intro hf
  have hy : (AdjoinRoot.root _ : rootChart A f n) ≠ 0 := by
    rw [← AdjoinRoot.mk_X]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow_sub_C _ (Nat.ne_zero_of_lt hn))
      X_ne_zero (by rwa [natDegree_X, natDegree_X_pow_sub_C])
  apply pow_ne_zero n hy
  simp only [AdjoinRoot.root_X_pow_sub_C_pow, hf, map_zero]

variable (A : Type*) [CommRing A] (f : A) (n : ℕ)

/-- The coaction `δ : A[t]/(tⁿ - f) → A[h]/(hⁿ - 1) ⊗[A] A[t]/(tⁿ - f)` of the coordinate ring
of `μ_n` on the affine root chart: the `A`-algebra map with `δ(t) = h ⊗ t`. It is the coordinate
ring map of the action of `μ_n` on `Spec A[t]/(tⁿ - f)` scaling the root. -/
noncomputable def rootChartCoaction : rootChart A f n →ₐ[A] rootChart A 1 n ⊗[A] rootChart A f n :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (AdjoinRoot.root _ ⊗ₜ AdjoinRoot.root _) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, Algebra.TensorProduct.tmul_pow,
      AdjoinRoot.root_X_pow_sub_C_pow, map_one, sub_eq_zero]
    -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
    exact (Algebra.TensorProduct.algebraMap_apply' f).symm)

/-- The coaction sends the root `t` to `h ⊗ t`. -/
@[simp]
theorem rootChartCoaction_root :
    rootChartCoaction A f n (AdjoinRoot.root _) = AdjoinRoot.root _ ⊗ₜ AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The coaction fixes constants: `δ(a) = 1 ⊗ a`. -/
theorem rootChartCoaction_algebraMap (a : A) :
    rootChartCoaction A f n (algebraMap A _ a) = 1 ⊗ₜ algebraMap A _ a := by
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply']

/-- The coaction fixes constants, stated with `AdjoinRoot.of`, the simp normal form of
`algebraMap` (`AdjoinRoot.algebraMap_eq`): `δ(a) = 1 ⊗ a`. -/
@[simp]
theorem rootChartCoaction_of (a : A) :
    rootChartCoaction A f n (AdjoinRoot.of _ a) = 1 ⊗ₜ AdjoinRoot.of _ a := by
  simpa using rootChartCoaction_algebraMap A f n a

/-- The character weight of a root power: the coaction sends `tⁱ` to `hⁱ ⊗ tⁱ`. -/
theorem rootChartCoaction_root_pow (i : ℕ) :
    rootChartCoaction A f n (AdjoinRoot.root _ ^ i) =
      (AdjoinRoot.root _ ^ i) ⊗ₜ (AdjoinRoot.root _ ^ i) := by
  rw [map_pow, rootChartCoaction_root, Algebra.TensorProduct.tmul_pow]

/-- An `A`-algebra map `A[t]/(tⁿ - f) → A[h]/(hⁿ - 1) ⊗[A] A[t]/(tⁿ - f)` sending `t` to `h ⊗ t` is
the coaction. -/
theorem eq_rootChartCoaction_of_root
    {ψ : rootChart A f n →ₐ[A] rootChart A 1 n ⊗[A] rootChart A f n}
    (hψ : ψ (AdjoinRoot.root _) = AdjoinRoot.root _ ⊗ₜ AdjoinRoot.root _) :
    ψ = rootChartCoaction A f n :=
  AdjoinRoot.algHom_ext (by rw [hψ, rootChartCoaction_root])

/-- The action comparison `Θ : B ⊗[A] B → H ⊗[A] B`, `b ⊗ c ↦ δ(b) (1 ⊗ c)`, for the affine root
chart `B = A[t]/(tⁿ - f)` and `H = A[h]/(hⁿ - 1)`. It is the coordinate ring map of the action
comparison `μ_n ×_A Spec B → Spec B ×_A Spec B`, `(ζ, x) ↦ (ζ x, x)`. -/
noncomputable def rootChartComparison :
    rootChart A f n ⊗[A] rootChart A f n →ₐ[A] rootChart A 1 n ⊗[A] rootChart A f n :=
  Algebra.TensorProduct.lift (rootChartCoaction A f n) Algebra.TensorProduct.includeRight
    fun _ _ => Commute.all _ _

/-- The action comparison on a pure tensor: `Θ(b ⊗ c) = δ(b) (1 ⊗ c)`. -/
@[simp]
theorem rootChartComparison_tmul (b c : rootChart A f n) :
    rootChartComparison A f n (b ⊗ₜ c) = rootChartCoaction A f n b * (1 ⊗ₜ c) := by
  rw [rootChartComparison, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.includeRight_apply]

/-- The weighted permutation formula for the action comparison on monomials:
`Θ(tⁱ ⊗ tʲ) = f ^ ((i + j) / n) • (hⁱ ⊗ t^((i + j) % n))`. For `i, j < n` the weight is `f` when
`n ≤ i + j` and `1` otherwise. -/
theorem rootChartComparison_root_pow_tmul_root_pow (i j : ℕ) :
    rootChartComparison A f n ((AdjoinRoot.root _ ^ i) ⊗ₜ (AdjoinRoot.root _ ^ j)) =
      f ^ ((i + j) / n) •
        ((AdjoinRoot.root (X ^ n - C 1 : A[X]) ^ i) ⊗ₜ (AdjoinRoot.root _ ^ ((i + j) % n))) := by
  rw [rootChartComparison_tmul, rootChartCoaction_root_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, ← pow_add, AdjoinRoot.root_X_pow_sub_C_pow_eq_mul_pow_mod n (i + j) f]
  -- Move the weight `f ^ ((i + j) / n)` out of the second factor as a scalar.
  rw [← tmul_smul, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_pow]

section Criteria

variable [NeZero n]

/-- For `p : Fin n × Fin n`, the weight `f ^ ((p.1 + p.2) / n)` lies in a class of elements
closed under powers of `f` and containing `1` for every `p` exactly when `n = 1` or `f` lies in
the class: the weight is `f` at `p = (1, n - 1)` once `n ≥ 2`, and `1` throughout when `n = 1`. -/
private theorem forall_pow_div_iff {P : A → Prop} (hpow : ∀ k, P f → P (f ^ k)) (hone : P 1) :
    (∀ p : Fin n × Fin n, P (f ^ (((p.1 : ℕ) + p.2) / n))) ↔ n = 1 ∨ P f := by
  have hn := NeZero.ne n
  refine ⟨fun h => or_iff_not_imp_left.2 fun hn1 => ?_, ?_⟩
  · have := h (⟨1, by omega⟩, ⟨n - 1, by omega⟩)
    rwa [show (1 + (n - 1)) / n = 1 by rw [Nat.add_sub_cancel' (by omega), Nat.div_self (by omega)],
      pow_one] at this
  · rintro (rfl | hf) p
    · have h1 := p.1.isLt
      have h2 := p.2.isLt
      rwa [show ((p.1 : ℕ) + p.2) / 1 = 0 by omega, pow_zero]
    · exact hpow _ hf

/-- The action comparison sends each monomial `tⁱ ⊗ tʲ` of the source basis to
`f ^ ((i + j) / n)` times the monomial `hⁱ ⊗ t^(i + j)` of the target basis, the exponent of `t`
read modulo `n`. -/
theorem rootChartComparison_basis_tensorProduct [Nontrivial A] (p : Fin n × Fin n) :
    rootChartComparison A f n ((AdjoinRoot.basisXPowSubC n f).tensorProduct
        (AdjoinRoot.basisXPowSubC n f) p) =
      f ^ (((p.1 : ℕ) + p.2) / n) • (((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct
        (AdjoinRoot.basisXPowSubC n f)).reindex
          (Equiv.prodShear (Equiv.refl _) Equiv.addLeft).symm p) := by
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.tensorProduct_apply',
    Module.Basis.tensorProduct_apply']
  simp only [AdjoinRoot.basisXPowSubC_apply, Equiv.prodShear_apply, Equiv.refl_apply,
    Equiv.coe_addLeft, Fin.val_add]
  exact rootChartComparison_root_pow_tmul_root_pow A f n _ _

/-- **Sharp injectivity criterion.** For `n ≠ 0`, the action comparison
`A[t]/(tⁿ - f) ⊗[A] A[t]/(tⁿ - f) → A[h]/(hⁿ - 1) ⊗[A] A[t]/(tⁿ - f)` is injective if and only if
`n = 1` or multiplication by `f` on `A` is injective. -/
theorem rootChartComparison_injective_iff :
    Function.Injective (rootChartComparison A f n) ↔ n = 1 ∨ IsLeftRegular f := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A f n ⊗[A] rootChart A f n)
    exact iff_of_true (Function.injective_of_subsingleton _)
      (Or.inr fun _ _ _ => Subsingleton.elim _ _)
  | inr _ =>
    rw [← forall_pow_div_iff A f n (fun k hf => hf.pow k) isRegular_one.left]
    exact Module.Basis.injective_iff_forall_isLeftRegular_of_apply_eq_smul _ _
      (g := (rootChartComparison A f n).toLinearMap)
      (rootChartComparison_basis_tensorProduct A f n)

/-- **Sharp surjectivity criterion.** For `n ≠ 0`, the action comparison
`A[t]/(tⁿ - f) ⊗[A] A[t]/(tⁿ - f) → A[h]/(hⁿ - 1) ⊗[A] A[t]/(tⁿ - f)` is surjective if and only if
`n = 1` or `f` is a unit. -/
theorem rootChartComparison_surjective_iff :
    Function.Surjective (rootChartComparison A f n) ↔ n = 1 ∨ IsUnit f := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A 1 n ⊗[A] rootChart A f n)
    exact iff_of_true (Function.surjective_to_subsingleton _) (Or.inr (isUnit_of_subsingleton f))
  | inr _ =>
    rw [← forall_pow_div_iff A f n (fun k hf => hf.pow k) isUnit_one]
    exact Module.Basis.surjective_iff_forall_isUnit_of_apply_eq_smul _ _
      (g := (rootChartComparison A f n).toLinearMap)
      (rootChartComparison_basis_tensorProduct A f n)

/-- **Sharp bijectivity criterion.** For `n ≠ 0`, the action comparison
`A[t]/(tⁿ - f) ⊗[A] A[t]/(tⁿ - f) → A[h]/(hⁿ - 1) ⊗[A] A[t]/(tⁿ - f)` is bijective if and only if
`n = 1` or `f` is a unit; invertibility of `n` in `A` is not needed. -/
theorem rootChartComparison_bijective_iff :
    Function.Bijective (rootChartComparison A f n) ↔ n = 1 ∨ IsUnit f := by
  rw [Function.Bijective, rootChartComparison_injective_iff, rootChartComparison_surjective_iff]
  exact ⟨And.right, fun h => ⟨h.imp_right IsUnit.isRegular |>.imp_right IsRegular.left, h⟩⟩

end Criteria

section Invariants

/-! ### The invariants of the coaction

An element `b` of the root chart is invariant under `μ_n` when `δ(b) = 1 ⊗ b`. Writing
`b = ∑ cᵢ tⁱ` in the monomial basis, the coefficient `cᵢ` sits at the coordinate `(i, i)` of
`δ(b)` (the character `hⁱ` is attached to `tⁱ`) and at `(0, i)` of `1 ⊗ b`. Comparing the
diagonal coordinates shows that the invariant elements are exactly the constants. The argument
reads off character coordinates over `A` itself; it neither divides by `n` nor evaluates at
field-valued points of `μ_n`, so it holds over the zero ring, with nilpotent `f`, and when `n` is
divisible by a residue characteristic. -/

variable [NeZero n]

/-- The diagonal character coordinates of the coaction: in the monomial bases, the coordinate of
`δ(b)` at `(r, s)` is the coefficient of `tˢ` in `b` when `r = s`, and `0` otherwise. -/
theorem rootChartCoaction_repr [Nontrivial A] (b : rootChart A f n) (r s : Fin n) :
    ((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct (AdjoinRoot.basisXPowSubC n f)).repr
        (rootChartCoaction A f n b) (r, s) =
      if r = s then (AdjoinRoot.basisXPowSubC n f).repr b s else 0 := by
  conv_lhs => rw [← (AdjoinRoot.basisXPowSubC n f).sum_repr b]
  simp only [map_sum, map_smul, AdjoinRoot.basisXPowSubC_apply, rootChartCoaction_root_pow]
  by_cases h : r = s <;> simp [h, Finsupp.single_apply, eq_comm]

/-- **Invariant coefficients.** In the monomial basis `1, t, …, tⁿ⁻¹`, an element `b` of the
affine root chart satisfies `δ(b) = 1 ⊗ b` if and only if its coefficient of `tⁱ` vanishes for
every `i ≠ 0`. -/
theorem rootChartCoaction_eq_includeRight_iff_repr [Nontrivial A] (b : rootChart A f n) :
    rootChartCoaction A f n b = Algebra.TensorProduct.includeRight b ↔
      ∀ i : Fin n, i ≠ 0 → (AdjoinRoot.basisXPowSubC n f).repr b i = 0 := by
  -- The coordinate of `1 ⊗ b` at `(r, s)` is the coefficient of `tˢ` when `r = 0`, else `0`.
  have hb (r s : Fin n) :
      ((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct (AdjoinRoot.basisXPowSubC n f)).repr
          (Algebra.TensorProduct.includeRight b) (r, s) =
        if r = 0 then (AdjoinRoot.basisXPowSubC n f).repr b s else 0 := by
    by_cases h : r = 0 <;> simp [h]
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · have := congr(((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct
      (AdjoinRoot.basisXPowSubC n f)).repr $h (i, i))
    simpa [rootChartCoaction_repr, hb, hi] using this
  · refine Module.Basis.ext_elem
      ((AdjoinRoot.basisXPowSubC n (1 : A)).tensorProduct (AdjoinRoot.basisXPowSubC n f))
      fun ⟨r, s⟩ => ?_
    rw [rootChartCoaction_repr, hb]
    split_ifs with hrs hr hr
    · rfl
    · exact h s (hrs ▸ hr)
    · exact (h s fun hs => hrs (hr.trans hs.symm)).symm
    · rfl

/-- **Invariants of the affine root chart.** For `n ≠ 0`, an element `b` of `A[t]/(tⁿ - f)` is
fixed by the `μ_n`-coaction, `δ(b) = 1 ⊗ b`, if and only if it is a constant from `A`. This holds
for every commutative ring `A` and every `f ∈ A`, with no reducedness of `A` and no
invertibility of `n`. -/
theorem rootChartCoaction_eq_includeRight_iff (b : rootChart A f n) :
    rootChartCoaction A f n b = Algebra.TensorProduct.includeRight b ↔
      b ∈ (algebraMap A (rootChart A f n)).range := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A f n)
    have := Module.subsingleton A (rootChart A 1 n ⊗[A] rootChart A f n)
    exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  | inr _ =>
    refine ⟨fun h => ⟨(AdjoinRoot.basisXPowSubC n f).repr b 0, ?_⟩, ?_⟩
    · refine (AdjoinRoot.basisXPowSubC n f).ext_elem fun i => ?_
      rw [Algebra.algebraMap_eq_smul_one, map_smul, AdjoinRoot.basisXPowSubC_repr_one]
      by_cases hi : i = 0
      · simp [hi]
      · simp [Ne.symm hi,
          (rootChartCoaction_eq_includeRight_iff_repr A f n b).1 h i hi]
    · rintro ⟨a, rfl⟩
      exact rootChartCoaction_algebraMap A f n a

/-- For `n ≠ 0`, the invariant subalgebra of the affine root chart, the equalizer of the coaction
`δ` and `b ↦ 1 ⊗ b`, is the subalgebra `⊥` of constants. -/
theorem equalizer_rootChartCoaction_includeRight :
    AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight = ⊥ := by
  ext b
  rw [AlgHom.mem_equalizer, rootChartCoaction_eq_includeRight_iff, Algebra.mem_bot,
    RingHom.mem_range, Set.mem_range]

/-- For `n ≠ 0`, the coefficient ring `A` is isomorphic, by the structure map, to the invariant
subalgebra of the affine root chart, the equalizer of the coaction `δ` and `b ↦ 1 ⊗ b`. -/
noncomputable def rootChartInvariantEquiv :
    A ≃ₐ[A] AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight :=
  ((Subalgebra.equivOfEq _ _ (equalizer_rootChartCoaction_includeRight A f n)).trans
    (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective A (rootChart A f n)))).symm

/-- The invariant attached to `a ∈ A` by `TauCeti.rootChartInvariantEquiv` is the constant `a`. -/
@[simp]
theorem coe_rootChartInvariantEquiv_apply (a : A) :
    (rootChartInvariantEquiv A f n a : rootChart A f n) = algebraMap A _ a :=
  -- An `A`-algebra equivalence commutes with the structure maps, and `algebraMap A A a` is `a`.
  congrArg Subtype.val ((rootChartInvariantEquiv A f n).commutes a)

/-- An invariant element of the affine root chart is the constant given by its coefficient under
`TauCeti.rootChartInvariantEquiv`. Not `@[simp]`: `algebraMap` is not in simp normal form here
(`AdjoinRoot.algebraMap_eq`). -/
theorem algebraMap_rootChartInvariantEquiv_symm
    (x : AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight) :
    algebraMap A (rootChart A f n) ((rootChartInvariantEquiv A f n).symm x) = x := by
  rw [← coe_rootChartInvariantEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The coefficient of an invariant element `x` under `TauCeti.rootChartInvariantEquiv` is `a`
exactly when `x` is the constant `a`. -/
theorem rootChartInvariantEquiv_symm_eq_iff
    (x : AlgHom.equalizer (rootChartCoaction A f n) Algebra.TensorProduct.includeRight) (a : A) :
    (rootChartInvariantEquiv A f n).symm x = a ↔ (x : rootChart A f n) = algebraMap A _ a := by
  rw [AlgEquiv.symm_apply_eq, ← coe_rootChartInvariantEquiv_apply, Subtype.ext_iff, eq_comm]

end Invariants

section Transition

/-! ### Divisibility transitions -/

/-- For `n ∣ N`, the divisibility transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)` is the `A`-algebra
map sending the root `tₙ` to `t_N ^ (N / n)`. It is the chart map of the transition from `N`th
roots of `f` to `n`th roots, taking a root to its `(N / n)`th power. -/
noncomputable def rootChartTransition {n N : ℕ} (h : n ∣ N) :
    rootChart A f n →ₐ[A] rootChart A f N :=
  (AdjoinRoot.algHomEquiv _ _).symm ⟨AdjoinRoot.root _ ^ (N / n), by
    simp [← pow_mul, Nat.div_mul_cancel h]⟩

variable {A f}

/-- The divisibility transition sends the root `tₙ` to `t_N ^ (N / n)`. -/
@[simp]
theorem rootChartTransition_root {n N : ℕ} (h : n ∣ N) :
    rootChartTransition A f h (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (N / n) :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

/-- The divisibility transition fixes constants. -/
@[simp]
theorem rootChartTransition_of {n N : ℕ} (h : n ∣ N) (a : A) :
    rootChartTransition A f h (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
  (rootChartTransition A f h).commutes a

/-- An `A`-algebra map `A[t]/(tⁿ - f) → A[t]/(t^N - f)` sending `tₙ` to `t_N ^ (N / n)` is the
divisibility transition. -/
theorem eq_rootChartTransition_of_root {n N : ℕ} (h : n ∣ N)
    {ψ : rootChart A f n →ₐ[A] rootChart A f N}
    (hψ : ψ (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (N / n)) :
    ψ = rootChartTransition A f h :=
  AdjoinRoot.algHom_ext (by rw [hψ, rootChartTransition_root])

/-- For `n ≠ 0`, the transition from `A[t]/(tⁿ - f)` to itself is the identity. (For `n = 0` it
sends the root to `1`.) -/
@[simp]
theorem rootChartTransition_self {n : ℕ} [NeZero n] (h : n ∣ n) :
    rootChartTransition A f h = AlgHom.id A _ :=
  (eq_rootChartTransition_of_root h (by
    rw [AlgHom.id_apply, Nat.div_self (NeZero.pos n), pow_one])).symm

/-- The divisibility transitions compose: for `n ∣ N ∣ K`, the composite
`A[t]/(tⁿ - f) → A[t]/(t^N - f) → A[t]/(t^K - f)` is the transition for `n ∣ K`. -/
theorem rootChartTransition_comp_rootChartTransition {n N K : ℕ} (hnN : n ∣ N) (hNK : N ∣ K) :
    (rootChartTransition A f hNK).comp (rootChartTransition A f hnN) =
      rootChartTransition A f (hnN.trans hNK) :=
  eq_rootChartTransition_of_root _ (by
    rw [AlgHom.comp_apply, rootChartTransition_root, map_pow, rootChartTransition_root, ← pow_mul,
      Nat.div_mul_div hNK hnN])

/-- The divisibility transitions compose, elementwise. -/
@[simp]
theorem rootChartTransition_rootChartTransition {n N K : ℕ} (hnN : n ∣ N) (hNK : N ∣ K)
    (x : rootChart A f n) :
    rootChartTransition A f hNK (rootChartTransition A f hnN x) =
      rootChartTransition A f (hnN.trans hNK) x := by
  rw [← rootChartTransition_comp_rootChartTransition hnN hNK, AlgHom.comp_apply]

/-- For `N ≠ 0` and `n ∣ N`, the divisibility transition `A[t]/(tⁿ - f) → A[t]/(t^N - f)` is
injective, over every commutative ring `A` and for every `f`: it sends the monomial basis vector
`tⁱ` (`i < n`) to the monomial basis vector `t_N ^ (i (N / n))`, and these are distinct. (For
`N = 0` the target is `A[t]/(1 - f)`, which is zero when `f = 0`.) -/
theorem rootChartTransition_injective {n N : ℕ} [NeZero N] (h : n ∣ N) :
    Function.Injective (rootChartTransition A f h) := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have := Module.subsingleton A (rootChart A f n)
    exact Function.injective_of_subsingleton _
  | inr _ =>
    obtain ⟨m, rfl⟩ := h
    have hm : m ≠ 0 := right_ne_zero_of_mul (NeZero.ne (n * m))
    have : NeZero n := ⟨left_ne_zero_of_mul (NeZero.ne (n * m))⟩
    -- The transition sends the `i`th basis vector to the `(i * m)`th one.
    let e : Fin n → Fin (n * m) := fun i => ⟨i * m, Nat.mul_lt_mul_of_pos_right i.isLt
      (Nat.pos_of_ne_zero hm)⟩
    have he : Function.Injective e := fun i j hij =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm) (Fin.val_eq_of_eq hij))
    have hb : (rootChartTransition A f ⟨m, rfl⟩).toLinearMap ∘ AdjoinRoot.basisXPowSubC n f =
        AdjoinRoot.basisXPowSubC (n * m) f ∘ e := by
      funext i
      simp [e, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero (NeZero.ne n)), ← pow_mul,
        mul_comm]
    refine LinearMap.injective_of_linearIndependent
      (f := (rootChartTransition A f ⟨m, rfl⟩).toLinearMap)
      (AdjoinRoot.basisXPowSubC n f).span_eq ?_
    rw [hb]
    exact (AdjoinRoot.basisXPowSubC (n * m) f).linearIndependent.comp e he

end Transition

end TauCeti
