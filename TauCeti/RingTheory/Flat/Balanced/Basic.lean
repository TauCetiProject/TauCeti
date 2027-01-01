/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Order.Filter.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Filter.Finite
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Vanishing

/-!
# Flat modules over noncommutative rings

A left module `M` over a ring `A` is flat (`TauCeti.Module.BalancedFlat A M`) if, for every
finitely generated right ideal `I` of `A`, the map `I ⊗_A M → A ⊗_A M` induced by the inclusion
is injective. Right ideals are `Aᵐᵒᵖ`-submodules of `A`, and `⊗_A` is the balanced tensor product
`TauCeti.BalancedTensorProduct ℤ A`. Mathlib's `Module.Flat` requires a commutative ring.

The equational criterion `TauCeti.Module.balancedFlat_iff_equational_criterion` characterizes
flatness elementwise: every relation `∑ j, a j • x j = 0` in `M` is trivial, so that
`x j = ∑ i, b j i • z i` for some `z i ∈ M` and coefficients `b j i` with `∑ j, a j * b j i = 0`
([Chase 1960, Prop. 2.3]; [Lam-LMR, (4.24)]). For a commutative ring, this is Mathlib's
equational criterion for `Module.Flat`, so the two notions agree
(`TauCeti.Module.balancedFlat_iff_flat`). In terms of maps, a relation in a flat module, given by an
element `x` of the kernel of a map `p : F → M` from a free module, can be killed by a factorization
of `p` through a free module (`TauCeti.Module.BalancedFlat.exists_factorization_of_apply_eq_zero`).
Since the criterion concerns finitely many elements at a time, flatness can be checked on flat
modules over subalgebras which exhaust `M` and `A`
(`TauCeti.Module.BalancedFlat.of_eventually_mem`).

For a right module `N`, a left module over `Aᵐᵒᵖ`, the criterion shows that `N` is flat if
`N ⊗_A I → N ⊗_A A` is injective for every finitely generated left ideal `I`
(`TauCeti.Module.balancedFlat_mulOpposite_of_injective_lTensor`).

The criterion also shows that a retract of a flat module is flat
(`TauCeti.Module.BalancedFlat.of_retract`), so that flatness is invariant under linear equivalence
(`TauCeti.Module.BalancedFlat.equiv_iff`), and that `A` is flat as a left module.

## Implementation notes

For a right ideal `I` spanned by `a 1, …, a n`, every element of `I ⊗_A M` is `∑ j, a j ⊗ x j`. The
criterion follows from the vanishing criterion for such sums
(`TauCeti.BalancedTensorProduct.sum_tmul_eq_zero_iff`), applied over `Aᵐᵒᵖ` to the reversed tensors
`∑ j, x j ⊗ a j` in `M ⊗ I`.

## References

* S. U. Chase, *Direct products of modules*, Trans. Amer. Math. Soc. 97 (1960), 457–473.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999.
-/

public section

namespace TauCeti.Module

open MulOpposite BalancedTensorProduct

variable (A M : Type*) [Ring A] [AddCommGroup M] [Module A M]

/-- A left `A`-module `M` is flat if, for every finitely generated right ideal `I` of `A`, the map
`I ⊗_A M → A ⊗_A M` induced by the inclusion `I → A` is injective. -/
class BalancedFlat : Prop where
  injective_rTensor_subtype ⦃I : Submodule Aᵐᵒᵖ A⦄ (hI : I.FG) :
    Function.Injective (rTensor ℤ M I.subtype)

variable {A M}

namespace BalancedFlat

variable {n : ℕ} (a : Fin n → A)

/-- The right ideal spanned by the row `a`, viewed as an `Aᵐᵒᵖ`-submodule. -/
private abbrev rowIdeal : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ (Set.range a)

/-- The generators `a j` of the right ideal spanned by `a`. -/
private def gen (j : Fin n) : rowIdeal a := ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩

/-- Every element of `I ⊗_A M`, for the right ideal `I` spanned by `a`, is `∑ j, a j ⊗ x j`. -/
private theorem exists_eq_sum_tmul_gen (z : BalancedTensorProduct ℤ A (rowIdeal a) M) :
    ∃ x : Fin n → M, z = ∑ j, tmul ℤ A (gen a j) (x j) := by
  induction z using induction_on with
  | ht y m =>
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Aᵐᵒᵖ).mp y.property
    have hy : y = ∑ j, c j • gen a j := Subtype.ext (by rw [← hc]; simp [gen])
    refine ⟨fun j ↦ unop (c j) • m, ?_⟩
    simp only [hy, sum_tmul, ← balance, op_unop]
  | ha z z' hz hz' =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨x', rfl⟩ := hz'
    exact ⟨x + x', by simp only [Pi.add_apply, tmul_add, Finset.sum_add_distrib]⟩

/-- The vanishing criterion for `∑ j, a j ⊗ x j` in `I ⊗_A M`, for the right ideal `I` spanned by
`a`. -/
private theorem sum_tmul_gen_eq_zero_iff (x : Fin n → M) :
    ∑ j, tmul ℤ A (gen a j) (x j) = 0 ↔ ∃ (m : ℕ) (b : Fin n → Fin m → A) (z : Fin m → M),
      (∀ j, x j = ∑ i, b j i • z i) ∧ ∀ i, ∑ j, a j * b j i = 0 := by
  let _ : Module Aᵐᵒᵖᵐᵒᵖ M := opOpModule A M
  have hM (s : A) (m : M) : op (op s) • m = s • m := opOpModule_smul _ m
  have hgen : Submodule.span Aᵐᵒᵖ (Set.range (gen a)) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff _ _).mpr rfl
  rw [← map_eq_zero_iff _ (reverseEquiv ℤ A (V := rowIdeal a) hM).injective, map_sum]
  simp only [reverseEquiv_tmul]
  rw [sum_tmul_eq_zero_iff hgen]
  have hb (c : Fin n → Aᵐᵒᵖ) : ∑ j, c j • gen a j = 0 ↔ ∑ j, a j * unop (c j) = 0 := by
    simp [← Subtype.coe_inj, gen, MulOpposite.smul_eq_mul_unop]
  -- On the left the relations for the `x j` have scalars in `Aᵐᵒᵖᵐᵒᵖ`, on the right in `A`.
  simp only [opOpModule_smul, unop_op]
  exact ⟨fun ⟨m, b, z, hx, h⟩ ↦ ⟨m, fun j i ↦ unop (b i j), z, hx, fun i ↦ (hb _).mp (h i)⟩,
    fun ⟨m, b, z, hx, h⟩ ↦ ⟨m, fun i j ↦ op (b j i), z, hx, fun i ↦ (hb _).mpr (h i)⟩⟩

/-- The inclusion `I → A` sends `∑ j, a j ⊗ x j` to `1 ⊗ ∑ j, a j • x j`. -/
private theorem rTensor_sum_tmul_gen (x : Fin n → M) :
    rTensor ℤ M (rowIdeal a).subtype (∑ j, tmul ℤ A (gen a j) (x j)) =
      tmul ℤ A (1 : A) (∑ j, a j • x j) := by
  rw [map_sum, tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rTensor_tmul]
  exact tmul_eq_one_tmul ℤ A (a j) (x j)

end BalancedFlat

variable (A M) in
/-- **Equational criterion for flatness** over a noncommutative ring: `M` is flat if and only if
every relation `∑ j, a j • x j = 0` in `M` is trivial, that is, `x j = ∑ i, b j i • z i` for some
`z i ∈ M` and coefficients with `∑ j, a j * b j i = 0`. -/
theorem balancedFlat_iff_equational_criterion :
    BalancedFlat A M ↔ ∀ {n : ℕ} {a : Fin n → A} {x : Fin n → M}, ∑ j, a j • x j = 0 →
      ∃ (m : ℕ) (b : Fin n → Fin m → A) (z : Fin m → M),
        (∀ j, x j = ∑ i, b j i • z i) ∧ ∀ i, ∑ j, a j * b j i = 0 := by
  open BalancedFlat in
  refine ⟨fun h n a x hx ↦ (sum_tmul_gen_eq_zero_iff a x).mp ?_, fun H ↦ ⟨fun I hI ↦ ?_⟩⟩
  · refine h.injective_rTensor_subtype (Submodule.fg_span (Set.finite_range a)) ?_
    rw [rTensor_sum_tmul_gen, hx, tmul_zero, map_zero]
  · obtain ⟨n, a, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := exists_eq_sum_tmul_gen a z
    refine (sum_tmul_gen_eq_zero_iff a x).mpr (H ?_)
    have := congrArg (lid ℤ A M) hz
    rwa [rTensor_sum_tmul_gen, lid_tmul, one_smul, map_zero] at this

/-- A right module `N` is flat if `N ⊗_A I → N ⊗_A A` is injective for every finitely generated
left ideal `I`. -/
theorem balancedFlat_mulOpposite_of_injective_lTensor {N : Type*} [AddCommGroup N] [Module Aᵐᵒᵖ N]
    (h : ∀ I : Ideal A, I.FG → Function.Injective (lTensor ℤ N I.subtype)) :
    BalancedFlat Aᵐᵒᵖ N := by
  refine (balancedFlat_iff_equational_criterion Aᵐᵒᵖ N).mpr fun {n a x} hx ↦ ?_
  have hsum : ∑ j, tmul ℤ A (x j) (unop (a j)) = 0 := by
    have hj (j : Fin n) : tmul ℤ A (x j) (unop (a j)) = tmul ℤ A (a j • x j) 1 := by
      rw [← op_unop (a j), balance, unop_op, smul_eq_mul, mul_one]
    simp only [hj, ← sum_tmul, hx, zero_tmul]
  obtain ⟨r, b, z, hz, hb⟩ := (sum_tmul_eq_zero_iff_of_injective_lTensor
    (h _ (Submodule.fg_span (Set.finite_range _)))).mp hsum
  refine ⟨r, fun j i ↦ op (b i j), z, hz, fun i ↦ ?_⟩
  rw [← unop_inj]
  simpa using hb i

namespace BalancedFlat

variable (A) in
/-- The regular left module is flat: a relation `∑ j, a j * x j = 0` in `A` is trivialized by
the single element `1`. -/
instance self : BalancedFlat A A :=
  (balancedFlat_iff_equational_criterion A A).mpr fun {_ _ x} hx ↦
    ⟨1, fun j _ ↦ x j, fun _ ↦ 1, fun j ↦ by simp, fun _ ↦ by simpa using hx⟩

/-- A retract of a flat module is flat: a relation in `N` is trivialized in `M`. -/
theorem of_retract {N : Type*} [AddCommGroup N] [Module A N] [BalancedFlat A M] (i : N →ₗ[A] M)
    (r : M →ₗ[A] N) (h : r ∘ₗ i = LinearMap.id) : BalancedFlat A N := by
  refine (balancedFlat_iff_equational_criterion A N).mpr fun {n a x} hx ↦ ?_
  obtain ⟨m, b, z, hz, hb⟩ := (balancedFlat_iff_equational_criterion A M).mp ‹_›
    (show ∑ j, a j • i (x j) = 0 by simp only [← map_smul, ← map_sum, hx, map_zero])
  refine ⟨m, b, r ∘ z, fun j ↦ ?_, hb⟩
  rw [← LinearMap.id_apply (R := A) (x j), ← h, LinearMap.comp_apply, hz]
  simp

/-- A module linearly equivalent to a flat module is flat. -/
theorem of_linearEquiv {N : Type*} [AddCommGroup N] [Module A N] [BalancedFlat A M]
    (e : N ≃ₗ[A] M) : BalancedFlat A N :=
  of_retract e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)

/-- Flatness is invariant under linear equivalence. -/
theorem equiv_iff {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    BalancedFlat A M ↔ BalancedFlat A N :=
  ⟨fun _ ↦ of_linearEquiv e.symm, fun _ ↦ of_linearEquiv e⟩

/-- Let `p` be a map from a free module to a flat module, and let `p x = 0`. Then `p` factors
through a map `q` to a free module with `q x = 0`. Its analogue for a commutative ring and
finite `ι` is `Module.Flat.exists_factorization_of_apply_eq_zero_of_free`, where the map `q` goes to
a finite free module. -/
theorem exists_factorization_of_apply_eq_zero [BalancedFlat A M] {ι : Type*}
    {p : (ι →₀ A) →ₗ[A] M} {x : ι →₀ A} (hx : p x = 0) :
    ∃ (k : ℕ) (q : (ι →₀ A) →ₗ[A] (ι ⊕ Fin k →₀ A)) (p' : (ι ⊕ Fin k →₀ A) →ₗ[A] M),
      p' ∘ₗ q = p ∧ q x = 0 := by
  classical
  let σ := x.support.equivFin
  have h : ∑ j, x (σ.symm j) • p (.single (σ.symm j : ι) 1) = 0 := by
    rw [σ.symm.sum_comp fun b : x.support ↦ x b • p (.single (b : ι) 1),
      x.support.sum_coe_sort fun b ↦ x b • p (.single b 1), ← hx]
    conv_rhs => rw [← x.sum_single, Finsupp.sum, map_sum]
    simp [← map_smul]
  obtain ⟨k, β, z, hz, hβ⟩ := (balancedFlat_iff_equational_criterion A M).1 ‹_› h
  refine ⟨k, Finsupp.linearCombination A fun b ↦ if hb : b ∈ x.support then
      ∑ i, .single (.inr i) (β (σ ⟨b, hb⟩) i) else .single (.inl b) 1,
    Finsupp.linearCombination A (Sum.elim (fun b ↦ p (.single b 1)) z), ?_, ?_⟩
  · ext b
    by_cases hb : b ∈ x.support
    · simpa [hb, -Finsupp.mem_support_iff] using (hz (σ ⟨b, hb⟩)).symm
    · simp [hb, -Finsupp.mem_support_iff]
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, ← x.support.sum_coe_sort, ← σ.symm.sum_comp]
    simp only [Finset.coe_mem, dite_eq_left, Subtype.coe_eta, Equiv.apply_symm_apply,
      Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finsupp.single_finsetSum, hβ, Finsupp.single_zero]

/-- Let `S i` be subalgebras of `A` and let `P i ⊆ M` be flat modules over `S i`, for `i` in the
index set of a nontrivial filter. If every element of `A` lies in `S i`, and every element of `M` in
`P i`, for all large `i`, then `M` is flat over `A`. The `P i` need not be flat over a common ring,
nor increase with `i`. -/
theorem of_eventually_mem {R ι : Type*} [CommRing R] [Algebra R A] {l : Filter ι} [l.NeBot]
    (S : ι → Subalgebra R A) (P : ∀ i, Submodule (S i) M) [∀ i, BalancedFlat (S i) (P i)]
    (hS : ∀ a, ∀ᶠ i in l, a ∈ S i) (hP : ∀ x, ∀ᶠ i in l, x ∈ P i) : BalancedFlat A M := by
  refine (balancedFlat_iff_equational_criterion A M).2 fun {n a x} h ↦ ?_
  obtain ⟨i, ha, hx⟩ := ((Filter.eventually_all.2 fun j ↦ hS (a j)).and
    (Filter.eventually_all.2 fun j ↦ hP (x j))).exists
  have h' : ∑ j, (⟨a j, ha j⟩ : S i) • (⟨x j, hx j⟩ : P i) = 0 :=
    Subtype.ext (by simpa [Subalgebra.smul_def] using h)
  obtain ⟨m, b, z, hz, hb⟩ := (balancedFlat_iff_equational_criterion _ _).1 inferInstance h'
  refine ⟨m, fun j k ↦ b j k, fun k ↦ z k, fun j ↦ ?_, fun k ↦ ?_⟩
  · simpa [Subalgebra.smul_def] using congrArg Subtype.val (hz j)
  · simpa using congrArg Subtype.val (hb k)

end BalancedFlat

/-- Over a commutative ring, flatness in the sense of balanced tensor products with right ideals
is Mathlib's `Module.Flat`: both are characterized by the equational criterion. -/
theorem balancedFlat_iff_flat {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] :
    BalancedFlat R N ↔ _root_.Module.Flat R N := by
  rw [balancedFlat_iff_equational_criterion, _root_.Module.Flat.iff_forall_isTrivialRelation]

/-- Over a commutative ring, a flat module in the sense of Mathlib's `Module.Flat` is flat in the
sense of balanced tensor products with right ideals. -/
instance BalancedFlat.of_flat {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [_root_.Module.Flat R N] : BalancedFlat R N :=
  balancedFlat_iff_flat.mpr ‹_›

end TauCeti.Module
