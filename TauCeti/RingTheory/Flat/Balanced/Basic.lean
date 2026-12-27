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

## Implementation notes

The criterion is proved without right exactness of `⊗_A`. For `I` spanned by `a 1, …, a n`,
every element of `I ⊗_A M` is `∑ j, a j ⊗ x j`. Sending `y ⊗ m` to the class of `(c j • m)_j`,
for any coefficients `c` with `y = ∑ j, a j * c j`, is well defined modulo the trivial relation
vectors, and sends `∑ j, a j ⊗ x j` to the class of `x`.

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

/-- The vectors `(b j • z)_j` with `∑ j, a j * b j = 0` span the trivial relations for the row
`a`. -/
private def trivialRelations : Submodule ℤ (Fin n → M) :=
  Submodule.span ℤ {v | ∃ (b : Fin n → A) (z : M), ∑ j, a j * b j = 0 ∧ v = fun j ↦ b j • z}

/-- Every vector in the span of the trivial relations is a combination of trivial relations
with coefficients annihilating the row `a`. -/
private theorem exists_of_mem_trivialRelations {x : Fin n → M}
    (hx : x ∈ trivialRelations (M := M) a) :
    ∃ (m : ℕ) (b : Fin n → Fin m → A) (z : Fin m → M),
      (∀ j, x j = ∑ i, b j i • z i) ∧ ∀ i, ∑ j, a j * b j i = 0 := by
  obtain ⟨m, c, v, rfl⟩ := Submodule.mem_span_set'.mp hx
  choose b z hb hv using fun i ↦ (v i).property
  refine ⟨m, fun j i ↦ b i j, fun i ↦ c i • z i, fun j ↦ ?_, hb⟩
  simp only [Finset.sum_apply, Pi.smul_apply, hv, smul_comm (c _) (b _ j)]

/-- Two coefficient rows for the same element of the right ideal differ by a trivial relation. -/
private theorem mkQ_eq_of_sum_smul_eq {c c' : Fin n → Aᵐᵒᵖ}
    (h : ∑ i, c i • a i = ∑ i, c' i • a i) (y : M) :
    (trivialRelations a).mkQ (fun j ↦ unop (c j) • y) =
      (trivialRelations a).mkQ (fun j ↦ unop (c' j) • y) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨fun j ↦ unop (c j) - unop (c' j), y, ?_, ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, ← MulOpposite.smul_eq_mul_unop, h, sub_self]
  · ext j
    simp only [Pi.sub_apply, sub_smul]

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

/-- Chosen coefficients expressing an element of the right ideal spanned by `a`. -/
private noncomputable def coeffs (x : rowIdeal a) : Fin n → Aᵐᵒᵖ :=
  ((Submodule.mem_span_range_iff_exists_fun Aᵐᵒᵖ).mp x.property).choose

/-- The chosen coefficients express the element. -/
private theorem sum_coeffs_smul (x : rowIdeal a) : ∑ i, coeffs a x i • a i = x :=
  ((Submodule.mem_span_range_iff_exists_fun Aᵐᵒᵖ).mp x.property).choose_spec

variable (M) in
/-- For `x = ∑ i, a i * c i`, the class of `(c j • y)_j` modulo the trivial relations. -/
private noncomputable def relationClass (x : rowIdeal a) :
    M →ₗ[ℤ] (Fin n → M) ⧸ trivialRelations (M := M) a :=
  (trivialRelations a).mkQ ∘ₗ
    LinearMap.pi fun j ↦ (DistribSMul.toAddMonoidHom M (unop (coeffs a x j))).toIntLinearMap

/-- The class `relationClass a x y` may be computed from any coefficients of `x`. -/
private theorem relationClass_apply {x : rowIdeal a} (c : Fin n → Aᵐᵒᵖ)
    (hc : ∑ i, c i • a i = x) (y : M) :
    relationClass M a x y = (trivialRelations a).mkQ (fun j ↦ unop (c j) • y) :=
  mkQ_eq_of_sum_smul_eq a ((sum_coeffs_smul a x).trans hc.symm) y

variable (M) in
/-- `relationClass` is additive in the element of the right ideal. -/
private noncomputable def relationClassHom :
    rowIdeal a →+ M →ₗ[ℤ] (Fin n → M) ⧸ trivialRelations (M := M) a where
  toFun := relationClass M a
  map_zero' := LinearMap.ext fun y ↦ by
    rw [relationClass_apply a 0 (by simp)]
    simp only [Pi.zero_apply, unop_zero, zero_smul]
    exact map_zero _
  map_add' x x' := LinearMap.ext fun y ↦ by
    rw [LinearMap.add_apply, relationClass_apply a _ (sum_coeffs_smul a x),
      relationClass_apply a _ (sum_coeffs_smul a x'),
      relationClass_apply a (coeffs a x + coeffs a x') (by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_coeffs_smul,
          Submodule.coe_add]), ← map_add (trivialRelations (M := M) a).mkQ]
    congr 1
    ext j
    simp only [Pi.add_apply, unop_add, add_smul]

/-- `relationClassHom` evaluates to `relationClass`. -/
private theorem relationClassHom_apply (x : rowIdeal a) :
    relationClassHom M a x = relationClass M a x := (rfl)

variable (M) in
/-- The map `I ⊗_A M → Mⁿ ⧸ (trivial relations)`, `x ⊗ y ↦ [(c j • y)_j]` for any coefficients
`c` with `x = ∑ j, a j * c j`. -/
private noncomputable def relationTensorMap :=
  lift (relationClassHom M a).toIntLinearMap fun (b : A) x y ↦ by
    rw [AddMonoidHom.coe_toIntLinearMap, relationClassHom_apply, relationClassHom_apply,
      relationClass_apply a (fun i ↦ op b * coeffs a x i) (by
        simp only [mul_smul, ← Finset.smul_sum, sum_coeffs_smul, Submodule.coe_smul]),
      relationClass_apply a _ (sum_coeffs_smul a x)]
    simp only [unop_mul, unop_op, mul_smul]

/-- `relationTensorMap` sends the pure tensor `a k ⊗ y` to the class of `y` in coordinate `k`. -/
private theorem relationTensorMap_tmul_gen (k : Fin n) (y : M) :
    relationTensorMap M a (tmul ℤ A (gen a k) y) = (trivialRelations a).mkQ (Pi.single k y) := by
  rw [relationTensorMap, lift_tmul, AddMonoidHom.coe_toIntLinearMap, relationClassHom_apply]
  refine (relationClass_apply a (Pi.single k 1) ?_ y).trans (congrArg _ ?_)
  · simp [Pi.single_apply, ite_smul, gen]
  · ext j
    rcases eq_or_ne j k with rfl | hj <;> simp [*]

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
  refine ⟨fun h n a x hx ↦ exists_of_mem_trivialRelations a ?_, fun H ↦ ⟨fun I hI ↦ ?_⟩⟩
  · have hz : ∑ j, tmul ℤ A (gen a j) (x j) = 0 := by
      refine h.injective_rTensor_subtype (Submodule.fg_span (Set.finite_range a)) ?_
      rw [rTensor_sum_tmul_gen, hx, tmul_zero, map_zero]
    have := congrArg (relationTensorMap M a) hz
    simp only [map_sum, relationTensorMap_tmul_gen, map_zero] at this
    rw [← map_sum, Finset.univ_sum_single] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  · obtain ⟨n, a, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := exists_eq_sum_tmul_gen a z
    have hx : ∑ j, a j • x j = 0 := by
      have := congrArg (lid ℤ A M) hz
      rwa [rTensor_sum_tmul_gen, lid_tmul, one_smul, map_zero] at this
    obtain ⟨m, b, z, hxz, hb⟩ := H hx
    have hgen (i : Fin m) : ∑ j, op (b j i) • gen a j = 0 :=
      Subtype.ext (by simpa [gen, op_smul_eq_mul] using hb i)
    calc ∑ j, tmul ℤ A (gen a j) (x j)
        = ∑ i, tmul ℤ A (∑ j, op (b j i) • gen a j) (z i) := by
          simp only [hxz, tmul_sum, sum_tmul, balance]
          exact Finset.sum_comm
      _ = 0 := by simp [hgen]

namespace BalancedFlat

variable (A) in
/-- The regular left module is flat: a relation `∑ j, a j * x j = 0` in `A` is trivialized by
the single element `1`. -/
instance self : BalancedFlat A A :=
  (balancedFlat_iff_equational_criterion A A).mpr fun {_ _ x} hx ↦
    ⟨1, fun j _ ↦ x j, fun _ ↦ 1, fun j ↦ by simp, fun _ ↦ by simpa using hx⟩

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
