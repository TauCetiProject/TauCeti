/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.Basic
public import TauCeti.RingTheory.CubicRing.IndexForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.LinearAlgebra.Determinant.LinearIndependent

/-!
# Two-dimensional subalgebras of a cubic algebra over a field

Let `A` be a commutative algebra over a field `F` with a basis `b = ⟨1, b 1, b 2⟩`. A
two-dimensional subalgebra `T` of `A` contains `1`, so it is `F + F ξ` for a vector
`ξ = x • b 1 + y • b 2` determined by `T` up to a nonzero scalar, that is by a point `(x : y)` of
the projective line. Conversely `F + F ξ` is a subalgebra exactly when `ξ ^ 2 ∈ F + F ξ`, which says
that `1, ξ, ξ ^ 2` are linearly dependent, that is `det_b(1, ξ, ξ ^ 2) = 0`; this determinant is
the value `I_b(x, y)` of the index form of `b` (`Module.Basis.det_one_smul_add_smul_sq`). Hence the
two-dimensional subalgebras of `A` correspond to the zeros of the index form on the projective
line (`Module.Basis.finrankTwoSubalgebraEquiv`).

Over `F = 𝔽_p` this is the count of index-`p` subrings of a cubic ring: such a subring contains
`p` times the ring, so it is the preimage of a two-dimensional subalgebra of the reduction modulo
`p`, whose index form is the reduction of the index form.

## Main definitions

* `Module.Basis.finrankTwoSubalgebraEquiv`: for a basis `b` of `A` with `b 0 = 1`, the bijection
  between two-dimensional subalgebras of `A` and projective zeros of the index form of `b`.

## Main results

* `Module.Basis.smul_add_smul_sq_mem_span_iff`: for `(x, y) ≠ 0` and `ξ = x • b 1 + y • b 2`,
  `ξ ^ 2 ∈ span {1, ξ}` iff the index form of `b` vanishes at `(x, y)`.
* `Module.Basis.coe_finrankTwoSubalgebraEquiv_eq_mk_iff`: the point attached to `T` is `(x : y)`
  exactly when `x • b 1 + y • b 2 ∈ T`.
* `Module.Basis.toSubmodule_finrankTwoSubalgebraEquiv_symm`: the subalgebra attached to a zero
  `(x : y)` is `span {1, x • b 1 + y • b 2}`, for any representative `(x, y)`.
* `Module.Basis.card_subalgebra_finrank_eq_two_eq_card_projectiveZeros`: the number of
  two-dimensional subalgebras is the number of projective zeros of the index form.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, Proposition 15 and its proof.
-/

public section

open MvPolynomial Module
open scoped LinearAlgebra.Projectivization

namespace Module.Basis

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] (b : Basis (Fin 3) F A)

/-- The linear map `F² → A`, `v ↦ v 0 • b 1 + v 1 • b 2`, through which points of the projective
line give vectors of `A` modulo scalars. -/
private noncomputable abbrev coordMap : (Fin 2 → F) →ₗ[F] A :=
  Fintype.linearCombination F fun i : Fin 2 ↦ b i.succ

private theorem coordMap_apply (v : Fin 2 → F) : b.coordMap v = v 0 • b 1 + v 1 • b 2 := by
  simp [coordMap, Fintype.linearCombination_apply, Fin.sum_univ_two]

private theorem coordMap_injective : Function.Injective b.coordMap :=
  (b.linearIndependent.comp _ (Fin.succ_injective 2)).fintypeLinearCombination_injective

/-- Together with `1 = b 0`, the image of `coordMap` spans `A`. -/
private theorem span_one_sup_range_coordMap (hb : b 0 = 1) :
    F ∙ (1 : A) ⊔ LinearMap.range b.coordMap = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  have ha : a = b.repr a 0 • (1 : A) + b.coordMap (fun i ↦ b.repr a i.succ) := by
    conv_lhs => rw [← b.sum_repr a]
    rw [coordMap_apply, Fin.sum_univ_three, hb]
    simp [add_assoc]
  rw [ha]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1))
    (LinearMap.mem_range_self _ _)

/-- For `(x, y) ≠ 0`, the vectors `1` and `x • b 1 + y • b 2` are linearly independent. -/
theorem linearIndependent_one_smul_add_smul (hb : b 0 = 1) {v : Fin 2 → F} (hv : v ≠ 0) :
    LinearIndependent F ![1, v 0 • b 1 + v 1 • b 2] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h := Fintype.linearIndependent_iff.1 b.linearIndependent ![s, t * v 0, t * v 1] (by
    rw [Fin.sum_univ_three, hb]
    simpa [mul_smul, smul_add, add_assoc] using hst)
  have hs : s = 0 := by simpa using h 0
  refine ⟨hs, ?_⟩
  by_contra ht
  refine hv (funext fun i ↦ ?_)
  fin_cases i
  · simpa [ht] using h 1
  · simpa [ht] using h 2

/-- For `(x, y) ≠ 0` and `ξ = x • b 1 + y • b 2`, the square `ξ ^ 2` lies in the span of `1` and
`ξ` exactly when the index form of `b` vanishes at `(x, y)`, that is when `F + F ξ` is a
subalgebra. -/
theorem smul_add_smul_sq_mem_span_iff (hb : b 0 = 1) {v : Fin 2 → F} (hv : v ≠ 0) :
    (v 0 • b 1 + v 1 • b 2) ^ 2 ∈ Submodule.span F {1, v 0 • b 1 + v 1 • b 2} ↔
      eval v (b.indexForm.toPoly.homogenize 3) = 0 := by
  have hsnoc : (Fin.snoc ![1, v 0 • b 1 + v 1 • b 2] ((v 0 • b 1 + v 1 • b 2) ^ 2) : Fin 3 → A) =
      ![1, v 0 • b 1 + v 1 • b 2, (v 0 • b 1 + v 1 • b 2) ^ 2] := by
    ext i
    fin_cases i <;> rfl
  rw [← Matrix.range_cons_cons_empty, ← b.det_snoc_eq_zero_iff
    (b.linearIndependent_one_smul_add_smul hb hv), hsnoc, det_one_smul_add_smul_sq,
    Cubic.homogenize_toPoly]
  simp only [map_add, map_mul, eval_C, eval_X, map_pow]

private theorem finrank_span_one_smul_add_smul (hb : b 0 = 1) {v : Fin 2 → F} (hv : v ≠ 0) :
    finrank F (Submodule.span F {1, v 0 • b 1 + v 1 • b 2}) = 2 := by
  rw [← Matrix.range_cons_cons_empty,
    finrank_span_eq_card (b.linearIndependent_one_smul_add_smul hb hv), Fintype.card_fin]

/-- A two-dimensional subalgebra containing `x • b 1 + y • b 2`, for `(x, y) ≠ 0`, is the span of
`1` and this vector. -/
private theorem toSubmodule_eq_span_of_mem (hb : b 0 = 1) {T : Subalgebra F A}
    (hT : finrank F T = 2) {v : Fin 2 → F} (hv : v ≠ 0) (h : v 0 • b 1 + v 1 • b 2 ∈ T) :
    Subalgebra.toSubmodule T = Submodule.span F {1, v 0 • b 1 + v 1 • b 2} := by
  have := Module.Finite.of_basis b
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨T.one_mem, h⟩
  · rw [b.finrank_span_one_smul_add_smul hb hv, Subalgebra.finrank_toSubmodule, hT]

/-- The vectors of `F²` that `coordMap` sends into a two-dimensional subalgebra form a line. -/
private theorem finrank_comap_coordMap (hb : b 0 = 1) {T : Subalgebra F A}
    (hT : finrank F T = 2) : finrank F ((Subalgebra.toSubmodule T).comap b.coordMap) = 1 := by
  have := Module.Finite.of_basis b
  have hsup : Subalgebra.toSubmodule T ⊔ LinearMap.range b.coordMap = ⊤ :=
    eq_top_iff.2 <| (b.span_one_sup_range_coordMap hb).ge.trans <| sup_le_sup_right
      ((Submodule.span_singleton_le_iff_mem _ _).2 T.one_mem) _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Subalgebra.toSubmodule T)
    (LinearMap.range b.coordMap)
  rw [hsup, finrank_top, finrank_eq_card_basis b, LinearMap.finrank_range_of_inj
    b.coordMap_injective, Subalgebra.finrank_toSubmodule, hT, Module.finrank_fin_fun,
    Fintype.card_fin, inf_comm, ← Submodule.map_comap_eq] at h
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ b.coordMap_injective _)]
  omega

/-- If a two-dimensional subalgebra contains `x • b 1 + y • b 2` with `(x, y) ≠ 0`, the index form
of `b` vanishes at `(x, y)`. -/
private theorem eval_indexForm_eq_zero_of_mem (hb : b 0 = 1) {T : Subalgebra F A}
    (hT : finrank F T = 2) {v : Fin 2 → F} (hv : v ≠ 0) (h : v 0 • b 1 + v 1 • b 2 ∈ T) :
    eval v (b.indexForm.toPoly.homogenize 3) = 0 := by
  rw [← b.smul_add_smul_sq_mem_span_iff hb hv, ← b.toSubmodule_eq_span_of_mem hb hT hv h]
  exact T.pow_mem h 2

/-- The line of `F²` attached to a two-dimensional subalgebra is a projective zero of the index
form. -/
private theorem mk''_comap_coordMap_mem_projectiveZeros (hb : b 0 = 1) {T : Subalgebra F A}
    (hT : finrank F T = 2) :
    Projectivization.mk'' _ (b.finrank_comap_coordMap hb hT) ∈ b.indexForm.projectiveZeros := by
  refine Cubic.mem_projectiveZeros.2 fun v hv ↦ ?_
  rw [Projectivization.submodule_mk'', Submodule.mem_comap, Subalgebra.mem_toSubmodule,
    coordMap_apply] at hv
  by_cases hv0 : v = 0
  · simp [hv0, Cubic.homogenize_toPoly]
  · exact b.eval_indexForm_eq_zero_of_mem hb hT hv0 hv

/-- A vector of the line attached to a two-dimensional subalgebra `T` gives an element of `T`. -/
private theorem smul_add_smul_mem_of_mem_submodule (hb : b 0 = 1) {T : Subalgebra F A}
    (hT : finrank F T = 2) {v : Fin 2 → F}
    (hv : v ∈ (Projectivization.mk'' _ (b.finrank_comap_coordMap hb hT)).submodule) :
    v 0 • b 1 + v 1 • b 2 ∈ T := by
  rwa [Projectivization.submodule_mk'', Submodule.mem_comap, Subalgebra.mem_toSubmodule,
    coordMap_apply] at hv

/-- The subalgebra generated by the vector `x • b 1 + y • b 2` of a projective zero `(x : y)` of
the index form is the span of `1` and this vector. -/
private theorem toSubmodule_adjoin_rep (hb : b 0 = 1) (x : b.indexForm.projectiveZeros) :
    Subalgebra.toSubmodule (Algebra.adjoin F {x.val.rep 0 • b 1 + x.val.rep 1 • b 2}) =
      Submodule.span F {1, x.val.rep 0 • b 1 + x.val.rep 1 • b 2} :=
  TauCeti.Algebra.toSubmodule_adjoin_singleton_eq_span_one_pair <|
    (b.smul_add_smul_sq_mem_span_iff hb x.val.rep_ne_zero).2
      ((Cubic.mem_projectiveZeros_iff_eval_rep _).1 x.property)

private theorem finrank_adjoin_rep (hb : b 0 = 1) (x : b.indexForm.projectiveZeros) :
    finrank F (Algebra.adjoin F {x.val.rep 0 • b 1 + x.val.rep 1 • b 2}) = 2 := by
  rw [← Subalgebra.finrank_toSubmodule, b.toSubmodule_adjoin_rep hb,
    b.finrank_span_one_smul_add_smul hb x.val.rep_ne_zero]

/-- For a basis `b = ⟨1, b 1, b 2⟩` of a commutative algebra `A` over a field `F`, the
**two-dimensional subalgebras** of `A` correspond to the **projective zeros of the index form**
of `b`: a subalgebra `T` goes to the point `(x : y)` with `x • b 1 + y • b 2 ∈ T`
(`Module.Basis.coe_finrankTwoSubalgebraEquiv_eq_mk_iff`), and a zero `(x : y)` goes to the
subalgebra `F[x • b 1 + y • b 2] = F + F (x • b 1 + y • b 2)`
(`Module.Basis.toSubmodule_finrankTwoSubalgebraEquiv_symm`). -/
noncomputable def finrankTwoSubalgebraEquiv (hb : b 0 = 1) :
    {T : Subalgebra F A // finrank F T = 2} ≃ b.indexForm.projectiveZeros where
  toFun T := ⟨_, b.mk''_comap_coordMap_mem_projectiveZeros hb T.property⟩
  invFun x := ⟨Algebra.adjoin F {x.val.rep 0 • b 1 + x.val.rep 1 • b 2}, b.finrank_adjoin_rep hb x⟩
  left_inv T := by
    refine Subtype.ext <| Subalgebra.toSubmodule_injective ?_
    rw [b.toSubmodule_adjoin_rep hb ⟨_, b.mk''_comap_coordMap_mem_projectiveZeros hb T.property⟩]
    refine (b.toSubmodule_eq_span_of_mem hb T.property
      (Projectivization.mk'' _ (b.finrank_comap_coordMap hb T.property)).rep_ne_zero
      (b.smul_add_smul_mem_of_mem_submodule hb T.property ?_)).symm
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  right_inv x := by
    refine Subtype.ext <| Projectivization.submodule_injective ?_
    have := Module.Finite.of_basis b
    rw [Projectivization.submodule_mk'']
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [x.val.submodule_eq, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap,
        coordMap_apply]
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    · rw [x.val.finrank_submodule, b.finrank_comap_coordMap hb (b.finrank_adjoin_rep hb x)]

/-- The point attached to `T` is the line of `F²` that `coordMap` sends into `T`. -/
private theorem coe_finrankTwoSubalgebraEquiv (hb : b 0 = 1)
    (T : {T : Subalgebra F A // finrank F T = 2}) :
    (b.finrankTwoSubalgebraEquiv hb T : ℙ F (Fin 2 → F)) =
      Projectivization.mk'' _ (b.finrank_comap_coordMap hb T.property) :=
  rfl

/-- The point of the projective line attached to a two-dimensional subalgebra `T` is `(x : y)`
exactly when `x • b 1 + y • b 2 ∈ T`. -/
theorem coe_finrankTwoSubalgebraEquiv_eq_mk_iff (hb : b 0 = 1)
    (T : {T : Subalgebra F A // finrank F T = 2}) {v : Fin 2 → F} (hv : v ≠ 0) :
    (b.finrankTwoSubalgebraEquiv hb T : ℙ F (Fin 2 → F)) = Projectivization.mk F v hv ↔
      v 0 • b 1 + v 1 • b 2 ∈ T.val := by
  have := Module.Finite.of_basis b
  rw [coe_finrankTwoSubalgebraEquiv]
  refine ⟨fun h ↦ b.smul_add_smul_mem_of_mem_submodule hb T.property ?_, fun h ↦ ?_⟩
  · rw [h, Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self v
  · rw [← Projectivization.submodule_injective.eq_iff, Projectivization.submodule_mk'',
      Projectivization.submodule_mk]
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rwa [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, coordMap_apply]
    · rw [finrank_span_singleton hv, b.finrank_comap_coordMap hb T.property]

/-- The subalgebra attached to a projective zero `(x : y)` of the index form is the span of `1`
and `x • b 1 + y • b 2`, for any nonzero representative `(x, y)` of the point. -/
theorem toSubmodule_finrankTwoSubalgebraEquiv_symm (hb : b 0 = 1)
    (x : b.indexForm.projectiveZeros) {v : Fin 2 → F} (hv : v ≠ 0)
    (hx : x.val = Projectivization.mk F v hv) :
    Subalgebra.toSubmodule ((b.finrankTwoSubalgebraEquiv hb).symm x).val =
      Submodule.span F {1, v 0 • b 1 + v 1 • b 2} :=
  b.toSubmodule_eq_span_of_mem hb ((b.finrankTwoSubalgebraEquiv hb).symm x).property hv <|
    (b.coe_finrankTwoSubalgebraEquiv_eq_mk_iff hb _ hv).1 (by rw [Equiv.apply_symm_apply, hx])

/-- Over a field, the number of two-dimensional subalgebras of an algebra with basis
`⟨1, b 1, b 2⟩` is the number of projective zeros of the index form of the basis. -/
theorem card_subalgebra_finrank_eq_two_eq_card_projectiveZeros (hb : b 0 = 1) :
    Nat.card {T : Subalgebra F A // finrank F T = 2} = Nat.card b.indexForm.projectiveZeros :=
  Nat.card_congr (b.finrankTwoSubalgebraEquiv hb)

end Module.Basis
