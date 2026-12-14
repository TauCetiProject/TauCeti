/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.AdicCompletion.Functoriality

import TauCeti.RingTheory.Ideal.Operations

/-!
# Coordinates on the adic completion of a free module

Let `I` be an ideal of a commutative ring `R` for which `R` is `I`-adically complete, and let `M`
be a free `R`-module with basis `b` indexed by `κ`. Every element `x` of the `I`-adic completion of
`M` has coordinates `b.adicCompletionCoord I i x ∈ R`, the completions of the coordinate
functionals of `b`. They tend to zero `I`-adically: for every `n`, all but finitely many of them
lie in `Iⁿ`. Conversely every family with this property is the family of coordinates of exactly
one element, so that `x` is the convergent sum `∑ i, b.adicCompletionCoord I i x • b i`.
`Module.Basis.adicCompletionCoordEquiv` identifies the completion with the module
`I.restrictedFamilies κ` of such families. Over the ring of integers `R` of a complete discretely
valued field this is the unit ball `c₀(κ, R)` of the Banach space of null families. The order
of vanishing of `x`, the largest `n` with `x` zero modulo `Iⁿ`, is the least order of vanishing of
its coordinates (`Module.Basis.eval_eq_zero_iff_forall_adicCompletionCoord_mem`); in Banach-space
terms, the norm with unit ball the completion is the supremum of the absolute values of the
coordinates.

## Main definitions

* `Ideal.restrictedFamilies I κ`: the families `κ → R` tending to zero `I`-adically along the
  cofinite filter.
* `Module.Basis.adicCompletionCoord b I i`: the `i`-th coordinate on `AdicCompletion I M`.
* `Module.Basis.adicCompletionCoordEquiv b I`: the linear equivalence of `AdicCompletion I M`
  with `I.restrictedFamilies κ`.

## References

* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean analysis*, §2.2 (restricted sequences
  and the Banach spaces `c(I)`).
* P. Schneider, *Nonarchimedean functional analysis*, §10 (the Banach spaces `c₀(I)`).
-/

public section

open AdicCompletion Filter Submodule

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (κ : Type*)

/-- The families `κ → R` tending to zero `I`-adically along the cofinite filter: for every `n`, all
but finitely many entries lie in `I ^ n`. Over the ring of integers of a complete discretely valued
field and its maximal ideal this is the unit ball `c₀(κ, R)` of the Banach space of null
families. -/
def restrictedFamilies : Submodule R (κ → R) where
  carrier := {c | ∀ n : ℕ, ∀ᶠ i in cofinite, c i ∈ I ^ n}
  add_mem' hc hd n := (hc n).mp ((hd n).mono fun _ hd hc => add_mem hc hd)
  zero_mem' _ := Eventually.of_forall fun _ => zero_mem _
  smul_mem' r _ hc n := (hc n).mono fun _ hc => mul_mem_left _ r hc

variable {I κ}

@[simp]
theorem mem_restrictedFamilies {c : κ → R} :
    c ∈ I.restrictedFamilies κ ↔ ∀ n : ℕ, ∀ᶠ i in cofinite, c i ∈ I ^ n := Iff.rfl

end Ideal

/-- A finitely supported family tends to zero. -/
theorem Finsupp.coe_mem_restrictedFamilies {R : Type*} [CommRing R] {I : Ideal R} {κ : Type*}
    (c : κ →₀ R) : ⇑c ∈ I.restrictedFamilies κ := fun _ =>
  c.support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.mpr fun h => hi (by simp [h])

namespace Module.Basis

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {κ : Type*}
  (b : Basis κ R M) (I : Ideal R)

section Coord

variable [IsAdicComplete I R]

/-- The `i`-th coordinate of an element of the `I`-adic completion of a free module, with values in
the `I`-adically complete ring `R`: the completion of the coordinate functional `b.coord i`. -/
noncomputable def adicCompletionCoord (i : κ) : AdicCompletion I M →ₗ[R] R :=
  (AdicCompletion.ofLinearEquiv I R).symm.toLinearMap ∘ₗ
    (AdicCompletion.map I (b.coord i)).restrictScalars R

/-- The image in the completion of `R` of a coordinate is the completion of the coordinate
functional applied to `x`. This characterizes the coordinate, since `R` is `I`-adically
complete. -/
theorem of_adicCompletionCoord (i : κ) (x : AdicCompletion I M) :
    AdicCompletion.of I R (b.adicCompletionCoord I i x) = AdicCompletion.map I (b.coord i) x :=
  AdicCompletion.of_ofLinearEquiv_symm I _

/-- On the image of `M`, the coordinates are those of the basis. -/
@[simp]
theorem adicCompletionCoord_of (i : κ) (m : M) :
    b.adicCompletionCoord I i (AdicCompletion.of I M m) = b.repr m i := by
  simp [adicCompletionCoord, AdicCompletion.map_of]

/-- Modulo `Iⁿ`, the coordinates of an element of the completion are those of any representative
of its image in `M ⧸ Iⁿ M`. -/
theorem adicCompletionCoord_sub_repr_mem {n : ℕ} {x : AdicCompletion I M} {m : M}
    (hm : AdicCompletion.eval I M n x = Submodule.Quotient.mk m) (i : κ) :
    b.adicCompletionCoord I i x - b.repr m i ∈ I ^ n := by
  have h := congrArg (fun y => y.val n) (b.of_adicCompletionCoord I i x)
  simp only [AdicCompletion.of_apply, AdicCompletion.map_val_apply] at h
  rw [← AdicCompletion.eval_apply, hm, LinearMap.reduceModIdeal_apply, coord_apply] at h
  rw [← Ideal.mul_top (I ^ n), ← smul_eq_mul, ← Submodule.Quotient.eq]
  exact h

/-- **The order of vanishing is read off from the coordinates.** The image of `x` in `M ⧸ Iⁿ M`
vanishes exactly when every coordinate of `x` lies in `Iⁿ`. -/
theorem eval_eq_zero_iff_forall_adicCompletionCoord_mem {n : ℕ} {x : AdicCompletion I M} :
    AdicCompletion.eval I M n x = 0 ↔ ∀ i, b.adicCompletionCoord I i x ∈ I ^ n := by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I M n x)
  have hsub := b.adicCompletionCoord_sub_repr_mem I hm.symm
  rw [← hm, Submodule.Quotient.mk_eq_zero, b.mem_smul_top_iff]
  refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
  · simpa using add_mem (hsub i) h
  · simpa using sub_mem h (hsub i)

/-- Elements of the completion with the same coordinates are equal. -/
theorem adicCompletion_ext_elem {x y : AdicCompletion I M}
    (h : ∀ i, b.adicCompletionCoord I i x = b.adicCompletionCoord I i y) : x = y := by
  rw [← sub_eq_zero]
  refine AdicCompletion.ext fun n => ?_
  rw [← AdicCompletion.eval_apply, AdicCompletion.val_zero_apply,
    b.eval_eq_zero_iff_forall_adicCompletionCoord_mem]
  simp [h]

/-- The coordinates of an element of the completion tend to zero `I`-adically. -/
theorem adicCompletionCoord_mem_restrictedFamilies (x : AdicCompletion I M) :
    (fun i => b.adicCompletionCoord I i x) ∈ I.restrictedFamilies κ := by
  intro n
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I M n x)
  refine (Finsupp.coe_mem_restrictedFamilies (I := I) (b.repr m) n).mono fun i hi => ?_
  simpa using add_mem (b.adicCompletionCoord_sub_repr_mem I hm.symm i) hi

/-- **Every family tending to zero is a family of coordinates.** The element is the limit of the
finite partial sums of `∑ i, c i • b i`. -/
theorem exists_adicCompletionCoord_eq {c : κ → R} (hc : c ∈ I.restrictedFamilies κ) :
    ∃ x : AdicCompletion I M, ∀ i, b.adicCompletionCoord I i x = c i := by
  classical
  -- The `n`-th partial sum keeps the finitely many entries of `c` outside `I ^ n`.
  let s : ℕ → κ →₀ R := fun n =>
    Finsupp.ofSupportFinite (fun i => if c i ∈ I ^ n then 0 else c i)
      ((hc n).subset fun i hi => by
        simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hi
        exact hi.1)
  have hs : ∀ n i, s n i - c i ∈ I ^ n := fun n i => by
    by_cases h : c i ∈ I ^ n <;> simp [s, Finsupp.ofSupportFinite_coe, h]
  let f : AdicCauchySequence I M := AdicCauchySequence.mk I M (fun n => b.repr.symm (s n))
    fun n => by
      rw [SModEq.sub_mem, b.mem_smul_top_iff]
      intro i
      simpa using sub_mem (hs n i) (Ideal.pow_le_pow_right n.le_succ (hs (n + 1) i))
  refine ⟨AdicCompletion.mk I M f, fun i => ?_⟩
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have h := b.adicCompletionCoord_sub_repr_mem I (n := n) (x := AdicCompletion.mk I M f)
    (m := b.repr.symm (s n))
    (by simp only [f, AdicCompletion.eval_apply, AdicCompletion.mk_apply_coe, Submodule.mkQ_apply,
      AdicCauchySequence.mk_coe]) i
  simpa using add_mem h (hs n i)

/-- **The completion of a free module is the module of families tending to zero**, through the
coordinates of a basis. -/
noncomputable def adicCompletionCoordEquiv : AdicCompletion I M ≃ₗ[R] I.restrictedFamilies κ :=
  LinearEquiv.ofBijective
    { toFun x := ⟨fun i => b.adicCompletionCoord I i x,
        b.adicCompletionCoord_mem_restrictedFamilies I x⟩
      map_add' x y := Subtype.ext <| funext fun _ => map_add _ x y
      map_smul' r x := Subtype.ext <| funext fun _ => map_smul _ r x }
    ⟨fun _ _ h => b.adicCompletion_ext_elem I fun i => congrFun (congrArg Subtype.val h) i,
      fun c => (b.exists_adicCompletionCoord_eq I c.property).elim fun x hx =>
        ⟨x, Subtype.ext <| funext hx⟩⟩

/-- The equivalence `Module.Basis.adicCompletionCoordEquiv` sends an element to its family of
coordinates. -/
@[simp]
theorem adicCompletionCoordEquiv_apply_coe (x : AdicCompletion I M) (i : κ) :
    (b.adicCompletionCoordEquiv I x : κ → R) i = b.adicCompletionCoord I i x := (rfl)

/-- The element of the completion with a prescribed family of coordinates has these
coordinates. -/
@[simp]
theorem adicCompletionCoord_adicCompletionCoordEquiv_symm (c : I.restrictedFamilies κ) (i : κ) :
    b.adicCompletionCoord I i ((b.adicCompletionCoordEquiv I).symm c) = (c : κ → R) i := by
  rw [← adicCompletionCoordEquiv_apply_coe, LinearEquiv.apply_symm_apply]

/-- **Elements of the completion are convergent sums.** If a finite set `t` contains every index
whose coordinate does not lie in `Iⁿ`, then `x` agrees modulo `Iⁿ` with the partial sum of
`∑ i, b.adicCompletionCoord I i x • b i` over `t`. -/
theorem eval_sub_sum_adicCompletionCoord_smul_eq_zero (x : AdicCompletion I M) {n : ℕ}
    (t : Finset κ) (ht : ∀ i ∉ t, b.adicCompletionCoord I i x ∈ I ^ n) :
    AdicCompletion.eval I M n
      (x - AdicCompletion.of I M (∑ i ∈ t, b.adicCompletionCoord I i x • b i)) = 0 := by
  classical
  rw [b.eval_eq_zero_iff_forall_adicCompletionCoord_mem]
  intro i
  by_cases hi : i ∈ t
  · simp [Finsupp.single_apply, hi]
  · simpa [Finsupp.single_apply, hi] using ht i hi

end Coord

end Module.Basis
