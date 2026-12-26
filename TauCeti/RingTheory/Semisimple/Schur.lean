/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
-- Proof-only: inverses `(x - a)⁻¹` of a transcendental element are linearly independent.
import Mathlib.RingTheory.Algebraic.LinearIndependent

/-!
# Schur's lemma for simple modules

This file packages the two forms of Schur's lemma used by the semisimple-algebra development.

For simple modules over an arbitrary ring, Mathlib proves that a linear map is either bijective or
zero (`LinearMap.bijective_or_eq_zero`). Consequently the entire hom group vanishes exactly when the
two modules are not linearly equivalent. When an equivalence does exist, Mathlib's
`LinearEquiv.arrowCongrAddEquiv` identifies the hom group with either endomorphism ring by
composition; no separate construction is needed here.

Over an algebraically closed field `k`, a domain algebra that is integral over `k` is `k` itself.
The proof uses Mathlib's theorem that the algebra map from an algebraically closed field into such
an algebra is bijective; a finite-dimensional division algebra is a special case, with integrality
coming from finite dimensionality. The same collapse for the endomorphism ring of a
finite-dimensional simple module is Mathlib's
`IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed`, packaged here as an algebra equivalence.
Without integrality, a division algebra of rank less than `#k` is still `k`: an element `x`
outside `k` is transcendental, and the inverses `(x - a)⁻¹`, `a : k`, are linearly independent
in the commutative double centralizer of `x`. Evaluation at a nonzero vector embeds the
endomorphism ring of a simple module into the module, so Schur's lemma holds for simple modules
of rank less than `#k`, such as modules of countable dimension over `ℂ`.

Both forms are then read as statements about dimensions, for a `k`-algebra `A` acting on modules
that are `k`-modules compatibly: the hom space between inequivalent simple modules has dimension
`0`, and between equivalent finite-dimensional simple modules it is a line. Transporting a hom
space along an isomorphism of its target, `LinearEquiv.homCongrRight`, carries the endomorphism
computation to an arbitrary equivalent target.

## Main results

* `TauCeti.hom_eq_zero_of_isEmpty_linearEquiv`: every map between inequivalent simple modules is
  zero.
* `TauCeti.subsingleton_linearMap_iff_isEmpty_linearEquiv`: the corresponding characterization of
  the whole hom group.
* `TauCeti.nontrivial_linearMap_iff_nonempty_linearEquiv`: two simple modules are equivalent exactly
  when their hom group is nontrivial.
* `TauCeti.nonempty_algEquiv_self_of_isIntegral`: a domain algebra over an algebraically closed
  field that is integral over that field is isomorphic to it as an algebra, with
  `TauCeti.nonempty_algEquiv_self_of_finiteDimensional_divisionRing` the finite-dimensional
  division algebra special case.
* `IsAlgClosed.algebraMap_bijective_of_lift_rank_lt`: a division algebra over an algebraically
  closed field `k` of rank less than `#k` is `k`; the inverses `(x - a)⁻¹` of an element outside
  `k` would be `#k` many linearly independent elements.
* `IsSimpleModule.algebraMap_end_bijective_of_lift_rank_lt`: consequently every endomorphism of
  a simple module of rank less than `#k` is a scalar. This is Schur's lemma for modules of
  countable dimension over `ℂ`, which need not be finite-dimensional.
* `IsSimpleModule.finrank_eq_one_of_isMulCommutative_of_lift_rank_lt`: over an algebraically
  closed field `k`, a simple module of rank less than `#k` over a commutative `k`-algebra is
  one-dimensional.
* `TauCeti.endAlgEquivSelfOfIsSimpleModule`: the endomorphism ring of a finite-dimensional simple
  module over an algebraically closed field collapses to that field, canonically, as the inverse
  of the structure map; `TauCeti.nonempty_end_algEquiv_self_of_isSimpleModule` is its existence
  form.
* `TauCeti.finrank_linearMap_eq_zero_of_isEmpty_linearEquiv` and
  `LinearEquiv.finrank_linearMap_eq_one`: the two forms of Schur's lemma in
  dimensions. More generally, `TauCeti.finiteDimensional_linearMap_of_isSimpleModule` shows that
  maps from any finite-dimensional module into a simple module form a finite-dimensional space.
  In particular `TauCeti.finrank_end_pos`: the endomorphism ring of a finite-dimensional simple
  module has positive dimension.

## References

See N. Jacobson, *Basic Algebra II*, Chapter 3, or T. Y. Lam, *A First Course in Noncommutative
Rings*, Chapter 1. For the cardinality form, see J. N. Bernstein, *Representations of p-adic
groups*, lecture notes by K. E. Rumelhart, Harvard University, 1992, Chapter I, §4.2, Lemma 8
and Schur's Lemma.
-/

public section

namespace TauCeti

universe u v w

/-! ### Maps between simple modules -/

section SimpleModules

variable {R : Type u} [Ring R]
variable {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [IsSimpleModule R M] [IsSimpleModule R N]

/-- **Schur's lemma, vanishing form.** A linear map between simple modules is zero if the two
modules are not linearly equivalent.

The `IsEmpty` hypothesis is the constructive form of saying that no equivalence exists. -/
theorem hom_eq_zero_of_isEmpty_linearEquiv (h : IsEmpty (M ≃ₗ[R] N)) (f : M →ₗ[R] N) :
    f = 0 := by
  rcases f.bijective_or_eq_zero with hf | hf
  · exact (h.false (LinearEquiv.ofBijective f hf)).elim
  · exact hf

/-- The hom group between simple modules is a subsingleton if the modules are not linearly
equivalent. -/
theorem subsingleton_linearMap_of_isEmpty_linearEquiv (h : IsEmpty (M ≃ₗ[R] N)) :
    Subsingleton (M →ₗ[R] N) :=
  ⟨fun f g ↦ sub_eq_zero.mp (hom_eq_zero_of_isEmpty_linearEquiv h (f - g))⟩

/-- The hom group between two simple modules is a subsingleton exactly when the modules are not
linearly equivalent. -/
theorem subsingleton_linearMap_iff_isEmpty_linearEquiv :
    Subsingleton (M →ₗ[R] N) ↔ IsEmpty (M ≃ₗ[R] N) := by
  constructor
  · intro h
    let := h
    exact ⟨fun e ↦ by
      have hzero : e.toLinearMap = 0 := Subsingleton.elim _ _
      have := IsSimpleModule.nontrivial R M
      exact e.toLinearMap.ne_zero_of_injective e.injective hzero⟩
  · exact subsingleton_linearMap_of_isEmpty_linearEquiv

/-- The hom group between two simple modules is nontrivial exactly when the modules are linearly
equivalent. This is the existence form of Schur's lemma. -/
theorem nontrivial_linearMap_iff_nonempty_linearEquiv :
    Nontrivial (M →ₗ[R] N) ↔ Nonempty (M ≃ₗ[R] N) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_linearMap_iff_isEmpty_linearEquiv,
    not_isEmpty_iff]

end SimpleModules

/-! ### Domain algebras over algebraically closed fields -/

section IsAlgClosed

variable {k : Type u} {D : Type v} [Field k] [IsAlgClosed k]

section Domain

variable [Ring D] [IsDomain D] [Algebra k D]

/-- A domain algebra over an algebraically closed field `k` that is integral over `k` is `k`
itself, as an isomorphism of algebras.

Mathlib proves that the algebra map from an algebraically closed field to such an algebra is
bijective; this packages that bijection as an algebra equivalence. -/
theorem nonempty_algEquiv_self_of_isIntegral [Algebra.IsIntegral k D] : Nonempty (D ≃ₐ[k] k) :=
  ⟨(AlgEquiv.ofBijective (Algebra.ofId k D)
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm⟩

end Domain

/-- A finite-dimensional division algebra over an algebraically closed field is the field itself,
as an isomorphism of algebras. Finite dimensionality supplies integrality, so this is the
special case of `nonempty_algEquiv_self_of_isIntegral` that the semisimple-algebra development
uses. -/
theorem nonempty_algEquiv_self_of_finiteDimensional_divisionRing [DivisionRing D] [Algebra k D]
    [FiniteDimensional k D] : Nonempty (D ≃ₐ[k] k) :=
  nonempty_algEquiv_self_of_isIntegral

/-- **A division algebra of rank less than the cardinality of an algebraically closed field `k`
is `k`**: the structure map `k → D` is bijective. In particular a division algebra of countable
dimension over an uncountable algebraically closed field, such as `ℂ`, is the field itself. -/
theorem _root_.IsAlgClosed.algebraMap_bijective_of_lift_rank_lt [DivisionRing D] [Algebra k D]
    (h : Cardinal.lift.{u} (Module.rank k D) < Cardinal.lift.{v} (Cardinal.mk k)) :
    Function.Bijective (algebraMap k D) := by
  refine ⟨(algebraMap k D).injective, fun x ↦ ?_⟩
  by_contra hx
  -- `x` is transcendental: over an algebraically closed field its minimal polynomial is linear.
  have ht : Transcendental k x := fun halg ↦ hx <| minpoly.mem_range_of_degree_eq_one k x <|
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible halg.isIntegral)
  -- The double centralizer of `x` is a commutative division subalgebra, hence a field, in which
  -- the `#k` many inverses `(x - a)⁻¹` are linearly independent.
  let S := Subalgebra.centralizer k (Subalgebra.centralizer k ({x} : Set D) : Set D)
  have hxS : x ∈ S := Set.subset_centralizer_centralizer rfl
  have hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a :=
    Set.centralizer_centralizer_comm_of_comm (by simp)
  let : Field S := IsField.toField
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm a b := Subtype.ext (hcomm _ a.property _ b.property)
      mul_inv_cancel {a} ha := ⟨⟨(a : D)⁻¹, Set.inv_mem_centralizer₀ a.property⟩,
        Subtype.ext (mul_inv_cancel₀ fun h ↦ ha (Subtype.ext h))⟩ }
  have htS : Transcendental k (⟨x, hxS⟩ : S) := fun halg ↦ ht (halg.algHom S.val)
  have hli := (htS.linearIndependent_sub_inv.map' S.val.toLinearMap
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)).cardinal_lift_le_rank
  exact hli.not_gt h

end IsAlgClosed

/-! ### Endomorphisms of a simple module over an algebraically closed field -/

section SimpleEnd

variable {k : Type u} {A : Type v} {S : Type w} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S] [IsSimpleModule A S]
variable [FiniteDimensional k S]

/-- **Schur's lemma over an algebraically closed field.** The endomorphism ring of a
finite-dimensional simple module over a `k`-algebra is the field `k` itself.

Mathlib's `IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed` proves that every such
endomorphism is a scalar; this packages that bijection as an algebra equivalence. Finite
dimensionality is needed: an infinite-dimensional simple module can have a larger division
endomorphism ring.

The equivalence involves no choices: it is the inverse of the structure map `k → End A S`, which
Schur's lemma proves bijective. Its inverse is therefore `algebraMap` on the nose, and the scalar
attached to an endomorphism is characterized by
`TauCeti.endAlgEquivSelfOfIsSimpleModule_smul`. -/
noncomputable def endAlgEquivSelfOfIsSimpleModule : Module.End A S ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (Module.End A S))
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k)).symm

/-- The inverse of the Schur equivalence is the structure map of the endomorphism algebra. -/
@[simp]
theorem endAlgEquivSelfOfIsSimpleModule_symm_apply (c : k) :
    (endAlgEquivSelfOfIsSimpleModule (k := k) (A := A) (S := S)).symm c =
      algebraMap k (Module.End A S) c :=
  (rfl)

/-- The scalar attached to an endomorphism of a simple module is the scalar it acts by. -/
@[simp]
theorem endAlgEquivSelfOfIsSimpleModule_smul (f : Module.End A S) (s : S) :
    endAlgEquivSelfOfIsSimpleModule (k := k) f • s = f s := by
  conv_rhs =>
    rw [← (endAlgEquivSelfOfIsSimpleModule (k := k) (A := A) (S := S)).symm_apply_apply f]
  rw [endAlgEquivSelfOfIsSimpleModule_symm_apply, Module.algebraMap_end_apply]

/-- The existence statement of Schur's lemma over an algebraically closed field, for consumers
that only need to know that some algebra equivalence exists. -/
theorem nonempty_end_algEquiv_self_of_isSimpleModule : Nonempty (Module.End A S ≃ₐ[k] k) :=
  ⟨endAlgEquivSelfOfIsSimpleModule⟩

end SimpleEnd

/-! ### Endomorphisms of a simple module of small rank -/

section SimpleEndRank

variable (k : Type u) {A : Type v} {S : Type w} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S] [IsSimpleModule A S]

/-- **Schur's lemma for simple modules of rank less than the cardinality of the field.** If a
simple module over a `k`-algebra, `k` algebraically closed, has `k`-rank less than `#k`, then
every endomorphism is a scalar. This replaces the finite dimensionality assumed by Mathlib's
`IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed` by a cardinality bound, which covers
modules of countable dimension over `ℂ`. -/
theorem _root_.IsSimpleModule.algebraMap_end_bijective_of_lift_rank_lt
    (h : Cardinal.lift.{u} (Module.rank k S) < Cardinal.lift.{w} (Cardinal.mk k)) :
    Function.Bijective (algebraMap k (Module.End A S)) := by
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  -- Evaluation at `s` is injective: a nonzero endomorphism of a simple module is bijective.
  let ev : Module.End A S →ₗ[k] S := LinearMap.applyₗ' k s
  have hev : Function.Injective ev := by
    refine (injective_iff_map_eq_zero ev).2 fun f hf ↦ by_contra fun hf0 ↦ hs ?_
    rw [LinearMap.applyₗ'_apply_apply] at hf
    exact (LinearMap.bijective_of_ne_zero hf0).injective (hf.trans (map_zero f).symm)
  refine IsAlgClosed.algebraMap_bijective_of_lift_rank_lt (lt_of_le_of_lt ?_ h)
  simpa using Cardinal.lift_le.{u}.2 (LinearMap.lift_rank_le_of_injective ev hev)

open scoped IsMulCommutative in
/-- **Simple modules of small rank over a commutative algebra are lines.** Over an algebraically
closed field `k`, a simple module over a commutative `k`-algebra whose rank over `k` is less than
the cardinality of `k` is one-dimensional over `k`. This replaces the finite dimensionality assumed
by Mathlib's `IsSimpleModule.finrank_eq_one_of_isMulCommutative` by a cardinality bound, which
covers modules of countable dimension over `ℂ`. -/
theorem _root_.IsSimpleModule.finrank_eq_one_of_isMulCommutative_of_lift_rank_lt
    [IsMulCommutative A]
    (h : Cardinal.lift.{u} (Module.rank k S) < Cardinal.lift.{w} (Cardinal.mk k)) :
    Module.finrank k S = 1 := by
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  -- Every `a : A` acts by a scalar, and `s` generates `S` over `A`.
  refine (finrank_eq_one_iff_of_ne_zero' s hs).2 fun t ↦ ?_
  obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective A hs t
  obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_lift_rank_lt k h).surjective
    (Module.toModuleEnd A S a)
  refine ⟨c, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, ← Module.algebraMap_end_apply (S := A), hc,
    Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply]

end SimpleEndRank

/-! ### Schur's lemma in dimension form -/

section Vanishing

section Semiring

variable {k A S N : Type*} [CommSemiring k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module A S] [IsSimpleModule A S]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [IsSimpleModule A N]

/-- **Schur's lemma, vanishing form, in dimensions.**  Between inequivalent simple modules the
hom space is trivial, hence of dimension zero.

Schur's lemma is normally read with a field of scalars, but this half of it does not need one.
The conclusion is a statement about the zero module, whose `Module.finrank` vanishes over any
nontrivial commutative semiring, and `k` is nontrivial because it acts on the nontrivial simple
module `N`. So the result is available wherever the simple modules live over an algebra, without
first arranging a field to measure the hom space in. -/
theorem finrank_linearMap_eq_zero_of_isEmpty_linearEquiv (h : IsEmpty (S ≃ₗ[A] N)) :
    Module.finrank k (S →ₗ[A] N) = 0 := by
  have : Subsingleton (S →ₗ[A] N) := subsingleton_linearMap_of_isEmpty_linearEquiv h
  have : Nontrivial N := IsSimpleModule.nontrivial A N
  have : Nontrivial k := Module.nontrivial k N
  exact Module.finrank_zero_of_subsingleton

end Semiring

variable {k A S N : Type*} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module A S] [IsSimpleModule A S]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [IsSimpleModule A N]

/-- The hom space between inequivalent simple modules is finite-dimensional, being trivial. -/
theorem finiteDimensional_linearMap_of_isEmpty_linearEquiv (h : IsEmpty (S ≃ₗ[A] N)) :
    FiniteDimensional k (S →ₗ[A] N) := by
  have : Subsingleton (S →ₗ[A] N) := subsingleton_linearMap_of_isEmpty_linearEquiv h
  exact Module.Finite.of_surjective (0 : k →ₗ[k] (S →ₗ[A] N)) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

end Vanishing

section SimpleTarget

variable {k A S N : Type*} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
variable [FiniteDimensional k S]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [IsSimpleModule A N]

/-- The hom space from a finite-dimensional module into a simple module is finite-dimensional
over any field. -/
theorem finiteDimensional_linearMap_of_isSimpleModule : FiniteDimensional k (S →ₗ[A] N) := by
  -- A nonzero map is surjective and makes the target finite-dimensional;
  -- otherwise the hom space is trivial.
  by_cases h : ∃ f : S →ₗ[A] N, f ≠ 0
  · obtain ⟨f, hf⟩ := h
    have : FiniteDimensional k N :=
      Module.Finite.of_surjective (f.restrictScalars k) (f.surjective_of_ne_zero hf)
    infer_instance
  · have : Subsingleton (S →ₗ[A] N) := ⟨fun f g ↦ by simp_all⟩
    infer_instance

/-- The division algebra `End_A(S)` of a simple module that is finite-dimensional over `k` has
positive dimension over `k`. -/
theorem finrank_end_pos [IsSimpleModule A S] : 0 < Module.finrank k (Module.End A S) := by
  have : FiniteDimensional k (Module.End A S) := finiteDimensional_linearMap_of_isSimpleModule
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  exact Module.finrank_pos

end SimpleTarget

section SimpleSymmetry

variable {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]

/-- Hom-space finrank is symmetric between simple modules over an algebra. -/
theorem finrank_linearMap_comm_of_isSimpleModule
    (S N : Type*) [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [IsSimpleModule A S] [IsSimpleModule A N] :
    Module.finrank k (S →ₗ[A] N) = Module.finrank k (N →ₗ[A] S) := by
  by_cases h : Nonempty (S ≃ₗ[A] N)
  · obtain ⟨e⟩ := h
    exact ((LinearEquiv.homCongrRight k e.symm).trans (LinearEquiv.congrLeft S k e)).finrank_eq
  · rw [finrank_linearMap_eq_zero_of_isEmpty_linearEquiv (not_nonempty_iff.mp h),
      finrank_linearMap_eq_zero_of_isEmpty_linearEquiv
        ⟨fun e ↦ h ⟨e.symm⟩⟩]

end SimpleSymmetry

section SchurDimension

variable {k A S : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S] [IsSimpleModule A S]
variable [FiniteDimensional k S]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- **Schur's lemma over an algebraically closed field, in dimensions.**  Between equivalent
finite-dimensional simple modules the hom space is a line: every map is a scalar multiple of a
fixed isomorphism. -/
theorem _root_.LinearEquiv.finrank_linearMap_eq_one (e : S ≃ₗ[A] N) :
    Module.finrank k (S →ₗ[A] N) = 1 := by
  have hend : Module.finrank k (Module.End A S) = 1 := by
    rw [(endAlgEquivSelfOfIsSimpleModule (k := k) (A := A) (S := S)).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  rw [← (LinearEquiv.homCongrRight k (S := S) e).finrank_eq]
  exact hend

end SchurDimension

end TauCeti
