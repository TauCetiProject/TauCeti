/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Quotients by the image of a module under scalar extension

For a lattice `M` over a domain `R` with fraction field `A`, the discrete module attached to
the lattice is `(A ⊗[R] M) / M`. When extending coefficients to `S` with fraction field `B`,
one must divide by the image of the extended lattice. If the canonical map `S ⊗[R] A → B` is
an isomorphism, the resulting quotient is the base change of the original discrete module.

The construction works for any pushout of commutative rings `B = S ⊗[R] A`. In the fraction
field case, import `Mathlib.RingTheory.Algebraic.Integral` for the pushout instance for a
faithful algebraic extension of domains. The module need not be free, since the quotient uses
the image of the canonical map to the tensor product.

For an arbitrary submodule `K` of `M` and a base change `j : M → M'`, given by the predicate
`IsBaseChange`, the quotient of `M'` by the span of the image of `K` is a base change of `M ⧸ K`.
This applies to explicit models of the base change, such as `(ι → R) → (ι → S)`.

* `IsBaseChange.quotient`: the quotient by the span of the image of `K` is a base change of `M ⧸ K`.
* `TauCeti.baseChangeQuotient.isBaseChange_map` gives coefficient extension of the quotient
  by right exactness (`IsBaseChange.of_right_exact` and `IsBaseChange.tensorProduct`).
* `TauCeti.baseChangeQuotient.tensorEquiv` identifies `N ⊗[R] (A/R)` with `(B ⊗[S] N) / N`
  via `TensorProduct.AlgebraTensorModule.tensorQuotientEquiv` and `IsBaseChange.cancelBaseChange`.
  The identification commutes with lattice maps and hence with group actions.
* `TauCeti.baseChangeQuotient.rankOneEquiv` computes the quotient in a rank-one coordinate.
-/

public section

noncomputable section

open TensorProduct LinearMap

/-- **Quotients commute with base change.** Let `j : M → M'` be a base change along `R → S`, let `K`
be a submodule of `M` and `K'` the `S`-span of its image. Then the map `M ⧸ K → M' ⧸ K'` induced
by `j` is a base change. No flatness is needed. -/
theorem IsBaseChange.quotient {R S M M' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module S M']
    [IsScalarTower R S M']
    {j : M →ₗ[R] M'} (hj : IsBaseChange S j) {K : Submodule R M} {K' : Submodule S M'}
    (hK : K' = Submodule.span S (j '' K)) {g : M ⧸ K →ₗ[R] M' ⧸ K'}
    (hg : ∀ m, g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (j m)) : IsBaseChange S g := by
  -- The scalar extension of `K` maps onto `K'`, so both quotients are right exact sequences.
  refine .of_right_exact S (TensorProduct.mk R S K 1) j g (f := K.subtype) (g := K.mkQ)
    (f' := hj.equiv.toLinearMap ∘ₗ K.subtype.baseChange S) (g' := K'.mkQ) ?_ ?_
    (TensorProduct.isBaseChange R K S) hj (exact_subtype_mkQ K) K.mkQ_surjective ?_
    K'.mkQ_surjective
  · ext
    simp
  · ext
    simp [hg]
  · rw [exact_iff, Submodule.ker_mkQ, hK, hj.span_image_eq_map_baseChange, range_comp,
      Submodule.baseChange]

namespace TauCeti

/-- The cokernel of the scalar extension map `M → A ⊗[R] M`. For a lattice and the fraction
field this is the ambient vector space modulo the lattice. -/
abbrev baseChangeQuotient (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] :=
  (A ⊗[R] M) ⧸ range (TensorProduct.mk R A M 1)

namespace baseChangeQuotient

variable {R S A B M N : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra S B] [Algebra R B] [Algebra A B]
  [IsScalarTower R S B] [IsScalarTower R A B]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]

/-- Classes of pure tensors generate the quotient additively. -/
@[elab_as_elim]
theorem inductionOn {motive : baseChangeQuotient R A M → Prop} (x : baseChangeQuotient R A M)
    (tmul : ∀ (a : A) (m : M), motive (Submodule.Quotient.mk (a ⊗ₜ[R] m)))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x with
    | tmul a m => exact tmul a m
    | add x y hx hy =>
      rw [Submodule.Quotient.mk_add]
      exact add _ _ hx hy

section Map

variable (S A B)

/-- The map of quotients for a commutative square of algebras and a compatible map of
modules. It sends the class of `a ⊗ m` to the class of `a ⊗ f m` over the new coefficients. -/
def map (f : M →ₗ[R] N) :
    baseChangeQuotient R A M →ₗ[R] baseChangeQuotient S B N :=
  (Submodule.Quotient.restrictScalarsEquiv R (range (TensorProduct.mk S B N 1))).toLinearMap ∘ₗ
    (range (TensorProduct.mk R A M 1)).mapQ
      ((range (TensorProduct.mk S B N 1)).restrictScalars R)
      (mapOfCompatibleSMul S R R B N ∘ₗ
        TensorProduct.map (IsScalarTower.toAlgHom R A B).toLinearMap f) (by
        rw [← range_restrictScalars]
        exact range_le_comap_range_of_comp_eq (f := f) (by ext m; simp))

@[simp]
theorem map_mk_tmul (f : M →ₗ[R] N) (a : A) (m : M) :
    map S A B f (Submodule.Quotient.mk (a ⊗ₜ[R] m)) =
      Submodule.Quotient.mk (algebraMap A B a ⊗ₜ[S] f m) := by
  simp [map]

/-- Extending both the algebra and the module in a pushout extends their quotient.
The equivalence `S ⊗[R] ((A ⊗[R] M) / M) ≃ (B ⊗[S] N) / N` is given by
`IsBaseChange.equiv`. -/
theorem isBaseChange_map [h : Algebra.IsPushout R S A B] {f : M →ₗ[R] N}
    (hf : IsBaseChange S f) : IsBaseChange S (map S A B f) := by
  refine IsBaseChange.of_right_exact S f _ _ ?_ ?_ hf (h.out.tensorProduct hf)
    (exact_map_mkQ_range (TensorProduct.mk R A M 1)) (Submodule.mkQ_surjective _)
    (exact_map_mkQ_range (TensorProduct.mk S B N 1)) (Submodule.mkQ_surjective _)
  · ext m
    simp
  · ext a m
    simp

end Map

@[simp]
theorem map_id (x : baseChangeQuotient R A M) :
    map R A A (LinearMap.id (R := R) (M := M)) x = x := by
  induction x using baseChangeQuotient.inductionOn with
  | tmul => simp
  | add x y hx hy => simp only [map_add, hx, hy]

section Tensor

variable [h : Algebra.IsPushout R S A B]

variable (R S A B N)

/-- For a pushout `B = S ⊗[R] A`, tensoring an `S`-module with `A/R` over `R` gives
`(B ⊗[S] N) / N`. Here and throughout, division by a module means quotient by its image. -/
def tensorEquiv :
    N ⊗[R] (A ⧸ range (Algebra.linearMap R A)) ≃ₗ[S] baseChangeQuotient S B N :=
  AlgebraTensorModule.tensorQuotientEquiv S R N (range (Algebra.linearMap R A)) ≪≫ₗ
    Submodule.Quotient.equiv _ _ _ h.map_range_lTensor

@[simp]
theorem tensorEquiv_tmul_mk (n : N) (a : A) :
    tensorEquiv R S A B N (n ⊗ₜ[R] Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (algebraMap A B a ⊗ₜ[S] n) := by
  rw [tensorEquiv, LinearEquiv.trans_apply, AlgebraTensorModule.tensorQuotientEquiv_apply_tmul,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  simp

@[simp]
theorem tensorEquiv_symm_mk_tmul (a : A) (n : N) :
    (tensorEquiv R S A B N).symm (Submodule.Quotient.mk (algebraMap A B a ⊗ₜ[S] n)) =
      n ⊗ₜ[R] Submodule.Quotient.mk a := by
  rw [LinearEquiv.symm_apply_eq, tensorEquiv_tmul_mk]

end Tensor

section Tower

variable {T C P : Type*} [CommRing T] [CommRing C] [Algebra R T] [Algebra S T]
  [Algebra T C] [Algebra S C] [Algebra R C] [Algebra B C] [Algebra A C]
  [IsScalarTower R T C] [IsScalarTower R A C] [IsScalarTower S B C]
  [IsScalarTower S T C] [IsScalarTower A B C]
  [AddCommGroup P] [Module T P] [Module S P] [Module R P]
  [IsScalarTower S T P] [IsScalarTower R S P] [IsScalarTower R T P]

/-- Extending a class twice agrees with extending it along the composite. -/
@[simp]
theorem map_map (f : M →ₗ[R] N) (g : N →ₗ[S] P) (x : baseChangeQuotient R A M) :
    map T B C g (map S A B f x) = map T A C (g.restrictScalars R ∘ₗ f) x := by
  induction x using baseChangeQuotient.inductionOn with
  | tmul a m => simp [IsScalarTower.algebraMap_apply A B C]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Algebra.IsPushout R S A B] [Algebra.IsPushout R T A C]

/-- With a common base `A/R`, the quotient map between two coefficient extensions
corresponds to applying the lattice map in the first tensor factor. In particular,
an action on the lattice gives the same action in both descriptions of the quotient. -/
@[simp]
theorem map_tensorEquiv (g : N →ₗ[S] P) (x : N ⊗[R] (A ⧸ range (Algebra.linearMap R A))) :
    map T B C g (tensorEquiv R S A B N x) =
      tensorEquiv R T A C P (AlgebraTensorModule.map g LinearMap.id x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n a =>
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [tensorEquiv_tmul_mk, map_mk_tmul, AlgebraTensorModule.map_tmul, id_apply,
      tensorEquiv_tmul_mk, IsScalarTower.algebraMap_apply A B C]

end Tower

variable (A B) in
/-- If a lattice map intertwines two endomorphisms, the induced map of quotients does too.
This applies elementwise to equivariant coefficient extension of representations. -/
theorem semiconj_map
    {f : M →ₗ[R] N} {u : M →ₗ[R] M} {v : N →ₗ[S] N} (hf : Function.Semiconj f u v) :
    Function.Semiconj (map S A B f) (map R A A u) (map S B B v) := by
  intro x
  rw [map_map, map_map]
  exact congrArg (fun g : M →ₗ[R] N ↦ map S A B g x) (LinearMap.ext hf)

section RankOne

variable (A) (e : M ≃ₗ[R] R)

/-- A coordinate on a rank-one lattice identifies the associated discrete module with
`A/R`. For a discrete valuation ring and its fraction field this exhibits corank one. -/
def rankOneEquiv : baseChangeQuotient R A M ≃ₗ[R] A ⧸ range (Algebra.linearMap R A) :=
  (tensorEquiv R R A A M).symm ≪≫ₗ e.rTensor _ ≪≫ₗ TensorProduct.lid R _

@[simp]
theorem rankOneEquiv_mk_tmul (a : A) (m : M) :
    rankOneEquiv A e (Submodule.Quotient.mk (a ⊗ₜ[R] m)) =
      Submodule.Quotient.mk (e m • a) := by
  have h := tensorEquiv_symm_mk_tmul R R A A M a m
  simp only [Algebra.algebraMap_self_apply] at h
  simp [rankOneEquiv, LinearEquiv.trans_apply, h, Submodule.Quotient.mk_smul]

@[simp]
theorem rankOneEquiv_symm_mk (a : A) :
    (rankOneEquiv A e).symm (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (a ⊗ₜ[R] e.symm 1) := by
  rw [LinearEquiv.symm_apply_eq, rankOneEquiv_mk_tmul, e.apply_symm_apply, one_smul]

end RankOne

end baseChangeQuotient

end TauCeti
