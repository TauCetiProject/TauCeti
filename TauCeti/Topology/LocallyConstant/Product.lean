/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DiscreteQuotient
public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Locally constant functions and products

A function `f` on a product `X × Y` is continuous if its slices `x ↦ f (x, y)` are continuous and
the map that sends `y` to this slice is locally constant
(`IsLocallyConstant.continuous_of_continuous_slice`).

When the second factor is compact, locally constant functions on a product are equivalent to
locally constant families of locally constant functions on the second factor.

For two compact factors, finitely many locally constant functions on the product factor through one
product of discrete quotients (`LocallyConstant.exists_discreteQuotient_prod`).
-/

public section

/-- A function `f` on `X × Y` is continuous if its slices `x ↦ f (x, y)` are continuous and the map
that sends `y` to this slice is locally constant. -/
theorem IsLocallyConstant.continuous_of_continuous_slice {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X × Y → Z}
    (hf : IsLocallyConstant fun y x ↦ f (x, y)) (hc : ∀ y, Continuous fun x ↦ f (x, y)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  refine ((hc p.2).comp continuous_fst).continuousAt.congr ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (hf.eventually_eq p.2)] with q hq
  exact (congrFun hq q.1).symm

namespace LocallyConstant

variable {T S M : Type*} [TopologicalSpace T] [TopologicalSpace S]

/-- Uncurrying a locally constant family by evaluation on the two product coordinates. -/
def uncurry (f : LocallyConstant T (LocallyConstant S M)) : LocallyConstant (T × S) M :=
  ⟨fun p ↦ f p.1 p.2, by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
    filter_upwards [Filter.Eventually.prod_nhds
      (f.isLocallyConstant.eventually_eq p.1)
      ((f p.1).isLocallyConstant.eventually_eq p.2)] with q hq
    exact (congrArg (fun g : LocallyConstant S M ↦ g q.2) hq.1).trans hq.2⟩

/-- Uncurrying evaluates the family at the first coordinate and then at the second coordinate. -/
@[simp]
theorem uncurry_apply (f : LocallyConstant T (LocallyConstant S M)) (p : T × S) :
    uncurry f p = f p.1 p.2 := by
  rfl

variable [CompactSpace S]

/-- Currying a locally constant function on a product with a compact second factor. -/
def curryEquiv :
    LocallyConstant (T × S) M ≃ LocallyConstant T (LocallyConstant S M) where
  toFun f := ⟨fun t ↦ ⟨fun s ↦ f (t, s),
      f.isLocallyConstant.comp_continuous (continuous_const.prodMk continuous_id)⟩,
    IsLocallyConstant.of_uncurry_coe f.isLocallyConstant⟩
  invFun := uncurry
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating the curried function recovers evaluation on the product. -/
@[simp]
theorem curryEquiv_apply_apply (f : LocallyConstant (T × S) M) (t : T) (s : S) :
    curryEquiv f t s = f (t, s) := by
  rfl

/-- Evaluating the inverse equivalence applies the family at the two coordinates. -/
@[simp]
theorem curryEquiv_symm_apply_apply (f : LocallyConstant T (LocallyConstant S M))
    (t : T) (s : S) : (curryEquiv.symm f) (t, s) = f t s := by
  rfl

/-- The linear refinement of currying with a compact second factor. -/
def curryLinearEquiv (R : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    LocallyConstant (T × S) M ≃ₗ[R] LocallyConstant T (LocallyConstant S M) where
  toEquiv := curryEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating the linear currying equivalence recovers evaluation on the product. -/
@[simp]
theorem curryLinearEquiv_apply_apply (R : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (f : LocallyConstant (T × S) M) (t : T) (s : S) :
    curryLinearEquiv R f t s = f (t, s) := by
  rfl

/-- The inverse linear equivalence evaluates a family at the product coordinates. -/
@[simp]
theorem curryLinearEquiv_symm_apply_apply (R : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] (f : LocallyConstant T (LocallyConstant S M)) (t : T) (s : S) :
    (curryLinearEquiv R).symm f (t, s) = f t s := by
  rfl

/-- Finitely many locally constant functions on a product of two compact spaces factor through one
product of discrete quotients of the factors. -/
theorem exists_discreteQuotient_prod [CompactSpace T] {ι : Type*} [Finite ι]
    (f : ι → LocallyConstant (T × S) M) :
    ∃ (P : DiscreteQuotient T) (Q : DiscreteQuotient S),
      ∀ i, ∃ g : P × Q → M, ⇑(f i) = g ∘ Prod.map P.proj Q.proj := by
  -- Treat the whole family as one function with values in `ι → M`.
  let F : LocallyConstant (T × S) (ι → M) := LocallyConstant.unflip f
  let F' : LocallyConstant (S × T) (ι → M) := F.comap ContinuousMap.prodSwap
  -- The quotients identify the points at which the curried functions agree.
  let P := (curryEquiv F).discreteQuotient
  let Q := (curryEquiv F').discreteQuotient
  refine ⟨P, Q, fun i ↦ ⟨fun q ↦ Quotient.liftOn₂' q.1 q.2
    (fun t s ↦ f i (t, s)) ?_, rfl⟩⟩
  intro t s t' s' ht hs
  have e₁ : curryEquiv F t = curryEquiv F t' :=
    congrArg (curryEquiv F).lift (Quotient.sound ht)
  have e₂ : curryEquiv F' s = curryEquiv F' s' :=
    congrArg (curryEquiv F').lift (Quotient.sound hs)
  calc f i (t, s) = F (t', s) i := congrFun (DFunLike.congr_fun e₁ s) i
    _ = f i (t', s') := congrFun (DFunLike.congr_fun e₂ t') i

end LocallyConstant
