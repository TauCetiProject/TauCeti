/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Quotient.Principal

/-!
# Projectivity of principal ideals of idempotents

For an idempotent `e` in a semiring `R`, right multiplication by `e` retracts the regular
module onto its principal left ideal `Re`. Thus `Re` is projective. This is the projectivity
input for constructing projective covers from primitive idempotents.
If `R` is projective over a coefficient semiring `k` acting compatibly with multiplication
(`IsScalarTower k R R`), the same retraction makes `Re` projective over those coefficients.

For an idempotent `e` of an `R`-algebra `S` that is projective over a commutative semiring `R`, with
`e S = R e`, the surjection `R → R e` splits, so some `c : R` acts as the identity on `e` and
kills the annihilator of `e` (`IsIdempotentElem.exists_smul_eq_self_and_mul_eq_zero`).

The right ideal `e R` of an idempotent is projective as well
(`IsIdempotentElem.projective_mulOpposite_span_singleton`).

For an idempotent `g` of a ring `R` and an element `c` such that left multiplication by `c` is
injective on `g R`, the right ideal `c g R` is projective
(`IsIdempotentElem.projective_mulOpposite_span_singleton_mul`).

For an idempotent `e` of a ring `R`, the left-module quotient `R ⧸ (e)` is projective, being
isomorphic to the principal left ideal `R(1 - e)`
(`Module.Projective.quotient_span_singleton_of_isIdempotentElem`).

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., §21.
-/

public section

namespace IsIdempotentElem

variable {R : Type*} [Semiring R] {e : R}

/-- A principal idempotent ideal of a semiring that is projective over a compatible coefficient
semiring is projective over those coefficients. The retraction is right multiplication by the
idempotent. -/
theorem projective_span_singleton_restrictScalars {k : Type*} [Semiring k] [Module k R]
    [IsScalarTower k R R] [Module.Projective k R] (he : IsIdempotentElem e) :
    Module.Projective k (Ideal.span {e} : Ideal R) := by
  apply Module.Projective.of_split ((Ideal.span {e} : Ideal R).subtype.restrictScalars k)
    ((LinearMap.toSpanSingleton R _ (TauCeti.spanSingletonGenerator e)).restrictScalars k)
  exact LinearMap.ext (TauCeti.smul_spanSingletonGenerator he)

/-- The principal left ideal of an idempotent is projective: right multiplication by the
idempotent retracts the regular module onto that ideal. -/
theorem projective_span_singleton (he : IsIdempotentElem e) :
    Module.Projective R (Ideal.span {e} : Ideal R) :=
  he.projective_span_singleton_restrictScalars (k := R)

/-- Left multiplication by an idempotent `e` is the identity on the right ideal `e R`. -/
theorem mul_eq_self_of_mem_mulOpposite_span_singleton (he : IsIdempotentElem e) {x : R}
    (hx : x ∈ Submodule.span Rᵐᵒᵖ {e}) : e * x = x := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, he.eq]

/-- The principal right ideal `e R` of an idempotent `e` is projective. Right `R`-modules are
modules over the opposite ring `Rᵐᵒᵖ`. -/
theorem projective_mulOpposite_span_singleton (he : IsIdempotentElem e) :
    Module.Projective Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {e}) := by
  -- The right ideal `e R` is the principal left ideal of `op e` in the opposite ring.
  have hop : IsIdempotentElem (MulOpposite.op e) := by
    rw [IsIdempotentElem, ← MulOpposite.op_mul, he.eq]
  have := hop.projective_span_singleton
  let l := MulOpposite.opLinearEquiv Rᵐᵒᵖ (M := R)
  have h : (Submodule.span Rᵐᵒᵖ {e}).map l.toLinearMap = Ideal.span {MulOpposite.op e} := by
    simp [l, Submodule.map_span]
  exact .of_equiv' (l.ofSubmodules _ _ h).symm

/-- Let `e` be an idempotent of an `R`-algebra `S` that is projective as an `R`-module, with
`e S = R e`. Then the surjection `R → R e` splits: some `c : R` has `c e = e` and kills the
annihilator of `e`. -/
theorem exists_smul_eq_self_and_mul_eq_zero {R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S]
    [Module.Projective R S] {e : S} (he : IsIdempotentElem e)
    (hσ : ∀ y : S, ∃ σ : R, σ • e = e * y) :
    ∃ c : R, c • e = e ∧ ∀ r : R, r • e = 0 → r * c = 0 := by
  -- The summand `e S` of `S` is projective, so `R → e S`, `r ↦ r e` has a section `τ`.
  let L := LinearMap.mulLeft R e
  have hL (y : S) : L y ∈ LinearMap.range L := LinearMap.mem_range_self L y
  have : Module.Projective R (LinearMap.range L) :=
    Module.Projective.of_split (LinearMap.range L).subtype (L.codRestrict _ hL) (by
      ext ⟨_, y, rfl⟩
      simp [L, ← mul_assoc, he.eq])
  let e' : LinearMap.range L := ⟨e, by simpa [L] using hL 1⟩
  have hρ : Function.Surjective (LinearMap.toSpanSingleton R (LinearMap.range L) e') := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨σ, hσ⟩ := hσ y
    exact ⟨σ, Subtype.ext hσ⟩
  obtain ⟨τ, hτ⟩ := Module.projective_lifting_property _ LinearMap.id hρ
  refine ⟨τ e', congrArg Subtype.val (LinearMap.congr_fun hτ e'), fun r hr ↦ ?_⟩
  have hre : r • e' = 0 := Subtype.ext hr
  rw [← smul_eq_mul, ← map_smul, hre, map_zero]

end IsIdempotentElem

/-- Let `g` be an idempotent of a ring `R` such that left multiplication by `c` is injective on the
right ideal `g R`. Then the right ideal `c g R` is projective, being isomorphic to `g R`. Right
`R`-modules are modules over the opposite ring `Rᵐᵒᵖ`. -/
theorem IsIdempotentElem.projective_mulOpposite_span_singleton_mul {R : Type*} [Ring R]
    {c g : R} (hg : IsIdempotentElem g) (hc : ∀ y, c * (g * y) = 0 → g * y = 0) :
    Module.Projective Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {c * g}) := by
  have := hg.projective_mulOpposite_span_singleton
  -- Left multiplication by `c` maps `g R` isomorphically onto `c g R`.
  let f := (LinearMap.mulLeft Rᵐᵒᵖ c).comp (Submodule.span Rᵐᵒᵖ {g}).subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun ⟨y, hy⟩ h ↦ Subtype.ext ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simpa [MulOpposite.smul_eq_mul_unop] using
      hc a.unop (by simpa [f, MulOpposite.smul_eq_mul_unop] using h)
  have hrange : LinearMap.range f = Submodule.span Rᵐᵒᵖ {c * g} := by
    simp [f, LinearMap.range_comp, Submodule.map_span]
  exact .of_equiv' ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hrange))

/-- For an idempotent `e` of a ring `R`, the left-module quotient `R ⧸ (e)` is projective: it is
linearly isomorphic to the principal left ideal `R(1 - e)`. -/
theorem Module.Projective.quotient_span_singleton_of_isIdempotentElem {R : Type*} [Ring R]
    {e : R} (he : IsIdempotentElem e) : Module.Projective R (R ⧸ Ideal.span {e}) :=
  have := he.one_sub.projective_span_singleton
  Module.Projective.of_equiv
    (he.one_sub.spanSingletonEquivQuotientOneSub.trans
      (Submodule.quotEquivOfEq _ _ (by rw [sub_sub_cancel])))
