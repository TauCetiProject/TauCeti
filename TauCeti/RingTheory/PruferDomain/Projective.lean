/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Module.LocalizedModule.Saturation
public import TauCeti.RingTheory.PruferDomain.Basic
import TauCeti.RingTheory.FractionalIdeal.FiniteProjective
import TauCeti.RingTheory.PruferDomain.Flat

/-!
# Projective modules over Prüfer domains

A domain `R` is a Prüfer domain exactly when every finitely generated torsion-free `R`-module is
projective. Over a Prüfer domain this holds for modules in every universe, as an instance; the
converse only needs the ideals of `R` with two generators to be projective, since projective
modules are flat and a domain whose ideals with two generators are flat is a Prüfer domain.

Finite generation cannot be dropped: `ℚ` is a torsion-free `ℤ`-module that is flat but not
projective.

## Main statements

* `TauCeti.projective_of_isPruferDomain`: a finitely generated torsion-free module over a Prüfer
  domain is projective.
* `Submodule.projective_quotient_iff_isClosed_saturation_nonZeroDivisors`: over a Prüfer domain,
  the quotient of a finitely generated module by a submodule is projective exactly when the
  submodule is saturated.
* `Submodule.projective_quotient_comap_restrictScalars`: for a subspace `W` of the localization of a
  finitely generated module `M`, the quotient of `M` by the preimage of `W` is projective.
* `TauCeti.IsPruferDomain.of_forall_projective_span_pair`: if every ideal of `R` with two
  generators is projective, then `R` is a Prüfer domain.
* `TauCeti.isPruferDomain_iff_projective_of_finite_isTorsionFree`: `R` is a Prüfer domain exactly
  when every finitely generated torsion-free `R`-module in the universe of `R` is projective.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Theorems XII-4.1 and
  XII-4.5 (pp. 698–699).
-/

public section

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Every finitely generated torsion-free module over a Prüfer domain is projective, in any
universe. -/
instance (priority := 100) projective_of_isPruferDomain [IsPruferDomain R] {M : Type*}
    [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Module.Projective R M :=
  projective_of_finite_isTorsionFree_of_isUnit_fg_ideals IsPruferDomain.isUnit_coeIdeal M

/-- Over a Prüfer domain, the quotient of a finitely generated module by a submodule `N` is
projective exactly when `N` is saturated, that is, `x ∈ N` if `r • x ∈ N` for some `r ≠ 0`. -/
theorem _root_.Submodule.projective_quotient_iff_isClosed_saturation_nonZeroDivisors
    [IsPruferDomain R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {N : Submodule R M} :
    Module.Projective R (M ⧸ N) ↔ (Submodule.saturation (nonZeroDivisors R)).IsClosed N := by
  rw [Submodule.isClosed_saturation_nonZeroDivisors_iff]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- Let `M` be a finitely generated module over a Prüfer domain `R`, and let `f : M → N` be its
localization at the nonzero elements. The quotient of `M` by the preimage of a subspace `W` of `N`
is projective. -/
theorem _root_.Submodule.projective_quotient_comap_restrictScalars [IsPruferDomain R]
    {K M N : Type*} [CommSemiring K] [Algebra R K] [IsLocalization (nonZeroDivisors R) K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommMonoid N] [Module R N] [Module K N]
    [IsScalarTower R K N] (f : M →ₗ[R] N) [IsLocalizedModule (nonZeroDivisors R) f]
    (W : Submodule K N) : Module.Projective R (M ⧸ (W.restrictScalars R).comap f) :=
  Submodule.projective_quotient_iff_isClosed_saturation_nonZeroDivisors.2
    (Submodule.isClosed_saturation_comap K _ f W)

/-- If every ideal of `R` with two generators is projective, then `R` is a Prüfer domain. -/
theorem IsPruferDomain.of_forall_projective_span_pair
    (h : ∀ a b : R, Module.Projective R (Ideal.span ({a, b} : Set R))) : IsPruferDomain R :=
  IsPruferDomain.of_forall_flat_span_pair fun a b ↦ have := h a b; inferInstance

variable (R) in
/-- A domain `R` is a Prüfer domain if and only if every finitely generated torsion-free
`R`-module in the universe of `R` is projective. -/
theorem isPruferDomain_iff_projective_of_finite_isTorsionFree :
    IsPruferDomain R ↔
      ∀ (M : Type u) [AddCommMonoid M] [Module R M] [Module.Finite R M]
        [Module.IsTorsionFree R M], Module.Projective R M :=
  ⟨fun _ _ _ _ _ _ ↦ inferInstance, fun h ↦ IsPruferDomain.of_forall_projective_span_pair
    fun a b ↦ have : Module.Finite R (Ideal.span ({a, b} : Set R)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_span (Set.toFinite _))
    h _⟩

end TauCeti
