/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.PruferDomain.Localization

/-!
# Flat modules over Prüfer domains

A domain `R` is a Prüfer domain exactly when every torsion-free `R`-module in the universe of `R`
is flat, exactly when every finitely generated ideal of `R` is flat. The flatness instance for a
Prüfer domain holds for torsion-free modules in every universe.

## Main statements

* `TauCeti.flat_of_isPruferDomain`: a torsion-free module over a Prüfer domain is flat.
* `TauCeti.IsPruferDomain.of_forall_flat_span_pair`: if every ideal of `R` with two generators is
  flat, then `R` is a Prüfer domain.
* `TauCeti.isPruferDomain_tfae_flat`: `R` is a Prüfer domain; every torsion-free `R`-module in the
  universe of `R` is flat; every finitely generated ideal of `R` is flat.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Proposition VIII-4.4
  (p. 462), Theorem XII-3.2 (p. 692).
-/

public section

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Every torsion-free module over a Prüfer domain is flat. Mathlib proves the same for Dedekind
domains with `IsDedekindDomain.flat_iff_torsion_eq_bot` and the flatness instance next to it. -/
instance (priority := 100) flat_of_isPruferDomain [IsPruferDomain R] {M : Type*}
    [AddCommMonoid M] [Module R M] [Module.IsTorsionFree R M] : Module.Flat R M :=
  letI := Module.addCommMonoidToAddCommGroup R (M := M)
  -- The localizations of a Prüfer domain at maximal ideals are valuation rings.
  (Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal
    fun _ _ => inferInstance).2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1 ‹_›)

/-- If every ideal of `R` with two generators is flat, then `R` is a Prüfer domain. -/
theorem IsPruferDomain.of_forall_flat_span_pair
    (h : ∀ a b : R, Module.Flat R (Ideal.span ({a, b} : Set R))) : IsPruferDomain R := by
  refine IsPruferDomain.of_valuationRing_localization fun P _ => ?_
  -- The local ring `R_P` is a valuation ring once every ideal with two generators is principal.
  refine ValuationRing.iff_local_bezout_domain.2
    ⟨inferInstance, IsBezout.iff_span_pair_isPrincipal.2 fun x y => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  -- Clearing denominators writes the ideal as the extension of `(a, b)`.
  have hab : Ideal.span {IsLocalization.mk' (Localization P.primeCompl) a s,
      IsLocalization.mk' (Localization P.primeCompl) b t} =
      (Ideal.span ({a, b} : Set R)).map (algebraMap R (Localization P.primeCompl)) := by
    rw [Ideal.map_span, Set.image_pair]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;>
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    · simp only [IsLocalization.mk'_mem_iff]
      exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩
    · exact ⟨(IsLocalization.mk'_mem_iff (y := s)).1 (Ideal.subset_span (by simp)),
        (IsLocalization.mk'_mem_iff (y := t)).1 (Ideal.subset_span (by simp))⟩
  rw [hab]
  have := h a b
  -- Mathlib's `Algebra.idealMap_isLocalizedModule` makes the extended ideal a localization of
  -- `(a, b)`, so `Module.Flat.of_isLocalizedModule` gives its flatness.
  have := Module.Flat.of_isLocalizedModule (Localization P.primeCompl) P.primeCompl
    (Algebra.idealMap (Localization P.primeCompl) (Ideal.span ({a, b} : Set R)))
  have hfg : (Ideal.span ({a, b} : Set R)).FG := Submodule.fg_span (Set.toFinite _)
  exact (hfg.map _).isPrincipal_of_flat_of_isLocalRing

variable (R) in
/-- The following are equivalent: `R` is a Prüfer domain; every torsion-free `R`-module in the
universe of `R` is flat; every finitely generated ideal of `R` is flat. -/
theorem isPruferDomain_tfae_flat :
    List.TFAE
      [IsPruferDomain R,
        ∀ (M : Type u) [AddCommMonoid M] [Module R M] [Module.IsTorsionFree R M], Module.Flat R M,
        ∀ I : Ideal R, I.FG → Module.Flat R I] := by
  tfae_have 1 → 2 := fun _ _ _ _ _ => inferInstance
  tfae_have 2 → 3 := fun h I _ => @h I _ _ (Submodule.instIsTorsionFree I)
  tfae_have 3 → 1 := fun h =>
    IsPruferDomain.of_forall_flat_span_pair fun a b => h _ (Submodule.fg_span (Set.toFinite _))
  tfae_finish

end TauCeti
