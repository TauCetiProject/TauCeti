/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.Localization
import TauCeti.RingTheory.Ideal.Free
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.PruferDomain.Localization

/-!
# Flat modules over Prüfer domains

A domain `R` is a Prüfer domain exactly when every torsion-free `R`-module is flat, exactly when
every finitely generated ideal of `R` is flat.

## Main statements

* `Module.Flat.of_isPruferDomain`: a torsion-free module over a Prüfer domain is flat.
* `TauCeti.IsPruferDomain.of_forall_fg_ideal_flat`: if every finitely generated ideal of `R` is
  flat, then `R` is a Prüfer domain.
* `TauCeti.isPruferDomain_tfae_flat`: `R` is a Prüfer domain; every torsion-free `R`-module is
  flat; every finitely generated ideal of `R` is flat.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Proposition VIII-4.4
  (p. 462), Theorem XII-3.2 (p. 692).
-/

public section

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Every torsion-free module over a Prüfer domain is flat. -/
instance _root_.Module.Flat.of_isPruferDomain [IsPruferDomain R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree R M] : Module.Flat R M :=
  -- The localizations of a Prüfer domain at maximal ideals are valuation rings.
  (Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal
    fun _ _ => inferInstance).2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1 ‹_›)

/-- If every finitely generated ideal of `R` is flat, then `R` is a Prüfer domain. -/
theorem IsPruferDomain.of_forall_fg_ideal_flat (h : ∀ I : Ideal R, I.FG → Module.Flat R I) :
    IsPruferDomain R := by
  refine IsPruferDomain.of_valuationRing_localization fun P _ => ?_
  -- The local ring `R_P` is a valuation ring once every finitely generated ideal is principal.
  refine ValuationRing.iff_local_bezout_domain.2 ⟨inferInstance, ⟨fun J hJ => ?_⟩⟩
  classical
  obtain ⟨s, rfl⟩ := hJ
  -- Clearing denominators writes `J` as `I R_P` for a finitely generated ideal `I` of `R`.
  rw [← IsLocalization.map_span_finsetIntegerMultiple P.primeCompl s]
  set I := Ideal.span (IsLocalization.finsetIntegerMultiple P.primeCompl s : Set R)
  have hI : I.FG := Submodule.fg_span (Finset.finite_toSet _)
  have := h I hI
  have := Ideal.flat_map_algebraMap_of_isLocalization P.primeCompl (Localization P.primeCompl) I
  exact Ideal.isPrincipal_of_flat_of_isLocalRing (hI.map _)

variable (R) in
/-- The following are equivalent: `R` is a Prüfer domain; every torsion-free `R`-module (in the
universe of `R`) is flat; every finitely generated ideal of `R` is flat. -/
theorem isPruferDomain_tfae_flat :
    List.TFAE
      [IsPruferDomain R,
        ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M], Module.Flat R M,
        ∀ I : Ideal R, I.FG → Module.Flat R I] := by
  tfae_have 1 → 2 := fun _ _ _ _ _ => inferInstance
  tfae_have 2 → 3 := fun h I _ =>
    -- Without this local instance, instance search for `Module.IsTorsionFree R I` reaches the
    -- heartbeat limit here.
    have : Module.IsTorsionFree R R := ⟨fun _ hr => hr.left⟩
    h I
  tfae_have 3 → 1 := IsPruferDomain.of_forall_fg_ideal_flat
  tfae_finish

end TauCeti
