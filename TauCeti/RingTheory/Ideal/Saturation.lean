/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Ideal.Quotient.Saturation
import TauCeti.RingTheory.Localization.Away.Quotient

/-!
# Kernels on principal opens and saturation

Let `x` be a family in a commutative ring `R` whose classes modulo an ideal `I` span a finitely
generated ideal. The kernel of a coefficient map into the product of the localizations of
`R ⧸ I` at the classes of the `x i` is the contraction of the saturation of `I` by the span of `x`
(`Ideal.ker_pi_algebraMap_quotient_away_eq_comap`).
-/

public section

namespace Ideal

variable {R A ι : Type*} [CommRing R] [Semiring A]

/-- The kernel of the coefficient map into a product of localizations of a quotient
is the contraction of the saturation by the span of `x` if its image modulo `I`
is finitely generated. -/
theorem ker_pi_algebraMap_quotient_away_eq_comap (I : Ideal R) (x : ι → R)
    (hx : ((span (Set.range x)).map (Quotient.mk I)).FG) (S : ι → Type*) [∀ i, CommSemiring (S i)]
    [∀ i, Algebra (R ⧸ I) (S i)] [∀ i, IsLocalization.Away (Quotient.mk I (x i)) (S i)]
    (c : A →+* R) :
    RingHom.ker (RingHom.pi fun i ↦
      (algebraMap (R ⧸ I) (S i)).comp
        ((Quotient.mk I).comp c)) =
      (⨆ n : ℕ, I.colon (↑(span (Set.range x) ^ n) : Set R)).comap c := by
  ext a
  rw [Pi.ker_ringHom, Submodule.mem_iInf, mem_comap,
    mem_iSup_colon_pow_span_range_iff_forall_exists_of_fg_map _ _ _ hx]
  refine forall_congr' fun i ↦ ?_
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply,
    algebraMap_quotient_away_mk_eq_zero_iff I (x i)]

end Ideal
