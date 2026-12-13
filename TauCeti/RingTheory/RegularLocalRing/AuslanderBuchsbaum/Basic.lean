/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Mathlib.RingTheory.IntegralDomain
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Auslander–Buchsbaum over a regular local ring

Serre's projective-dimension bound and `TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim`
specialize the Auslander–Buchsbaum formula to
`ModuleCat.projectiveDimension_add_depth_eq_ringKrullDim`.
Consequently, `ModuleCat.projectiveDimension_lt_ringKrullDim_iff_depth_ne_zero` characterizes
modules of positive depth. With finite residue field,
`TauCeti.projectiveDimension_lt_ringKrullDim_iff_forall_finite_eq_bot` compares the same
bound with the absence of nonzero finite submodules, using
`Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes`.
-/

public section

open CategoryTheory

universe u v

/-- Over a regular local ring, the Auslander–Buchsbaum formula for a nonzero finitely generated
module identifies projective dimension plus depth with the Krull dimension of the ring.
See Stacks, Proposition 10.111.1 (090V). -/
theorem ModuleCat.projectiveDimension_add_depth_eq_ringKrullDim {R : Type u}
    [CommRing R] [IsRegularLocalRing R] [Small.{v} R] (M : ModuleCat.{v} R)
    [Module.Finite R M] [Nontrivial M] :
    projectiveDimension M + (IsLocalRing.depth M : WithBot ℕ∞) = ringKrullDim R :=
  (M.projectiveDimension_add_depth_eq_depth
    (M.projectiveDimension_le_ringKrullDim.trans_lt ringKrullDim_lt_top).ne).trans
    TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim

/-- A finitely generated module over a regular local ring has projective dimension strictly
below the ring's Krull dimension exactly when it has positive depth. -/
theorem ModuleCat.projectiveDimension_lt_ringKrullDim_iff_depth_ne_zero {R : Type u}
    [CommRing R] [IsRegularLocalRing R] [Small.{v} R] (M : ModuleCat.{v} R)
    [Module.Finite R M] : projectiveDimension M < ringKrullDim R ↔ IsLocalRing.depth M ≠ 0 := by
  cases subsingleton_or_nontrivial M
  · rw [(projectiveDimension_eq_bot_iff _).mpr (ModuleCat.isZero_of_subsingleton M),
      IsLocalRing.depth_eq_top_of_subsingleton]
    exact iff_of_true ((WithBot.bot_lt_coe (0 : ℕ∞)).trans_le
      ringKrullDim_nonneg_of_nontrivial) ENat.top_ne_zero
  have hpd : projectiveDimension M ≠ ⊥ := fun h ↦
    not_subsingleton M
      (ModuleCat.isZero_iff_subsingleton.mp ((projectiveDimension_eq_bot_iff _).mp h))
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hpd
  have hfin : d ≠ ⊤ := by
    rw [ne_eq, ← WithBot.coe_eq_top, hd]
    exact (M.projectiveDimension_le_ringKrullDim.trans_lt ringKrullDim_lt_top).ne
  rw [← M.projectiveDimension_add_depth_eq_ringKrullDim, ← hd, ← WithBot.coe_add,
    WithBot.coe_lt_coe]
  exact ⟨fun h hz ↦ (by simpa only [hz, add_zero] using h : d < d).false,
    fun h ↦ add_comm (IsLocalRing.depth M) d ▸ ENat.lt_add_left hfin (pos_iff_ne_zero.mpr h)⟩

open IsLocalRing

namespace TauCeti

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]

/-- Over a regular local ring with finite residue field, a finitely generated module has projective
dimension strictly below the Krull dimension exactly when it has no nonzero finite submodule. -/
theorem projectiveDimension_lt_ringKrullDim_iff_forall_finite_eq_bot [IsRegularLocalRing R]
    [Finite (ResidueField R)] [Small.{v} R] [Module R M] [Module.Finite R M] :
    projectiveDimension (ModuleCat.of R M) < ringKrullDim R ↔
      ∀ N : Submodule R M, Finite N → N = ⊥ := by
  rw [ModuleCat.projectiveDimension_lt_ringKrullDim_iff_depth_ne_zero, ne_eq,
    Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes (IsNoetherian.noetherian _)]
  constructor
  · intro h N hN
    by_contra hbot
    have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hbot
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R N
    obtain ⟨hp', f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p N).mp
      (AssociatedPrimes.mem_iff.mp hp)
    have : Finite (R ⧸ p) := Finite.of_injective f hf
    have hmax := eq_maximalIdeal (Ideal.Quotient.maximal_of_isField p
      (Finite.isField_of_domain (R ⧸ p)))
    exact h (hmax ▸ associatedPrimes.subset_of_injective N.injective_subtype hp)
  · intro h hass
    obtain ⟨_, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap (maximalIdeal R) M).mp
      (AssociatedPrimes.mem_iff.mp hass)
    have : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
    have : Finite f.range := Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
    exact (LinearMap.ne_zero_of_injective hf) (LinearMap.range_eq_bot.mp (h _ inferInstance))

end TauCeti
