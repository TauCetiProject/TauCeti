/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.FormalGroup.Module.Height.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.FormalGroup.Rigidity

/-!
# Rigidity of homomorphisms of formal modules

Let `O` be a discrete valuation ring and `R` a local `O`-algebra whose structure map is a local
homomorphism and which is Hausdorff for the topology of its maximal ideal `𝔪`. A homomorphism of
formal `O`-modules over `R` out of a formal module of finite height is determined by its reduction
to the residue field. In particular two homomorphisms between lifts of a formal module of finite
height that agree on the special fibre are equal, so comparisons between deformations of such a
module are unique when they exist.

A homomorphism of formal modules commutes with the action `[π]` of a uniformizer `π`. The linear
coefficient of `[π]` is the image of `π`, which lies in `𝔪`, and finite height says exactly that
the reduction of `[π]` is nonzero. The rigidity of homomorphisms intertwining two endomorphisms
(`TauCeti.FormalGroupHom.eq_of_comp_eq_comp_of_map_residue_eq`) then applies. Its input, that
the residue field of `R` has prime characteristic, follows from finite height: the reduction of
`[π]` has order a power of the residue cardinality `q` of `O`, and this order is at least one,
so the residue field of `O` is finite.

The rigidity of formal group laws through multiplication by `p`
(`TauCeti.FormalGroupHom.eq_of_map_residue_eq`) asks for the underlying law to have finite height.
That fails for formal `O`-modules when the fraction field of `O` has characteristic `p`: over
`O = 𝔽_q⟦t⟧` the element `p` is zero, so `[p] = 0` and the height of the underlying law is
infinite, while the Lubin–Tate module of `t X + X ^ q` has `O`-height one. The statement here
uses `[π]` and covers both characteristics.

## Main results

* `TauCeti.FormalModule.Hom.eq_of_map_residue_eq`: homomorphisms of formal modules out of a
  formal module of finite height are determined by their reductions.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), 49–59, §2.
* E. Viehmann and K. Ziegler, *Formal moduli of formal O_K-modules*, Astérisque 312 (2007),
  57–66, Lemma 2.6.
-/

public section

open IsLocalRing

namespace TauCeti.FormalModule

variable {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing R]
  [IsLocalRing R] [Algebra O R] [IsLocalHom (algebraMap O R)] {F G : FormalGroup R}

/-- A formal module of finite height over a local algebra of a discrete valuation ring `O` has
residue field of prime characteristic: the residue field of `O` is then finite, and its
characteristic passes to the residue field of the algebra. -/
private theorem exists_charP_residueField_of_height_ne_top (ρ : FormalModule O F)
    (hρ : ρ.height ≠ ⊤) : ∃ p : ℕ, p.Prime ∧ CharP (ResidueField R) p := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hρ
  have hord := (ρ.height_eq_natCast_iff hπ).mp hh.symm
  have h1 : 1 ≤ h := by exact_mod_cast hh ▸ ρ.one_le_height
  -- With an infinite residue field the residue cardinality is zero, so the reduction of `[π]`
  -- would have order `0 ^ h = 0`, which its zero constant coefficient rules out.
  have : Finite (ResidueField O) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    rw [Nat.card_eq_zero_of_infinite, zero_pow (by omega), Nat.cast_zero] at hord
    exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr
      (ρ.specialFiber.act π).zero_constantCoeff hord
  exact ⟨ringChar (ResidueField O), CharP.char_is_prime (ResidueField O) _,
    charP_of_injective_ringHom (ResidueField.map (algebraMap O R)).injective _⟩

variable [IsHausdorff (maximalIdeal R) R] {ρ : FormalModule O F} {τ : FormalModule O G}

/-- **Rigidity of homomorphisms of formal modules.** Let `O` be a discrete valuation ring and `R`
an `𝔪`-adically Hausdorff local `O`-algebra with local structure map. A homomorphism of formal
`O`-modules over `R` out of a formal module of finite height is determined by its reduction to
the residue field. -/
theorem Hom.eq_of_map_residue_eq (f g : ρ.Hom τ) (hρ : ρ.height ≠ ⊤)
    (hfg : f.toPowerSeries.map (residue R) = g.toPowerSeries.map (residue R)) : f = g := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, hp, _⟩ := ρ.exists_charP_residueField_of_height_ne_top hρ
  have : Fact p.Prime := ⟨hp⟩
  refine Hom.ext (congrArg FormalGroupHom.toPowerSeries
    (f.toFormalGroupHom.eq_of_comp_eq_comp_of_map_residue_eq p g.toFormalGroupHom
      (ρ.act π) (τ.act π) ?_ ?_ (f.comp_act π) (g.comp_act π) hfg))
  · rw [← FormalGroupHom.map_toPowerSeries, ← specialFiber_act]
    exact (ρ.height_eq_top_iff hπ).not.mp hρ
  · rw [coeff_one_act]
    exact map_nonunit _ _ hπ.not_isUnit

end TauCeti.FormalModule
