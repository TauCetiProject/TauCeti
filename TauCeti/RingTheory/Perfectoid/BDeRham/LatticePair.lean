/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.LatticePair.Dual
public import TauCeti.RingTheory.Perfectoid.BDeRham.Ainf
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Étale and de Rham lattice pairs

Let `C` be an algebraically closed field of characteristic zero with a `p`-adically complete
valuation subring `R` in which `p` is not a unit, for instance `C = ℂ_p`. This file specializes
lattice pairs (`TauCeti.LatticePair`) to `ℤ_p`, `B_dR⁺ = BDeRhamPlus R p` and
`B_dR = BDeRham R p`: a pair `(T, Ξ)` consists of a finite free `ℤ_p`-module `T` and a finite free
`B_dR⁺`-submodule `Ξ` of `B_dR ⊗ T` spanning it over `B_dR`, and a morphism is a `ℤ_p`-linear map
whose `B_dR`-linear extension carries `Ξ` into `Ξ'`. By a theorem of Fargues these pairs are
equivalent to finite free Breuil–Kisin–Fargues modules over `A_inf`; that equivalence is not
proved here.

Let `ξ` be a generator of the kernel of `θ : B_dR⁺ → C`, that is, a uniformizer of `B_dR⁺`. Every
`Ξ` lies between `ξⁿ` and `ξ⁻ⁿ` times the standard lattice `B_dR⁺ ⊗ T`, and `(ℤ_p, ξ⁻¹ B_dR⁺)` is
not isomorphic to the standard pair `(ℤ_p, B_dR⁺)`. Under `B_dR ⊗ ℤ_p ≃ B_dR` the lattice
`ξⁿ B_dR⁺` is the step `Filⁿ` of the de Rham filtration.

## Main definitions

* `BDeRham.instAlgebraPadicIntPlus`, `BDeRham.instIsScalarTowerPadicIntPlus`: `B_dR⁺` as a
  `ℤ_[p]`-algebra, compatibly with `B_dR`.
* `BDeRham.instIsFractionRing`: `B_dR` is the fraction field of `B_dR⁺`, as an instance.
* `TauCeti.BDeRhamLatticePair p R`: the category of pairs `(T, Ξ)`. For `T : Type` it is a rigid
  symmetric monoidal category, by the instances for `TauCeti.LatticePair`.

## Main results

* `TauCeti.irreducible_iff_ker_fontaineThetaBDeRhamPlus_eq_span`: the uniformizers of `B_dR⁺` are
  the generators of the kernel of `θ`.
* `TauCeti.BDeRhamLatticePair.exists_zpow_smul_standardLattice_le`: every lattice lies between
  `ξⁿ` and `ξ⁻ⁿ` times the standard one.
* `TauCeti.BDeRhamLatticePair.isEmpty_iso_line_inv`: `(ℤ_p, ξ⁻¹ B_dR⁺)` is nonstandard.
* `TauCeti.BDeRhamLatticePair.map_rid_lattice_line`: the lattice `ξⁿ B_dR⁺` is `Filⁿ`.
* `TauCeti.BDeRhamLatticePair.not_isFullLattice_bot`: for `T = ℤ_p`, zero is not a lattice.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Theorem 4.28, <https://arxiv.org/abs/1602.03148>.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), Proposition 12.4.6 and Theorem 14.1.1.
-/

public section

open CategoryTheory TensorProduct
open Ideal (span)
open scoped Pointwise BDeRham TauCeti.Perfectoid.ACris

universe u

namespace BDeRham

section Algebra

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

/-- `B_dR⁺` is a `ℤ_[p]`-algebra, through `A_inf`. -/
noncomputable scoped instance instAlgebraPadicIntPlus : Algebra ℤ_[p] (BDeRhamPlus R p) :=
  ((TauCeti.toBDeRhamPlus R p).comp
    (algebraMap ℤ_[p] (WittVector p (PreTilt R p)))).toAlgebra

/-- The `ℤ_[p]`-algebra structures of `B_dR⁺` and `B_dR` are compatible. -/
scoped instance instIsScalarTowerPadicIntPlus :
    IsScalarTower ℤ_[p] (BDeRhamPlus R p) (BDeRham R p) :=
  .of_algebraMap_eq fun _ ↦ rfl

end Algebra

/-- `B_dR` is the fraction field of `B_dR⁺`. -/
scoped instance instIsFractionRing {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C]
    [IsAlgClosed C] {R : ValuationSubring C} [Fact ¬IsUnit (p : R)]
    [IsAdicComplete (span {(p : R)}) R] : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
  TauCeti.bDeRham_isFractionRing p C R

end BDeRham

namespace TauCeti

/-- The category of pairs `(T, Ξ)` of a finite free `ℤ_p`-module `T` and a finite free
`B_dR⁺`-lattice `Ξ` in `B_dR ⊗ T`. -/
abbrev BDeRhamLatticePair (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Fact ¬IsUnit (p : R)]
    [IsAdicComplete (span {(p : R)}) R] :=
  LatticePair.{u} ℤ_[p] (BDeRhamPlus R p) (BDeRham R p)

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The uniformizers of `B_dR⁺` are the generators of the kernel of `θ`. -/
theorem irreducible_iff_ker_fontaineThetaBDeRhamPlus_eq_span {ξ : BDeRhamPlus R p} :
    Irreducible ξ ↔ RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {ξ} := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
    maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R]

namespace BDeRhamLatticePair

variable {ξ : BDeRhamPlus R p} {u : (BDeRham R p)ˣ}

/-- **Every lattice lies between multiples of the standard lattice.** For a generator `ξ` of the
kernel of `θ` on `B_dR⁺`, regarded as a unit `u` of `B_dR`, the lattice of a pair `(T, Ξ)`
satisfies `ξⁿ (B_dR⁺ ⊗ T) ⊆ Ξ ⊆ ξ⁻ⁿ (B_dR⁺ ⊗ T)` for some `n`. -/
theorem exists_zpow_smul_standardLattice_le
    (hξ : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {ξ})
    (hu : (u : BDeRham R p) = algebraMap (BDeRhamPlus R p) (BDeRham R p) ξ)
    (X : BDeRhamLatticePair.{u} p R) :
    ∃ n : ℕ,
      u ^ (n : ℤ) • LatticePair.standardLattice ℤ_[p] (BDeRhamPlus R p) (BDeRham R p) X ≤
          X.lattice ∧
        X.lattice ≤
          u ^ (-n : ℤ) • LatticePair.standardLattice ℤ_[p] (BDeRhamPlus R p) (BDeRham R p) X :=
  have : IsLocalization.Away ξ (BDeRham R p) :=
    (irreducible_iff_ker_fontaineThetaBDeRhamPlus_eq_span.2 hξ).isLocalizationAway_fractionRing
  LatticePair.exists_zpow_smul_standardLattice_le ξ hu X

/-- **A nonstandard pair.** For a generator `ξ` of the kernel of `θ` on `B_dR⁺`, regarded as a unit
`u` of `B_dR`, the pair `(ℤ_p, ξ⁻¹ B_dR⁺)` is not isomorphic to the standard pair
`(ℤ_p, B_dR⁺)`. -/
theorem isEmpty_iso_line_inv
    (hξ : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {ξ})
    (hu : (u : BDeRham R p) = algebraMap (BDeRhamPlus R p) (BDeRham R p) ξ) :
    IsEmpty (LatticePair.line ℤ_[p] (BDeRhamPlus R p) u⁻¹ ≅
      LatticePair.standard ℤ_[p] (BDeRhamPlus R p) (BDeRham R p) ℤ_[p]) :=
  LatticePair.isEmpty_iso_line_inv _ _
    (irreducible_iff_ker_fontaineThetaBDeRhamPlus_eq_span.2 hξ).not_isUnit hu

/-- Under `B_dR ⊗ ℤ_p ≃ B_dR`, the lattice `ξⁿ B_dR⁺` of the rank-one pair `(ℤ_p, ξⁿ B_dR⁺)` is
the step `Filⁿ` of the de Rham filtration. -/
theorem map_rid_lattice_line
    (hξ : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) ξ)) (n : ℤ) :
    (LatticePair.line ℤ_[p] (BDeRhamPlus R p) (hξ.unit ^ n)).lattice.map
        ((AlgebraTensorModule.rid ℤ_[p] (BDeRham R p) (BDeRham R p)).toLinearMap.restrictScalars
          (BDeRhamPlus R p)) = bDeRhamFil hξ n := by
  ext x
  simp [Submodule.map_span, mem_bDeRhamFil_iff, Submodule.mem_span_singleton, Algebra.smul_def]

/-- For `T = ℤ_p`, the zero submodule of `B_dR ⊗ ℤ_p ≃ B_dR` is not a lattice. -/
theorem not_isFullLattice_bot :
    ¬ (⊥ : Submodule (BDeRhamPlus R p) (BDeRham R p ⊗[ℤ_[p]] ℤ_[p])).IsFullLattice
      (BDeRham R p) :=
  have : Nontrivial (BDeRham R p) :=
    (IsFractionRing.injective (BDeRhamPlus R p) (BDeRham R p)).nontrivial
  LatticePair.not_isFullLattice_bot

end BDeRhamLatticePair

end TauCeti
