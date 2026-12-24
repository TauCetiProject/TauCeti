/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Action
public import TauCeti.RingTheory.Perfectoid.BDeRham.Filtration

/-!
# `B_dR` as an algebra over `A_inf`

Let `R` be a `p`-adically complete commutative ring in which `p` is not a unit, and let
`A_inf = W(R♭)`. The ring `B_dR = BDeRham R p` is an algebra over `A_inf` through
`A_inf → B_dR⁺ → B_dR`, and hence over `ℤ_[p]`. These structures let one speak of `A_inf`-linear
maps into `B_dR`, such as the period pairings with values in `B_dR` of integral `p`-adic Hodge
theory. When a group `G` acts on `R`, its action on `B_dR` is semilinear over its action on `A_inf`
and is `ℤ_[p]`-linear, and the Frobenius-shifted maps `ι_a = φ ^ (-a) : A_inf → B_dR`
(`TauCeti.shiftedToBDeRham`) are `G`-equivariant.

The algebra structures are scoped instances in `BDeRham`, built on the `ℤ_[p]`-algebra structure of
`A_inf`, which is scoped in `TauCeti.Perfectoid.ACris`; files using them open both scopes.

## Main definitions

* `BDeRham.instAlgebraAinf`, `BDeRham.instAlgebraPadicInt`: `B_dR` as an algebra over `A_inf` and
  over `ℤ_[p]`.

## Main statements

* `BDeRham.smul_algebraMap_ainf`: the structure map `A_inf → B_dR` is equivariant.
* `BDeRham.smul_ainf_smul`, `BDeRham.smul_padicInt_smul`: `g (a b) = g(a) g(b)` for `a ∈ A_inf` and
  `b ∈ B_dR`, and `g (z b) = z g(b)` for `z ∈ ℤ_[p]`.
* `Submodule.ainf_smul_mem`: a `B_dR⁺`-submodule of `B_dR` is stable under `A_inf`.
* `TauCeti.shiftedToBDeRham_eq_algebraMap`, `TauCeti.smul_shiftedToBDeRham`: `ι_a` is `φ ^ (-a)`
  followed by the structure map `A_inf → B_dR`, and it is equivariant.

## Provenance

Adapted from `src/Lib/PadicHodge/Kisin/Modules.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean,
where the ring is `𝓞_ℂ_[p]` and the group is the absolute Galois group of `ℚ_p`.
-/

public section

open scoped TauCeti.Perfectoid.ACris

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

namespace BDeRham

/-- `B_dR` is an `A_inf`-algebra, through `A_inf → B_dR⁺ → B_dR`. -/
noncomputable scoped instance instAlgebraAinf :
    Algebra (WittVector p (PreTilt R p)) (BDeRham R p) :=
  ((algebraMap (BDeRhamPlus R p) (BDeRham R p)).comp (TauCeti.toBDeRhamPlus R p)).toAlgebra

/-- `B_dR` is a `ℤ_[p]`-algebra, through `A_inf`. -/
noncomputable scoped instance instAlgebraPadicInt : Algebra ℤ_[p] (BDeRham R p) :=
  ((algebraMap (WittVector p (PreTilt R p)) (BDeRham R p)).comp
    (algebraMap ℤ_[p] (WittVector p (PreTilt R p)))).toAlgebra

scoped instance instIsScalarTowerPadicIntAinf :
    IsScalarTower ℤ_[p] (WittVector p (PreTilt R p)) (BDeRham R p) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The structure map `A_inf → B_dR` is the composite `A_inf → B_dR⁺ → B_dR`. -/
theorem algebraMap_ainf_apply (r : WittVector p (PreTilt R p)) :
    algebraMap (WittVector p (PreTilt R p)) (BDeRham R p) r =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) (TauCeti.toBDeRhamPlus R p r) := by
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]

section Action

variable {G : Type*} [Group G] [MulSemiringAction G R]

/-- The structure map `A_inf → B_dR` is equivariant. -/
@[simp]
theorem smul_algebraMap_ainf (g : G) (r : WittVector p (PreTilt R p)) :
    g • algebraMap (WittVector p (PreTilt R p)) (BDeRham R p) r =
      algebraMap (WittVector p (PreTilt R p)) (BDeRham R p) (g • r) := by
  rw [algebraMap_ainf_apply, algebraMap_ainf_apply, smul_algebraMap_eq_algebraMap_smul,
    BDeRhamPlus.smul_toBDeRhamPlus]

/-- The action on `B_dR` is semilinear over the action on `A_inf`: `g (a b) = g(a) g(b)` for
`a ∈ A_inf` and `b ∈ B_dR`. -/
theorem smul_ainf_smul (g : G) (a : WittVector p (PreTilt R p)) (b : BDeRham R p) :
    g • (a • b) = (g • a) • (g • b) := by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap_ainf]

/-- The action on `B_dR` is `ℤ_[p]`-linear. -/
theorem smul_padicInt_smul (g : G) (z : ℤ_[p]) (b : BDeRham R p) :
    g • (z • b) = z • (g • b) := by
  rw [← algebraMap_smul (WittVector p (PreTilt R p)) z b, smul_ainf_smul,
    ← algebraMap_smul (WittVector p (PreTilt R p)) z (g • b), RingHom.algebraMap_toAlgebra,
    WittVector.smul_def, TauCeti.WittVector.map_padicIntHom]

end Action

end BDeRham

open scoped BDeRham

/-- A `B_dR⁺`-submodule of `B_dR` is stable under `A_inf`. -/
theorem Submodule.ainf_smul_mem (W : Submodule (BDeRhamPlus R p) (BDeRham R p))
    (r : WittVector p (PreTilt R p)) {b : BDeRham R p} (hb : b ∈ W) : r • b ∈ W := by
  rw [Algebra.smul_def, BDeRham.algebraMap_ainf_apply, ← Algebra.smul_def]
  exact W.smul_mem _ hb

namespace TauCeti

/-- `ι_a : A_inf → B_dR` is `φ ^ (-a)` followed by the structure map `A_inf → B_dR`. -/
theorem shiftedToBDeRham_eq_algebraMap (a : ℕ) (r : WittVector p (PreTilt R p)) :
    shiftedToBDeRham R p a r = algebraMap (WittVector p (PreTilt R p)) (BDeRham R p)
      ((WittVector.frobeniusEquiv p (PreTilt R p) ^ a).symm r) := by
  rw [shiftedToBDeRham_apply, shiftedToBDeRhamPlus_apply, BDeRham.algebraMap_ainf_apply]

/-- `ι_a : A_inf → B_dR`, that is `φ ^ (-a)` followed by `A_inf → B_dR`, is equivariant. -/
@[simp]
theorem smul_shiftedToBDeRham {G : Type*} [Group G] [MulSemiringAction G R] (g : G) (a : ℕ)
    (r : WittVector p (PreTilt R p)) :
    g • shiftedToBDeRham R p a r = shiftedToBDeRham R p a (g • r) := by
  rw [shiftedToBDeRham_eq_algebraMap, shiftedToBDeRham_eq_algebraMap,
    BDeRham.smul_algebraMap_ainf, WittVector.frobeniusEquiv_pow_symm_smul]

end TauCeti
