/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The units of an integrally closed subring after a change of coefficients

Let `A` be integrally closed in a commutative ring `K`, for instance the ring of integers `𝓞 K`
of a number field `K`, whose units `E = (𝓞 K)ˣ` are the global units. Euler system arguments work
in `O ⊗ Kˣ`, the multiplicative group written additively with coefficients extended to a ring
`O`, and they need the global units there as `O ⊗ E`. This file shows that `O ⊗ Aˣ → O ⊗ Kˣ` is
injective for every commutative ring `O`, so `O ⊗ Aˣ` is a submodule of `O ⊗ Kˣ`, the range of
this map, and an element of that range has a unique preimage in `O ⊗ Aˣ`.

The reason is that the image of `Aˣ` is saturated in `Kˣ`
(`IsIntegrallyClosedIn.exists_units_map_eq_of_zpow_eq`). Hence `Kˣ / Aˣ` is a torsion-free
abelian group, so it is flat over `ℤ`, and tensoring `0 → Aˣ → Kˣ → Kˣ / Aˣ → 0` with `O` keeps
the first map injective. For `O` itself torsion-free (for instance `O = ℤ_p`) this holds without
the saturation, but for `O = ℤ / p` it does not: there `O ⊗ E = E / E^p`, and its map to
`Kˣ / (Kˣ)^p` is injective only because a global unit that is a `p`-th power in `K` is a `p`-th
power of a global unit. The same saturation gives the `p`-adic completion analogue
`IsIntegrallyClosedIn.adicCompletion_map_units_injective`.

## Main results

* `IsIntegrallyClosedIn.baseChange_unitsMap_algebraMap_injective`: for every commutative ring
  `O`, the map `O ⊗ Aˣ → O ⊗ Kˣ` is injective.
-/

public section

open TensorProduct

namespace IsIntegrallyClosedIn

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] [IsIntegrallyClosedIn A K]

/-- **The units of an integrally closed subring stay a subgroup after a change of coefficients.**
If `A` is integrally closed in `K`, then for every commutative ring `O` the map
`O ⊗ Aˣ → O ⊗ Kˣ` induced by `A → K` is injective. The quotient `Kˣ / Aˣ` is torsion-free
(`IsIntegrallyClosedIn.exists_units_map_eq_of_zpow_eq`), hence flat over `ℤ`. -/
theorem baseChange_unitsMap_algebraMap_injective (O : Type*) [CommRing O] :
    Function.Injective
      ((Units.map (algebraMap A K : A →* K)).toAdditive.toIntLinearMap.baseChange O) := by
  set f := Units.map (algebraMap A K : A →* K)
  set g := f.toAdditive.toIntLinearMap
  have hg (u : Additive Aˣ) : g u = .ofMul (f u.toMul) := by
    rw [AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive, Function.comp_apply,
      Function.comp_apply]
  have hg_inj : Function.Injective g := fun u v h ↦ Additive.toMul.injective <|
    Units.map_injective (IsIntegralClosure.algebraMap_injective A A K)
      (Additive.ofMul.injective ((hg u).symm.trans (h.trans (hg v))))
  -- `Kˣ / Aˣ` is torsion-free, hence flat over `ℤ`
  have : Module.IsTorsionFree ℤ (Additive Kˣ ⧸ LinearMap.range g) := by
    refine Submodule.isTorsionFree_quotient_iff.mpr fun r y hr ⟨x, hx⟩ ↦ ?_
    have hx' : y.toMul ^ r = f x.toMul := by rw [← toMul_zsmul, ← hx, hg, toMul_ofMul]
    obtain ⟨v, hv⟩ := exists_units_map_eq_of_zpow_eq (isRegular_iff_ne_zero.mp hr) hx'
    exact ⟨.ofMul v, by rw [hg, toMul_ofMul, hv, ofMul_toMul]⟩
  rw [LinearMap.baseChange_eq_lTensor]
  exact LinearMap.lTensor_injective_of_exact_of_flat _ (Submodule.mkQ_surjective _) g hg_inj
    (LinearMap.exact_map_mkQ_range g) O

end IsIntegrallyClosedIn
