/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.Algebra.MonoidAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Filtration
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Prod.Basic

/-!
# The power-series coordinate of `ℤ_p[[C × Γ]]`

For a finite discrete group `C` and an infinite procyclic pro-`p` group `Γ` with topological
generator `γ`, so that `Γ ≅ ℤ_p`, the completed group algebra `ℤ_p[[C × Γ]]` is the power-series
ring over the group ring `ℤ_p[C]`:

```text
ℤ_p[C]⟦X⟧ ≃ₐ[ℤ_p] ℤ_p[[C × Γ]],   X ↦ (1, γ) - 1,   c ↦ (c, 1).
```

This is `TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinate`, the composite of three
isomorphisms: `ℤ_p[C]⟦X⟧ ≅ ℤ_p⟦X⟧[C]` (`MonoidAlgebra.powerSeriesAlgEquiv`, `C` finite),
the power-series coordinate `ℤ_p⟦X⟧ ≅ ℤ_p[[Γ]]` of the Iwasawa algebra applied to the
coefficients (`TauCeti.completedGroupAlgebra.powerSeriesCoordinate`), and
`ℤ_p[[Γ]][C] ≅ ℤ_p[[C × Γ]]` (`TauCeti.completedGroupAlgebra.monoidAlgebraProdEquiv`). As for
the procyclic coordinate, it depends on the generator `γ`.

The finite levels of `ℤ_p[[C × Γ]]` are read through the coordinate as well. For an open normal
subgroup `U` of `Γ`, the kernel of the projection to the level `{1} × U` is, through the coordinate,
the set of multiples of `ω_U = (1 + X) ^ |Γ ⧸ U| - 1`
(`TauCeti.completedGroupAlgebra.proj_prodPowerSeriesCoordinate_eq_zero_iff`): the level `{1} × U`
reads the level `U` on each of the `|C|` coefficient series of `ℤ_p[C]⟦X⟧ ≅ ℤ_p⟦X⟧[C]`, where the
procyclic kernel formula of `TauCeti.completedGroupAlgebra.proj_powerSeriesCoordinate_eq_zero_iff`
applies, and `ω_U` has coefficients in `ℤ_p`, so divisibility by it is also read coefficientwise.
Since `ω_U` is central, this is the principal ideal `(ω_U)` of `ℤ_p[C]⟦X⟧`
(`TauCeti.completedGroupAlgebra.ker_proj_comp_prodPowerSeriesCoordinate`), and the kernel of the
level `{1} × U` of `ℤ_p[[C × Γ]]` itself is the principal ideal `((1, γ) ^ |Γ ⧸ U| - 1)`
(`TauCeti.completedGroupAlgebra.ker_proj_bot_prod`). The group `C` need not be commutative.

The case `Γ = ℤ_p`, transported along a topological isomorphism `Γ' ≃ₜ* C × ℤ_p`, is the coordinate
of `TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Prod.PadicIntCoordinate`. For
`p = 2` and `C = C₂ = Multiplicative (ZMod 2)` it is the coordinate over which Labute's argument for
the even-rank Demushkin groups with `q = 2` runs (Labute, §4, p. 122).

## Main definitions

* `TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinate C hΓ hγ`: the isomorphism
  `ℤ_p[C]⟦X⟧ ≃ₐ[ℤ_p] ℤ_p[[C × Γ]]`, with `prodPowerSeriesCoordinate_X` and
  `prodPowerSeriesCoordinate_C_single` as its values on `X` and on the group ring, and
  `prodPowerSeriesCoordinate_symm_of_inl` and `prodPowerSeriesCoordinate_symm_of_inr` as the
  values of its inverse on the group elements `(c, 1)` and `(1, γ)`.

## Main results

* `TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinate_map_singleOneRingHom`: a series with
  coefficients in `ℤ_p` goes to the image along `γ ↦ (1, γ)` of its procyclic coordinate; so
  `c · (1 + X) ^ u` goes to the group element `(c, γ ^ u)`
  (`TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinate_C_single_mul_map_binomialSeries`).
* `TauCeti.completedGroupAlgebra.proj_prodPowerSeriesCoordinate_eq_zero_iff`: a power series over
  `ℤ_p[C]` projects to zero at the level `{1} × U` exactly when `(1 + X) ^ |Γ ⧸ U| - 1` divides it.
* `TauCeti.completedGroupAlgebra.ker_proj_comp_prodPowerSeriesCoordinate`,
  `TauCeti.completedGroupAlgebra.ker_proj_bot_prod`: the
  kernel of the level `{1} × U` is the principal ideal `((1 + X) ^ |Γ ⧸ U| - 1)` of `ℤ_p[C]⟦X⟧`,
  and the principal ideal `((1, γ) ^ |Γ ⧸ U| - 1)` of `ℤ_p[[C × Γ]]`.

## References

* J. P. Labute, *Classification of Demushkin groups*, Canad. J. Math. 19 (1967), Section 4.
-/

public section

open PowerSeries

namespace TauCeti.completedGroupAlgebra

section ProdPowerSeries

variable {p : ℕ} [Fact p.Prime] (C : Type*) [Group C] [TopologicalSpace C] [DiscreteTopology C]
  [Finite C] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [IsMulCommutative Γ] [TotallyDisconnectedSpace Γ] [Infinite Γ] (hΓ : IsProP p Γ) {γ : Γ}
  (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)

/-- **The power-series coordinate of `ℤ_p[[C × Γ]]`.** For a finite discrete group `C` and a
topological generator `γ` of the infinite commutative pro-`p` group `Γ` (so that `Γ ≅ ℤ_p`), the
completed group algebra of `C × Γ` is the power-series ring over the group ring `ℤ_p[C]`, with
`X ↦ (1, γ) - 1` and the group element `c` going to `(c, 1)`. The coordinate depends on `γ`. -/
noncomputable def prodPowerSeriesCoordinate :
    PowerSeries (MonoidAlgebra ℤ_[p] C) ≃ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] (C × Γ) :=
  (MonoidAlgebra.powerSeriesAlgEquiv ℤ_[p] ℤ_[p] C).symm.trans
    ((MonoidAlgebra.mapAlgEquiv ℤ_[p] C (powerSeriesCoordinate hΓ hγ)).trans
      (monoidAlgebraProdEquiv ℤ_[p] C Γ))

/-- The product coordinate collects coefficient series, applies the procyclic coordinate to
each coefficient, and identifies the resulting group algebra with the completed product. -/
theorem prodPowerSeriesCoordinate_def :
    prodPowerSeriesCoordinate C hΓ hγ =
      (MonoidAlgebra.powerSeriesAlgEquiv ℤ_[p] ℤ_[p] C).symm.trans
        ((MonoidAlgebra.mapAlgEquiv ℤ_[p] C (powerSeriesCoordinate hΓ hγ)).trans
          (monoidAlgebraProdEquiv ℤ_[p] C Γ)) :=
  (rfl)

/-- The coordinate sends `X` to `(1, γ) - 1`. -/
@[simp]
theorem prodPowerSeriesCoordinate_X :
    prodPowerSeriesCoordinate C hΓ hγ PowerSeries.X = of ℤ_[p] (C × Γ) (1, γ) - 1 := by
  rw [prodPowerSeriesCoordinate, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    MonoidAlgebra.powerSeriesAlgEquiv_symm_X, MonoidAlgebra.mapAlgEquiv_single,
    powerSeriesCoordinate_X, coe_monoidAlgebraProdEquiv, monoidAlgebraProdHom_single_one, map_sub,
    map_of, map_one, MonoidHom.inr_apply]

/-- The coordinate sends `1 + X` to the group element `(1, γ)`. -/
@[simp]
theorem prodPowerSeriesCoordinate_one_add_X :
    prodPowerSeriesCoordinate C hΓ hγ (1 + PowerSeries.X) = of ℤ_[p] (C × Γ) (1, γ) := by
  rw [map_add, map_one, prodPowerSeriesCoordinate_X, add_sub_cancel]

/-- The coordinate sends the constant `a · c` of the group ring to `a` times the group element
`(c, 1)`. -/
@[simp]
theorem prodPowerSeriesCoordinate_C_single (c : C) (a : ℤ_[p]) :
    prodPowerSeriesCoordinate C hΓ hγ (PowerSeries.C (MonoidAlgebra.single c a)) =
      algebraMap ℤ_[p] (completedGroupAlgebra ℤ_[p] (C × Γ)) a * of ℤ_[p] (C × Γ) (c, 1) := by
  rw [prodPowerSeriesCoordinate, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    MonoidAlgebra.powerSeriesAlgEquiv_symm_C_single, MonoidAlgebra.mapAlgEquiv_single,
    PowerSeries.C_eq_algebraMap, AlgEquiv.commutes, coe_monoidAlgebraProdEquiv,
    monoidAlgebraProdHom_single, AlgHom.commutes]

/-- The coordinate sends the group element `c` of the group ring to the group element `(c, 1)`. -/
theorem prodPowerSeriesCoordinate_C_single_one (c : C) :
    prodPowerSeriesCoordinate C hΓ hγ (PowerSeries.C (MonoidAlgebra.single c 1)) =
      of ℤ_[p] (C × Γ) (c, 1) := by
  rw [prodPowerSeriesCoordinate_C_single, map_one, one_mul]

/-- The inverse coordinate sends the group element `(c, 1)` to the group element `c` of the
group ring. -/
@[simp]
theorem prodPowerSeriesCoordinate_symm_of_inl (c : C) :
    (prodPowerSeriesCoordinate C hΓ hγ).symm (of ℤ_[p] (C × Γ) (c, 1)) =
      PowerSeries.C (MonoidAlgebra.single c 1) :=
  (prodPowerSeriesCoordinate C hΓ hγ).symm_apply_eq.mpr
    (prodPowerSeriesCoordinate_C_single_one C hΓ hγ c).symm

/-- The inverse coordinate sends the group element `(1, γ)` to `1 + X`. -/
@[simp]
theorem prodPowerSeriesCoordinate_symm_of_inr :
    (prodPowerSeriesCoordinate C hΓ hγ).symm (of ℤ_[p] (C × Γ) (1, γ)) = 1 + PowerSeries.X :=
  (prodPowerSeriesCoordinate C hΓ hγ).symm_apply_eq.mpr
    (prodPowerSeriesCoordinate_one_add_X C hΓ hγ).symm

/-- **Series with coefficients in `ℤ_p`.** The coordinate sends a power series over `ℤ_p`, read
in `ℤ_p[C]⟦X⟧` along `ℤ_p → ℤ_p[C]`, to the image along `γ ↦ (1, γ)` of its procyclic
coordinate in `ℤ_p[[Γ]]`. -/
@[simp]
theorem prodPowerSeriesCoordinate_map_singleOneRingHom (φ : PowerSeries ℤ_[p]) :
    prodPowerSeriesCoordinate C hΓ hγ (PowerSeries.map MonoidAlgebra.singleOneRingHom φ) =
      map ℤ_[p] (MonoidHom.inr C Γ) (continuous_inr C Γ) (powerSeriesCoordinate hΓ hγ φ) := by
  simp [prodPowerSeriesCoordinate]

/-- **Group elements in the coordinate.** The coordinate sends the product of the group element
`c` of `ℤ_p[C]` with the binomial series `(1 + X) ^ u` to the group element `(c, γ ^ u)`. -/
theorem prodPowerSeriesCoordinate_C_single_mul_map_binomialSeries (c : C) (u : ℤ_[p]) :
    prodPowerSeriesCoordinate C hΓ hγ (PowerSeries.C (MonoidAlgebra.single c 1) *
        PowerSeries.map MonoidAlgebra.singleOneRingHom (PowerSeries.binomialSeries ℤ_[p] u)) =
      of ℤ_[p] (C × Γ) (c, hΓ.padicPow γ u) := by
  simp [powerSeriesCoordinate_binomialSeries, map_of, ← (of ℤ_[p] (C × Γ)).map_mul]

/-- **The finite levels through the coordinate.** For an open normal subgroup `U` of `Γ`, a power
series over `ℤ_p[C]` projects to zero at the level `{1} × U` of `ℤ_p[[C × Γ]]` exactly when
`(1 + X) ^ |Γ ⧸ U| - 1` divides it: the level `{1} × U` reads the level `U` on each of the
coefficient series, where the procyclic kernel formula applies. -/
theorem proj_prodPowerSeriesCoordinate_eq_zero_iff (U : OpenNormalSubgroup Γ)
    (ψ : PowerSeries (MonoidAlgebra ℤ_[p] C)) :
    proj ℤ_[p] (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U)
        (prodPowerSeriesCoordinate C hΓ hγ ψ) = 0 ↔
      (1 + PowerSeries.X) ^ Nat.card (Γ ⧸ U.toSubgroup) - 1 ∣ ψ := by
  -- The divisor has coefficients in `ℤ_p`, so divisibility by it is read on the coefficient
  -- series at the elements of `C`.
  have hω : ((1 + PowerSeries.X) ^ Nat.card (Γ ⧸ U.toSubgroup) - 1 :
      PowerSeries (MonoidAlgebra ℤ_[p] C)) =
        PowerSeries.map MonoidAlgebra.singleOneRingHom
          ((1 + PowerSeries.X) ^ Nat.card (Γ ⧸ U.toSubgroup) - 1 : PowerSeries ℤ_[p]) := by
    rw [map_sub, map_pow, map_add, map_one, PowerSeries.map_X]
  rw [hω, MonoidAlgebra.map_singleOneRingHom_dvd_iff ℤ_[p], prodPowerSeriesCoordinate,
    AlgEquiv.trans_apply, AlgEquiv.trans_apply, coe_monoidAlgebraProdEquiv]
  set f := (MonoidAlgebra.powerSeriesAlgEquiv ℤ_[p] ℤ_[p] C).symm ψ
  -- At the level `{1} × U`, the coefficient at the class of `(c, δ)` is the coefficient at the
  -- class of `δ` of the level `U` of the coordinate of the coefficient series at `c`.
  have hcoeff (c : C) (δ : Γ) : (proj ℤ_[p] (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U)
      (monoidAlgebraProdHom ℤ_[p] C Γ
        (MonoidAlgebra.mapAlgEquiv ℤ_[p] C (powerSeriesCoordinate hΓ hγ) f))).coeff
          ((c, δ) : (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup) =
        (proj ℤ_[p] Γ U (powerSeriesCoordinate hΓ hγ (f.coeff c))).coeff
          (δ : Γ ⧸ U.toSubgroup) := by
    rw [coeff_proj_monoidAlgebraProdHom]
    simp
  constructor
  · intro h c
    rw [← proj_powerSeriesCoordinate_eq_zero_iff hΓ hγ U]
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_)
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← hcoeff, h]
    simp
  · intro h
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_)
    obtain ⟨⟨c, δ⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hcoeff, (proj_powerSeriesCoordinate_eq_zero_iff hΓ hγ U _).mpr (h c)]
    simp

/-- **The kernel of a finite level of `ℤ_p[C]⟦X⟧ → ℤ_p[[C × Γ]] → ℤ_p[(C × Γ) ⧸ ({1} × U)]`**, for
a finite group `C`, is the principal ideal `((1 + X) ^ |Γ ⧸ U| - 1)`. The group `C` may be
noncommutative, since the generator is central. -/
theorem ker_proj_comp_prodPowerSeriesCoordinate (U : OpenNormalSubgroup Γ) :
    RingHom.ker ((proj ℤ_[p] (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U)).comp
        (prodPowerSeriesCoordinate C hΓ hγ).toAlgHom : PowerSeries (MonoidAlgebra ℤ_[p] C) →+*
          MonoidAlgebra ℤ_[p] ((C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup)) =
      Ideal.span {((1 + PowerSeries.X) ^ Nat.card (Γ ⧸ U.toSubgroup) - 1 :
        PowerSeries (MonoidAlgebra ℤ_[p] C))} := by
  ext ψ
  have hω (φ : PowerSeries (MonoidAlgebra ℤ_[p] C)) :
      Commute φ ((1 + PowerSeries.X) ^ Nat.card (Γ ⧸ U.toSubgroup) - 1) :=
    (((Commute.one_right φ).add_right (PowerSeries.commute_X φ)).pow_right _).sub_right
      (Commute.one_right φ)
  rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    proj_prodPowerSeriesCoordinate_eq_zero_iff, Ideal.mem_span_singleton', dvd_def]
  exact exists_congr fun φ ↦ by rw [(hω φ).eq, eq_comm]

include hΓ hγ in
/-- **The kernel of the level `{1} × U` of `ℤ_p[[C × Γ]]` is principal**, for a finite group `C`
and a topological generator `γ` of `Γ`: it is generated by `(1, γ) ^ |Γ ⧸ U| - 1`. -/
theorem ker_proj_bot_prod (U : OpenNormalSubgroup Γ) :
    RingHom.ker (proj ℤ_[p] (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U) :
        completedGroupAlgebra ℤ_[p] (C × Γ) →+*
          MonoidAlgebra ℤ_[p] ((C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup)) =
      Ideal.span {of ℤ_[p] (C × Γ) (1, γ) ^ Nat.card (Γ ⧸ U.toSubgroup) - 1} := by
  ext x
  obtain ⟨ψ, rfl⟩ := (prodPowerSeriesCoordinate C hΓ hγ).surjective x
  have h := SetLike.ext_iff.mp (ker_proj_comp_prodPowerSeriesCoordinate C hΓ hγ U) ψ
  rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Ideal.mem_span_singleton'] at h
  rw [RingHom.mem_ker, RingHom.coe_coe, h, Ideal.mem_span_singleton',
    (prodPowerSeriesCoordinate C hΓ hγ).surjective.exists]
  simp only [← prodPowerSeriesCoordinate_one_add_X C hΓ hγ, ← map_pow,
    ← map_one (prodPowerSeriesCoordinate C hΓ hγ), ← map_sub, ← map_mul,
    EmbeddingLike.apply_eq_iff_eq]

end ProdPowerSeries

end TauCeti.completedGroupAlgebra
