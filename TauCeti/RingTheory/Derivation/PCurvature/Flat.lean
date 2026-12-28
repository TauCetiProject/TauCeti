/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Restricted.Basic

/-!
# The `p`-curvature of a flat connection

Katz's structure theorem for the `p`-curvature `ψ(D) = (∇_D)^p - ∇_{D^[p]}` of a connection that
is flat in the bracket form (`TauCeti.ModuleConnection.IsFlat`).

* `TauCeti.ModuleConnection.IsFlat.pCurvature_add`: `ψ` is additive in the derivation. Jacobson's
  formula expands both `(∇_D + ∇_E)^p` in `Module.End R M` and `(D + E)^[p]` among derivations
  with the correction term `Λ_p`, and a flat connection carries `Λ_p(D, E)` to `Λ_p(∇_D, ∇_E)`.
  Together with the `p`-linearity `TauCeti.ModuleConnection.pCurvature_smul`, this makes `ψ`
  a `p`-linear map from derivations to `A`-linear endomorphisms.
* `TauCeti.ModuleConnection.IsFlat.commute_evalDerivation_pCurvature`: the values of `ψ` are
  horizontal, `⁅∇_E, ψ(D)⁆ = 0`. In particular `ψ(D)` commutes with `∇_D` and with `∇_{D^[p]}`.
* `TauCeti.ModuleConnection.IsFlat.commute_pCurvature`: the values of `ψ` commute with each other.
* `TauCeti.ModuleConnection.IsFlat.pCurvature_eq_sum_liftKaehlerDifferential_smul`: for a finite
  basis of `Ω[A⁄R]`, `ψ(D)` is a combination of the `p`-curvatures along the dual derivations.
* `TauCeti.ModuleConnection.IsFlat.pCurvature_eq_sum_smul`: if `Ω[A⁄R]` has a finite basis of
  exact differentials `ds_i`, with dual derivations `∂_i`, then
  `ψ(D) = ∑ i, D(s_i)^p • ψ(∂_i)`, where `ψ(∂_i) = (∇_{∂_i})^p`
  (`TauCeti.ModuleConnection.pCurvature_dualDerivation_restrictScalars`).

Flatness is needed for additivity: on `𝔽_2[x, y]` the connection `d + x dy` is not flat, and
`ψ(∂_x + ∂_y) = x^2 + 1` while `ψ(∂_x) + ψ(∂_y) = x^2`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Proposition 5.2, (5.2.0)–(5.2.8)
  and (5.4.3)–(5.4.4).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}

attribute [local instance 100] LieRing.ofAssociativeRing

section Horizontality

variable (p : ℕ) [ExpChar A p]

/-- **The `p`-curvature is horizontal** (Katz, (5.2.1) and (5.2.3)). For any flat connection `c`,
the `p`-curvature `ψ(D)` commutes with every covariant derivative `∇_E`. -/
theorem IsFlat.commute_evalDerivation_pCurvature (hc : c.IsFlat)
    (D E : Derivation R A A) :
    Commute (c.evalDerivation E) ((c.pCurvature p D).restrictScalars R) := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : Fact p.Prime := ⟨hp⟩
    let := RestrictedLieAlgebra.ofModuleEnd R M p
      (Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p))
    -- `⁅(∇_D)^p, ∇_E⁆ = (ad ∇_D)^p ∇_E = ∇_((ad D)^p E) = ∇_⁅D^[p], E⁆`.
    have hpow : ⁅c.evalDerivation D ^ p, c.evalDerivation E⁆ =
        c.evalDerivation ⁅D.pPow p, E⁆ := by
      have h := hc.evalDerivationLieHom.map_ad_pow D p E
      rw [← Derivation.ad_pPow p D, LieAlgebra.ad_apply, hc.evalDerivationLieHom_apply,
        hc.evalDerivationLieHom_apply, hc.evalDerivationLieHom_apply,
        ← RestrictedLieAlgebra.pMap_lie (R := R) (p := p),
        RestrictedLieAlgebra.ofModuleEnd_pMap] at h
      exact h.symm
    rw [commute_iff_lie_eq, ← lie_skew, pCurvature_restrictScalars, sub_lie, hpow,
      hc.evalDerivation_lie, sub_self, neg_zero]

/-- **The values of the `p`-curvature commute** (Katz, (5.2.2)): the `p`-curvatures of a flat
connection along any two derivations commute. -/
theorem IsFlat.commute_pCurvature (hc : c.IsFlat) (D E : Derivation R A A) :
    Commute (c.pCurvature p D) (c.pCurvature p E) := by
  -- `ψ(D)` commutes with `∇_E` and `∇_{E^[p]}`, hence with `ψ(E) = (∇_E)^p - ∇_{E^[p]}`.
  have h : Commute ((c.pCurvature p E).restrictScalars R)
      ((c.pCurvature p D).restrictScalars R) := by
    rw [pCurvature_restrictScalars (p := p) (D := E)]
    exact ((hc.commute_evalDerivation_pCurvature p D E).pow_left p).sub_left
      (hc.commute_evalDerivation_pCurvature p D (E.pPow p))
  apply LinearMap.restrictScalars_injective R
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.restrictScalars_comp,
    LinearMap.restrictScalars_comp]
  exact h.symm.eq


end Horizontality

section Structure

variable (p : ℕ) [ExpChar A p]

/-- **Katz's additivity** (Katz, Proposition 5.2, (5.2.0)): the `p`-curvature of a flat
connection is additive in the derivation, `ψ(D + E) = ψ(D) + ψ(E)`. -/
theorem IsFlat.pCurvature_add (hc : c.IsFlat) (D E : Derivation R A A) :
    c.pCurvature p (D + E) = c.pCurvature p D + c.pCurvature p E := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · ext m
    simp
  · have : Fact p.Prime := ⟨hp⟩
    let := RestrictedLieAlgebra.ofModuleEnd R M p
      (Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p))
    -- Jacobson's formula in `Module.End R M`, without assuming `M` nontrivial.
    have hJ := RestrictedLieAlgebra.pMap_add (R := R) (p := p) (c.evalDerivation D)
      (c.evalDerivation E)
    simp only [RestrictedLieAlgebra.ofModuleEnd_pMap] at hJ
    apply LinearMap.restrictScalars_injective R
    simp only [pCurvature_restrictScalars, LinearMap.restrictScalars_add, map_add,
      Derivation.pPow_add, hJ, hc.evalDerivation_jacobson]
    abel

/-- The `p`-curvature of a flat connection is additive over finite sums of derivations. -/
theorem IsFlat.pCurvature_sum (hc : c.IsFlat) {ι : Type*} (s : Finset ι)
    (D : ι → Derivation R A A) :
    c.pCurvature p (∑ i ∈ s, D i) = ∑ i ∈ s, c.pCurvature p (D i) :=
  map_sum (AddMonoidHom.mk' (c.pCurvature p) (hc.pCurvature_add p)) D s

/-- For a finite basis `b` of `Ω[A⁄R]`, the `p`-curvature of a flat connection along `D` is the
combination of its values along the dual derivations `∂_i` whose coefficients are the `p`-th powers
of the values at the `b i` of the linear form induced by `D`. -/
theorem IsFlat.pCurvature_eq_sum_liftKaehlerDifferential_smul (hc : c.IsFlat) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι A Ω[A⁄R]) (D : Derivation R A A) :
    c.pCurvature p D =
      ∑ i, D.liftKaehlerDifferential (b i) ^ p • c.pCurvature p (b.dualDerivation i) := by
  conv_lhs => rw [← b.sum_liftKaehlerDifferential_smul_dualDerivation D]
  simp only [hc.pCurvature_sum p, pCurvature_smul]

/-- For a flat connection, `∇_D` commutes with `∇_{D^[p]}` (Katz, (5.2.1)). -/
theorem IsFlat.commute_evalDerivation_pPow (hc : c.IsFlat) (D : Derivation R A A) :
    Commute (c.evalDerivation D) (c.evalDerivation (D.pPow p)) := by
  refine hc.commute_evalDerivation_of_lie_eq_zero ?_
  rw [← lie_skew, ← Derivation.pMap_eq_pPow (R := R) p, RestrictedLieAlgebra.pMap_lie_self,
    neg_zero]

end Structure

/-! ### Coordinates -/

section Coordinates

variable {ι : Type*} {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A}
  (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
include hs

variable (c) in
/-- Along a derivation `∂_i` dual to a basis of exact differentials, the `p`-curvature of any
connection is the `p`-th power of the covariant derivative, since `∂_i^[p] = 0`. -/
theorem pCurvature_dualDerivation_restrictScalars (p : ℕ) [Fact p.Prime] [CharP A p] (i : ι) :
    (c.pCurvature p (b.dualDerivation i)).restrictScalars R =
      c.evalDerivation (b.dualDerivation i) ^ p := by
  rw [pCurvature_restrictScalars, Derivation.pPow_dualDerivation_eq_zero hs, map_zero, sub_zero]

variable (p : ℕ) [ExpChar A p]

/-- **The `p`-curvature in coordinates** (Katz, (5.4.3)–(5.4.4)). If `Ω[A⁄R]` has a finite basis
of exact differentials `ds_i` with dual derivations `∂_i`, the `p`-curvature of a flat connection
is `ψ(D) = ∑ i, D(s_i)^p • ψ(∂_i)`. -/
theorem IsFlat.pCurvature_eq_sum_smul [Fintype ι] (hc : c.IsFlat) (D : Derivation R A A) :
    c.pCurvature p D = ∑ i, D (s i) ^ p • c.pCurvature p (b.dualDerivation i) := by
  simpa only [← hs, Derivation.liftKaehlerDifferential_comp_D] using
    hc.pCurvature_eq_sum_liftKaehlerDifferential_smul p b D

end Coordinates

end TauCeti.ModuleConnection
