/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.RingTheory.Derivation.Basic

/-!
# The `p`-curvature of a flat connection

Katz's structure theorem for the `p`-curvature `ψ(D) = (∇_D)^p - ∇_{D^[p]}` of a connection that
is flat in the bracket form (`TauCeti.ModuleConnection.IsFlat`).

* `TauCeti.ModuleConnection.IsFlat.pCurvature_add`: `ψ` is additive in the derivation. Jacobson's
  formula expands both `(∇_D + ∇_E)^p` in `Module.End R M` and `(D + E)^[p]` among derivations
  with the correction term `Λ_p`, and a flat connection carries `Λ_p(D, E)` to `Λ_p(∇_D, ∇_E)`.
  Together with the `p`-linearity `TauCeti.ModuleConnection.pCurvature_smul`, this makes `ψ`
  a `p`-linear map from derivations to `A`-linear endomorphisms.
* `TauCeti.ModuleConnection.IsFlat.commute_pCurvature_evalDerivation` and
  `TauCeti.ModuleConnection.IsFlat.commute_pCurvature_evalDerivation_pPow`: `ψ(D)` commutes
  with `∇_D` and with `∇_{D^[p]}`.
* `TauCeti.ModuleConnection.IsFlat.pCurvature_eq_sum_liftKaehlerDifferential_smul`: for a finite
  basis of `Ω[A⁄R]`, `ψ(D)` is a combination of the `p`-curvatures along the dual derivations.
* `TauCeti.ModuleConnection.IsFlat.pCurvature_eq_sum_smul`: if `Ω[A⁄R]` has a finite basis of
  exact differentials `ds_i`, with dual derivations `∂_i`, then
  `ψ(D) = ∑ i, D(s_i)^p • ψ(∂_i)`, where `ψ(∂_i) = (∇_{∂_i})^p`
  (`TauCeti.ModuleConnection.pCurvature_dualDerivation_restrictScalars`).
* `TauCeti.ModuleConnection.IsFlat.commute_pCurvature` and
  `TauCeti.ModuleConnection.IsFlat.commute_evalDerivation_pCurvature`: in such coordinates the
  values of `ψ` commute with each other and are horizontal, `⁅∇_E, ψ(D)⁆ = 0`.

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
    have hM (m : M) : p • m = 0 := by
      rw [← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]
    let := RestrictedLieAlgebra.ofModuleEnd R M p hM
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

/-- For a flat connection, the `p`-curvature `ψ(D)` commutes with `∇_D` (Katz, (5.2.1)). -/
theorem IsFlat.commute_pCurvature_evalDerivation (hc : c.IsFlat) (D : Derivation R A A) :
    Commute ((c.pCurvature p D).restrictScalars R) (c.evalDerivation D) := by
  rw [pCurvature_restrictScalars]
  exact ((Commute.refl _).pow_left p).sub_left (hc.commute_evalDerivation_pPow p D).symm

/-- For a flat connection, the `p`-curvature `ψ(D)` commutes with `∇_{D^[p]}` (Katz, (5.2.1)). -/
theorem IsFlat.commute_pCurvature_evalDerivation_pPow (hc : c.IsFlat) (D : Derivation R A A) :
    Commute ((c.pCurvature p D).restrictScalars R) (c.evalDerivation (D.pPow p)) := by
  rw [pCurvature_restrictScalars]
  exact ((hc.commute_evalDerivation_pPow p D).pow_left p).sub_left (Commute.refl _)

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

/-- The `p`-curvatures of a flat connection along two coordinate derivations commute. -/
theorem IsFlat.commute_pCurvature_dualDerivation (hc : c.IsFlat) (i j : ι) :
    Commute (c.pCurvature p (b.dualDerivation i)) (c.pCurvature p (b.dualDerivation j)) := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : Fact p.Prime := ⟨hp⟩
    apply LinearMap.restrictScalars_injective R
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.restrictScalars_comp,
      LinearMap.restrictScalars_comp, pCurvature_dualDerivation_restrictScalars c hs,
      pCurvature_dualDerivation_restrictScalars c hs]
    exact ((hc.commute_evalDerivation_of_lie_eq_zero
      (Module.Basis.lie_dualDerivation_eq_zero hs i j)).pow_pow p p).eq

/-- **The values of the `p`-curvature commute** (Katz, (5.2.2)). If `Ω[A⁄R]` has a finite basis of
exact differentials, the `p`-curvatures of a flat connection along any two derivations commute. -/
theorem IsFlat.commute_pCurvature [Finite ι] (hc : c.IsFlat) (D E : Derivation R A A) :
    Commute (c.pCurvature p D) (c.pCurvature p E) := by
  cases nonempty_fintype ι
  rw [hc.pCurvature_eq_sum_smul hs p D, hc.pCurvature_eq_sum_smul hs p E]
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    ((hc.commute_pCurvature_dualDerivation hs p i j).smul_left _).smul_right _

/-- The `p`-curvature of a flat connection along a coordinate derivation is horizontal. -/
theorem IsFlat.commute_evalDerivation_pCurvature_dualDerivation [Finite ι] (hc : c.IsFlat)
    (E : Derivation R A A) (i : ι) :
    Commute (c.evalDerivation E) ((c.pCurvature p (b.dualDerivation i)).restrictScalars R) := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : Fact p.Prime := ⟨hp⟩
    cases nonempty_fintype ι
    have hj (j : ι) : Commute (c.evalDerivation (b.dualDerivation j))
        ((c.pCurvature p (b.dualDerivation i)).restrictScalars R) := by
      rw [pCurvature_dualDerivation_restrictScalars c hs]
      exact (hc.commute_evalDerivation_of_lie_eq_zero
        (Module.Basis.lie_dualDerivation_eq_zero hs j i)).pow_right p
    -- Write `∇_E = ∑ j, E (s j) • ∇_{∂_j}`; the `A`-linear `ψ(∂_i)` commutes with each term.
    rw [← Module.Basis.sum_smul_dualDerivation hs E, map_sum]
    refine Commute.sum_left _ _ _ fun j _ ↦ ?_
    ext m
    have h := congr($((hj j).eq) m)
    simp only [mul_apply_eq_comp, LinearMap.restrictScalars_apply] at h
    simp only [mul_apply_eq_comp, map_smul, LinearMap.smul_apply,
      LinearMap.restrictScalars_apply, h]

/-- **The `p`-curvature is horizontal** (Katz, (5.2.3)). If `Ω[A⁄R]` has a finite basis of exact
differentials, the `p`-curvature `ψ(D)` of a flat connection commutes with every covariant
derivative `∇_E`. -/
theorem IsFlat.commute_evalDerivation_pCurvature [Finite ι] (hc : c.IsFlat)
    (D E : Derivation R A A) :
    Commute (c.evalDerivation E) ((c.pCurvature p D).restrictScalars R) := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · cases nonempty_fintype ι
    -- With `ψ(D) = ∑ i, D (s i) ^ p • ψ(∂_i)`, the scalars `D (s i) ^ p` are killed by `E`.
    ext m
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, hc.pCurvature_eq_sum_smul hs p D]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, c.evalDerivation_leibniz,
      E.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p), zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (D (s i) ^ p • ·) ?_
    exact congr($((hc.commute_evalDerivation_pCurvature_dualDerivation hs p E i).eq) m)

end Coordinates

end TauCeti.ModuleConnection
