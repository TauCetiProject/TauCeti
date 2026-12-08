/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.RepresentationTheory.Smooth.Exponent.Adjoint
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.CyclicSpan
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Eigenvector
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Swap.Sort
import TauCeti.RepresentationTheory.Smooth.Iwahori.UOperatorBijective
import TauCeti.RepresentationTheory.Smooth.UOperator.Eigencharacter
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Sorted pro-`p` Iwahori eigenvectors of unitary representations

Let `K` be a discretely valued field (`Valued K ℤᵐ⁰`) with valuation subring `𝒪`, uniformizer `ϖ`
and finite residue field of cardinality `q`, and let `ρ` be a smooth complex representation of
`GL_N(K)` carrying a `ρ`-invariant anisotropic sesquilinear form `B` (for instance a unitary
representation). Let `x ≠ 0` be fixed by the pro-`p` Iwahori subgroup `I₁`, let the unit diagonal
matrices act on `x` by `τ`, let every permutation matrix whose permutation preserves the values of
`τ` on units act on `x` by a scalar, and let the `I₁`-invariants of the cyclic subrepresentation of
`x` be finite dimensional. Then there are characters `θ i` of `Kˣ` such that

* some pro-`p` Iwahori exponent for `normalizedTorusChar δ θ` does not vanish at `x`,
* `θ i ε = τ (Pi.mulSingle i ε)` for every unit `ε`, and
* for some permutation `σ` the absolute values `‖θ (σ i) ϖ‖` do not increase in `i`, and the cyclic
  subrepresentation of `x` contains a nonzero `I₁`-invariant joint eigenvector of the `U`-operators
  for `normalizedTorusChar δ (θ ∘ σ)`.

## Main definitions and results

* `Valuation.dominantDiagChar`: the restriction of a character of the torus `m → Rˣ` to the
  dominant diagonal submonoid `v.dominantDiagSubmonoid m` of `GL_m(R)`.
* `Representation.exists_antitone_normalizedTorusChar_uOperator_eigenvector`: the statement above.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. J. Haines, R. E. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*,
  arXiv:math/0309168, §1.
* Ported from `New.exists_sorted_isIwahoriEigen_of_diagGL_smul` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` of leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
  descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix WithZero

namespace Valuation

variable {R Γ₀ H : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [MulOneClass H]
  (v : Valuation R Γ₀) {m : Type*} [Fintype m] [DecidableEq m] [Preorder m]

/-- The restriction of a character `χ` of the torus `m → Rˣ` to the dominant diagonal submonoid
`v.dominantDiagSubmonoid m` of `GL_m(R)`, along `TauCeti.diagGL`. -/
noncomputable def dominantDiagChar (χ : (m → Rˣ) →* H) : v.dominantDiagSubmonoid m →* H :=
  (χ.comp (MonoidHom.ofInjective TauCeti.diagGL_injective).symm.toMonoidHom).comp
    (Submonoid.inclusion (fun _ hg ↦
      let ⟨t, _, ht⟩ := v.mem_dominantDiagSubmonoid_iff.mp hg
      ⟨t, ht⟩))

/-- On a dominant diagonal matrix `diagGL t`, `v.dominantDiagChar χ` takes the value `χ t`. -/
@[simp]
theorem dominantDiagChar_diagGL (χ : (m → Rˣ) →* H) {t : m → Rˣ}
    (ht : TauCeti.diagGL t ∈ v.dominantDiagSubmonoid m) :
    v.dominantDiagChar χ ⟨TauCeti.diagGL t, ht⟩ = χ t := by
  rw [dominantDiagChar, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  congr 1
  exact (MonoidHom.ofInjective TauCeti.diagGL_injective).symm_apply_eq.mpr
    (Subtype.ext (MonoidHom.ofInjective_apply TauCeti.diagGL_injective).symm)

end Valuation

namespace Representation

variable {K V : Type*} [Field K] [Valued K ℤᵐ⁰] [AddCommGroup V] [Module ℂ V] {N : ℕ}
  [Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
  {ρ : Representation ℂ (GL (Fin N) K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder ℂ
    ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}

/-- Let `ρ` be a smooth complex representation of `GL_N(K)` with a `ρ`-invariant anisotropic
sesquilinear form `B`, `ϖ` a uniformizer, and `δ` a character of `Kˣ` trivial on units with
`q * δ ϖ = 1`. Let `x ≠ 0` be fixed by `I₁`, let the unit diagonal matrices act on `x` by `τ`, let
every permutation matrix whose permutation preserves `τ` on units act on `x` by a scalar, and let
the `I₁`-invariants of the cyclic subrepresentation of `x` be finite dimensional. Then there are
characters `θ i` of `Kˣ` with `θ i ε = τ (Pi.mulSingle i ε)` for units `ε`, a pro-`p` Iwahori
exponent for `normalizedTorusChar δ θ` not vanishing at `x`, and a permutation `σ` with
`‖θ (σ i) ϖ‖` non-increasing such that the cyclic subrepresentation of `x` contains a nonzero
`I₁`-invariant `y` with `U_t y = normalizedTorusChar δ (θ ∘ σ) t • y` for every dominant diagonal
`t`. -/
theorem exists_antitone_normalizedTorusChar_uOperator_eigenvector
    (δ : Kˣ →* ℂˣ) {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : ℂ) * (δ ϖ : ℂ) = 1)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ g v w, B (ρ g v) (ρ g w) = B v w)
    (hB_aniso : ∀ v, v ≠ 0 → B v v ≠ 0)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hx_ne : x ≠ 0)
    [Module.Finite ℂ ((ρ.cyclicSubrepresentation x).toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    (τ : (Fin N → Kˣ) → ℂ)
    (hτ : ∀ t : Fin N → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (TauCeti.diagGL t) x = τ t • x)
    (hP : ∀ σ : Equiv.Perm (Fin N),
      (∀ (a : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 →
        τ (Pi.mulSingle a ε) = τ (Pi.mulSingle (σ a) ε)) →
      ∃ c : ℂ, ρ (TauCeti.permutationGL σ) x = c • x) :
    ∃ θ : Fin N → Kˣ →* ℂˣ,
      (∃ ℓ : V →ₗ[ℂ] ℂ,
        IsExponent ρ ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N))
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
            ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ))) ℓ ∧ ℓ x ≠ 0) ∧
      (∀ (i : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 → (θ i ε : ℂ) = τ (Pi.mulSingle i ε)) ∧
      ∃ σ : Equiv.Perm (Fin N), Antitone (fun i ↦ ‖(θ (σ i) ϖ : ℂ)‖) ∧
        ∃ y ∈ ρ.cyclicSubrepresentation x, y ≠ 0 ∧ y ∈ invariants (ρ.comp
          ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
          ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N),
            uOperator ρ _ hI t y =
              (Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
                ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ))) t • y := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne (Fin N) 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let W := ρ.cyclicSubrepresentation x
  have : MulArchimedean 𝒪.ValueGroupˣ :=
    (Valued.v (R := K)).mulArchimedean_valueGroup_units_valuationSubring
  have hequiv := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  -- `ϖ` generates the maximal ideal for the valuation of `𝒪`
  have hϖ_lt : 𝒪.valuation (ϖ : K) < 1 := by
    rw [← map_one 𝒪.valuation, ← hequiv.lt_iff_lt, hϖ, map_one]
    exact exp_lt_exp.mpr (by norm_num)
  have hϖ_max : ∀ z : K, 𝒪.valuation z < 1 → 𝒪.valuation z ≤ 𝒪.valuation (ϖ : K) := by
    intro z hz
    rw [← map_one 𝒪.valuation, ← hequiv.lt_iff_lt, map_one] at hz
    rw [← hequiv.le_iff_le, hϖ]
    exact TauCeti.lt_one_iff_le_exp_neg_one.mp hz
  obtain ⟨s, hs, hs_bij⟩ := exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ_lt hϖ_max
  -- a single unit entry gives a diagonal matrix with unit entries
  have hsingle_one (i : Fin N) {ε : Kˣ} (hε : Valued.v (ε : K) = 1) (j : Fin N) :
      Valued.v ((Pi.mulSingle (M := fun _ ↦ Kˣ) i ε j : Kˣ) : K) = 1 := by
    rcases eq_or_ne j i with rfl | h
    · simpa using hε
    · simp [Pi.mulSingle_eq_of_ne h]
  -- a joint eigenvector `y` of all `U_t` in `W`, with eigencharacter `ξ` of the whole torus
  let ι := Fin N × {ε : Kˣ // Valued.v (ε : K) = 1}
  have hsingle (p : ι) : Pi.mulSingle p.1 p.2.val ∈ TauCeti.dominantTorus (Fin N) 𝒪.valuation :=
    (TauCeti.mem_dominantTorus_iff _ _).mpr fun i j _ ↦ by
      dsimp only
      rw [hequiv.eq_one_iff_eq_one.mp (hsingle_one p.1 p.2.property i),
        hequiv.eq_one_iff_eq_one.mp (hsingle_one p.1 p.2.property j)]
  obtain ⟨ξ, y, hyW, -, hy_ne, hy_eig, hy_τ⟩ :=
    ρ.exists_unitHom_jointEigenvector_uOperator_of_apply_eq_smul I₁ hI
      (TauCeti.diagGL.comp (TauCeti.dominantTorus (Fin N) 𝒪.valuation).subtype)
      (fun t t' c hc ↦ by
        obtain ⟨a, b, hcab, ha, hb⟩ := 𝒪.exists_map_iwahoriOne_split hc
        exact ⟨a, b, hcab, ha t ((TauCeti.mem_dominantTorus_iff _ _).mp t.prop),
          hb t' ((TauCeti.mem_dominantTorus_iff _ _).mp t'.prop)⟩)
      _ (𝒪.valuation.dominantTorusAwayMap hs) W
      (fun v _ hvC hv0 ↦ congrArg Subtype.val (hs_bij.injective (a₁ := ⟨v, hvC⟩) (a₂ := 0)
        (Subtype.ext (by simpa [coe_iwahoriUOperatorHom_apply] using hv0))))
      (fun p : ι ↦ ⟨Pi.mulSingle p.1 p.2.val, hsingle p⟩) (fun p ↦ τ (Pi.mulSingle p.1 p.2.val))
      (ρ.mem_cyclicSubrepresentation_self x) hx hx_ne
      (fun p ↦ hτ _ (hsingle_one p.1 p.2.property))
  let θ := (TauCeti.normalizedTorusChar δ).symm ξ
  have hξθ : TauCeti.normalizedTorusChar δ θ = ξ :=
    (TauCeti.normalizedTorusChar δ).apply_symm_apply ξ
  let χ (σ : Equiv.Perm (Fin N)) : 𝒪.valuation.dominantDiagSubmonoid (Fin N) →* ℂ :=
    𝒪.valuation.dominantDiagChar ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ)))
  have hχ (σ : Equiv.Perm (Fin N)) (t : Fin N → Kˣ)
      (ht : Monotone fun i ↦ 𝒪.valuation (t i : K)) :
      χ σ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ σ) t := by
    simp [χ]
  -- `θ i` agrees with `τ` on units
  have hθτ (i : Fin N) (ε : Kˣ) (hε : Valued.v (ε : K) = 1) :
      (θ i ε : ℂ) = τ (Pi.mulSingle i ε) := by
    rw [← hy_τ (i, ⟨ε, hε⟩)]
    simp [θ, hδ_one ε hε]
  have hy_eig' (t : 𝒪.valuation.dominantDiagSubmonoid (Fin N)) :
      ρ.uOperator I₁ hI t y = χ 1 t • y := by
    obtain ⟨t', ht', ht⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp t.prop
    obtain rfl : t =
        ⟨TauCeti.diagGL t', (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht'⟩ :=
      Subtype.ext ht.symm
    rw [hχ 1 t' ht', Equiv.Perm.coe_one, Function.comp_id, hξθ]
    simpa using hy_eig ⟨t', (TauCeti.mem_dominantTorus_iff _ _).mpr ht'⟩
  -- the form `B w` is an exponent for `θ`, and it does not vanish at `x`
  obtain ⟨w, hwW, -, hww, hexp⟩ :=
    ρ.exists_isExponent_sesquilinear_of_uOperator_eigenvector I₁ hI B hB W
      (fun v _ _ hv ↦ hB_aniso v hv) _
      (fun s t ↦ LinearMap.ext fun v ↦ Subtype.ext (by
        simpa [coe_invariantsUOperator_apply] using (uOperator_comm_iwahori ρ hI s t v.prop)))
      (χ 1) hyW hy_ne hy_eig'
  have hunit (ε : 𝒪ˣ) : Valued.v ((ε : 𝒪) : K) = 1 :=
    hequiv.eq_one_iff_eq_one.mpr (𝒪.valuation_unit ε)
  have hχ_unit (i : Fin N) (ε : 𝒪ˣ) : χ 1 (𝒪.unitDiag (Pi.mulSingle i ε)) =
      τ (Pi.mulSingle i (Units.map (algebraMap 𝒪 K : 𝒪 →* K) ε)) := by
    rw [← hθτ i _ (hunit ε)]
    have := hχ 1 (Pi.mulSingle i (Units.map (algebraMap 𝒪 K : 𝒪 →* K) ε))
      (by rw [← Valuation.diagGL_mem_dominantDiagSubmonoid_iff, ← 𝒪.unitDiag_mulSingle_coe]
          exact (𝒪.unitDiag _).prop)
    simp only [← 𝒪.unitDiag_mulSingle_coe, Subtype.coe_eta] at this
    rw [this, Equiv.Perm.coe_one, Function.comp_id, TauCeti.normalizedTorusChar_mulSingle,
      hδ_one _ (hunit ε)]
    simp
  have hwx : B w x ≠ 0 :=
    hexp.map_ne_zero_of_ne_zero_on_cyclicSubrepresentation_iwahoriOne
      (ξ' := (Units.coeHom ℂ).comp ξ) (fun t ht ↦ by simpa [hξθ] using hχ 1 t ht) hx hs
      (fun i ε ↦ by
        rw [hχ_unit, 𝒪.unitDiag_mulSingle_coe]
        exact hτ _ (hsingle_one i (hunit ε)))
      (fun σ hσ ↦ hP σ fun a ε hε ↦ by
        -- `ε` is the image of a unit of `𝒪`, whose value in `K` is `ε` by definition
        obtain ⟨u, rfl⟩ : ∃ u : 𝒪ˣ, Units.map (algebraMap 𝒪 K : 𝒪 →* K) u = ε :=
          ⟨𝒪.unitGroupMulEquiv ⟨ε, (Valuation.mem_unitGroup_iff (v := Valued.v) (x := ε)).mpr hε⟩,
            Units.ext rfl⟩
        have h := hσ a u
        rwa [hχ_unit, hχ_unit] at h)
      hwW hww
  -- sort the exponent, and take an eigenvector for the sorted character
  obtain ⟨σ, hanti, ℓ', hexp', hℓ'⟩ :=
    hexp.exists_antitone_normalizedTorusChar_norm δ θ χ hχ hϖ hδ_one hδ_unif hx τ hτ hP hwx
  obtain ⟨y', hy'W, hy'_ne, hy'C, hy'_eig⟩ :=
    hexp'.exists_uOperator_eigenvector_of_subrepresentation_iwahoriOne W
      (W.apply_mem_toSubmodule _ (ρ.mem_cyclicSubrepresentation_self x)) hℓ'
  exact ⟨θ, ⟨B w, hexp, hwx⟩, hθτ, σ, hanti, y', hy'W, hy'_ne, hy'C, hy'_eig⟩

end Representation
