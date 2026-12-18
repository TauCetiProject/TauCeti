/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.DeRham
public import TauCeti.RingTheory.Connection.Flat
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative

/-!
# Integrable connections are the flat connections in bracket form

Let `∇` be a connection on an `A`-module `M` with values in the Kähler differentials `Ω = Ω[A⁄R]`,
and let `F_∇ : M → M ⊗ ⋀²Ω` be its curvature (`TauCeti.ModuleConnection.curvature`), formed with
the algebraic exterior derivative of `Ω`. Contracting `F_∇` with two `R`-derivations `D` and `E` of
`A` gives an `A`-linear endomorphism `F_∇(D, E)` of `M` (`TauCeti.ModuleConnection.evalCurvature`),
and Katz's formula computes it from the covariant derivatives:

`F_∇(D, E) = ⁅∇_D, ∇_E⁆ - ∇_⁅D, E⁆`

(`TauCeti.ModuleConnection.evalCurvature_apply`). Hence an integrable connection, one with zero
curvature, is flat in the bracket form of `TauCeti.ModuleConnection.IsFlat`
(`TauCeti.ModuleConnection.IsIntegrable.isFlat`).

The converse holds when `Ω` is a projective `A`-module, for instance when `A` is smooth over `R`:
the pairings of `M ⊗ ⋀²Ω` with the bivectors `D ∧ E` then detect zero, so the curvature is
determined by its values on pairs of derivations, and integrability is equivalent to flatness in
bracket form (`TauCeti.ModuleConnection.isIntegrable_iff_isFlat`). Some hypothesis on `Ω` is
needed: over `A = k[x, y]/(x, y)²` with `k` of characteristic zero, the connection `d + x dy` on `A`
has curvature `dx ∧ dy ≠ 0`, yet every derivation of `A` maps `x` and `y` into `(x, y)`, so that
`x dy` vanishes on every derivation and the connection is flat in bracket form.

## Main definitions

* `TauCeti.ModuleConnection.evalCurvature c D E`: the curvature of `c` evaluated on the
  derivations `D` and `E`.

## Main results

* `TauCeti.ModuleConnection.evalCurvature_apply`: Katz's formula
  `F_∇(D, E) = ⁅∇_D, ∇_E⁆ - ∇_⁅D, E⁆`.
* `TauCeti.ModuleConnection.IsIntegrable.isFlat`: an integrable connection is flat in bracket form.
* `TauCeti.ModuleConnection.isIntegrable_iff_forall_evalCurvature_eq_zero`: for projective `Ω`,
  the curvature vanishes as soon as it vanishes on every pair of derivations.
* `TauCeti.ModuleConnection.isIntegrable_iff_isFlat`: the flatness criterion, for projective `Ω`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  (1.0.5). <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open CliffordAlgebra TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  (c : ModuleConnection (KaehlerDifferential.D R A) M)

/-- The `A`-linear form on `⋀Ω` evaluating a `2`-form on the derivations `D` and `E`: contract with
`D`, then with `E`, and take the constant term. On `α ∧ β` it is `α D * β E - β D * α E`. -/
private noncomputable def evalForm (D E : Derivation R A A) :
    ExteriorAlgebra A Ω[A⁄R] →ₗ[A] A :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    contractLeft (Q := (0 : QuadraticForm A Ω[A⁄R])) E.liftKaehlerDifferential ∘ₗ
      contractLeft (Q := (0 : QuadraticForm A Ω[A⁄R])) D.liftKaehlerDifferential

private theorem evalForm_apply (D E : Derivation R A A) (x : ExteriorAlgebra A Ω[A⁄R]) :
    evalForm D E x = ExteriorAlgebra.algebraMapInv
      (contractLeft E.liftKaehlerDifferential (contractLeft D.liftKaehlerDifferential x)) :=
  (rfl)

/-- The **curvature of a connection evaluated on two derivations** `D` and `E`: the `A`-linear
endomorphism `F_∇(D, E)` of `M` obtained by contracting the curvature `F_∇ m ∈ M ⊗ ⋀²Ω` first with
`D` and then with `E`. Katz's formula `TauCeti.ModuleConnection.evalCurvature_apply` computes it as
`⁅∇_D, ∇_E⁆ - ∇_⁅D, E⁆`. -/
noncomputable def evalCurvature (D E : Derivation R A A) : M →ₗ[A] M :=
  LinearMap.tensorComponent (evalForm D E) ∘ₗ c.curvature (KaehlerDeRham.isExtDeriv_extDeriv R A)

/-- Contracting a one-form with derivations, for the exterior derivative of the connection: on the
image of `x ∈ M ⊗ Ω` in `M ⊗ ⋀Ω`, evaluating `d∇ x` on `D` and `E` gives
`∇_D (x E) - ∇_E (x D) - x ⁅D, E⁆`. -/
private theorem tensorComponent_evalForm_extDeriv (D E : Derivation R A A)
    (x : M ⊗[A] Ω[A⁄R]) :
    LinearMap.tensorComponent (evalForm D E)
        (c.extDeriv (KaehlerDeRham.isExtDeriv_extDeriv R A)
          ((ExteriorAlgebra.ι A).lTensor M x)) =
      c.evalDerivation D (LinearMap.tensorComponent E.liftKaehlerDifferential x) -
        c.evalDerivation E (LinearMap.tensorComponent D.liftKaehlerDifferential x) -
          LinearMap.tensorComponent ⁅D, E⁆.liftKaehlerDifferential x := by
  induction x using TensorProduct.inductionOn with
  | tmul m ω =>
    -- The term `∇m ∧ ω` pairs `∇m` against the form `α ↦ α D * ω E - ω D * α E`.
    have hform : evalForm D E ∘ₗ LinearMap.mulRight A (ExteriorAlgebra.ι A ω) ∘ₗ
        ExteriorAlgebra.ι A =
          E.liftKaehlerDifferential ω • D.liftKaehlerDifferential -
            D.liftKaehlerDifferential ω • E.liftKaehlerDifferential := by
      ext α
      simp [evalForm_apply, mul_comm]
    have hpair : LinearMap.tensorComponent (evalForm D E)
        ((LinearMap.mulRight A (ExteriorAlgebra.ι A ω)).lTensor M
          ((ExteriorAlgebra.ι A).lTensor M (c m))) =
        E.liftKaehlerDifferential ω • c.evalDerivation D m -
          D.liftKaehlerDifferential ω • c.evalDerivation E m := by
      rw [LinearMap.lTensor_def, LinearMap.lTensor_def, LinearMap.tensorComponent_map,
        LinearMap.tensorComponent_map, LinearMap.comp_assoc, hform]
      simp [evalDerivation_eq_contract, contract_apply]
    have hd : evalForm D E (KaehlerDeRham.extDeriv R A (ExteriorAlgebra.ι A ω)) =
        D (E.liftKaehlerDifferential ω) - E (D.liftKaehlerDifferential ω) -
          ⁅D, E⁆.liftKaehlerDifferential ω := by
      rw [evalForm_apply, D.algebraMapInv_contractLeft_contractLeft_extDeriv_ι E ω]
    rw [LinearMap.lTensor_tmul, extDeriv_tmul, map_add, hpair]
    simp only [LinearMap.tensorComponent_tmul, hd, evalDerivation_leibniz]
    module
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

/-- **Katz's formula.** The curvature of a Kähler-valued connection evaluated on two derivations is
the defect of the covariant derivative from preserving their bracket:
`F_∇(D, E) = ⁅∇_D, ∇_E⁆ - ∇_⁅D, E⁆`. -/
@[simp]
theorem evalCurvature_apply (D E : Derivation R A A) (m : M) :
    c.evalCurvature D E m =
      ⁅c.evalDerivation D, c.evalDerivation E⁆ m - c.evalDerivation ⁅D, E⁆ m := by
  rw [evalCurvature, LinearMap.comp_apply, curvature_apply, tensorComponent_evalForm_extDeriv]
  simp only [← contract_apply, ← evalDerivation_eq_contract, Ring.lie_def, LinearMap.sub_apply,
    mul_apply_eq_comp]

/-- Katz's formula as an identity of `R`-linear endomorphisms of `M`. -/
theorem restrictScalars_evalCurvature (D E : Derivation R A A) :
    (c.evalCurvature D E).restrictScalars R =
      ⁅c.evalDerivation D, c.evalDerivation E⁆ - c.evalDerivation ⁅D, E⁆ :=
  LinearMap.ext fun m ↦ c.evalCurvature_apply D E m

variable {c}

/-- A connection is flat in bracket form exactly when its curvature vanishes on every pair of
derivations. -/
theorem isFlat_iff_forall_evalCurvature_eq_zero :
    c.IsFlat ↔ ∀ D E : Derivation R A A, c.evalCurvature D E = 0 := by
  rw [isFlat_iff]
  refine forall₂_congr fun D E ↦
    ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ LinearMap.ext fun m ↦ ?_⟩
  · rw [evalCurvature_apply, h, sub_self, LinearMap.zero_apply]
  · have hm := LinearMap.congr_fun h m
    rw [evalCurvature_apply, LinearMap.zero_apply, sub_eq_zero] at hm
    exact hm.symm

/-- The curvature of an integrable connection vanishes on every pair of derivations. -/
theorem IsIntegrable.evalCurvature_eq_zero
    (hc : c.IsIntegrable (KaehlerDeRham.isExtDeriv_extDeriv R A)) (D E : Derivation R A A) :
    c.evalCurvature D E = 0 :=
  LinearMap.ext fun m ↦ by
    rw [evalCurvature, LinearMap.comp_apply, (isIntegrable_iff c _).mp hc m, map_zero,
      LinearMap.zero_apply]

/-- **An integrable connection is flat in bracket form**: if the curvature vanishes, then
`∇_⁅D, E⁆ = ⁅∇_D, ∇_E⁆` for all derivations `D` and `E`. -/
theorem IsIntegrable.isFlat (hc : c.IsIntegrable (KaehlerDeRham.isExtDeriv_extDeriv R A)) :
    c.IsFlat :=
  isFlat_iff_forall_evalCurvature_eq_zero.mpr hc.evalCurvature_eq_zero

/-- **The curvature is determined by its values on pairs of derivations** when the Kähler
differentials are projective: then a connection is integrable as soon as its curvature vanishes on
every pair of derivations. -/
theorem isIntegrable_iff_forall_evalCurvature_eq_zero [Module.Projective A Ω[A⁄R]] :
    c.IsIntegrable (KaehlerDeRham.isExtDeriv_extDeriv R A) ↔
      ∀ D E : Derivation R A A, c.evalCurvature D E = 0 := by
  refine ⟨fun hc ↦ hc.evalCurvature_eq_zero, fun h ↦ (isIntegrable_iff c _).mpr fun m ↦ ?_⟩
  -- The curvature lies in `M ⊗ ⋀²Ω`, where the pairings with the bivectors `D ∧ E` detect zero.
  obtain ⟨y, hy⟩ := c.curvature_mem_range_lTensor_exteriorPower
    (KaehlerDeRham.isExtDeriv_extDeriv R A) m
  suffices y = 0 by rw [← hy, this, map_zero]
  refine exteriorPower.tensor_eq_zero_of_forall_tensorComponent_pairingDual_ιMulti fun f ↦ ?_
  -- Every linear form on `Ω` is induced by a derivation.
  obtain ⟨D, hD⟩ := (KaehlerDifferential.linearMapEquivDerivation R A).symm.surjective (f 0)
  obtain ⟨E, hE⟩ := (KaehlerDifferential.linearMapEquivDerivation R A).symm.surjective (f 1)
  rw [KaehlerDifferential.linearMapEquivDerivation_symm_apply] at hD hE
  have hf : f = ![D.liftKaehlerDifferential, E.liftKaehlerDifferential] := by
    rw [hD, hE]
    funext i
    fin_cases i <;> rfl
  have hpair : exteriorPower.pairingDual A Ω[A⁄R] 2 (exteriorPower.ιMulti A 2 f) =
      evalForm D E ∘ₗ (⋀[A]^2 Ω[A⁄R]).subtype := LinearMap.ext fun x ↦ by
    rw [hf, exteriorPower.pairingDual_ιMulti_two_apply, LinearMap.comp_apply, evalForm_apply,
      Submodule.subtype_apply]
  rw [hpair, ← LinearMap.id_apply (R := A) (LinearMap.tensorComponent _ y),
    ← LinearMap.tensorComponent_map, ← LinearMap.lTensor_def, hy]
  have hm := LinearMap.congr_fun (h D E) m
  rwa [evalCurvature, LinearMap.comp_apply, LinearMap.zero_apply] at hm

/-- **The flatness criterion.** When the Kähler differentials `Ω[A⁄R]` are projective, a
Kähler-valued connection is integrable, that is, has zero curvature, exactly when it is flat in
bracket form, `∇_⁅D, E⁆ = ⁅∇_D, ∇_E⁆` for all derivations `D` and `E`. -/
theorem isIntegrable_iff_isFlat [Module.Projective A Ω[A⁄R]] :
    c.IsIntegrable (KaehlerDeRham.isExtDeriv_extDeriv R A) ↔ c.IsFlat := by
  rw [isIntegrable_iff_forall_evalCurvature_eq_zero, isFlat_iff_forall_evalCurvature_eq_zero]

end TauCeti.ModuleConnection
