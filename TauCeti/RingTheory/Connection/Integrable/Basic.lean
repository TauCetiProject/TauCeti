/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.DeRham
public import TauCeti.RingTheory.Connection.Flat
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.LinearAlgebra.ExteriorPower.PairingDual

/-!
# Katz's formula and the flatness criterion for Kähler-valued connections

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
* `TauCeti.ModuleConnection.evalCurvature_self`, `TauCeti.ModuleConnection.evalCurvature_swap`,
  `TauCeti.ModuleConnection.IsHorizontal.evalCurvature`: alternating and functoriality laws for
  `evalCurvature`.
* `TauCeti.ModuleConnection.IsIntegrable.isFlat`: an integrable connection is flat in bracket form.
* `TauCeti.ModuleConnection.isFlat_of_span_eq_top`: spanning horizontal sections force flatness.
* `TauCeti.ModuleConnection.isIntegrable_iff_forall_evalCurvature_eq_zero`: for projective `Ω`,
  the curvature vanishes as soon as it vanishes on every pair of derivations.
* `TauCeti.ModuleConnection.isIntegrable_iff_isFlat`: the flatness criterion, for projective `Ω`.

It suffices to check evaluated curvature on a spanning family of derivations
(`TauCeti.ModuleConnection.isFlat_iff_evalCurvature_on`).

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

/-- The **curvature of a connection evaluated on two derivations** `D` and `E`: the `A`-linear
endomorphism `F_∇(D, E)` of `M` obtained by contracting the curvature `F_∇ m ∈ M ⊗ ⋀²Ω` first with
`D` and then with `E`. Katz's formula `TauCeti.ModuleConnection.evalCurvature_apply` computes it as
`⁅∇_D, ∇_E⁆ - ∇_⁅D, E⁆`. -/
noncomputable def evalCurvature (D E : Derivation R A A) : M →ₗ[A] M :=
  LinearMap.tensorComponent (D.evalForm E) ∘ₗ c.curvature (KaehlerDeRham.isExtDeriv_extDeriv R A)

/-- The curvature evaluated on `D` and `E` is the contraction of the curvature against the form
`D.evalForm E` evaluating `2`-forms on `D` and `E`. -/
theorem evalCurvature_def (D E : Derivation R A A) :
    c.evalCurvature D E = LinearMap.tensorComponent (D.evalForm E) ∘ₗ
      c.curvature (KaehlerDeRham.isExtDeriv_extDeriv R A) :=
  (rfl)

/-- Contracting a one-form with derivations, for the exterior derivative of the connection: on the
image of `x ∈ M ⊗ Ω` in `M ⊗ ⋀Ω`, evaluating `d∇ x` on `D` and `E` gives
`∇_D (x E) - ∇_E (x D) - x ⁅D, E⁆`. -/
private theorem tensorComponent_evalForm_extDeriv (D E : Derivation R A A)
    (x : M ⊗[A] Ω[A⁄R]) :
    LinearMap.tensorComponent (D.evalForm E)
        (c.extDeriv (KaehlerDeRham.isExtDeriv_extDeriv R A)
          ((ExteriorAlgebra.ι A).lTensor M x)) =
      c.evalDerivation D (LinearMap.tensorComponent E.liftKaehlerDifferential x) -
        c.evalDerivation E (LinearMap.tensorComponent D.liftKaehlerDifferential x) -
          LinearMap.tensorComponent ⁅D, E⁆.liftKaehlerDifferential x := by
  induction x using TensorProduct.inductionOn with
  | tmul m ω =>
    -- The term `∇m ∧ ω` pairs `∇m` against the form `α ↦ α D * ω E - ω D * α E`.
    have hform : D.evalForm E ∘ₗ LinearMap.mulRight A (ExteriorAlgebra.ι A ω) ∘ₗ
        ExteriorAlgebra.ι A =
          E.liftKaehlerDifferential ω • D.liftKaehlerDifferential -
            D.liftKaehlerDifferential ω • E.liftKaehlerDifferential := by
      ext α
      simp [mul_comm]
    have hpair : LinearMap.tensorComponent (D.evalForm E)
        ((LinearMap.mulRight A (ExteriorAlgebra.ι A ω)).lTensor M
          ((ExteriorAlgebra.ι A).lTensor M (c m))) =
        E.liftKaehlerDifferential ω • c.evalDerivation D m -
          D.liftKaehlerDifferential ω • c.evalDerivation E m := by
      rw [LinearMap.tensorComponent_lTensor, LinearMap.tensorComponent_lTensor,
        LinearMap.comp_assoc, hform]
      simp [evalDerivation_eq_contract, contract_apply]
    rw [LinearMap.lTensor_tmul, extDeriv_tmul, map_add, hpair]
    simp only [LinearMap.tensorComponent_tmul, D.evalForm_extDeriv_ι E ω, evalDerivation_leibniz]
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

/-- A connection whose horizontal sections span the module is flat. -/
theorem isFlat_of_span_eq_top (h : Submodule.span A {m : M | c m = 0} = ⊤) : c.IsFlat :=
  (isIntegrable_of_span_eq_top (KaehlerDeRham.isExtDeriv_extDeriv R A) h).isFlat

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
    ext i : 1
    fin_cases i <;> simp [hD, hE]
  rw [hf, D.pairingDual_ιMulti_two_eq_evalForm, ← LinearMap.tensorComponent_lTensor, hy]
  have hm := LinearMap.congr_fun (h D E) m
  rwa [evalCurvature, LinearMap.comp_apply, LinearMap.zero_apply] at hm

/-- **The flatness criterion.** When the Kähler differentials `Ω[A⁄R]` are projective, a
Kähler-valued connection is integrable, that is, has zero curvature, exactly when it is flat in
bracket form, `∇_⁅D, E⁆ = ⁅∇_D, ∇_E⁆` for all derivations `D` and `E`. -/
theorem isIntegrable_iff_isFlat [Module.Projective A Ω[A⁄R]] :
    c.IsIntegrable (KaehlerDeRham.isExtDeriv_extDeriv R A) ↔ c.IsFlat := by
  rw [isIntegrable_iff_forall_evalCurvature_eq_zero, isFlat_iff_forall_evalCurvature_eq_zero]

/-- The bracket identity for a connection can be checked on pairs of generating
directions, for example on coordinate derivations in the Gauss–Manin calculation. -/
theorem isFlat_iff_evalCurvature_on (c : ModuleConnection (KaehlerDifferential.D R A) M)
    {s : Set (Derivation R A A)} (hs : Submodule.span A s = ⊤) :
    c.IsFlat ↔ ∀ D ∈ s, ∀ E ∈ s, c.evalCurvature D E = 0 := by
  rw [isFlat_iff_forall_evalCurvature_eq_zero]
  refine ⟨fun h D _ E _ ↦ h D E, ?_⟩
  intro h D E
  let I : Derivation R A A →ₗ[A] Module.End A (ExteriorAlgebra A Ω[A⁄R]) :=
    contractLeft (Q := (0 : QuadraticForm A Ω[A⁄R])) ∘ₗ
      (KaehlerDifferential.linearMapEquivDerivation R A).symm.toLinearMap
  let T : Module.Dual A (ExteriorAlgebra A Ω[A⁄R]) →ₗ[A] Module.End A M :=
    (c.curvature (KaehlerDeRham.isExtDeriv_extDeriv R A)).lcomp A M ∘ₗ LinearMap.tensorComponent
  let J : Derivation R A A →ₗ[A] Module.Dual A (ExteriorAlgebra A Ω[A⁄R]) :=
    ExteriorAlgebra.algebraMapInv.toLinearMap.compRight A ∘ₗ I
  let B := ((LinearMap.llcomp A _ _ A).compl₁₂ J I).flip.compr₂ T
  have he (X Y : Derivation R A A) : c.evalCurvature X Y = B X Y := by
    have hp : X.evalForm Y = (J Y).comp (I X) := by
      apply LinearMap.ext
      intro x
      simp only [J, I, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        KaehlerDifferential.linearMapEquivDerivation_symm_apply]
      exact X.evalForm_apply Y x
    rw [evalCurvature_def, hp]
    rfl
  simp only [he] at h ⊢
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span ⊥ s s B h D E ?_ ?_ <;>
    simp only [hs, Submodule.mem_top]

/-- Evaluated curvature vanishes on equal derivations: `F_∇(D, D) = 0`. -/
@[simp]
theorem evalCurvature_self (D : Derivation R A A) : c.evalCurvature D D = 0 := by
  ext m
  simp [evalCurvature_apply, Ring.lie_def, lie_self]

/-- Evaluated curvature is alternating in the two derivations: `F_∇(E, D) = -F_∇(D, E)`. -/
theorem evalCurvature_swap (D E : Derivation R A A) :
    c.evalCurvature E D = -c.evalCurvature D E := by
  ext m
  rw [evalCurvature_apply, LinearMap.neg_apply, evalCurvature_apply, ← lie_skew E D, map_neg]
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.neg_apply]
  abel

/-- A horizontal linear map intertwines evaluated curvatures:
`F_{∇'}(D, E) (f m) = f (F_∇(D, E) m)`. -/
theorem IsHorizontal.evalCurvature {N : Type*} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (D E : Derivation R A A) (m : M) :
    c'.evalCurvature D E (f m) = f (c.evalCurvature D E m) := by
  simp only [evalCurvature_apply, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply, hf.evalDerivation, map_sub]

end TauCeti.ModuleConnection
