/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CharFn
public import TauCeti.Topology.LocallyConstant.CompactSupport.Ideal
public import TauCeti.LinearAlgebra.Dual.RightAction
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval

/-!
# Distributions on locally profinite spaces

Distributions with values in a module are linear maps from the compactly supported locally
constant scalar functions. Scalar-valued distributions are their algebraic dual.
Locally constant functions act on distributions by
multiplication on test functions. A distribution is fixed by the characteristic
function of a clopen set exactly when it vanishes on test functions vanishing there. The smooth
part and its compact-support characterization are developed in
`TauCeti.Topology.LocallyConstant.Distribution.Smooth`.

Evaluation on test functions supplies the Dirac distributions. No topology on the coefficient
semiring, and no continuity condition on the linear functionals, is imposed.

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local
  shtuka spaces*, Forum of Mathematics, Pi 10 (2022), Example 4.2.1 and Appendix B.2.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti

/-- The module of `M`-valued distributions on `X` over `R`: linear maps from the compactly
supported locally constant scalar functions. The synonym separates the action on test functions
from any action already present on `M`. -/
-- The module compiler needs the synonym exposed to compile its inherited operations.
@[expose] def LocallyConstantDistribution (R X M : Type*) [CommSemiring R] [TopologicalSpace X]
    [AddCommMonoid M] [Module R M] :=
  compactlySupported R X R →ₗ[R] M

namespace LocallyConstantDistribution

variable {R X M : Type*} [TopologicalSpace X]

section Semiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

instance : AddCommMonoid (LocallyConstantDistribution R X M) :=
  inferInstanceAs (AddCommMonoid (compactlySupported R X R →ₗ[R] M))

instance : Module R (LocallyConstantDistribution R X M) :=
  inferInstanceAs (Module R (compactlySupported R X R →ₗ[R] M))

instance : FunLike (LocallyConstantDistribution R X M) (compactlySupported R X R) M :=
  inferInstanceAs (FunLike (compactlySupported R X R →ₗ[R] M) _ _)

instance : LinearMapClass (LocallyConstantDistribution R X M) R (compactlySupported R X R) M :=
  inferInstanceAs (LinearMapClass (compactlySupported R X R →ₗ[R] M) _ _ _)

variable (R X M) in
/-- Distributions are the linear maps on scalar test functions. -/
def equivLinearMap : LocallyConstantDistribution R X M ≃ₗ[R]
    (compactlySupported R X R →ₗ[R] M) := LinearEquiv.refl R _

@[simp]
theorem equivLinearMap_apply (μ : LocallyConstantDistribution R X M)
    (f : compactlySupported R X R) : equivLinearMap R X M μ f = μ f := (rfl)

@[simp]
theorem equivLinearMap_symm_apply (μ : compactlySupported R X R →ₗ[R] M)
    (f : compactlySupported R X R) : (equivLinearMap R X M).symm μ f = μ f := (rfl)

@[simp]
theorem zero_apply (f : compactlySupported R X R) :
    (0 : LocallyConstantDistribution R X M) f = 0 := (rfl)

@[simp]
theorem add_apply (μ ν : LocallyConstantDistribution R X M)
    (f : compactlySupported R X R) : (μ + ν) f = μ f + ν f := (rfl)

@[simp]
theorem smul_scalar_apply (r : R) (μ : LocallyConstantDistribution R X M)
    (f : compactlySupported R X R) : (r • μ) f = r • μ f := (rfl)

@[ext]
theorem ext {μ ν : LocallyConstantDistribution R X M} (h : ∀ f, μ f = ν f) : μ = ν :=
  LinearMap.ext h

/-- Locally constant functions act on distributions by multiplication on test functions. -/
instance : Module (LocallyConstant X R) (LocallyConstantDistribution R X M) := by
  let e := (equivLinearMap R X M).trans
    (LinearEquiv.arrowCongr
      (LinearEquiv.ofEq _ _ (restrictScalars_compactlySupportedIdeal (X := X) (R := R)).symm)
      (LinearEquiv.refl R M))
  exact Module.compHom _ (e.symm.conjRingEquiv.toRingHom.comp
    ((linearMapOpAction R (compactlySupportedIdeal X R) M).comp
      (RingEquiv.toOpposite (LocallyConstant X R)).toRingHom))

@[simp]
theorem smul_apply (μ : LocallyConstantDistribution R X M) (φ : LocallyConstant X R)
    (f : compactlySupported R X R) :
    (φ • μ) f = μ (compactlySupported.smulLocallyConstant f φ) := by
  let e₀ : compactlySupported R X R ≃ₗ[R] compactlySupportedIdeal X R :=
    LinearEquiv.ofEq _ _ (restrictScalars_compactlySupportedIdeal (X := X) (R := R)).symm
  let e := (equivLinearMap R X M).trans (e₀.arrowCongr (LinearEquiv.refl R M))
  have h : φ • μ = e.symm
      (linearMapOpAction R (compactlySupportedIdeal X R) M (MulOpposite.op φ) (e μ)) := (rfl)
  have h₀ (g : compactlySupportedIdeal X R) : (e₀.symm g : LocallyConstant X R) = g :=
    LinearEquiv.coe_ofEq_apply (restrictScalars_compactlySupportedIdeal (X := X) (R := R)) g
  have h₁ (g : compactlySupported R X R) : (e₀ g : LocallyConstant X R) = g :=
    LinearEquiv.coe_ofEq_apply
      (restrictScalars_compactlySupportedIdeal (X := X) (R := R)).symm g
  rw [h]
  suffices μ (e₀.symm (φ • e₀ f)) = μ (compactlySupported.smulLocallyConstant f φ) by
    simpa [e] using this
  exact congrArg μ (compactlySupported.ext fun x => by
    simp [h₀, h₁, mul_comm])

instance : SMulCommClass R (LocallyConstant X R) (LocallyConstantDistribution R X M) where
  smul_comm r φ μ := ext fun f => by
    simp only [smul_apply, smul_scalar_apply]

instance : IsScalarTower R (LocallyConstant X R) (LocallyConstantDistribution R X M) where
  smul_assoc r φ μ := ext fun f => by
    simp only [smul_apply, smul_scalar_apply]
    rw [← map_smul]
    exact congrArg μ (compactlySupported.ext fun x => by simp [mul_left_comm, mul_comm])

variable (R M) in
/-- The submodule of distributions vanishing on all test functions that vanish on `K`.
It is the kernel of restriction to the submodule of test functions supported in `Kᶜ`. -/
def supportedOn (K : Set X) : Submodule R (LocallyConstantDistribution R X M) :=
  (LinearMap.ker (LinearMap.domRestrict' ((compactlySupportedIn R R Kᶜ).comap
    (compactlySupported R X R).subtype))).comap (equivLinearMap R X M).toLinearMap

/-- A distribution is supported on `K` when it vanishes on every test function that vanishes
on `K`. For closed `K` this is the usual support condition. -/
def IsSupportedOn (μ : LocallyConstantDistribution R X M) (K : Set X) : Prop :=
  μ ∈ supportedOn R M K

@[simp]
theorem mem_supportedOn_iff (μ : LocallyConstantDistribution R X M) (K : Set X) :
    μ ∈ supportedOn R M K ↔ μ.IsSupportedOn K := Iff.rfl

/-- The support condition is vanishing on test functions that vanish on the supporting set. -/
theorem isSupportedOn_iff (μ : LocallyConstantDistribution R X M) (K : Set X) :
    μ.IsSupportedOn K ↔ ∀ f : compactlySupported R X R,
      (∀ x ∈ K, (f : LocallyConstant X R) x = 0) → μ f = 0 := by
  simp [IsSupportedOn, supportedOn, LinearMap.ext_iff, mem_compactlySupportedIn]

/-- Enlarging the supporting set preserves the support condition. -/
theorem IsSupportedOn.mono {μ : LocallyConstantDistribution R X M} {K L : Set X}
    (hμ : μ.IsSupportedOn K) (hKL : K ⊆ L) : μ.IsSupportedOn L :=
  (isSupportedOn_iff _ _).2 fun f hf => (isSupportedOn_iff _ _).1 hμ f fun x hx => hf x (hKL hx)

/-- Every distribution is supported on the whole space. -/
@[simp]
theorem isSupportedOn_univ (μ : LocallyConstantDistribution R X M) : μ.IsSupportedOn Set.univ := by
  rw [isSupportedOn_iff]
  intro f hf
  have : f = 0 := compactlySupported.ext fun x => hf x (Set.mem_univ x)
  simp [this]

/-- A distribution is supported on the empty set exactly when it is zero. -/
@[simp]
theorem isSupportedOn_empty_iff (μ : LocallyConstantDistribution R X M) :
    μ.IsSupportedOn ∅ ↔ μ = 0 := by
  constructor
  · intro h
    exact LinearMap.ext fun f => (isSupportedOn_iff _ _).1 h f (by simp)
  · rintro rfl
    exact (supportedOn R M ∅).zero_mem

/-- Multiplication by a locally constant function preserves support. -/
theorem IsSupportedOn.smul {μ : LocallyConstantDistribution R X M} {K : Set X}
    (hμ : μ.IsSupportedOn K) (φ : LocallyConstant X R) : (φ • μ).IsSupportedOn K := by
  rw [isSupportedOn_iff] at hμ ⊢
  intro f hf
  rw [smul_apply]
  exact hμ _ fun x hx => by simp [hf x hx]

variable (R) in
/-- The Dirac distribution at `x`, given by evaluation of test functions at `x`. -/
def dirac (x : X) : LocallyConstantDistribution R X R :=
  (equivLinearMap R X R).symm (compactlySupported.evalₗ R R x)

@[simp]
theorem dirac_apply (x : X) (f : compactlySupported R X R) :
    dirac R x f = (f : LocallyConstant X R) x := by
  simp [dirac, compactlySupported.evalₗ_apply]

/-- The locally constant action on a Dirac distribution is evaluation of the scalar. -/
@[simp]
theorem smul_dirac (φ : LocallyConstant X R) (x : X) :
    φ • dirac R x = φ x • dirac R x := by
  ext f
  simp [smul_apply, mul_comm]

/-- The Dirac distribution is supported at its point. -/
@[simp]
theorem isSupportedOn_dirac (x : X) : (dirac R x).IsSupportedOn {x} :=
  (isSupportedOn_iff _ _).2 fun _ hf => by
    simpa only [dirac_apply] using hf x (Set.mem_singleton x)

end Semiring

section Ring

variable [CommRing R] [AddCommGroup M] [Module R M]

instance : AddCommGroup (LocallyConstantDistribution R X M) :=
  inferInstanceAs (AddCommGroup (compactlySupported R X R →ₗ[R] M))

@[simp]
theorem neg_apply (μ : LocallyConstantDistribution R X M) (f : compactlySupported R X R) :
    (-μ) f = -μ f := (rfl)

@[simp]
theorem sub_apply (μ ν : LocallyConstantDistribution R X M)
    (f : compactlySupported R X R) : (μ - ν) f = μ f - ν f := (rfl)

/-- A supported distribution depends only on the values of a test function on its supporting
set. -/
theorem IsSupportedOn.congr {μ : LocallyConstantDistribution R X M} {K : Set X}
    (hμ : μ.IsSupportedOn K) {f g : compactlySupported R X R}
    (hfg : ∀ x ∈ K, (f : LocallyConstant X R) x = (g : LocallyConstant X R) x) : μ f = μ g := by
  have h := (isSupportedOn_iff _ _).1 hμ (f - g) fun x hx => by
    simp [LocallyConstant.sub_apply, hfg x hx]
  simpa only [map_sub, sub_eq_zero] using h

end Ring

section Semiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Multiplication by the characteristic function of a clopen set fixes a distribution exactly
when it is supported on that set. -/
@[simp]
theorem charFn_smul_eq_iff (μ : LocallyConstantDistribution R X M) {K : Set X}
    (hK : IsClopen K) : charFn R hK • μ = μ ↔ μ.IsSupportedOn K := by
  rw [isSupportedOn_iff]
  constructor
  · intro h f hf
    have hz : (charFn R hK • μ) f = 0 := by
      rw [smul_apply]
      exact (congrArg μ (compactlySupported.ext fun x => by
        simp only [compactlySupported.smulLocallyConstant_apply, smul_eq_mul, coe_charFn,
          ← Set.indicator_mul_right, Pi.one_apply, mul_one]
        exact Set.indicator_apply_eq_zero.2 (hf x))).trans (map_zero μ)
    exact (congrArg (fun ν : LocallyConstantDistribution R X M => ν f) h).symm.trans hz
  · intro h
    apply ext
    intro f
    rw [smul_apply]
    let g := compactlySupported.smulLocallyConstant f (charFn R hK)
    let g' := compactlySupported.smulLocallyConstant f (charFn R hK.compl)
    have hz : μ g' = 0 := h g' fun x hx => by simp [g', coe_charFn, hx]
    have hsum : g + g' = f := compactlySupported.ext fun x => by
      simp only [g, g', Submodule.coe_add, LocallyConstant.add_apply,
        compactlySupported.smulLocallyConstant_apply, smul_eq_mul, coe_charFn,
        ← Set.indicator_mul_right, Pi.one_apply, mul_one]
      exact Set.indicator_self_add_compl_apply K _ x
    calc
      μ g = μ g + μ g' := by rw [hz, add_zero]
      _ = μ (g + g') := (map_add μ g g').symm
      _ = μ f := congrArg μ hsum

/-- Cutting a distribution off along a clopen set gives a distribution supported on that set. -/
@[simp]
theorem isSupportedOn_charFn_smul (μ : LocallyConstantDistribution R X M) {K : Set X}
    (hK : IsClopen K) : (charFn R hK • μ).IsSupportedOn K := by
  apply (charFn_smul_eq_iff _ hK).1
  rw [← mul_smul, isIdempotentElem_charFn R hK]

/-- Cutting a distribution off along a compact open set gives a distribution supported there. -/
@[simp]
theorem isSupportedOn_compactOpen_charFn_smul [T2Space X]
    (μ : LocallyConstantDistribution R X M) (U : CompactOpens X) :
    (U.charFn R • μ).IsSupportedOn (U : Set X) := by
  rw [CompactOpens.charFn_def]
  exact isSupportedOn_charFn_smul μ U.toClopens.isClopen

end Semiring

end LocallyConstantDistribution

end TauCeti
