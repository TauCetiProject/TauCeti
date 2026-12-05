/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CharFn
public import TauCeti.Topology.LocallyConstant.CompactSupport.Filtration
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
theorem smul_scalar_apply (r : R) (μ : LocallyConstantDistribution R X M)
    (f : compactlySupported R X R) : (r • μ) f = r • μ f := (rfl)

@[ext]
theorem ext {μ ν : LocallyConstantDistribution R X M} (h : ∀ f, μ f = ν f) : μ = ν :=
  LinearMap.ext h

/-- Locally constant functions act on distributions by multiplication on test functions. -/
instance : Module (LocallyConstant X R) (LocallyConstantDistribution R X M) where
  smul φ μ := μ.comp ((LinearMap.mulLeft R φ).restrict fun _ hf =>
    mem_compactlySupported.2 (mem_compactlySupported.1 hf).mul_left)
  one_smul μ := LinearMap.ext fun f => congrArg μ (compactlySupported.ext fun x => by simp)
  mul_smul φ ψ μ := LinearMap.ext fun f => congrArg μ
    (compactlySupported.ext fun x => by simp [mul_left_comm])
  smul_zero φ := LinearMap.ext fun f => rfl
  smul_add φ μ ν := LinearMap.ext fun f => rfl
  add_smul φ ψ μ := LinearMap.ext fun f =>
    (congrArg μ (compactlySupported.ext fun x => by simp [add_mul])).trans
      (μ.map_add _ _)
  zero_smul μ := LinearMap.ext fun f =>
    (congrArg μ (compactlySupported.ext fun x => by simp)).trans μ.map_zero

@[simp]
theorem smul_apply (μ : LocallyConstantDistribution R X M) (φ : LocallyConstant X R)
    (f : compactlySupported R X R) :
    (φ • μ) f =
      μ ⟨φ * f, mem_compactlySupported.2 (mem_compactlySupported.1 f.property).mul_left⟩ :=
  (rfl)

instance : SMulCommClass R (LocallyConstant X R) (LocallyConstantDistribution R X M) where
  smul_comm r φ μ := ext fun f => by
    simp only [smul_apply, smul_scalar_apply]

instance : IsScalarTower R (LocallyConstant X R) (LocallyConstantDistribution R X M) where
  smul_assoc r φ μ := ext fun f => by
    simp only [smul_apply, smul_scalar_apply]
    rw [← map_smul]
    exact congrArg μ (compactlySupported.ext fun x => by simp)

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
  simp only [IsSupportedOn, supportedOn, Submodule.mem_comap, LinearMap.mem_ker,
    LinearMap.ext_iff, LinearMap.domRestrict'_apply, LinearEquiv.coe_toLinearMap,
    equivLinearMap_apply, LinearMap.zero_apply, Subtype.forall]
  simp [mem_compactlySupportedIn]

/-- Enlarging the supporting set preserves the support condition. -/
theorem IsSupportedOn.mono {μ : LocallyConstantDistribution R X M} {K L : Set X}
    (hμ : μ.IsSupportedOn K) (hKL : K ⊆ L) : μ.IsSupportedOn L :=
  (isSupportedOn_iff _ _).2 fun f hf => (isSupportedOn_iff _ _).1 hμ f fun x hx => hf x (hKL hx)

/-- The zero distribution is supported on every set. -/
@[simp]
theorem isSupportedOn_zero (K : Set X) : (0 : LocallyConstantDistribution R X M).IsSupportedOn K :=
  (supportedOn R M K).zero_mem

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
    exact isSupportedOn_zero _

/-- The sum of distributions supported on `K` is supported on `K`. -/
theorem IsSupportedOn.add {μ ν : LocallyConstantDistribution R X M} {K : Set X}
    (hμ : μ.IsSupportedOn K) (hν : ν.IsSupportedOn K) : (μ + ν).IsSupportedOn K :=
  (supportedOn R M K).add_mem hμ hν

/-- Multiplication by a locally constant function preserves support. -/
theorem IsSupportedOn.smul {μ : LocallyConstantDistribution R X M} {K : Set X}
    (hμ : μ.IsSupportedOn K) (φ : LocallyConstant X R) : (φ • μ).IsSupportedOn K := by
  rw [isSupportedOn_iff] at hμ ⊢
  intro f hf
  rw [smul_apply]
  exact hμ _ fun x hx => by simp [hf x hx]

/-- Multiplication by a coefficient scalar preserves support. -/
theorem IsSupportedOn.smul_scalar {μ : LocallyConstantDistribution R X M} {K : Set X}
    (hμ : μ.IsSupportedOn K) (r : R) : (r • μ).IsSupportedOn K :=
  (supportedOn R M K).smul_mem r hμ

/-- The locally constant action on a Dirac distribution is evaluation of the scalar. -/
@[simp]
theorem smul_evalₗ (φ : LocallyConstant X R) (x : X) :
    φ • ((equivLinearMap R X R).symm (compactlySupported.evalₗ R R x)) =
      φ x • ((equivLinearMap R X R).symm (compactlySupported.evalₗ R R x)) := by
  apply ext
  intro f
  simp [smul_apply, compactlySupported.evalₗ_apply]

/-- The Dirac distribution, given by evaluation on test functions, is supported at its point. -/
theorem isSupportedOn_evalₗ (x : X) :
    IsSupportedOn ((equivLinearMap R X R).symm (compactlySupported.evalₗ R R x)) {x} :=
  (isSupportedOn_iff _ _).2 fun _ hf => by
    simpa only [equivLinearMap_symm_apply, compactlySupported.evalₗ_apply] using
      hf x (Set.mem_singleton x)

end Semiring

section Ring

variable [CommRing R] [AddCommGroup M] [Module R M]

instance : AddCommGroup (LocallyConstantDistribution R X M) :=
  inferInstanceAs (AddCommGroup (compactlySupported R X R →ₗ[R] M))

/-- Negation preserves support. -/
theorem IsSupportedOn.neg {μ : LocallyConstantDistribution R X M} {K : Set X}
    (hμ : μ.IsSupportedOn K) : (-μ).IsSupportedOn K :=
  (supportedOn R M K).neg_mem hμ

/-- Subtraction of distributions supported on `K` preserves support. -/
theorem IsSupportedOn.sub {μ ν : LocallyConstantDistribution R X M} {K : Set X}
    (hμ : μ.IsSupportedOn K) (hν : ν.IsSupportedOn K) : (μ - ν).IsSupportedOn K :=
  (supportedOn R M K).sub_mem hμ hν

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
        by_cases hx : x ∈ K <;> simp [coe_charFn, hx, hf])).trans (map_zero μ)
    exact (congrArg (fun ν : LocallyConstantDistribution R X M => ν f) h).symm.trans hz
  · intro h
    apply ext
    intro f
    rw [smul_apply]
    let g : compactlySupported R X R :=
      ⟨charFn R hK * f, mem_compactlySupported.2 (mem_compactlySupported.1 f.property).mul_left⟩
    let g' : compactlySupported R X R :=
      ⟨charFn R hK.compl * f,
        mem_compactlySupported.2 (mem_compactlySupported.1 f.property).mul_left⟩
    have hz : μ g' = 0 := h g' fun x hx => by simp [g', coe_charFn, hx]
    have hsum : g + g' = f := compactlySupported.ext fun x => by
      by_cases hx : x ∈ K <;> simp [g, g', coe_charFn, hx]
    calc
      μ g = μ g + μ g' := by rw [hz, add_zero]
      _ = μ (g + g') := (map_add μ g g').symm
      _ = μ f := congrArg μ hsum

/-- Multiplication by `1_U` fixes a distribution exactly when it is supported on `U`. -/
@[simp]
theorem compactOpen_charFn_smul_eq_iff [T2Space X]
    (μ : LocallyConstantDistribution R X M) (U : CompactOpens X) :
    U.charFn R • μ = μ ↔ μ.IsSupportedOn (U : Set X) := by
  rw [CompactOpens.charFn_def]
  exact charFn_smul_eq_iff μ U.toClopens.isClopen

end Semiring

end LocallyConstantDistribution

end TauCeti
