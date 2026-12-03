/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Smooth.LocallyConstant
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
import TauCeti.Topology.Spectral.Prespectral

/-!
# Distributions on locally profinite spaces

Distributions with coefficients in a commutative ring are the algebraic dual of the compactly
supported locally constant functions. Locally constant functions act on distributions by
multiplication on test functions. The smooth vectors for this action are exactly the
distributions supported on a compact set: a distribution is fixed by the characteristic
function of a compact open set exactly when it vanishes on test functions vanishing there.

Evaluation on test functions supplies the Dirac distributions. No topology on the coefficient
ring, and no continuity condition on the linear functionals, is imposed.

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local
  shtuka spaces*, Forum of Mathematics, Pi 10 (2022), Example 4.2.1 and Appendix B.2.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti

/-- The module of distributions on `X` with coefficients in `R`: the algebraic dual of the
compactly supported locally constant functions. -/
abbrev LocallyConstantDistribution (R X : Type*) [CommSemiring R] [TopologicalSpace X] :=
  Module.Dual R (compactlySupported R X R)

namespace LocallyConstantDistribution

variable {R X : Type*} [TopologicalSpace X]

section Semiring

variable [CommSemiring R]

/-- Locally constant functions act on distributions by multiplication on test functions. -/
instance : Module (LocallyConstant X R) (LocallyConstantDistribution R X) where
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
theorem smul_apply (μ : LocallyConstantDistribution R X) (φ : LocallyConstant X R)
    (f : compactlySupported R X R) :
    (φ • μ) f =
      μ ⟨φ * f, mem_compactlySupported.2 (mem_compactlySupported.1 f.property).mul_left⟩ :=
  (rfl)

instance : SMulCommClass R (LocallyConstant X R) (LocallyConstantDistribution R X) where
  smul_comm _ _ _ := LinearMap.ext fun _ => rfl

instance : IsScalarTower R (LocallyConstant X R) (LocallyConstantDistribution R X) where
  smul_assoc r φ μ := LinearMap.ext fun f => by
    simp only [smul_apply, LinearMap.smul_apply]
    rw [← map_smul]
    exact congrArg μ (compactlySupported.ext fun x => by simp)

/-- A distribution is supported on `K` when it vanishes on every test function that vanishes
on `K`. For closed `K` this is the usual support condition. -/
def IsSupportedOn (μ : LocallyConstantDistribution R X) (K : Set X) : Prop :=
  ∀ f : compactlySupported R X R, (∀ x ∈ K, (f : LocallyConstant X R) x = 0) → μ f = 0

/-- The support condition is vanishing on test functions that vanish on the supporting set. -/
theorem isSupportedOn_iff (μ : LocallyConstantDistribution R X) (K : Set X) :
    μ.IsSupportedOn K ↔ ∀ f : compactlySupported R X R,
      (∀ x ∈ K, (f : LocallyConstant X R) x = 0) → μ f = 0 := Iff.rfl

/-- Enlarging the supporting set preserves the support condition. -/
theorem IsSupportedOn.mono {μ : LocallyConstantDistribution R X} {K L : Set X}
    (hμ : μ.IsSupportedOn K) (hKL : K ⊆ L) : μ.IsSupportedOn L :=
  fun f hf => hμ f fun x hx => hf x (hKL hx)

/-- The zero distribution is supported on every set. -/
@[simp]
theorem isSupportedOn_zero (K : Set X) : (0 : LocallyConstantDistribution R X).IsSupportedOn K :=
  fun _ _ => rfl

/-- Every distribution is supported on the whole space. -/
@[simp]
theorem isSupportedOn_univ (μ : LocallyConstantDistribution R X) : μ.IsSupportedOn Set.univ := by
  intro f hf
  have : f = 0 := compactlySupported.ext fun x => hf x (Set.mem_univ x)
  simp [this]

/-- A distribution is supported on the empty set exactly when it is zero. -/
@[simp]
theorem isSupportedOn_empty_iff (μ : LocallyConstantDistribution R X) :
    μ.IsSupportedOn ∅ ↔ μ = 0 := by
  constructor
  · intro h
    exact LinearMap.ext fun f => h f (by simp)
  · rintro rfl
    exact isSupportedOn_zero _

/-- The sum of distributions supported on `K` is supported on `K`. -/
theorem IsSupportedOn.add {μ ν : LocallyConstantDistribution R X} {K : Set X}
    (hμ : μ.IsSupportedOn K) (hν : ν.IsSupportedOn K) : (μ + ν).IsSupportedOn K := by
  intro f hf
  simp [hμ f hf, hν f hf]

/-- Multiplication by a locally constant function preserves support. -/
theorem IsSupportedOn.smul {μ : LocallyConstantDistribution R X} {K : Set X}
    (hμ : μ.IsSupportedOn K) (φ : LocallyConstant X R) : (φ • μ).IsSupportedOn K := by
  intro f hf
  exact hμ _ fun x hx => by simp [hf x hx]

/-- The Dirac distribution, given by evaluation on test functions, is supported at its point. -/
theorem isSupportedOn_evalₗ (x : X) : IsSupportedOn (compactlySupported.evalₗ R R x) {x} :=
  fun _ hf => by simpa only [compactlySupported.evalₗ_apply] using hf x (Set.mem_singleton x)

end Semiring

section Ring

variable [CommRing R]

/-- A supported distribution depends only on the values of a test function on its supporting
set. -/
theorem IsSupportedOn.congr {μ : LocallyConstantDistribution R X} {K : Set X}
    (hμ : μ.IsSupportedOn K) {f g : compactlySupported R X R}
    (hfg : ∀ x ∈ K, (f : LocallyConstant X R) x = (g : LocallyConstant X R) x) : μ f = μ g := by
  have h := hμ (f - g) fun x hx => by simp [LocallyConstant.sub_apply, hfg x hx]
  simpa only [map_sub, sub_eq_zero] using h

section CompactOpens

variable [T2Space X]

/-- Multiplication by `1_U` fixes a distribution exactly when it is supported on `U`. -/
@[simp]
theorem charFn_smul_eq_iff (μ : LocallyConstantDistribution R X) (U : CompactOpens X) :
    U.charFn R • μ = μ ↔ μ.IsSupportedOn (U : Set X) := by
  constructor
  · intro h f hf
    have hz : (U.charFn R • μ) f = 0 := by
      rw [smul_apply]
      exact (congrArg μ (compactlySupported.ext fun x => by
        by_cases hx : x ∈ U <;> simp [hx, hf])).trans μ.map_zero
    exact (congrArg (fun ν : LocallyConstantDistribution R X => ν f) h).symm.trans hz
  · intro h
    apply LinearMap.ext
    intro f
    exact h.congr fun x hx => by simp [CompactOpens.charFn_apply_of_mem hx]

/-- The smooth part of the distribution module consists of distributions supported on a
compact open subset. -/
theorem mem_smoothPart_iff_exists_compactOpen (μ : LocallyConstantDistribution R X) :
    μ ∈ smoothPart (compactOpenIdeal X R) (LocallyConstantDistribution R X) ↔
      ∃ U : CompactOpens X, μ.IsSupportedOn (U : Set X) := by
  simp only [mem_smoothPart_compactOpenIdeal_iff, charFn_smul_eq_iff]

/-- On a space with a basis of compact opens, the smooth distributions are exactly those
supported on a compact set. In particular this applies to every locally profinite space. -/
theorem mem_smoothPart_iff_exists_isCompact [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    (μ : LocallyConstantDistribution R X) :
    μ ∈ smoothPart (compactOpenIdeal X R) (LocallyConstantDistribution R X) ↔
      ∃ K : Set X, IsCompact K ∧ μ.IsSupportedOn K := by
  let : PrespectralSpace X := .of_locallyCompactSpace_of_zeroDimensionalSpace
  rw [mem_smoothPart_iff_exists_compactOpen]
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨U, U.isCompact, hU⟩
  · rintro ⟨K, hK, hμ⟩
    obtain ⟨U, hUc, hUo, hKU, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
      hK isOpen_univ (Set.subset_univ K)
    exact ⟨⟨⟨U, hUc⟩, hUo⟩, hμ.mono hKU⟩

end CompactOpens

end Ring

end LocallyConstantDistribution

end TauCeti
