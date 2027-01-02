/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Kaehler.Logarithmic.Basic
import Mathlib.RingTheory.Etale.Kaehler
import TauCeti.Algebra.Module.LocalizedModule.Basic
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Logarithmic differentials of a ring and differentials of its total ring of fractions

Let `A` be a commutative ring with total ring of fractions `K`, over a base ring `k`, and give `A`
its canonical prelog structure, the inclusion of the multiplicative monoid `A⁰` of nonzerodivisors.
Every `b` in `A⁰` is invertible in `K`, so the logarithmic differentials of `A` map to the ordinary
differentials of `K`, by `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}`, `d a ↦ d a`, `dlog b ↦ b⁻¹ • d b`. The kernel
of this map is the torsion of `ω¹_{(A, A⁰)/k}`.

Now let `A` be an algebra over a `k`-algebra `R`, such that `K` is formally étale over `R`, for
instance a separable algebraic extension of the fraction field of `R`. If the nonzerodivisors of
`A` act invertibly on `A ⊗[R] Ω¹_{R/k}`, then the composite
`A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is an isomorphism. Hence the first fundamental exact
sequence `A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → ω¹_{(A, A⁰)/R} → 0` is also exact on the left and
splits: the torsion of `ω¹_{(A, A⁰)/k}` is a complement of the image of `A ⊗[R] Ω¹_{R/k}`. This
applies to discrete valuation rings over the Witt vectors
(`TauCeti.RingTheory.WittVector.LogKaehlerDifferential.Absolute`).

## Main definitions

* `TauCeti.LogKaehlerDifferential.toKaehlerDifferential`: the map
  `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}`.

## Main results

* `TauCeti.LogKaehlerDifferential.ker_toKaehlerDifferential`: its kernel is the torsion submodule.
* `TauCeti.LogKaehlerDifferential.bijective_toKaehlerDifferential_comp_mapBaseChange_iff`: if
  `K` is formally étale over `R`, then `A ⊗[R] Ω¹_{R/k} → Ω¹_{K/k}` is an isomorphism exactly when
  `A⁰` acts invertibly on `A ⊗[R] Ω¹_{R/k}`.
* `TauCeti.LogKaehlerDifferential.isCompl_range_mapBaseChange_torsion`: in this case the image of
  `A ⊗[R] Ω¹_{R/k}` and the torsion are complementary.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §2.2, Lemma 2.2.4.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

namespace LogKaehlerDifferential

section ToKaehlerDifferential

variable (k : Type*) {A : Type*} (K : Type*) [CommRing k] [CommRing A] [CommRing K]
  [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K] [IsFractionRing A K]

variable (A) in
/-- The prelog structure `A⁰ → K` induced by the canonical prelog structure of `A`. -/
private abbrev fractionRingPrelog : nonZeroDivisors A →* K :=
  (algebraMap A K : A →* K).comp (nonZeroDivisors A).subtype

/-- The map `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` from the logarithmic differentials of a ring `A`, with its
canonical prelog structure, to the differentials of its total ring of fractions `K`: it sends `d a`
to `d a` and `dlog b` to `b⁻¹ • d b`. -/
def toKaehlerDifferential :
    LogKaehlerDifferential k (nonZeroDivisors A).subtype ⊥ →ₗ[A] Ω[K⁄k] :=
  (ofKaehlerDifferentialEquiv k (fractionRingPrelog A K) ⊥
    (fun b ↦ by simpa using IsLocalization.map_units K b)
    (fun t ht ↦ by rw [Submonoid.mem_bot.1 ht]; simp)).symm.toLinearMap.restrictScalars A ∘ₗ
    map k k (.id _) (fun _ ↦ rfl) bot_le

@[simp]
theorem toKaehlerDifferential_D (a : A) :
    toKaehlerDifferential k K (D k (nonZeroDivisors A).subtype ⊥ a) =
      KaehlerDifferential.D k K (algebraMap A K a) := by
  simp [toKaehlerDifferential]

@[simp]
theorem toKaehlerDifferential_dlog (b : nonZeroDivisors A) :
    toKaehlerDifferential k K (dlog k (nonZeroDivisors A).subtype ⊥ (.ofMul b)) =
      Ring.inverse (algebraMap A K b) • KaehlerDifferential.D k K (algebraMap A K b) := by
  simp [toKaehlerDifferential]

@[simp]
theorem toKaehlerDifferential_ofKaehlerDifferential (ω : Ω[A⁄k]) :
    toKaehlerDifferential k K (ofKaehlerDifferential k (nonZeroDivisors A).subtype ⊥ ω) =
      KaehlerDifferential.map k k A K ω := by
  have h : toKaehlerDifferential k K ∘ₗ ofKaehlerDifferential k (nonZeroDivisors A).subtype ⊥ =
      KaehlerDifferential.map k k A K := by
    ext a
    simp
  exact congr($h ω)

/-- The kernel of `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is the torsion submodule. -/
theorem ker_toKaehlerDifferential :
    LinearMap.ker (toKaehlerDifferential k (A := A) K) =
      Submodule.torsion A (LogKaehlerDifferential k (nonZeroDivisors A).subtype ⊥) := by
  refine le_antisymm (fun ω hω ↦ ?_) ?_
  · obtain ⟨b, hb, η, hη⟩ := Submodule.mem_saturation_iff.1
      ((saturation_range_ofKaehlerDifferential (R := k) (β := (nonZeroDivisors A).subtype) (T := ⊥)
        fun n ↦ n.property).ge (Submodule.mem_top (x := ω)))
    have h : KaehlerDifferential.map k k A K η = 0 := by
      rw [← toKaehlerDifferential_ofKaehlerDifferential, hη, map_smul,
        LinearMap.mem_ker.1 hω, smul_zero]
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) _).1 h
    have hcb : c • b • ω = 0 := by rw [← hη, ← LinearMap.map_smul_of_tower, hc, map_zero]
    exact ⟨c * ⟨b, hb⟩, by rwa [mul_smul]⟩
  · rintro ω ⟨b, hb⟩
    have h : algebraMap A K b • toKaehlerDifferential k K ω = 0 := by
      rw [algebraMap_smul, ← map_smul, ← Submonoid.smul_def, hb, map_zero]
    exact (IsLocalization.map_units K b).smul_eq_zero.1 h

end ToKaehlerDifferential

section Splitting

variable (k R : Type*) {A : Type*} (K : Type*) [CommRing k] [CommRing R] [CommRing A]
  [CommRing K] [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A] [Algebra A K]
  [Algebra k K] [Algebra R K] [IsScalarTower k A K] [IsScalarTower R A K] [IsFractionRing A K]
  [Algebra.FormallyEtale R K]

/-- Let `K` be the total ring of fractions of `A`, and let `K` be formally étale over `R`. The map
`A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is an isomorphism exactly when every nonzerodivisor of
`A` acts invertibly on `A ⊗[R] Ω¹_{R/k}`. -/
theorem bijective_toKaehlerDifferential_comp_mapBaseChange_iff :
    Function.Bijective
        (toKaehlerDifferential k K ∘ₗ mapBaseChange k R (nonZeroDivisors A).subtype ⊥) ↔
      ∀ a : nonZeroDivisors A, IsUnit (algebraMap A (Module.End A (A ⊗[R] Ω[R⁄k])) a) := by
  have : IsScalarTower k R K := .to₁₂₄ k R A K
  have : IsLocalizedModule (nonZeroDivisors A)
      (toKaehlerDifferential k K ∘ₗ mapBaseChange k R (nonZeroDivisors A).subtype ⊥) := by
    refine (isLocalizedModule_iff_isBaseChange _ K _).2
      (.of_comp (TensorProduct.isBaseChange R Ω[R⁄k] A) ?_)
    convert KaehlerDifferential.isBaseChange_of_formallyEtale k R K
    ext r
    simp [← IsScalarTower.algebraMap_apply]
  exact IsLocalizedModule.bijective_iff_forall_isUnit _ _

omit [Algebra R K] [IsScalarTower R A K] [Algebra.FormallyEtale R K] in
/-- If `A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is an isomorphism, the image of
`A ⊗[R] Ω¹_{R/k}` in the logarithmic differentials of `A` over `k` is a complement of the torsion.
-/
theorem isCompl_range_mapBaseChange_torsion
    (h : Function.Bijective
      (toKaehlerDifferential k K ∘ₗ mapBaseChange k R (nonZeroDivisors A).subtype ⊥)) :
    IsCompl (LinearMap.range (mapBaseChange k R (nonZeroDivisors A).subtype ⊥))
      (Submodule.torsion A (LogKaehlerDifferential k (nonZeroDivisors A).subtype ⊥)) := by
  rw [← ker_toKaehlerDifferential k K]
  exact (LinearMap.bijective_comp_iff.1 h).2.1

end Splitting

end LogKaehlerDifferential

end TauCeti
