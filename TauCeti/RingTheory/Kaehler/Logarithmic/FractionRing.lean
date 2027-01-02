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

/-!
# Logarithmic differentials of a domain and differentials of its fraction field

Let `A` be a domain with fraction field `K`, over a base ring `k`, and give `A` its canonical
prelog structure, the inclusion of the multiplicative monoid `A⁰` of nonzero elements. Every `b` in
`A⁰` is invertible in `K`, so the logarithmic differentials of `A` map to the ordinary differentials
of `K`, by `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}`, `d a ↦ d a`, `dlog b ↦ b⁻¹ • d b`. The kernel of this map is
the torsion of `ω¹_{(A, A⁰)/k}`.

Now let `A` be an algebra over a `k`-algebra `R`, such that `K` is formally étale over `R`, for
instance a separable algebraic extension of the fraction field of `R`. If the nonzero elements of
`A` act invertibly on `A ⊗[R] Ω¹_{R/k}`, then the composite
`A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is an isomorphism. Hence the first fundamental exact
sequence `A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → ω¹_{(A, A⁰)/R} → 0` is also exact on the left and
splits: the torsion of `ω¹_{(A, A⁰)/k}` is a complement of the image of `A ⊗[R] Ω¹_{R/k}`. This
applies to discrete valuation rings over the Witt vectors
(`TauCeti.RingTheory.WittVector.LogKaehlerDifferential.Absolute`).

## Main definitions

* `TauCeti.LogKaehlerDifferential.toFractionRing`: the map `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}`.

## Main results

* `TauCeti.LogKaehlerDifferential.ker_toFractionRing`: its kernel is the torsion submodule.
* `TauCeti.LogKaehlerDifferential.bijective_toFractionRing_comp_mapBaseChange_iff`: if `K` is
  formally étale over `R`, then `A ⊗[R] Ω¹_{R/k} → Ω¹_{K/k}` is an isomorphism exactly when `A⁰`
  acts invertibly on `A ⊗[R] Ω¹_{R/k}`.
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

section ToFractionRing

variable (k : Type*) {A : Type*} (K : Type*) [CommRing k] [CommRing A] [Field K]
  [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K] [IsFractionRing A K]

variable (A) in
/-- The prelog structure `A⁰ → K` induced by the canonical prelog structure of `A`. -/
private abbrev fractionRingPrelog : nonZeroDivisors A →* K :=
  (algebraMap A K : A →* K).comp (nonZeroDivisors A).subtype

omit [IsFractionRing A K] in
private theorem fractionRingPrelog_id (b : nonZeroDivisors A) :
    fractionRingPrelog A K (MonoidHom.id _ b) = algebraMap A K ((nonZeroDivisors A).subtype b) := by
  simp

private theorem isUnit_fractionRingPrelog (b : nonZeroDivisors A) :
    IsUnit (fractionRingPrelog A K b) :=
  IsLocalization.map_units K b

/-- The map `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` from the logarithmic differentials of a domain `A`, with its
canonical prelog structure, to the differentials of its fraction field `K`: it sends `d a` to `d a`
and `dlog b` to `b⁻¹ • d b`. -/
def toFractionRing : LogKaehlerDifferential k (nonZeroDivisors A).subtype ⊥ →ₗ[A] Ω[K⁄k] :=
  (ofKaehlerDifferentialEquiv k (fractionRingPrelog A K) ⊥ (isUnit_fractionRingPrelog K)
    (fun t ht ↦ by rw [Submonoid.mem_bot.1 ht]; simp)).symm.toLinearMap.restrictScalars A ∘ₗ
    map k k (.id _) (fractionRingPrelog_id K) bot_le

@[simp]
theorem toFractionRing_D (a : A) :
    toFractionRing k K (D k (nonZeroDivisors A).subtype ⊥ a) =
      KaehlerDifferential.D k K (algebraMap A K a) := by
  simp [toFractionRing]

@[simp]
theorem toFractionRing_dlog (b : nonZeroDivisors A) :
    toFractionRing k K (dlog k (nonZeroDivisors A).subtype ⊥ (.ofMul b)) =
      (algebraMap A K b)⁻¹ • KaehlerDifferential.D k K (algebraMap A K b) := by
  simp [toFractionRing]

@[simp]
theorem toFractionRing_ofKaehlerDifferential (ω : Ω[A⁄k]) :
    toFractionRing k K (ofKaehlerDifferential k (nonZeroDivisors A).subtype ⊥ ω) =
      KaehlerDifferential.map k k A K ω := by
  have h : toFractionRing k K ∘ₗ ofKaehlerDifferential k (nonZeroDivisors A).subtype ⊥ =
      KaehlerDifferential.map k k A K := by
    ext a
    simp
  exact congr($h ω)

variable {k} in
/-- Every logarithmic differential of a domain has a nonzero multiple which is an ordinary
differential, since `b • dlog b = d b`. -/
private theorem exists_smul_mem_range_ofKaehlerDifferential
    (ω : LogKaehlerDifferential k (nonZeroDivisors A).subtype ⊥) :
    ∃ b : nonZeroDivisors A,
      b • ω ∈ LinearMap.range (ofKaehlerDifferential k (nonZeroDivisors A).subtype ⊥) := by
  set L := LinearMap.range (ofKaehlerDifferential k (nonZeroDivisors A).subtype ⊥)
  suffices h : (Submodule.torsion A (_ ⧸ L)).comap L.mkQ = ⊤ by
    obtain ⟨b, hb⟩ : L.mkQ ω ∈ Submodule.torsion A (_ ⧸ L) := Submodule.mem_comap.1 (h ▸ trivial)
    exact ⟨b, (Submodule.Quotient.mk_eq_zero L).1 hb⟩
  rw [eq_top_iff, ← span_range_D_union_range_dlog, Submodule.span_le]
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · exact ⟨1, (Submodule.Quotient.mk_eq_zero L).2 ⟨KaehlerDifferential.D k A a, by simp⟩⟩
  · exact ⟨b.toMul, (Submodule.Quotient.mk_eq_zero L).2 ⟨KaehlerDifferential.D k A b.toMul, by
      simpa using D_apply_eq_smul_dlog k (nonZeroDivisors A).subtype ⊥ b.toMul⟩⟩

/-- The kernel of `ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is the torsion submodule. -/
theorem ker_toFractionRing :
    LinearMap.ker (toFractionRing k (A := A) K) =
      Submodule.torsion A (LogKaehlerDifferential k (nonZeroDivisors A).subtype ⊥) := by
  refine le_antisymm (fun ω hω ↦ ?_) ?_
  · obtain ⟨b, η, hη⟩ := exists_smul_mem_range_ofKaehlerDifferential ω
    have : Algebra.FormallyEtale A K := .of_isLocalization (nonZeroDivisors A)
    have : IsLocalizedModule (nonZeroDivisors A) (KaehlerDifferential.map k k A K) :=
      (isLocalizedModule_iff_isBaseChange _ K _).2
        (KaehlerDifferential.isBaseChange_of_formallyEtale k A K)
    have h : KaehlerDifferential.map k k A K η = KaehlerDifferential.map k k A K 0 := by
      rw [← toFractionRing_ofKaehlerDifferential, hη, Submonoid.smul_def, map_smul,
        LinearMap.mem_ker.1 hω, smul_zero, map_zero]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors A) h
    refine ⟨c * b, ?_⟩
    rw [mul_smul, ← hη, Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hc, smul_zero,
      map_zero]
  · rintro ω ⟨a, ha⟩
    have h := congrArg (toFractionRing k K) ha
    rw [Submonoid.smul_def, map_smul, map_zero, ← algebraMap_smul K] at h
    exact (IsLocalization.map_units K a).smul_eq_zero.1 h

end ToFractionRing

section Splitting

variable (k R : Type*) {A : Type*} (K : Type*) [CommRing k] [CommRing R] [CommRing A] [Field K]
  [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A] [Algebra A K] [Algebra k K]
  [Algebra R K] [IsScalarTower k A K] [IsScalarTower R A K] [IsScalarTower k R K]
  [IsFractionRing A K] [Algebra.FormallyEtale R K]

/-- Let `K` be the fraction field of `A`, and let `K` be formally étale over `R`. The map
`A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is an isomorphism exactly when every nonzerodivisor of
`A` acts invertibly on `A ⊗[R] Ω¹_{R/k}`. -/
theorem bijective_toFractionRing_comp_mapBaseChange_iff :
    Function.Bijective
        (toFractionRing k K ∘ₗ mapBaseChange k R (nonZeroDivisors A).subtype ⊥) ↔
      ∀ a : nonZeroDivisors A, IsUnit (algebraMap A (Module.End A (A ⊗[R] Ω[R⁄k])) a) := by
  have : IsLocalizedModule (nonZeroDivisors A)
      (toFractionRing k K ∘ₗ mapBaseChange k R (nonZeroDivisors A).subtype ⊥) := by
    refine (isLocalizedModule_iff_isBaseChange _ K _).2
      (.of_comp (TensorProduct.isBaseChange R Ω[R⁄k] A) ?_)
    convert KaehlerDifferential.isBaseChange_of_formallyEtale k R K
    ext r
    simp [← IsScalarTower.algebraMap_apply]
  exact IsLocalizedModule.bijective_iff_forall_isUnit _ _

omit [Algebra R K] [IsScalarTower R A K] [IsScalarTower k R K] [Algebra.FormallyEtale R K] in
/-- If `A ⊗[R] Ω¹_{R/k} → ω¹_{(A, A⁰)/k} → Ω¹_{K/k}` is an isomorphism, the image of
`A ⊗[R] Ω¹_{R/k}` in the logarithmic differentials of `A` over `k` is a complement of the torsion.
-/
theorem isCompl_range_mapBaseChange_torsion
    (h : Function.Bijective
      (toFractionRing k K ∘ₗ mapBaseChange k R (nonZeroDivisors A).subtype ⊥)) :
    IsCompl (LinearMap.range (mapBaseChange k R (nonZeroDivisors A).subtype ⊥))
      (Submodule.torsion A (LogKaehlerDifferential k (nonZeroDivisors A).subtype ⊥)) := by
  rw [← ker_toFractionRing k K]
  refine ⟨Submodule.disjoint_def.2 ?_, Submodule.codisjoint_iff_exists_add_eq.2 fun ω ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    rw [(map_eq_zero_iff _ h.injective).1 hx, map_zero]
  · obtain ⟨x, hx⟩ := h.surjective (toFractionRing k K ω)
    exact ⟨_, ω - mapBaseChange k R _ ⊥ x, ⟨x, rfl⟩, by simp [← hx], by simp⟩

end Splitting

end LogKaehlerDifferential

end TauCeti
