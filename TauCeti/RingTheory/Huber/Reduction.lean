/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.Analysis.Normed.Ring.UnitBall
public import TauCeti.Topology.Algebra.Valued.Integer
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Canonical reduction of a nonarchimedean topological ring

The canonical reduction is `A° / A°°`, using the native power-bounded subring and its
ideal of topologically nilpotent elements. It is always reduced, even when `A` is not:
topological nilpotence of a positive power implies topological nilpotence of the element.
No completeness, uniformity or noetherianity is required. A topological ring isomorphism
induces a ring isomorphism of canonical reductions, and more generally a continuous ring
homomorphism carrying `A°` into `B°` induces a ring homomorphism `A° / A°° → B° / B°°`,
functorially; for a topological ring isomorphism it underlies the induced isomorphism
(`TauCeti.Huber.CanonicalReduction.toRingHom_ringEquiv`).

For an ultrametric normed field `K`, `K°` is a local ring with maximal ideal `K°°`, canonically
isomorphic to the valuation ring `𝒪[K]`, so `CanonicalReduction K ≃+* 𝓀[K]`. When `K` is
nontrivially normed, the canonical reduction of any nonarchimedean topological `K`-algebra with
continuous scalar multiplication inherits a natural `𝓀[K]`-algebra structure, under which
`CanonicalReduction K ≃ₐ[𝓀[K]] 𝓀[K]`.

For an ultrametric seminormed ring with a power-multiplicative norm, `A°°` consists of the
power-bounded elements of norm less than one. When `A°` is moreover the closed unit ball, as it is
in the presence of a pseudouniformiser, `A°°` is the open-ball ideal `TauCeti.unitBallIdeal A`, so
the canonical reduction is the residue ring of the norm.

## Main definitions

* `TauCeti.Huber.CanonicalReduction`: the quotient `A° / A°°`.
* `TauCeti.Huber.CanonicalReduction.ringEquiv`: ring isomorphism on canonical reductions induced by
  a topological ring isomorphism.
* `TauCeti.Huber.CanonicalReduction.map`: ring homomorphism on canonical reductions induced by a
  continuous ring homomorphism carrying power-bounded elements to power-bounded elements.
* `TauCeti.Huber.canonicalReductionRingEquivResidueField`: `CanonicalReduction K ≃+* 𝓀[K]` for an
  ultrametric normed field `K`.
* `TauCeti.Huber.instAlgebraResidueFieldCanonicalReduction` and
  `TauCeti.Huber.canonicalReductionAlgEquivResidueField`: the natural `𝓀[K]`-algebra structure on
  `CanonicalReduction A` and `CanonicalReduction K ≃ₐ[𝓀[K]] 𝓀[K]`.

## Main results

* `TauCeti.Huber.mem_topologicallyNilpotentIdeal_iff_norm_lt_one_of_isPowMul` and
  `TauCeti.Huber.map_topologicallyNilpotentIdeal_eq_unitBallIdeal_of_isPowMul`: for a
  power-multiplicative norm, `A°°` is the ideal of elements of norm less than one.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§6.3.1.
-/

public section

open Filter Topology IsLocalRing
open scoped NormedField Valued

namespace TauCeti.Huber

section Basic

variable (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
    [ContinuousMul A]

/-- The ideal of topologically nilpotent elements in the power-bounded subring is radical. -/
theorem isRadical_topologicallyNilpotentIdeal : (topologicallyNilpotentIdeal A).IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr
  intro a ha
  rw [mem_topologicallyNilpotentIdeal] at ha ⊢
  exact (isTopologicallyNilpotent_pow_iff two_ne_zero).mp ha

variable {A} in
/-- A natural number that is topologically nilpotent in `A`, such as a prime `p` in a perfectoid
ring, lies in `A°°`. -/
theorem natCast_mem_topologicallyNilpotentIdeal {n : ℕ} (hn : IsTopologicallyNilpotent (n : A)) :
    (n : powerBoundedSubring A) ∈ topologicallyNilpotentIdeal A :=
  mem_topologicallyNilpotentIdeal.mpr (by rwa [SubringClass.coe_natCast])

/-- The canonical reduction `A° / A°°` of a nonarchimedean topological ring. -/
abbrev CanonicalReduction := powerBoundedSubring A ⧸ topologicallyNilpotentIdeal A

instance : IsReduced (CanonicalReduction A) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_topologicallyNilpotentIdeal A)

end Basic

section Equiv

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
    [ContinuousMul A] [CommRing B] [TopologicalSpace B] [NonarchimedeanAddGroup B]
    [ContinuousMul B]

/-- A topological ring isomorphism induces a ring isomorphism of canonical reductions. -/
def CanonicalReduction.ringEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) : CanonicalReduction A ≃+* CanonicalReduction B :=
  Ideal.quotientEquiv (topologicallyNilpotentIdeal A) (topologicallyNilpotentIdeal B)
    (powerBoundedSubringEquiv e he he') (map_topologicallyNilpotentIdeal e he he').symm

@[simp]
theorem CanonicalReduction.ringEquiv_mk (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (a : powerBoundedSubring A) :
    CanonicalReduction.ringEquiv e he he' (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (powerBoundedSubringEquiv e he he' a) :=
  Ideal.quotientEquiv_mk _ _ _ _ a

@[simp]
theorem CanonicalReduction.ringEquiv_symm_mk (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (b : powerBoundedSubring B) :
    (CanonicalReduction.ringEquiv e he he').symm (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ ((powerBoundedSubringEquiv e he he').symm b) :=
  (CanonicalReduction.ringEquiv e he he').symm_apply_eq.mpr <| by
    rw [CanonicalReduction.ringEquiv_mk, RingEquiv.apply_symm_apply]

theorem CanonicalReduction.ringEquiv_symm (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) :
    (CanonicalReduction.ringEquiv e he he').symm =
      CanonicalReduction.ringEquiv e.symm he' (by simpa using he) := by
  ext x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (CanonicalReduction.ringEquiv e he he').symm_apply_eq.mpr ?_
  simp only [CanonicalReduction.ringEquiv_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (by simp))

end Equiv

section Map

variable {A B C : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
    [ContinuousMul A] [CommRing B] [TopologicalSpace B] [NonarchimedeanAddGroup B]
    [ContinuousMul B] [CommRing C] [TopologicalSpace C] [NonarchimedeanAddGroup C]
    [ContinuousMul C]

/-- The ring homomorphism `A° / A°° → B° / B°°` of canonical reductions induced by a continuous
ring homomorphism `φ : A → B` carrying `A°` into `B°`: continuity makes `φ` carry topologically
nilpotent elements to topologically nilpotent elements. A continuous ring homomorphism need not
carry `A°` into `B°`, which is why this is a hypothesis. -/
noncomputable def CanonicalReduction.map (φ : A →+* B) (hφ : Continuous φ)
    (hplus : ∀ a ∈ powerBoundedSubring A, φ a ∈ powerBoundedSubring B) :
    CanonicalReduction A →+* CanonicalReduction B :=
  Ideal.quotientMap _ (φ.restrict _ _ hplus) fun _ ha ↦
    mem_topologicallyNilpotentIdeal.mpr ((mem_topologicallyNilpotentIdeal.mp ha).map hφ)

@[simp]
theorem CanonicalReduction.map_mk (φ : A →+* B) (hφ : Continuous φ)
    (hplus : ∀ a ∈ powerBoundedSubring A, φ a ∈ powerBoundedSubring B)
    (a : powerBoundedSubring A) :
    CanonicalReduction.map φ hφ hplus (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (φ.restrict _ _ hplus a) :=
  Ideal.quotientMap_mk

/-- The identity induces the identity on canonical reductions. -/
@[simp]
theorem CanonicalReduction.map_id :
    CanonicalReduction.map (RingHom.id A) continuous_id (fun _ ha ↦ ha) = RingHom.id _ :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- The map on canonical reductions is functorial. -/
theorem CanonicalReduction.map_comp (ψ : B →+* C) (hψ : Continuous ψ)
    (hψplus : ∀ b ∈ powerBoundedSubring B, ψ b ∈ powerBoundedSubring C)
    (φ : A →+* B) (hφ : Continuous φ)
    (hφplus : ∀ a ∈ powerBoundedSubring A, φ a ∈ powerBoundedSubring B) :
    CanonicalReduction.map (ψ.comp φ) (hψ.comp hφ) (fun a ha ↦ hψplus _ (hφplus a ha)) =
      (CanonicalReduction.map ψ hψ hψplus).comp (CanonicalReduction.map φ hφ hφplus) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- The ring homomorphism underlying the isomorphism of canonical reductions induced by a
topological ring isomorphism `e` is the map of canonical reductions induced by `e`. -/
theorem CanonicalReduction.toRingHom_ringEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) :
    (CanonicalReduction.ringEquiv e he he').toRingHom =
      CanonicalReduction.map e.toRingHom he
        fun _ ha ↦ mem_powerBoundedSubring.mpr <|
          (isPowerBounded_ringEquiv_iff e he he').mpr (mem_powerBoundedSubring.mp ha) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ringEquiv_mk,
      map_mk]
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (powerBoundedSubringEquiv_apply e he he' a))

end Map

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The canonical reduction of an ultrametric normed field `K` is its valuation residue field
`𝓀[K]`.** -/
noncomputable def canonicalReductionRingEquivResidueField : CanonicalReduction K ≃+* 𝓀[K] :=
  Ideal.quotientEquiv (topologicallyNilpotentIdeal K) (maximalIdeal 𝒪[K])
    powerBoundedSubringEquivInteger
    (by
      rw [← maximalIdeal_powerBoundedSubring,
        IsLocalRing.map_maximalIdeal_of_surjective _ powerBoundedSubringEquivInteger.surjective])

@[simp]
theorem canonicalReductionRingEquivResidueField_mk (x : powerBoundedSubring K) :
    canonicalReductionRingEquivResidueField (Ideal.Quotient.mk _ x) =
      residue 𝒪[K] (powerBoundedSubringEquivInteger x) :=
  Ideal.quotientEquiv_mk _ _ _ _ x

@[simp]
theorem canonicalReductionRingEquivResidueField_symm_residue (c : 𝒪[K]) :
    canonicalReductionRingEquivResidueField.symm (residue 𝒪[K] c) =
      Ideal.Quotient.mk _ (powerBoundedSubringEquivInteger.symm c) :=
  canonicalReductionRingEquivResidueField.symm_apply_eq.mpr
    (((canonicalReductionRingEquivResidueField_mk _).trans
      (congrArg (residue 𝒪[K]) (powerBoundedSubringEquivInteger.apply_symm_apply c))).symm)

end NormedField

section PowMul

variable {R : Type*} [SeminormedCommRing R]

/-- **`R°°` for a power-multiplicative norm.** If `‖x ^ n‖ = ‖x‖ ^ n` for all `n ≥ 1`, a
power-bounded element lies in `R°°` exactly when its norm is less than one. -/
theorem mem_topologicallyNilpotentIdeal_iff_norm_lt_one_of_isPowMul [NonarchimedeanAddGroup R]
    (hR : IsPowMul (‖·‖ : R → ℝ)) {a : powerBoundedSubring R} :
    a ∈ topologicallyNilpotentIdeal R ↔ ‖(a : R)‖ < 1 :=
  mem_topologicallyNilpotentIdeal.trans (isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul hR)

/-- **`R°°` is the open-ball ideal for a power-multiplicative norm.** If `‖1‖ = 1`, the norm is
power-multiplicative and `R°` is the closed unit ball `R⁰` (for instance when `R` has a
pseudouniformiser, `TauCeti.Huber.IsPseudoUniformizer.coe_powerBoundedSubring_eq_closedBall`),
then transporting `R°°` to `R⁰` gives the ideal `TauCeti.unitBallIdeal R` of elements of norm
less than one, so `Ideal.quotientEquiv` identifies `R° ⧸ R°°` with `R⁰ ⧸ R⁰⁰`. -/
theorem map_topologicallyNilpotentIdeal_eq_unitBallIdeal_of_isPowMul [IsUltrametricDist R]
    [NormOneClass R] (hR : IsPowMul (‖·‖ : R → ℝ))
    (h : powerBoundedSubring R = Subring.unitClosedBall R) :
    (topologicallyNilpotentIdeal R).map (RingEquiv.subringCongr h : _ →+* _) =
      unitBallIdeal R := by
  ext x
  simp [Ideal.map_comap_of_equiv, mem_topologicallyNilpotentIdeal_iff_norm_lt_one_of_isPowMul hR]

end PowMul

section Algebra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

section TopologicalAlgebra

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
  [ContinuousMul A] [Algebra K A] [ContinuousSMul K A]

/-- **Natural `𝓀[K]`-algebra structure on `CanonicalReduction A`.** For a nontrivially normed
ultrametric field `K` and any nonarchimedean topological `K`-algebra `A` with continuous scalar
multiplication, `𝒪[K] → A°` sends `𝓂[K]` into `A°°`, inducing `𝓀[K] →+* CanonicalReduction A`.
Nontriviality of the norm on `K` is needed: `ℚ` with the trivial norm is discrete (`𝓀[ℚ] = ℚ`)
and acts continuously on `ℚ_[p]`, whose canonical reduction `𝔽_p` admits no ring map from `ℚ`. -/
noncomputable instance instAlgebraResidueFieldCanonicalReduction :
    Algebra 𝓀[K] (CanonicalReduction A) :=
  RingHom.toAlgebra <|
    Ideal.Quotient.lift (maximalIdeal 𝒪[K])
      ((Ideal.Quotient.mk (topologicallyNilpotentIdeal A)).comp (integerToPowerBounded K A))
      fun c hc ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
          mem_topologicallyNilpotentIdeal, coe_integerToPowerBounded]
        exact IsTopologicallyNilpotent.map (continuous_algebraMap K A)
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Valued.integer.mem_maximalIdeal_iff.mp hc))

@[simp]
theorem algebraMap_canonicalReduction_residue (c : 𝒪[K]) :
    algebraMap 𝓀[K] (CanonicalReduction A) (residue 𝒪[K] c) =
      Ideal.Quotient.mk _ (integerToPowerBounded K A c) := (rfl)

end TopologicalAlgebra

/-- For a nontrivially normed ultrametric field `K`, `CanonicalReduction K ≃ₐ[𝓀[K]] 𝓀[K]` as
`𝓀[K]`-algebras. -/
noncomputable def canonicalReductionAlgEquivResidueField : CanonicalReduction K ≃ₐ[𝓀[K]] 𝓀[K] :=
  AlgEquiv.ofCommutes (e := canonicalReductionRingEquivResidueField (K := K)) fun x ↦ by
    obtain ⟨c, rfl⟩ := residue_surjective (R := 𝒪[K]) x
    rw [algebraMap_canonicalReduction_residue, canonicalReductionRingEquivResidueField_mk,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact congrArg (residue 𝒪[K]) (Subtype.ext (by simp))

@[simp]
theorem coe_canonicalReductionAlgEquivResidueField :
    ⇑(canonicalReductionAlgEquivResidueField (K := K)) =
      ⇑(canonicalReductionRingEquivResidueField (K := K)) :=
  funext fun _ ↦ rfl

@[simp]
theorem coe_canonicalReductionAlgEquivResidueField_symm :
    ⇑(canonicalReductionAlgEquivResidueField (K := K)).symm =
      ⇑(canonicalReductionRingEquivResidueField (K := K)).symm :=
  funext fun _ ↦ rfl

@[simp]
theorem toRingEquiv_canonicalReductionAlgEquivResidueField :
    (canonicalReductionAlgEquivResidueField (K := K) : CanonicalReduction K ≃+* 𝓀[K]) =
      canonicalReductionRingEquivResidueField := by
  ext x
  simp [coe_canonicalReductionAlgEquivResidueField]

theorem canonicalReductionAlgEquivResidueField_mk (x : powerBoundedSubring K) :
    canonicalReductionAlgEquivResidueField (Ideal.Quotient.mk _ x) =
      residue 𝒪[K] (powerBoundedSubringEquivInteger x) :=
  (congrFun coe_canonicalReductionAlgEquivResidueField _).trans
    (canonicalReductionRingEquivResidueField_mk x)

theorem canonicalReductionAlgEquivResidueField_symm_residue (c : 𝒪[K]) :
    canonicalReductionAlgEquivResidueField.symm (residue 𝒪[K] c) =
      Ideal.Quotient.mk _ (powerBoundedSubringEquivInteger.symm c) :=
  (congrFun coe_canonicalReductionAlgEquivResidueField_symm _).trans
    (canonicalReductionRingEquivResidueField_symm_residue c)

end Algebra

end TauCeti.Huber
