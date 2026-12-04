/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedDividedPowers
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Frobenius on the principal Fontaine envelope

For a perfect ring `S` of characteristic `p` and `ξ ∈ W(S)`, Witt Frobenius extends to
an endomorphism of the explicit principal envelope and continuously to its ordinary
`p`-adic completion. For Fontaine data this supplies Frobenius on `A_cris`.

The key estimate is `φ(ξ) ∈ pD`: Witt Frobenius satisfies `φ(ξ) ≡ ξ^p mod p`, and
`ξ^p = p! γ_p(ξ)` in the envelope. Consequently Frobenius sends the entire
base-compatible divided-power ideal `J₀ + pD` into `pD`, and preserves its divided
powers. The completed endomorphism is uniquely determined by its values on the
uncompleted envelope.
No regularity of `ξ` or primitivity hypothesis is needed for these constructions.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§2.2–2.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open DividedPowers Ideal Topology

namespace TauCeti.periodPDEnvelope

variable (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (_root_.WittVector p S)] (ξ : _root_.WittVector p S)

local notation "W" => _root_.WittVector p S
local notation "D" => periodPDEnvelope p W ξ
local notation "φ" => (_root_.WittVector.frobenius : W →+* W)

/-- The image of the Witt Frobenius of the principal generator is divisible by `p`
in its divided-power envelope, including when `p = 2`. -/
theorem algebraMap_frobenius_mem_span_natCast :
    algebraMap W D (φ ξ) ∈ Ideal.span {(p : D)} := by
  have hdiff : (p : D) ∣ algebraMap W D (φ ξ) - algebraMap W D ξ ^ p := by
    simpa only [map_sub, map_pow, map_natCast] using
      map_dvd (algebraMap W D) ((_root_.WittVector.isFrobeniusLift_frobenius p S).dvd_sub_pow ξ)
  have hpow : (p : D) ∣ algebraMap W D ξ ^ p := by
    rw [← factorial_mul_dp]
    exact (Nat.cast_dvd_cast (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)).mul_right _
  exact Ideal.mem_span_singleton.mpr (by simpa using dvd_add hdiff hpow)

/-- Witt Frobenius on the principal Fontaine divided-power envelope. -/
def wittFrobenius : D →+* D :=
  (φ).mapPeriodPDEnvelopeOfMem
    (by
      rw [pdIdeal_eq_sup]
      exact Ideal.mem_sup_right (algebraMap_frobenius_mem_span_natCast p S ξ))

/-- The envelope Frobenius extends Witt Frobenius. -/
@[simp]
theorem wittFrobenius_algebraMap (a : W) :
    wittFrobenius p S ξ (algebraMap W D a) = algebraMap W D (φ a) :=
  (φ).mapPeriodPDEnvelopeOfMem_algebraMap _ a

/-- Frobenius sends the explicit generators to the divided powers of `φ(ξ)`. -/
@[simp]
theorem wittFrobenius_dp (n : ℕ) :
    wittFrobenius p S ξ (dp p W ξ n) =
      (dividedPowers p W ξ).dpow n (algebraMap W D (φ ξ)) :=
  (φ).mapPeriodPDEnvelopeOfMem_dp _ n

/-- Frobenius sends the base-compatible divided-power ideal into `pD`. -/
theorem map_wittFrobenius_pdIdeal_le_span_natCast :
    (pdIdeal p W ξ).map (wittFrobenius p S ξ) ≤ Ideal.span {(p : D)} := by
  rw [pdIdeal_eq_sup, Ideal.map_sup, sup_le_iff, Ideal.map_le_iff_le_comap, xiIdeal_le_iff]
  constructor
  · intro n hn
    rw [Ideal.mem_comap, wittFrobenius_dp]
    exact (isSubDPIdeal_span_singleton_natCast p W ξ).dpow_mem n hn
      (algebraMap_frobenius_mem_span_natCast p S ξ)
  · simp

/-- Frobenius on the algebraic envelope preserves its base-compatible divided powers. -/
theorem isDPMorphism_wittFrobenius :
    IsDPMorphism (dividedPowers p W ξ) (dividedPowers p W ξ) (wittFrobenius p S ξ) :=
  (φ).isDPMorphism_mapPeriodPDEnvelopeOfMem _

/-- Maps of perfect coefficient rings that preserve the principal ideal intertwine
Frobenius on the corresponding envelopes. In particular this applies to automorphisms
preserving a Fontaine kernel. -/
theorem wittFrobenius_map {T : Type*} [CommRing T] [CharP T p] [PerfectRing T p]
    [Algebra ℤ_[p] (_root_.WittVector p T)] (f : S →+* T) (η : _root_.WittVector p T)
    (h : η ∣ _root_.WittVector.map f ξ) (x : D) :
    wittFrobenius p T η ((_root_.WittVector.map f).mapPeriodPDEnvelope h x) =
      (_root_.WittVector.map f).mapPeriodPDEnvelope h (wittFrobenius p S ξ x) := by
  have he : (wittFrobenius p T η).comp ((_root_.WittVector.map f).mapPeriodPDEnvelope h) =
      ((_root_.WittVector.map f).mapPeriodPDEnvelope h).comp (wittFrobenius p S ξ) := by
    apply ringHom_ext p W ξ (isSMulRegular_factorial p (_root_.WittVector p T) η)
    intro a
    simp
  exact RingHom.congr_fun he x

end TauCeti.periodPDEnvelope

namespace TauCeti.periodPDEnvelopeCompletion

variable (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (_root_.WittVector p S)] (ξ : _root_.WittVector p S)

local notation "W" => _root_.WittVector p S
local notation "D" => periodPDEnvelope p W ξ
local notation "Dhat" => periodPDEnvelopeCompletion p W ξ
local notation "ι" => algebraMap D Dhat
local notation "F" => periodPDEnvelope.wittFrobenius p S ξ
local notation "I" => Ideal.span {(p : D)}

/-- Use the canonical integer algebra to apply the completion functor to ring maps. -/
local instance : Algebra ℤ D := Ring.toIntAlgebra _

/-- The continuous extension of Witt Frobenius to the completed principal envelope. -/
def wittFrobenius : Dhat →+* Dhat :=
  (AdicCompletion.mapₐ (F).toIntAlgHom Ideal.span_natCast_le_comap).toRingHom

/-- The completed Frobenius agrees with the algebraic envelope Frobenius. -/
@[simp]
theorem wittFrobenius_of (x : D) : wittFrobenius p S ξ (ι x) = ι (F x) :=
  AdicCompletion.mapₐ_of (F).toIntAlgHom Ideal.span_natCast_le_comap x

/-- The completed Frobenius extends Witt Frobenius on the base ring. -/
@[simp]
theorem wittFrobenius_algebraMap (a : W) :
    wittFrobenius p S ξ (algebraMap W Dhat a) =
      algebraMap W Dhat (_root_.WittVector.frobenius a) := by
  rw [IsScalarTower.algebraMap_apply W D Dhat, wittFrobenius_of,
    periodPDEnvelope.wittFrobenius_algebraMap, ← IsScalarTower.algebraMap_apply W D Dhat]

/-- Frobenius on the completed envelope is continuous for its `p`-adic topology. -/
theorem continuous_wittFrobenius : Continuous (wittFrobenius p S ξ) := by
  apply ((isAdic p W ξ).continuous_iff_exists_pos_pow_map_le (isAdic p W ξ)).mpr
  exact ⟨1, Nat.one_pos, by simp⟩

/-- Reduction of the completed Frobenius is the map induced by Frobenius on `D/p^n`. -/
@[simp]
theorem evalₐ_wittFrobenius (n : ℕ) (x : Dhat) :
    AdicCompletion.evalₐ I n (wittFrobenius p S ξ x) =
      Ideal.quotientMap (I ^ n) F
        ((Ideal.pow_right_mono Ideal.span_natCast_le_comap n).trans (Ideal.le_comap_pow _ n))
        (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_mapₐ (F).toIntAlgHom Ideal.span_natCast_le_comap n x

/-- Completed Frobenius sends the completed base-compatible divided-power ideal into
`p` times the completed envelope. -/
theorem map_wittFrobenius_pdIdeal_le_span_natCast :
    (pdIdeal p W ξ).map (wittFrobenius p S ξ) ≤ Ideal.span {(p : Dhat)} := by
  rw [pdIdeal_def, Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  simp only [Ideal.mem_comap, RingHom.comp_apply, wittFrobenius_of]
  simpa only [Ideal.map_span_natCast] using
    Ideal.mem_map_of_mem ι (periodPDEnvelope.map_wittFrobenius_pdIdeal_le_span_natCast p S ξ
      (Ideal.mem_map_of_mem (F) hx))

/-- Completed Frobenius preserves the completed divided powers. -/
theorem isDPMorphism_wittFrobenius :
    IsDPMorphism (dividedPowers p W ξ) (dividedPowers p W ξ) (wittFrobenius p S ξ) := by
  have hmap : (pdIdeal p W ξ).map (wittFrobenius p S ξ) ≤ pdIdeal p W ξ :=
    (map_wittFrobenius_pdIdeal_le_span_natCast p S ξ).trans
      ((Ideal.span_singleton_le_iff_mem _).mpr (natCast_mem_pdIdeal p W ξ))
  refine ⟨hmap, fun {n} x hx ↦ ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro e
  obtain ⟨a, ha, he⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ
    ((pdIdeal_def p W ξ) ▸ hx) e
  have hFa := (periodPDEnvelope.isDPMorphism_wittFrobenius p S ξ).ideal_comp
    (Ideal.mem_map_of_mem (F) ha)
  have heF : AdicCompletion.evalₐ I e (wittFrobenius p S ξ x) =
      Ideal.Quotient.mk (I ^ e) (F a) := by
    rw [evalₐ_wittFrobenius, ← he, Ideal.quotientMap_mk]
  rw [evalₐ_dividedPowers_dpow p W ξ (hmap (Ideal.mem_map_of_mem _ hx)) hFa heF,
    evalₐ_wittFrobenius, evalₐ_dividedPowers_dpow p W ξ hx ha he.symm,
    Ideal.quotientMap_mk,
    (periodPDEnvelope.isDPMorphism_wittFrobenius p S ξ).dpow_comp a ha]

/-- A ring endomorphism extending the algebraic envelope Frobenius is the constructed
completed Frobenius. Continuity need not be assumed separately. -/
theorem wittFrobenius_unique (g : Dhat →+* Dhat)
    (hg : ∀ x : D, g (ι x) = ι (F x)) : g = wittFrobenius p S ξ := by
  apply AdicCompletion.ringHom_ext (J := Ideal.span {(p : Dhat)})
    (Submodule.fg_span_singleton _)
  · simp
  · simp
  · exact RingHom.ext fun x ↦ by simpa using hg x

end TauCeti.periodPDEnvelopeCompletion
