/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
public import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Frobenius on the principal Fontaine envelope

A Frobenius lift on a `ℤ_[p]`-algebra extends to its principal envelope. In particular,
for a perfect ring `S` of characteristic `p` and `ξ ∈ W(S)`, Witt Frobenius extends to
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

section FrobeniusLift

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
  (ξ : A) (φ : A →+* A) (hφ : DeltaRing.IsFrobeniusLift p φ)

local notation "D" => periodPDEnvelope p A ξ

include hφ in
/-- The image under a Frobenius lift of the principal generator is divisible by `p`
in its divided-power envelope, including when `p = 2`. -/
theorem algebraMap_frobeniusLift_mem_span_natCast :
    algebraMap A D (φ ξ) ∈ Ideal.span {(p : D)} := by
  have hdiff : (p : D) ∣ algebraMap A D (φ ξ) - algebraMap A D ξ ^ p := by
    simpa only [map_sub, map_pow, map_natCast] using
      map_dvd (algebraMap A D) (hφ.dvd_sub_pow ξ)
  have hpow : (p : D) ∣ algebraMap A D ξ ^ p := by
    rw [← factorial_mul_dp]
    exact (Nat.cast_dvd_cast (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)).mul_right _
  exact Ideal.mem_span_singleton.mpr (by simpa using dvd_add hdiff hpow)

/-- The endomorphism induced by a Frobenius lift on the principal Fontaine
divided-power envelope. -/
def frobeniusLift : D →+* D :=
  (φ).mapPeriodPDEnvelopeOfMem
    (by
      rw [pdIdeal_eq_sup]
      exact Ideal.mem_sup_right (algebraMap_frobeniusLift_mem_span_natCast p A ξ φ hφ))

/-- The envelope map extends the given Frobenius lift. -/
@[simp]
theorem frobeniusLift_algebraMap (a : A) :
    frobeniusLift p A ξ φ hφ (algebraMap A D a) = algebraMap A D (φ a) :=
  (φ).mapPeriodPDEnvelopeOfMem_algebraMap _ a

/-- Frobenius sends the explicit generators to the divided powers of `φ(ξ)`. -/
@[simp]
theorem frobeniusLift_dp (n : ℕ) :
    frobeniusLift p A ξ φ hφ (dp p A ξ n) =
      (dividedPowers p A ξ).dpow n (algebraMap A D (φ ξ)) :=
  (φ).mapPeriodPDEnvelopeOfMem_dp _ n

/-- Frobenius sends the base-compatible divided-power ideal into `pD`. -/
theorem map_frobeniusLift_pdIdeal_le_span_natCast :
    (pdIdeal p A ξ).map (frobeniusLift p A ξ φ hφ) ≤ Ideal.span {(p : D)} := by
  rw [pdIdeal_eq_sup, Ideal.map_sup, sup_le_iff, Ideal.map_le_iff_le_comap, xiIdeal_le_iff]
  constructor
  · intro n hn
    rw [Ideal.mem_comap, frobeniusLift_dp]
    exact (isSubDPIdeal_span_singleton_natCast p A ξ).dpow_mem n hn
      (algebraMap_frobeniusLift_mem_span_natCast p A ξ φ hφ)
  · simp

/-- Frobenius on the algebraic envelope preserves its base-compatible divided powers. -/
theorem isDPMorphism_frobeniusLift :
    IsDPMorphism (dividedPowers p A ξ) (dividedPowers p A ξ) (frobeniusLift p A ξ φ hφ) :=
  (φ).isDPMorphism_mapPeriodPDEnvelopeOfMem _

/-- Maps commuting with Frobenius lifts intertwine their extensions to the envelopes. -/
theorem frobeniusLift_map {B : Type*} [CommRing B] [Algebra ℤ_[p] B] (η : B)
    (ψ : B →+* B) (hψ : DeltaRing.IsFrobeniusLift p ψ) (f : A →+* B)
    (h : η ∣ f ξ) (hcomm : ψ.comp f = f.comp φ) (x : D) :
    frobeniusLift p B η ψ hψ (f.mapPeriodPDEnvelope h x) =
      f.mapPeriodPDEnvelope h (frobeniusLift p A ξ φ hφ x) := by
  have he : (frobeniusLift p B η ψ hψ).comp (f.mapPeriodPDEnvelope h) =
      (f.mapPeriodPDEnvelope h).comp (frobeniusLift p A ξ φ hφ) := by
    apply ringHom_ext p A ξ (isSMulRegular_factorial p B η)
    intro a
    simpa using congrArg (algebraMap B (periodPDEnvelope p B η)) (RingHom.congr_fun hcomm a)
  exact RingHom.congr_fun he x

end FrobeniusLift

variable (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (_root_.WittVector p S)] (ξ : _root_.WittVector p S)

local notation "W" => _root_.WittVector p S
local notation "D" => periodPDEnvelope p W ξ
local notation "φ" => (_root_.WittVector.frobenius : W →+* W)

/-- The image of the Witt Frobenius of the principal generator is divisible by `p`
in its divided-power envelope, including when `p = 2`. -/
theorem algebraMap_frobenius_mem_span_natCast :
    algebraMap W D (φ ξ) ∈ Ideal.span {(p : D)} :=
  algebraMap_frobeniusLift_mem_span_natCast p W ξ φ
    (_root_.WittVector.isFrobeniusLift_frobenius p S)

/-- Witt Frobenius on the principal Fontaine divided-power envelope. -/
def wittFrobenius : D →+* D :=
  frobeniusLift p W ξ φ (_root_.WittVector.isFrobeniusLift_frobenius p S)

/-- The envelope Frobenius extends Witt Frobenius. -/
@[simp]
theorem wittFrobenius_algebraMap (a : W) :
    wittFrobenius p S ξ (algebraMap W D a) = algebraMap W D (φ a) :=
  frobeniusLift_algebraMap p W ξ φ (_root_.WittVector.isFrobeniusLift_frobenius p S) a

/-- Frobenius sends the explicit generators to the divided powers of `φ(ξ)`. -/
@[simp]
theorem wittFrobenius_dp (n : ℕ) :
    wittFrobenius p S ξ (dp p W ξ n) =
      (dividedPowers p W ξ).dpow n (algebraMap W D (φ ξ)) :=
  frobeniusLift_dp p W ξ φ (_root_.WittVector.isFrobeniusLift_frobenius p S) n

/-- Frobenius sends the base-compatible divided-power ideal into `pD`. -/
theorem map_wittFrobenius_pdIdeal_le_span_natCast :
    (pdIdeal p W ξ).map (wittFrobenius p S ξ) ≤ Ideal.span {(p : D)} :=
  map_frobeniusLift_pdIdeal_le_span_natCast p W ξ φ
    (_root_.WittVector.isFrobeniusLift_frobenius p S)

/-- Frobenius on the algebraic envelope preserves its base-compatible divided powers. -/
theorem isDPMorphism_wittFrobenius :
    IsDPMorphism (dividedPowers p W ξ) (dividedPowers p W ξ) (wittFrobenius p S ξ) :=
  isDPMorphism_frobeniusLift p W ξ φ (_root_.WittVector.isFrobeniusLift_frobenius p S)

/-- Maps of perfect coefficient rings that preserve the principal ideal intertwine
Frobenius on the corresponding envelopes. In particular this applies to automorphisms
preserving a Fontaine kernel. -/
theorem wittFrobenius_map {T : Type*} [CommRing T] [CharP T p] [PerfectRing T p]
    [Algebra ℤ_[p] (_root_.WittVector p T)] (f : S →+* T) (η : _root_.WittVector p T)
    (h : η ∣ _root_.WittVector.map f ξ) (x : D) :
    wittFrobenius p T η ((_root_.WittVector.map f).mapPeriodPDEnvelope h x) =
      (_root_.WittVector.map f).mapPeriodPDEnvelope h (wittFrobenius p S ξ x) := by
  apply frobeniusLift_map
  ext a
  simp

end TauCeti.periodPDEnvelope

namespace TauCeti.periodPDEnvelopeCompletion

/-- The completed extension of a Frobenius lift sends the base-compatible divided-power
ideal into `p` times the completed envelope. -/
theorem map_frobeniusLift_pdIdeal_le_span_natCast (p : ℕ) [Fact p.Prime]
    (A : Type*) [CommRing A] [Algebra ℤ_[p] A] (ξ : A) (φ : A →+* A)
    (hφ : DeltaRing.IsFrobeniusLift p φ) :
    (pdIdeal p A ξ).map (periodPDEnvelope.frobeniusLift p A ξ φ hφ).mapPeriodPDEnvelopeCompletion ≤
      Ideal.span {(p : periodPDEnvelopeCompletion p A ξ)} := by
  rw [pdIdeal_def, Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  simp only [Ideal.mem_comap, RingHom.comp_apply, RingHom.mapPeriodPDEnvelopeCompletion_of]
  simpa only [Ideal.map_span_natCast] using
    Ideal.mem_map_of_mem (algebraMap (periodPDEnvelope p A ξ) (periodPDEnvelopeCompletion p A ξ))
      (periodPDEnvelope.map_frobeniusLift_pdIdeal_le_span_natCast p A ξ φ hφ
        (Ideal.mem_map_of_mem _ hx))

variable (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (_root_.WittVector p S)] (ξ : _root_.WittVector p S)

local notation "W" => _root_.WittVector p S
local notation "D" => periodPDEnvelope p W ξ
local notation "Dhat" => periodPDEnvelopeCompletion p W ξ
local notation "ι" => algebraMap D Dhat
local notation "F" => periodPDEnvelope.wittFrobenius p S ξ
local notation "I" => Ideal.span {(p : D)}

/-- The continuous extension of Witt Frobenius to the completed principal envelope. -/
def wittFrobenius : Dhat →+* Dhat :=
  (F).mapPeriodPDEnvelopeCompletion

/-- The completed Frobenius agrees with the algebraic envelope Frobenius. -/
@[simp]
theorem wittFrobenius_of (x : D) : wittFrobenius p S ξ (ι x) = ι (F x) :=
  (F).mapPeriodPDEnvelopeCompletion_of x

/-- The completed Frobenius extends Witt Frobenius on the base ring. -/
@[simp]
theorem wittFrobenius_algebraMap (a : W) :
    wittFrobenius p S ξ (algebraMap W Dhat a) =
      algebraMap W Dhat (_root_.WittVector.frobenius a) := by
  rw [IsScalarTower.algebraMap_apply W D Dhat, wittFrobenius_of,
    periodPDEnvelope.wittFrobenius_algebraMap, ← IsScalarTower.algebraMap_apply W D Dhat]

/-- Frobenius on the completed envelope is continuous for its `p`-adic topology. -/
theorem continuous_wittFrobenius : Continuous (wittFrobenius p S ξ) :=
  (F).continuous_mapPeriodPDEnvelopeCompletion

/-- Reduction of the completed Frobenius is the map induced by Frobenius on `D/p^n`. -/
@[simp]
theorem evalₐ_wittFrobenius (n : ℕ) (x : Dhat) :
    AdicCompletion.evalₐ I n (wittFrobenius p S ξ x) =
      Ideal.quotientMap (I ^ n) F
        ((Ideal.pow_right_mono Ideal.span_natCast_le_comap n).trans (Ideal.le_comap_pow _ n))
        (AdicCompletion.evalₐ I n x) :=
  (F).evalₐ_mapPeriodPDEnvelopeCompletion n x

/-- Completed Frobenius sends the completed base-compatible divided-power ideal into
`p` times the completed envelope. -/
theorem map_wittFrobenius_pdIdeal_le_span_natCast :
    (pdIdeal p W ξ).map (wittFrobenius p S ξ) ≤ Ideal.span {(p : Dhat)} :=
  map_frobeniusLift_pdIdeal_le_span_natCast p W ξ _
    (_root_.WittVector.isFrobeniusLift_frobenius p S)

/-- Completed Frobenius preserves the completed divided powers. -/
theorem isDPMorphism_wittFrobenius :
    IsDPMorphism (dividedPowers p W ξ) (dividedPowers p W ξ) (wittFrobenius p S ξ) :=
  (F).isDPMorphism_mapPeriodPDEnvelopeCompletion
    (periodPDEnvelope.isDPMorphism_wittFrobenius p S ξ)

/-- A ring endomorphism extending the algebraic envelope Frobenius is the constructed
completed Frobenius. Continuity need not be assumed separately. -/
theorem wittFrobenius_unique (g : Dhat →+* Dhat)
    (hg : ∀ x : D, g (ι x) = ι (F x)) : g = wittFrobenius p S ξ :=
  (F).mapPeriodPDEnvelopeCompletion_unique g hg

end TauCeti.periodPDEnvelopeCompletion
