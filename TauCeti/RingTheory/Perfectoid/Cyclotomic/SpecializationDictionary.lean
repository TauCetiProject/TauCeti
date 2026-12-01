/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.PreTilt.Residue
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# The specialization dictionary of `A_inf`

The comparison theorems of integral `p`-adic Hodge theory specialize `A_inf`-cohomology along a
fixed collection of coefficient maps out of `A_inf = W(O_C♭)`: Fontaine's map `θ : A_inf → O_C`,
its Frobenius twist `θ' = θ ∘ φ⁻¹`, the Witt residue specialization `w : A_inf → W(k)` to the
crystalline coefficients of the special fibre, and the period maps `A_inf → A_cris → B_dR⁺`. These
are normalized by the cyclotomic elements `μ = [ε] - 1` and `ξ = ∑_{j < p} [ε ^ (1 / p)] ^ j`,
with `ξ' = φ(ξ)`.

A `TauCeti.SpecializationDictionary A O W Acrys BdRPlus` bundles these maps and elements for an
abstract ring `A` with a Frobenius automorphism `φ`. The predicate
`TauCeti.SpecializationDictionary.IsNormalized d p` records the equations relating them:

* `θ' = θ ∘ φ⁻¹`, and the arrow `A → B_dR⁺` factors through `A_cris`;
* `ker θ = (ξ)`;
* `w(ξ) = p`, `w(μ) = 0`, and `w ∘ φ = F ∘ w` for the Frobenius `F` of `W`;
* `μ = ξ · φ⁻¹(μ)`, the meaning of `ξ = μ / φ⁻¹(μ)` without division.

From these follow `θ(ξ) = θ(μ) = 0`, `ker θ' = (ξ')`, `θ'(ξ') = 0` and `w(ξ') = p`. The two maps `θ`
and `w` are told apart by `ξ`: `θ(ξ) = 0` while `w(ξ) = p`.

The standard dictionary
`TauCeti.SpecializationDictionary.standard O p Acrys toAcrys acrysToBdRPlus ε` of a local
`p`-adically complete ring `O` and `ε ∈ O♭` takes `A = W(O♭)` with its Witt vector
Frobenius, Fontaine's map `WittVector.fontaineTheta`, the shifted map
`TauCeti.WittVector.fontaineThetaShifted O p 1`, the Witt residue specialization
`WittVector.map (PreTilt.residue O p)` with the Frobenius of `W(k)`, the canonical map
`A_inf → A_inf[1/p] → BDeRhamPlus O p`, and the periods `TauCeti.WittVector.cyclotomicXi p ε` and
`TauCeti.WittVector.cyclotomicMu p ε`. The ring `A_cris` and its two maps are parameters. When `O`
is a local domain that is a ring of integral elements of a perfectoid Tate ring, for instance
`O = O_C`, the system `ε` is primitive (`PreTilt.IsPrimitiveRootSystem`), and `A_cris → B_dR⁺`
restricts on `A_inf` to the canonical map, the standard dictionary is normalized
(`TauCeti.SpecializationDictionary.standard_isNormalized`).

## Main definitions

* `TauCeti.SpecializationDictionary`: the coefficient maps and periods.
* `TauCeti.SpecializationDictionary.xiTilde`: `ξ' = φ(ξ)`.
* `TauCeti.SpecializationDictionary.IsNormalized`: the normalization equations.
* `TauCeti.SpecializationDictionary.standard`: the dictionary of `A_inf = W(O♭)`.

## Main results

* `TauCeti.SpecializationDictionary.IsNormalized.theta_xi`,
  `TauCeti.SpecializationDictionary.IsNormalized.theta_mu`,
  `TauCeti.SpecializationDictionary.IsNormalized.ker_thetaTilde`,
  `TauCeti.SpecializationDictionary.IsNormalized.thetaTilde_xiTilde`,
  `TauCeti.SpecializationDictionary.IsNormalized.witt_xiTilde`: the derived normalizations.
* `TauCeti.SpecializationDictionary.standard_isNormalized`: the standard dictionary is normalized.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, §1.2, §3.1, Lemma 3.12,
  Example 3.16, Definition 3.22 and §4.3.
-/

public section

open Ideal

namespace TauCeti

/-- The coefficient maps along which `A_inf`-cohomology is specialized, with the cyclotomic
periods normalizing them. For `A = A_inf` these are a Frobenius automorphism `phi` of `A`,
Fontaine's map `theta : A → O` and its twist `thetaTilde`, the Witt residue specialization
`witt : A → W` with the Frobenius `phiW` of `W`, the period maps `toAcrys : A → A_cris`,
`acrysToBdRPlus : A_cris → B_dR⁺` and `toBdRPlus : A → B_dR⁺`, and the periods `xi` and `mu`.
Their relations are recorded by `SpecializationDictionary.IsNormalized`. -/
@[ext]
structure SpecializationDictionary (A O W Acrys BdRPlus : Type*) [CommRing A] [CommRing O]
    [CommRing W] [CommRing Acrys] [CommRing BdRPlus] where
  /-- The Frobenius automorphism `φ` of `A`. -/
  phi : A ≃+* A
  /-- Fontaine's map `θ : A → O`. -/
  theta : A →+* O
  /-- The Frobenius-twisted Fontaine map `θ' : A → O`. -/
  thetaTilde : A →+* O
  /-- The Witt residue specialization `w : A → W`. -/
  witt : A →+* W
  /-- The Frobenius `F` of `W`. -/
  phiW : W →+* W
  /-- The map `A → A_cris`. -/
  toAcrys : A →+* Acrys
  /-- The map `A_cris → B_dR⁺`. -/
  acrysToBdRPlus : Acrys →+* BdRPlus
  /-- The map `A → B_dR⁺`. -/
  toBdRPlus : A →+* BdRPlus
  /-- The period `ξ`. -/
  xi : A
  /-- The period `μ`. -/
  mu : A

namespace SpecializationDictionary

variable {A O W Acrys BdRPlus : Type*} [CommRing A] [CommRing O] [CommRing W] [CommRing Acrys]
  [CommRing BdRPlus] (d : SpecializationDictionary A O W Acrys BdRPlus)

/-- The Frobenius twist `ξ' = φ(ξ)` of the period `ξ`. -/
def xiTilde : A := d.phi d.xi

theorem xiTilde_def : d.xiTilde = d.phi d.xi := (rfl)

@[simp]
theorem phi_xi : d.phi d.xi = d.xiTilde := (rfl)

@[simp]
theorem phi_symm_xiTilde : d.phi.symm d.xiTilde = d.xi :=
  d.phi.symm_apply_apply d.xi

/-- A specialization dictionary is *normalized* at the prime `p` when its maps and periods satisfy
the equations of integral `p`-adic Hodge theory: `θ' = θ ∘ φ⁻¹`, the arrow `A → B_dR⁺` factors
through `A_cris`, `ker θ = (ξ)`, `w(ξ) = p`, `w(μ) = 0`, `w ∘ φ = F ∘ w` and `μ = ξ · φ⁻¹(μ)`.
The equations `θ(ξ) = 0` and `ker θ' = (ξ')` follow (`IsNormalized.theta_xi`,
`IsNormalized.ker_thetaTilde`). -/
structure IsNormalized (p : ℕ) : Prop where
  /-- `θ' = θ ∘ φ⁻¹`. -/
  thetaTilde_apply (x : A) : d.thetaTilde x = d.theta (d.phi.symm x)
  /-- The map `A → B_dR⁺` is the composite `A → A_cris → B_dR⁺`. -/
  period_composite (x : A) : d.acrysToBdRPlus (d.toAcrys x) = d.toBdRPlus x
  /-- The kernel of `θ` is generated by `ξ`. -/
  ker_theta : RingHom.ker d.theta = span {d.xi}
  /-- `w(ξ) = p`. -/
  witt_xi : d.witt d.xi = p
  /-- `w(μ) = 0`. -/
  witt_mu : d.witt d.mu = 0
  /-- Residue reduction intertwines the two Frobenii: `w ∘ φ = F ∘ w`. -/
  witt_frobenius (x : A) : d.witt (d.phi x) = d.phiW (d.witt x)
  /-- `μ = ξ · φ⁻¹(μ)`. -/
  mu_eq_xi_mul : d.mu = d.xi * d.phi.symm d.mu

namespace IsNormalized

variable {d} {p : ℕ} (h : d.IsNormalized p)
include h

/-- `θ(ξ) = 0`. -/
theorem theta_xi : d.theta d.xi = 0 :=
  RingHom.mem_ker.mp (h.ker_theta ▸ mem_span_singleton_self d.xi)

/-- `θ(μ) = 0`, since `ξ` divides `μ`. -/
theorem theta_mu : d.theta d.mu = 0 := by
  rw [h.mu_eq_xi_mul, map_mul, h.theta_xi, zero_mul]

/-- The kernel of `θ' = θ ∘ φ⁻¹` is generated by `ξ' = φ(ξ)`. -/
theorem ker_thetaTilde : RingHom.ker d.thetaTilde = span {d.xiTilde} := by
  ext x
  rw [RingHom.mem_ker, h.thetaTilde_apply, ← RingHom.mem_ker, h.ker_theta,
    mem_span_singleton, mem_span_singleton, ← map_dvd_iff d.phi, phi_xi,
    RingEquiv.apply_symm_apply]

/-- `θ'(ξ') = 0`. -/
theorem thetaTilde_xiTilde : d.thetaTilde d.xiTilde = 0 := by
  rw [h.thetaTilde_apply, phi_symm_xiTilde, h.theta_xi]

/-- `w(ξ') = p`. -/
theorem witt_xiTilde : d.witt d.xiTilde = p := by
  rw [← phi_xi, h.witt_frobenius, h.witt_xi, map_natCast]

end IsNormalized

section Standard

open _root_.WittVector

variable (O : Type*) [CommRing O] [IsLocalRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

/-- The standard specialization dictionary of `A_inf = W(O♭)` for a local `p`-adically complete
ring `O` with residue field `k` and `ε ∈ O♭`: the Witt vector Frobenius of `W(O♭)`, Fontaine's map
`θ`, its twist `θ ∘ φ⁻¹`, the Witt residue specialization `W(O♭) → W(k)` with the Frobenius of
`W(k)`, the canonical map `W(O♭) → W(O♭)[1/p] → B_dR⁺`, and the cyclotomic periods
`ξ = ∑_{j < p} [ε ^ (1 / p)] ^ j` and `μ = [ε] - 1`. The ring `Acrys` and the maps
`toAcrys : W(O♭) → Acrys` and `acrysToBdRPlus : Acrys → B_dR⁺` are parameters. -/
noncomputable def standard (Acrys : Type*) [CommRing Acrys]
    (toAcrys : WittVector p (PreTilt O p) →+* Acrys) (acrysToBdRPlus : Acrys →+* BDeRhamPlus O p)
    (ε : PreTilt O p) :
    SpecializationDictionary (WittVector p (PreTilt O p)) O
      (WittVector p (IsLocalRing.ResidueField O)) Acrys (BDeRhamPlus O p) where
  phi := frobeniusEquiv p (PreTilt O p)
  theta := fontaineTheta O p
  thetaTilde := TauCeti.WittVector.fontaineThetaShifted O p 1
  witt := map (PreTilt.residue O p)
  phiW := frobenius
  toAcrys := toAcrys
  acrysToBdRPlus := acrysToBdRPlus
  toBdRPlus := (algebraMap (Localization.Away (p : WittVector p (PreTilt O p)))
    (BDeRhamPlus O p)).comp (algebraMap _ _)
  xi := TauCeti.WittVector.cyclotomicXi p ε
  mu := TauCeti.WittVector.cyclotomicMu p ε

variable {O p} {Acrys : Type*} [CommRing Acrys] (toAcrys : WittVector p (PreTilt O p) →+* Acrys)
  (acrysToBdRPlus : Acrys →+* BDeRhamPlus O p) (ε : PreTilt O p)

/-- The Frobenius of the standard dictionary is the Witt vector Frobenius of `W(O♭)`. -/
@[simp]
theorem standard_phi :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).phi = frobeniusEquiv p (PreTilt O p) := (rfl)

/-- The map `θ` of the standard dictionary is Fontaine's map. -/
@[simp]
theorem standard_theta :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).theta = fontaineTheta O p := (rfl)

/-- The map `θ'` of the standard dictionary is the Frobenius-shifted Fontaine map. -/
@[simp]
theorem standard_thetaTilde :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).thetaTilde =
      TauCeti.WittVector.fontaineThetaShifted O p 1 := (rfl)

/-- The map `w` of the standard dictionary is the Witt residue specialization. -/
@[simp]
theorem standard_witt :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).witt =
      _root_.WittVector.map (PreTilt.residue O p) := (rfl)

/-- The Frobenius `F` of the standard dictionary is the Witt vector Frobenius of `W(k)`. -/
@[simp]
theorem standard_phiW :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).phiW = _root_.WittVector.frobenius := (rfl)

@[simp]
theorem standard_toAcrys :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).toAcrys = toAcrys := (rfl)

@[simp]
theorem standard_acrysToBdRPlus :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).acrysToBdRPlus = acrysToBdRPlus := (rfl)

/-- The map `A_inf → B_dR⁺` of the standard dictionary is the canonical map
`W(O♭) → W(O♭)[1/p] → B_dR⁺` into the completion. -/
@[simp]
theorem standard_toBdRPlus :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).toBdRPlus =
      (algebraMap (Localization.Away (p : WittVector p (PreTilt O p))) (BDeRhamPlus O p)).comp
        (algebraMap _ _) := (rfl)

/-- The period `ξ` of the standard dictionary is the cyclotomic period
`TauCeti.WittVector.cyclotomicXi p ε = ∑_{j < p} [ε ^ (1 / p)] ^ j`. -/
@[simp]
theorem standard_xi :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).xi = TauCeti.WittVector.cyclotomicXi p ε :=
  (rfl)

/-- The period `μ` of the standard dictionary is the cyclotomic period
`TauCeti.WittVector.cyclotomicMu p ε = [ε] - 1`. -/
@[simp]
theorem standard_mu :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).mu = TauCeti.WittVector.cyclotomicMu p ε :=
  (rfl)

/-- The period `ξ'` of the standard dictionary is the cyclotomic period
`TauCeti.WittVector.cyclotomicXiTilde p ε = ∑_{j < p} [ε] ^ j`. -/
@[simp]
theorem standard_xiTilde :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).xiTilde =
      TauCeti.WittVector.cyclotomicXiTilde p ε := by
  rw [xiTilde_def, standard_phi, standard_xi, _root_.WittVector.frobeniusEquiv_apply,
    TauCeti.WittVector.frobenius_cyclotomicXi]

end Standard

section Normalized

open _root_.WittVector TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime]

/-- **The standard dictionary is normalized.** Let `O` be a local domain which is a ring of
integral elements of a complete perfectoid Tate ring, for instance the ring of integers `O_C` of a
complete algebraically closed extension `C` of `ℚ_p`, and let `ε ∈ O♭` be a primitive root system.
If `A_cris → B_dR⁺` restricts on `A_inf = W(O♭)` to the canonical map, then the standard
dictionary is normalized: `ker θ = (ξ)` (Bhatt–Morrow–Scholze, Example 3.16 and
Proposition 3.17), `w(ξ) = p` and `w(μ) = 0` because `ε` reduces to `1` in the residue field,
`w ∘ φ = F ∘ w` by naturality of the Witt vector Frobenius, and `μ = ξ · φ⁻¹(μ)` is the geometric
sum identity. -/
theorem standard_isNormalized {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] {O : Subring R} [IsDomain O] [IsLocalRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (span {(p : O)}) O] (hO : IsRingOfIntegralElements O) {Acrys : Type*}
    [CommRing Acrys] {toAcrys : WittVector p (PreTilt O p) →+* Acrys}
    {acrysToBdRPlus : Acrys →+* BDeRhamPlus O p}
    (hcomp : acrysToBdRPlus.comp toAcrys =
      (algebraMap (Localization.Away (p : WittVector p (PreTilt O p))) (BDeRhamPlus O p)).comp
        (algebraMap _ _))
    {ε : PreTilt O p} (hε : ε.IsPrimitiveRootSystem) :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).IsNormalized p where
  thetaTilde_apply x := TauCeti.WittVector.fontaineThetaShifted_one_apply x
  period_composite x := RingHom.congr_fun hcomp x
  ker_theta := hO.ker_fontaineTheta_eq_span_cyclotomicXi
    (hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm.geom_sum_eq_zero (Fact.out : p.Prime).one_lt)
  witt_xi := TauCeti.WittVector.map_residue_cyclotomicXi_eq_natCast hε.untilt_eq_one
  witt_mu := TauCeti.WittVector.map_residue_cyclotomicMu_eq_zero hε.untilt_eq_one
  witt_frobenius x := map_frobenius _ x
  mu_eq_xi_mul := TauCeti.WittVector.cyclotomicMu_eq_cyclotomicXi_mul p ε

end Normalized

end SpecializationDictionary

end TauCeti
