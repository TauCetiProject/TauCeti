/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Expand.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Integer power maps and the involution `q ↦ q⁻¹` of cyclotomic completions

The variable `q` is a unit of the cyclotomic completion `R[q]^T`
(`TauCeti.CycloCompletion.unitX`), so for every integer `a` the polynomials can be evaluated at
`q ^ a`. This evaluation extends to a continuous `R`-algebra map `R[q]^S → R[q]^T`,
`TauCeti.CycloCompletion.zexpand R a h`, whenever `m / gcd(m, |a|) ∈ S` for every positive order
`m ∈ T`. The condition is the one for the natural exponent `|a|`. For a negative exponent it still
suffices, but this does not follow from the substitution of polynomials alone: the continuity also
uses that `q` is a unit and that the cyclotomic polynomials are reciprocal, by which `Φ_n(u⁻¹)` and
`Φ_n(u)` differ by a unit factor for every unit `u`. Hence `f(q ^ a)` and `f(q ^ |a|)` generate the
same ideal of `R[q]^T` for every product `f` of cyclotomic polynomials.

As for natural exponents, for which the maps agree with `TauCeti.CycloCompletion.expand`, the
extension is unique among all `R`-algebra maps, the maps compose by multiplication of exponents, and
they commute with order restriction and coefficient change. On Laurent polynomials the map is the
substitution `T ↦ T ^ a`. The value of `x(q ^ a)` at a root `ζ` of `Φ_m` is the value of `x` at
`ζ ^ a`, and the Taylor expansion at `ζ` is that of `x` at `ζ ^ a` with `(ζ + X) ^ a - ζ ^ a`
substituted for its variable. Here `ζ` is a unit, and so is `ζ + X` as a power series.

The exponent `-1` is allowed for every set `S` of orders and gives an involution of `R[q]^S`,
`TauCeti.CycloCompletion.invert R S`. It extends Mathlib's `LaurentPolynomial.invert`, preserves
every kernel of a projection to an index quotient, and exchanges the values at `ζ` and `ζ⁻¹`.

## Main definitions

* `TauCeti.CycloCompletion.zexpand R a h`: the continuous `R`-algebra map `R[q]^S → R[q]^T` with
  `q ↦ q ^ a`, for `a : ℤ`.
* `TauCeti.CycloCompletion.invert R S`: the involution `q ↦ q⁻¹` of `R[q]^S`.

## Main results

* `TauCeti.CycloCompletion.eq_zexpand`: uniqueness of the power map among all algebra maps.
* `TauCeti.CycloCompletion.zexpand_natCast`, `TauCeti.CycloCompletion.zexpand_fromLaurent`:
  agreement with the natural power maps and with the substitution of Laurent polynomials.
* `TauCeti.CycloCompletion.zexpand_val_unitX_zpow`, `TauCeti.CycloCompletion.invert_val_unitX_zpow`:
  the values at the integer powers of `q`. `TauCeti.CycloCompletion.expand_val_unitX_zpow` and
  `TauCeti.CycloCompletion.expand_fromLaurent` are the corresponding statements for the natural
  power maps.
* `TauCeti.CycloCompletion.zexpand_one`, `TauCeti.CycloCompletion.zexpand_comp_zexpand`: the
  identity and composition laws. `TauCeti.CycloCompletion.zexpand_expand` and
  `TauCeti.CycloCompletion.expand_zexpand` are the composition laws with a natural power map.
* `TauCeti.CycloCompletion.restrict_zexpand`, `TauCeti.CycloCompletion.zexpand_restrict`,
  `TauCeti.CycloCompletion.map_zexpand`: compatibility with order restriction and coefficient
  change.
* `TauCeti.CycloCompletion.evalRoot_zexpand`, `TauCeti.CycloCompletion.taylorAt_zexpand`: the
  evaluation and Taylor equations; `TauCeti.CycloCompletion.evalRoot_invert` and
  `TauCeti.CycloCompletion.taylorAt_invert` are the case of the involution.
* `TauCeti.CycloCompletion.proj_invert_eq_zero_iff`: the involution preserves the kernel of the
  projection to every index quotient.
* `TauCeti.CycloCompletion.invert_fromPoly_factorialPoly`: the involution on the factorial
  polynomials `P_N = (1 - q) ⋯ (1 - q ^ N)`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §3.1 (the completions and their functoriality) and §7.1 (the unit `q`).
-/

public section

open LaurentPolynomial Polynomial
open scoped PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R] {S T U : Set ℕ} {a b : ℤ}

namespace CycloCompletion

open PolyFamilyLimit

/-- The substitution `q ↦ q ^ a` of polynomials into `R[q]^T` is `S`-cyclotomically continuous when
`m / gcd(m, |a|) ∈ S` for every positive `m ∈ T`. -/
theorem isCycloContinuous_aeval_unitX_zpow (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) :
    IsCycloContinuous S
      ((aeval (↑(unitX R T ^ a) : CycloCompletion R T) : R[X] →ₐ[R] CycloCompletion R T) :
        R[X] →+* CycloCompletion R T) := by
  rw [isCycloContinuous_iff]
  intro V hV
  obtain ⟨g, -, hg⟩ := (hasBasis_nhds_zero_span R T).mem_iff.mp hV
  obtain ⟨f, hf, hgf⟩ := exists_dvd_expand_of_mem_cycloIndex h g.property
  refine ⟨⟨f, hf⟩, fun p hp ↦ hg (Ideal.mem_span_singleton.mpr ?_)⟩
  have hfa : fromPoly R T (Polynomial.expand R a.natAbs f) =
      aeval ((unitX R T : CycloCompletion R T) ^ a.natAbs) f := by
    rw [← expand_aeval, val_unitX, aeval_algHom_apply, aeval_X_left_apply]
  exact ((map_dvd (fromPoly R T) hgf).trans
    (hfa ▸ (associated_aeval_zpow_of_mem_cycloIndex hf _ a).symm.dvd)).trans (map_dvd _ hp)

variable (R) in
/-- The power map `q ↦ q ^ a` of cyclotomic completions for an integer `a`: the continuous
`R`-algebra map `R[q]^S → R[q]^T` sending `q` to the power `q ^ a` of the unit `q`, for
`m / gcd(m, |a|) ∈ S` whenever `m ∈ T` is positive. -/
noncomputable def zexpand (a : ℤ) (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) :
    CycloCompletion R S →ₐ[R] CycloCompletion R T :=
  liftAlgHom S (isCycloContinuous_aeval_unitX_zpow h)

section Basic

variable (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S)

/-- On polynomials, the power map is evaluation at `q ^ a`. -/
@[simp]
theorem zexpand_fromPoly (p : R[X]) :
    zexpand R a h (fromPoly R S p) = aeval (↑(unitX R T ^ a) : CycloCompletion R T) p :=
  liftAlgHom_fromPoly _ p

/-- The power map is continuous for the cyclotomic topologies. -/
@[fun_prop, continuity]
theorem continuous_zexpand : Continuous (zexpand R a h) :=
  continuous_liftAlgHom _

/-- The power map is the only `R`-algebra map `R[q]^S → R[q]^T` sending `q` to `q ^ a`; continuity
is not assumed. -/
theorem eq_zexpand {φ : CycloCompletion R S →ₐ[R] CycloCompletion R T}
    (hφ : φ (fromPoly R S X) = ↑(unitX R T ^ a)) : φ = zexpand R a h :=
  (algHom_ext_of_continuous_left (continuous_zexpand h) (by simp [hφ])).symm

/-- The power map sends the unit `q` to the unit `q ^ a`. -/
@[simp]
theorem zexpand_unitX :
    Units.map (zexpand R a h : CycloCompletion R S →* CycloCompletion R T) (unitX R S) =
      unitX R T ^ a :=
  Units.ext (by simp)

/-- The power map sends `q ^ n` to `q ^ (a * n)`, for every integer `n`. -/
@[simp]
theorem zexpand_val_unitX_zpow (n : ℤ) :
    zexpand R a h ↑(unitX R S ^ n) = ↑(unitX R T ^ (a * n)) := by
  rw [zpow_mul]
  exact Units.map_val_zpow (by simp) n

/-- The power map sends the inverse of `q ^ n` to the inverse of `q ^ (a * n)`, for every integer
`n`. -/
@[simp]
theorem zexpand_val_inv_unitX_zpow (n : ℤ) :
    zexpand R a h ↑(unitX R S ^ n)⁻¹ = ↑(unitX R T ^ (a * n))⁻¹ := by
  simpa only [zpow_neg, mul_neg] using zexpand_val_unitX_zpow h (-n)

/-- The power map sends `q⁻¹` to the inverse of `q ^ a`. -/
@[simp]
theorem zexpand_val_inv_unitX : zexpand R a h ↑(unitX R S)⁻¹ = ↑(unitX R T ^ a)⁻¹ := by
  simpa only [zpow_one, mul_one] using zexpand_val_inv_unitX_zpow h 1

/-- The power map extends the substitution `T ↦ T ^ a` of Laurent polynomials. -/
@[simp]
theorem zexpand_comp_fromLaurent :
    (zexpand R a h).comp (fromLaurent R S) = (fromLaurent R T).comp
      (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight a)) := by
  rw [fromLaurent_def, fromLaurent_def, laurentEval_comp_mapDomainAlgHom_mulRight,
    comp_laurentEval, zexpand_unitX]

/-- On Laurent polynomials, the power map is the substitution `T ↦ T ^ a`. -/
@[simp]
theorem zexpand_fromLaurent (p : R[T;T⁻¹]) :
    zexpand R a h (fromLaurent R S p) =
      fromLaurent R T (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight a) p) :=
  AlgHom.congr_fun (zexpand_comp_fromLaurent h) p

end Basic

/-- For a natural exponent the integer power map is `CycloCompletion.expand`. This is not a `simp`
lemma: `simp` keeps the integer power maps, whose composition with natural ones is again of the
form `zexpand`. -/
theorem zexpand_natCast (a : ℕ) (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) :
    zexpand R (a : ℤ) h = expand R a h :=
  (eq_zexpand _ (by simp)).symm

/-- The natural power map sends `q⁻¹` to `q⁻¹ ^ a`. -/
@[simp]
theorem expand_val_inv_unitX {a : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) :
    expand R a h ↑(unitX R S)⁻¹ = (↑(unitX R T)⁻¹ : CycloCompletion R T) ^ a := by
  simpa only [zexpand_natCast, zpow_natCast, Units.inv_pow_eq_pow_inv] using
    zexpand_val_inv_unitX (R := R) (a := a) h

/-- The natural power map sends `q ^ n` to `q ^ (a * n)`, for every integer `n`. -/
@[simp]
theorem expand_val_unitX_zpow {a : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (n : ℤ) :
    expand R a h ↑(unitX R S ^ n) = ↑(unitX R T ^ (a * n)) := by
  simpa only [zexpand_natCast] using zexpand_val_unitX_zpow (R := R) (a := a) h n

/-- The natural power map sends the inverse of `q ^ n` to the inverse of `q ^ (a * n)`, for every
integer `n`. -/
@[simp]
theorem expand_val_inv_unitX_zpow {a : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (n : ℤ) :
    expand R a h ↑(unitX R S ^ n)⁻¹ = ↑(unitX R T ^ (a * n))⁻¹ := by
  simpa only [zexpand_natCast] using zexpand_val_inv_unitX_zpow (R := R) (a := a) h n

/-- On Laurent polynomials, the natural power map is the substitution `T ↦ T ^ a`. -/
@[simp]
theorem expand_fromLaurent {a : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (p : R[T;T⁻¹]) :
    expand R a h (fromLaurent R S p) =
      fromLaurent R T (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight (a : ℤ)) p) := by
  simpa only [zexpand_natCast] using zexpand_fromLaurent (a := a) h p

/-! ### Functoriality -/

/-- The power map for `a = 1` is order restriction. -/
theorem zexpand_one (hTS : T ⊆ S) :
    zexpand R 1 (fun m hm _ ↦ by simpa using hTS hm) = restrict R hTS :=
  (eq_zexpand _ (by simp)).symm

/-- The composition law `(q ^ a) ^ b = q ^ (b * a)` of integer power maps. -/
theorem zexpand_comp_zexpand (h₁ : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S)
    (h₂ : ∀ m ∈ U, 0 < m → m / m.gcd b.natAbs ∈ T) :
    (zexpand R b h₂).comp (zexpand R a h₁) =
      zexpand R (b * a) (by simpa only [Int.natAbs_mul] using div_gcd_mul_mem h₁ h₂) :=
  eq_zexpand _ (by
    rw [AlgHom.comp_apply, zexpand_fromPoly, aeval_X, zpow_mul]
    exact Units.map_val_zpow (by simp) a)

/-- The composition law `(q ^ a) ^ b = q ^ (b * a)` of integer power maps, on elements. -/
@[simp]
theorem zexpand_zexpand (h₁ : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S)
    (h₂ : ∀ m ∈ U, 0 < m → m / m.gcd b.natAbs ∈ T) (x : CycloCompletion R S) :
    zexpand R b h₂ (zexpand R a h₁ x) =
      zexpand R (b * a) (by simpa only [Int.natAbs_mul] using div_gcd_mul_mem h₁ h₂) x :=
  AlgHom.congr_fun (zexpand_comp_zexpand h₁ h₂) x

/-- The composition law `(q ^ a) ^ b = q ^ (b * a)` for a natural exponent `a` followed by an
integer exponent `b`. -/
@[simp]
theorem zexpand_expand {a : ℕ} (h₁ : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S)
    (h₂ : ∀ m ∈ U, 0 < m → m / m.gcd b.natAbs ∈ T) (x : CycloCompletion R S) :
    zexpand R b h₂ (expand R a h₁ x) =
      zexpand R (b * a) (by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using div_gcd_mul_mem h₁ h₂) x := by
  simpa only [zexpand_natCast] using zexpand_zexpand (a := a) (b := b) h₁ h₂ x

/-- The composition law `(q ^ a) ^ b = q ^ (b * a)` for an integer exponent `a` followed by a
natural exponent `b`. -/
@[simp]
theorem expand_zexpand {b : ℕ} (h₁ : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S)
    (h₂ : ∀ m ∈ U, 0 < m → m / m.gcd b ∈ T) (x : CycloCompletion R S) :
    expand R b h₂ (zexpand R a h₁ x) =
      zexpand R (b * a) (by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using div_gcd_mul_mem h₁ h₂) x := by
  simpa only [zexpand_natCast] using zexpand_zexpand (a := a) (b := b) h₁ h₂ x

/-- Restricting the target of the integer power map to `U ⊆ T` gives the power map into `U`. -/
@[simp]
theorem restrict_zexpand (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) (hUT : U ⊆ T)
    (x : CycloCompletion R S) :
    restrict R hUT (zexpand R a h x) = zexpand R a (fun m hm ↦ h m (hUT hm)) x :=
  AlgHom.congr_fun (eq_zexpand _ (φ := (restrict R hUT).comp (zexpand R a h))
    (by
      simpa using Units.map_val_zpow (g := restrict R hUT) (u := unitX R T) (v := unitX R U)
        (by simp) a)) x

/-- The integer power map out of `R[q]^U`, `U ⊆ S`, after restriction from `R[q]^S` is the power
map out of `R[q]^S`. -/
@[simp]
theorem zexpand_restrict (hUS : U ⊆ S) (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ U)
    (x : CycloCompletion R S) :
    zexpand R a h (restrict R hUS x) = zexpand R a (fun m hm hm₀ ↦ hUS (h m hm hm₀)) x :=
  AlgHom.congr_fun (eq_zexpand _ (φ := (zexpand R a h).comp (restrict R hUS)) (by simp)) x

/-- Integer power maps commute with coefficient change, as ring homomorphisms. -/
theorem map_comp_zexpand {R' : Type*} [CommRing R'] (φ : R →+* R')
    (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) :
    (map φ T).comp (zexpand R a h : CycloCompletion R S →+* CycloCompletion R T) =
      (zexpand R' a h : CycloCompletion R' S →+* CycloCompletion R' T).comp (map φ S) := by
  refine ringHom_ext_of_continuous ((continuous_map φ T).comp (continuous_zexpand h))
    ((continuous_zexpand h).comp (continuous_map φ S)) (Polynomial.ringHom_ext (fun r ↦ ?_) ?_)
  · simp
  · simp only [RingHom.comp_apply, RingHom.coe_coe, zexpand_fromPoly, aeval_X, map_fromPoly, map_X]
    exact Units.map_val_zpow (by simp) a

/-- Integer power maps commute with coefficient change. -/
@[simp]
theorem map_zexpand {R' : Type*} [CommRing R'] (φ : R →+* R')
    (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) (x : CycloCompletion R S) :
    map φ T (zexpand R a h x) = zexpand R' a h (map φ S x) :=
  RingHom.congr_fun (map_comp_zexpand φ h) x

/-! ### Values and Taylor expansions -/

section Eval

variable {B : Type*} {m n : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) (hm : m ∈ T)
  (hn : n ∈ S)

/-- The evaluation equation: the value of `x(q ^ a)` at a unit `ζ` that is a root of `Φ_m` is the
value of `x` at `ζ ^ a`, computed at any order `n ∈ S` with `Φ_n(ζ ^ a) = 0`. For positive `m` the
order `n = m / gcd(m, |a|)` always qualifies
(`TauCeti.aeval_zpow_cyclotomic_div_gcd_eq_zero`). -/
theorem evalRoot_zexpand [Semiring B] [Algebra R B] {ζ : Bˣ}
    (hζ : aeval (ζ : B) (cyclotomic m R) = 0) (hζa : aeval (↑(ζ ^ a) : B) (cyclotomic n R) = 0)
    (x : CycloCompletion R S) :
    evalRoot hm (ζ : B) hζ (zexpand R a h x) = evalRoot hn (↑(ζ ^ a) : B) hζa x :=
  AlgHom.congr_fun (algHom_eq_evalRoot ((evalRoot hm (ζ : B) hζ).comp (zexpand R a h)) hn
    (by
      simpa using Units.map_val_zpow (g := evalRoot hm (ζ : B) hζ) (u := unitX R T) (v := ζ)
        (by simp) a) hζa) x

/-- The Taylor equation: the Taylor expansion of `x(q ^ a)` at a unit `ζ` that is a root of `Φ_m` is
the Taylor expansion of `x` at `ζ ^ a`, computed at any order `n ∈ S` with `Φ_n(ζ ^ a) = 0`, with
`(ζ + X) ^ a - ζ ^ a` substituted for its variable. Here `V` is `ζ + X` as a unit of `B⟦X⟧`. -/
theorem taylorAt_zexpand [CommRing B] [Algebra R B] {ζ : Bˣ} {V : B⟦X⟧ˣ}
    (hV : (V : B⟦X⟧) = PowerSeries.X + PowerSeries.C (ζ : B))
    (hζ : aeval (ζ : B) (cyclotomic m R) = 0) (hζa : aeval (↑(ζ ^ a) : B) (cyclotomic n R) = 0)
    (x : CycloCompletion R S) :
    taylorAt hm (ζ : B) hζ (zexpand R a h x) = PowerSeries.subst
      ((↑(V ^ a) : B⟦X⟧) - PowerSeries.C (↑(ζ ^ a) : B)) (taylorAt hn (↑(ζ ^ a) : B) hζa x) := by
  have hX : ((taylorAt hm (ζ : B) hζ).comp (zexpand R a h)) (fromPoly R S X) = ↑(V ^ a) := by
    simpa using Units.map_val_zpow (g := taylorAt hm (ζ : B) hζ) (u := unitX R T) (by simp [hV]) a
  have hη : PowerSeries.constantCoeff (↑(V ^ a) : B⟦X⟧) = ↑(ζ ^ a) :=
    Units.map_val_zpow (by simp [hV]) a
  rw [← hX] at hη ⊢
  exact algHom_apply_eq_subst_taylorAt ((taylorAt hm (ζ : B) hζ).comp (zexpand R a h)) hn hη hζa x

end Eval

/-! ### The involution `q ↦ q⁻¹` -/

variable (R S) in
/-- The involution `q ↦ q⁻¹` of the cyclotomic completion `R[q]^S`, the integer power map for the
exponent `-1`. No condition on `S` is needed, as `ζ` and `ζ⁻¹` have the same order. -/
noncomputable def invert : CycloCompletion R S ≃ₐ[R] CycloCompletion R S :=
  have h : ∀ m ∈ S, 0 < m → m / m.gcd (-1 : ℤ).natAbs ∈ S := fun m hm _ ↦ by simpa using hm
  have hinv : (zexpand R (-1) h).comp (zexpand R (-1) h) = AlgHom.id R _ :=
    (zexpand_comp_zexpand h h).trans (eq_zexpand _ (by simp)).symm
  AlgEquiv.ofAlgHom (zexpand R (-1) h) (zexpand R (-1) h) hinv hinv

/-- The involution `q ↦ q⁻¹` is the integer power map for the exponent `-1`. -/
theorem invert_apply (x : CycloCompletion R S) :
    invert R S x = zexpand R (-1) (fun m hm _ ↦ by simpa using hm) x :=
  (rfl)

/-- The involution `q ↦ q⁻¹` is its own inverse. -/
@[simp]
theorem invert_symm : (invert R S).symm = invert R S :=
  (rfl)

/-- Applying `q ↦ q⁻¹` twice is the identity. -/
@[simp]
theorem invert_invert (x : CycloCompletion R S) : invert R S (invert R S x) = x :=
  (invert R S).symm_apply_apply x

/-- The map `q ↦ q⁻¹` is an involution. -/
theorem involutive_invert : Function.Involutive (invert R S) :=
  invert_invert

/-- The involution `q ↦ q⁻¹` is continuous. -/
@[fun_prop, continuity]
theorem continuous_invert : Continuous (invert R S) :=
  continuous_zexpand _

/-- On polynomials, the involution is evaluation at `q⁻¹`. -/
@[simp]
theorem invert_fromPoly (p : R[X]) :
    invert R S (fromPoly R S p) = aeval (↑(unitX R S)⁻¹ : CycloCompletion R S) p := by
  simp [invert_apply]

/-- The involution sends `q⁻¹` to `q`. -/
@[simp]
theorem invert_val_inv_unitX : invert R S ↑(unitX R S)⁻¹ = fromPoly R S X := by
  rw [← aeval_X (R := R) (↑(unitX R S)⁻¹ : CycloCompletion R S), ← invert_fromPoly, invert_invert]

/-- The involution sends `q ^ n` to its inverse, for every integer `n`. -/
@[simp]
theorem invert_val_unitX_zpow (n : ℤ) :
    invert R S ↑(unitX R S ^ n) = ↑(unitX R S ^ n)⁻¹ := by
  rw [invert_apply, zexpand_val_unitX_zpow, neg_one_mul, zpow_neg]

/-- The involution sends the inverse of `q ^ n` to `q ^ n`, for every integer `n`. -/
@[simp]
theorem invert_val_inv_unitX_zpow (n : ℤ) :
    invert R S ↑(unitX R S ^ n)⁻¹ = ↑(unitX R S ^ n) := by
  rw [← invert_val_unitX_zpow, invert_invert]

/-- On Laurent polynomials, the involution is Mathlib's `LaurentPolynomial.invert`. -/
@[simp]
theorem invert_fromLaurent (p : R[T;T⁻¹]) :
    invert R S (fromLaurent R S p) = fromLaurent R S (LaurentPolynomial.invert p) := by
  rw [fromLaurent_def, laurentEval_invert]
  exact AlgHom.congr_fun (laurentEval_unique (unitX R S)⁻¹
    ((invert R S : CycloCompletion R S →ₐ[R] CycloCompletion R S).comp (laurentEval (unitX R S)))
    (by simp)) p

/-- Following an integer power map by the involution negates its exponent. -/
@[simp]
theorem invert_zexpand (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) (x : CycloCompletion R S) :
    invert R T (zexpand R a h x) = zexpand R (-a) (by simpa using h) x := by
  simp [invert_apply]

/-- Preceding an integer power map by the involution negates its exponent. -/
@[simp]
theorem zexpand_invert (h : ∀ m ∈ T, 0 < m → m / m.gcd a.natAbs ∈ S) (x : CycloCompletion R S) :
    zexpand R a h (invert R S x) = zexpand R (-a) (by simpa using h) x := by
  simp [invert_apply]

/-- Following a natural power map by the involution negates its exponent. -/
@[simp]
theorem invert_expand {a : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (x : CycloCompletion R S) :
    invert R T (expand R a h x) = zexpand R (-a) (by simpa using h) x := by
  simp [invert_apply]

/-- Preceding a natural power map by the involution negates its exponent. -/
@[simp]
theorem expand_invert {a : ℕ} (h : ∀ m ∈ T, 0 < m → m / m.gcd a ∈ S) (x : CycloCompletion R S) :
    expand R a h (invert R S x) = zexpand R (-a) (by simpa using h) x := by
  simp [invert_apply]

/-- Order restriction commutes with the involution. -/
@[simp]
theorem restrict_invert (hUS : U ⊆ S) (x : CycloCompletion R S) :
    restrict R hUS (invert R S x) = invert R U (restrict R hUS x) := by
  simp [invert_apply]

/-- Coefficient change commutes with the involution. -/
@[simp]
theorem map_invert {R' : Type*} [CommRing R'] (φ : R →+* R') (x : CycloCompletion R S) :
    map φ S (invert R S x) = invert R' S (map φ S x) := by
  simp [invert_apply]

/-- The involution sends an index to a unit multiple of itself. -/
theorem associated_invert_fromPoly {f : R[X]} (hf : f ∈ cycloIndex R S) :
    Associated (invert R S (fromPoly R S f)) (fromPoly R S f) := by
  have h := associated_aeval_inv_of_mem_cycloIndex hf (unitX R S)
  rwa [← invert_fromPoly, val_unitX, aeval_algHom_apply, aeval_X_left_apply] at h

/-- The involution preserves the kernel of the projection to every index quotient. -/
@[simp]
theorem proj_invert_eq_zero_iff (f : cycloIndex R S) {x : CycloCompletion R S} :
    proj f (invert R S x) = 0 ↔ proj f x = 0 := by
  rw [proj_eq_zero_iff_dvd, proj_eq_zero_iff_dvd,
    ← (associated_invert_fromPoly f.property).dvd_iff_dvd_left, map_dvd_iff]

/-- The involution on the factorial polynomials:
`P_N(q⁻¹) = (-1) ^ N q ^ (-N (N + 1) / 2) P_N(q)`. -/
theorem invert_fromPoly_factorialPoly (N : ℕ) :
    invert R S (fromPoly R S (factorialPoly R N)) =
      (-1) ^ N * (↑(unitX R S)⁻¹ : CycloCompletion R S) ^ (N * (N + 1) / 2) *
        fromPoly R S (factorialPoly R N) := by
  rw [factorialPoly_eq_qPochhammer, map_qPochhammer, map_qPochhammer, invert_fromPoly, aeval_X,
    qPochhammer_inv_self, val_unitX]

section Eval

variable {B : Type*} {m n : ℕ} (hm : m ∈ S) (hn : n ∈ S)

/-- The evaluation equation of the involution: the value of `x(q⁻¹)` at a unit `ζ` is the value of
`x` at `ζ⁻¹`. -/
theorem evalRoot_invert [Semiring B] [Algebra R B] {ζ : Bˣ}
    (hζ : aeval (ζ : B) (cyclotomic m R) = 0) (hζ' : aeval (↑ζ⁻¹ : B) (cyclotomic n R) = 0)
    (x : CycloCompletion R S) :
    evalRoot hm (ζ : B) hζ (invert R S x) = evalRoot hn (↑ζ⁻¹ : B) hζ' x := by
  simpa [invert_apply] using evalRoot_zexpand (a := -1) (fun m hm _ ↦ by simpa using hm) hm hn hζ
    (by simpa using hζ') x

/-- The Taylor equation of the involution: the Taylor expansion of `x(q⁻¹)` at a unit `ζ` is the
Taylor expansion of `x` at `ζ⁻¹` with `(ζ + X)⁻¹ - ζ⁻¹` substituted for its variable. Here `V` is
`ζ + X` as a unit of `B⟦X⟧`. -/
theorem taylorAt_invert [CommRing B] [Algebra R B] {ζ : Bˣ} {V : B⟦X⟧ˣ}
    (hV : (V : B⟦X⟧) = PowerSeries.X + PowerSeries.C (ζ : B))
    (hζ : aeval (ζ : B) (cyclotomic m R) = 0) (hζ' : aeval (↑ζ⁻¹ : B) (cyclotomic n R) = 0)
    (x : CycloCompletion R S) :
    taylorAt hm (ζ : B) hζ (invert R S x) = PowerSeries.subst
      ((↑V⁻¹ : B⟦X⟧) - PowerSeries.C (↑ζ⁻¹ : B)) (taylorAt hn (↑ζ⁻¹ : B) hζ' x) := by
  simpa [invert_apply] using taylorAt_zexpand (a := -1) (fun m hm _ ↦ by simpa using hm) hm hn hV
    hζ (by simpa using hζ') x

end Eval

end CycloCompletion

end TauCeti
