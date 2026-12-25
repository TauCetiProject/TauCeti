/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Typical.Expansion
public import TauCeti.RingTheory.FormalGroup.Typical.Universal

/-!
# Strict isomorphisms of `p`-typical laws are represented by `V[t₁, t₂, …]`

Let `p` be a prime and `F` a commutative `p`-typical formal group law over a commutative ring `R`.
For a family `t = (t₁, t₂, …)` in `R`, the formal-group sum `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` with
`t₀ = 1` is a strict formal coordinate; its inverse `φ_t` (`FormalGroup.pTypicalStrictCoordinate`)
is a strict isomorphism `φ_t : F → φ_t • F` onto a `p`-typical law
(`FormalGroup.isPTypical_pTypicalStrictCoordinate_smul`). When every prime `q ≠ p` is invertible
in `R`, every strict isomorphism out of `F` with `p`-typical target is `φ_t` for a unique `t`
(`FormalGroup.pTypicalStrictCoordinateEquiv`). This is Ravenel's Lemma A2.1.26 in the form used to
parametrize strict isomorphisms: the lemma for a given isomorphism is
`TauCeti.FormalGroupIso.isPTypical_iff_exists_coeff_invHom_eq_coeff_sum_of_isStrict`, and the new
input is that every family `t` is realised.

Write `V = ℤ[v₁, v₂, …]` for the ring of Hazewinkel's universal `p`-typical law
(`TauCeti.universalHazewinkelIntegralFormalGroup`, `TauCeti.hazewinkelLift`) and
`VT = V[t₁, t₂, …] = MvPolynomial ℕ+ V`. Over a ring in which every prime `q ≠ p` is invertible,
ring homomorphisms `VT →+* R` classify pairs `(F, φ)` of a commutative `p`-typical law `F` and a
strict coordinate `φ` with `φ • F` `p`-typical (`TauCeti.typicalCoordinateChangeLift`). The source
`F` of the strict isomorphism `φ : F → φ • F` is classified by the left unit `η_L = C`, and its
target by the **right unit** `η_R = TauCeti.typicalRightUnit p : V →+* VT`, which classifies the
transport of the universal `p`-typical law along the universal coordinate `φ_t`
(`TauCeti.map_typicalRightUnit`). The right unit is defined integrally: the transported law is
`p`-typical over `VT` itself, and it is Hazewinkel's law because `VT` embeds in a `ℚ`-algebra.
The **counit** `ε = TauCeti.typicalCounit` sends every `tᵢ` to `0` and is a retraction of both
units. These are the units and counit of `(V, VT)`, which becomes a Hopf algebroid once its
coproduct is added; its localisation at `p` is `(BP_*, BP_*BP)` in topology.

Over a `ℚ`-algebra the right unit is computed on Hazewinkel's logarithm coefficients `ℓₙ`
(`TauCeti.hazewinkelLogCoeff`) by `η_R(ℓₙ) = ∑_{0 ≤ i ≤ n} ℓᵢ t_(n - i) ^ (p ^ i)`
(`TauCeti.hazewinkelLogCoeff_comp_typicalRightUnit`), and in particular
`η_R(v₁) = v₁ + p t₁` (`TauCeti.typicalRightUnit_X_one`), so the right unit differs from the left
unit.

## Main definitions

* `FormalGroup.pTypicalStrictCoordinate`: the strict coordinate `φ_t` with
  `φ_t⁻¹(X) = ∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)`, `t₀ = 1`.
* `FormalGroup.pTypicalStrictCoordinateEquiv`: the bijection between families `t` and strict
  coordinates transporting `F` to a `p`-typical law.
* `TauCeti.typicalRightUnit`: the right unit `η_R : V →+* VT`.
* `TauCeti.typicalCounit`: the counit `ε : VT →+* V`.
* `TauCeti.typicalCoordinateChangeLift`: `VT` represents strict isomorphisms of `p`-typical laws.

## Main results

* `FormalGroup.isPTypical_pTypicalStrictCoordinate_smul`: `φ_t • F` is `p`-typical.
* `FormalGroup.coeff_log_pTypicalStrictCoordinate_smul`: over a `ℚ`-algebra,
  `ℓₙ(φ_t • F) = ∑_{i ≤ n} ℓᵢ(F) t_(n - i) ^ (p ^ i)`.
* `TauCeti.map_comp_typicalRightUnit`: for every `f : VT →+* R`, `f ∘ η_R` classifies
  `φ_(f t) • F`, where `F` is classified by `f ∘ η_L`.
* `TauCeti.typicalCounit_comp_C`, `TauCeti.typicalCounit_comp_typicalRightUnit`: `ε` is a
  retraction of both units.
* `TauCeti.typicalCoordinateChangeLift_comp_typicalRightUnit`: `η_R` classifies the target of the
  classified strict isomorphism.
* `TauCeti.hazewinkelLogCoeff_comp_typicalRightUnit`, `TauCeti.typicalRightUnit_X_one`: Ravenel's
  formula for the right unit on the logarithm coefficients, and `η_R(v₁) = v₁ + p t₁`.

## References

* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Academic Press (1986),
  Appendix A2, Theorem A2.1.25, Lemma A2.1.26 and the paragraph after it, Theorem A2.1.27.
* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978], Chapter III, §16.
-/

public section

noncomputable section

open Finset
open PowerSeries (coeff)

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] (F : FormalGroup R) [F.IsComm] {p : ℕ}

/-! ### Strict coordinates from `p`-typical expansions -/

/-- **The strict coordinate of a `p`-typical expansion**: for `t = (t₁, t₂, …)`, the strict formal
coordinate `φ_t` whose inverse is the formal-group sum `φ_t⁻¹(X) = ∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` with
`t₀ = 1`. For prime `p` and a `p`-typical law `F`, the strict isomorphism `φ_t : F → φ_t • F` has
`p`-typical target, and when every prime `q ≠ p` is invertible these are all such strict
isomorphisms. -/
def pTypicalStrictCoordinate (hp : 1 < p) (t : ℕ+ → R) : TauCeti.FormalCoordinate R :=
  (⟨(F.pTypicalSumCurve hp fun n ↦ if n = 0 then 1 else t n.toPNat').toPowerSeries,
    Curve.constantCoeff_toPowerSeries _, by simp⟩ : TauCeti.FormalCoordinate R)⁻¹

/-- The inverse of `φ_t`, as a curve on `F`, is the formal-group sum
`∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` with `t₀ = 1`. -/
@[simp]
theorem inv_pTypicalStrictCoordinate_toCurve (hp : 1 < p) (t : ℕ+ → R) :
    (F.pTypicalStrictCoordinate hp t)⁻¹.toCurve F =
      F.pTypicalSumCurve hp fun n ↦ if n = 0 then 1 else t n.toPNat' := by
  ext1
  rw [TauCeti.FormalCoordinate.toPowerSeries_toCurve, pTypicalStrictCoordinate, inv_inv]

/-- The `p`-typical expansion coefficients of `φ_t⁻¹` on `F` are `t₀ = 1` and `t₁, t₂, …`. -/
theorem pTypicalCoeff_inv_pTypicalStrictCoordinate_toCurve (hp : 1 < p) (t : ℕ+ → R) (n : ℕ) :
    ((F.pTypicalStrictCoordinate hp t)⁻¹.toCurve F).pTypicalCoeff (Nat.ne_zero_of_lt hp) n =
      if n = 0 then 1 else t n.toPNat' := by
  rw [inv_pTypicalStrictCoordinate_toCurve, pTypicalCoeff_pTypicalSumCurve]

/-- `φ_t` is a strict coordinate. -/
@[simp]
theorem linearCoeff_pTypicalStrictCoordinate (hp : 1 < p) (t : ℕ+ → R) :
    TauCeti.FormalCoordinate.linearCoeff (F.pTypicalStrictCoordinate hp t) = 1 := by
  rw [← inv_eq_one, ← map_inv, ← Units.val_eq_one, TauCeti.FormalCoordinate.val_linearCoeff,
    ← TauCeti.FormalCoordinate.toPowerSeries_toCurve _ F, inv_pTypicalStrictCoordinate_toCurve,
    coeff_one_pTypicalSumCurve]
  simp

/-- The strict coordinate `φ_t` depends only on the formal group law, not on the instance. -/
theorem pTypicalStrictCoordinate_congr {G : FormalGroup R} [G.IsComm] (h : F = G) (hp : 1 < p)
    (t : ℕ+ → R) : F.pTypicalStrictCoordinate hp t = G.pTypicalStrictCoordinate hp t := by
  subst h
  rfl

/-- The family `t` is determined by `φ_t`. -/
theorem pTypicalStrictCoordinate_injective (hp : 1 < p) :
    Function.Injective (F.pTypicalStrictCoordinate hp) := fun t t' h ↦ funext fun i ↦ by
  simpa [i.ne_zero] using congrArg (fun φ : TauCeti.FormalCoordinate R ↦
    (φ⁻¹.toCurve F).pTypicalCoeff (Nat.ne_zero_of_lt hp) i) h

/-- For `t = 0` the series `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` is `X`, so `φ_0` is the identity. -/
@[simp]
theorem pTypicalStrictCoordinate_zero (hp : 1 < p) : F.pTypicalStrictCoordinate hp 0 = 1 := by
  rw [← inv_eq_one]
  ext1
  rw [← TauCeti.FormalCoordinate.toPowerSeries_toCurve _ F, inv_pTypicalStrictCoordinate_toCurve,
    TauCeti.FormalCoordinate.toPowerSeries_one, ← toPowerSeries_tautologicalCurve F]
  congr 1
  refine ((eq_pTypicalSumCurve_iff hp _ _).mpr fun n k hk ↦ ?_).symm
  have hsum : ∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j (Nat.ne_zero_of_lt hp))
      ((fun n ↦ if n = 0 then (1 : R) else (0 : ℕ+ → R) n.toPNat') j) =
      ∑ j ∈ range n, if j = 0 then F.tautologicalCurve else 0 :=
    sum_congr rfl fun j _ ↦ by
      split_ifs with hj
      · subst hj
        ext1
        simp
      · simp [hj]
  rw [hsum, sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [mem_range, Nat.not_lt, Nat.le_zero] at hn
    rw [hn, pow_zero, Nat.lt_one_iff] at hk
    simp [hk]

/-- **The target of `φ_t` is `p`-typical.** On a `p`-typical law, transporting along the strict
coordinate `φ_t` gives a `p`-typical law. -/
theorem isPTypical_pTypicalStrictCoordinate_smul (hF : F.IsPTypical p) (hp : p.Prime)
    (t : ℕ+ → R) : (F.pTypicalStrictCoordinate hp.one_lt t • F).IsPTypical p := by
  rw [← inv_inv (F.pTypicalStrictCoordinate hp.one_lt t), isPTypical_inv_smul_iff,
    inv_pTypicalStrictCoordinate_toCurve]
  exact hF.isPTypical_pTypicalSumCurve hp _

/-- The strict coordinate `φ_t` commutes with base change. -/
@[simp]
theorem map_pTypicalStrictCoordinate (f : R →+* S) (hp : 1 < p) (t : ℕ+ → R) :
    TauCeti.FormalCoordinate.map f (F.pTypicalStrictCoordinate hp t) =
      (F.map f).pTypicalStrictCoordinate hp (f ∘ t) := by
  rw [← inv_inj, ← map_inv]
  ext1
  rw [TauCeti.FormalCoordinate.toPowerSeries_map,
    ← TauCeti.FormalCoordinate.toPowerSeries_toCurve _ F,
    ← TauCeti.FormalCoordinate.toPowerSeries_toCurve _ (F.map f),
    inv_pTypicalStrictCoordinate_toCurve, inv_pTypicalStrictCoordinate_toCurve,
    ← Curve.toPowerSeries_map, map_pTypicalSumCurve]
  congr 3
  funext n
  split_ifs with hn <;> simp [hn]

/-- **The logarithm of the target of `φ_t`** (Ravenel, Theorem A2.1.27). For a commutative law
`F` over a `ℚ`-algebra, write `ℓₙ(F)` for the coefficient of `X ^ (p ^ n)` in `log_F`. Then
`ℓₙ(φ_t • F) = ∑_{i ≤ n} ℓᵢ(F) t_(n - i) ^ (p ^ i)` with `t₀ = 1`. -/
theorem coeff_log_pTypicalStrictCoordinate_smul [Algebra ℚ R] (hp : 1 < p) (t : ℕ+ → R)
    (n : ℕ) :
    coeff (p ^ n) (F.pTypicalStrictCoordinate hp t • F).log =
      coeff (p ^ n) F.log + ∑ i ∈ range n, coeff (p ^ i) F.log * t (n - i).toPNat' ^ p ^ i := by
  rw [log_smul, linearCoeff_pTypicalStrictCoordinate, Units.val_one, one_smul,
    ← TauCeti.FormalCoordinate.toPowerSeries_toCurve _ F, inv_pTypicalStrictCoordinate_toCurve,
    coeff_subst_pTypicalSumCurve_log, sum_range_succ', add_comm]
  congr 1
  · simp
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    rw [show n - (n - 1 - i + 1) = i by omega, show n - 1 - i + 1 = n - i by omega]
    simp [show n - i ≠ 0 by omega]

/-- **Strict isomorphisms onto `p`-typical laws are parametrized by `t₁, t₂, …`** (Ravenel,
Lemma A2.1.26). Let `F` be a `p`-typical law over a ring in which every prime `q ≠ p` is
invertible. Then `t ↦ φ_t` is a bijection from families `t = (t₁, t₂, …)` to the strict
coordinates `φ` for which `φ • F` is `p`-typical; the inverse sends `φ` to the `p`-typical
expansion coefficients of `φ⁻¹` on `F`. -/
def pTypicalStrictCoordinateEquiv (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (ℕ+ → R) ≃ {φ : TauCeti.FormalCoordinate R //
      TauCeti.FormalCoordinate.linearCoeff φ = 1 ∧ (φ • F).IsPTypical p} where
  toFun t := ⟨F.pTypicalStrictCoordinate hp.one_lt t, linearCoeff_pTypicalStrictCoordinate F _ t,
    F.isPTypical_pTypicalStrictCoordinate_smul hF hp t⟩
  invFun φ i := (φ.val⁻¹.toCurve F).pTypicalCoeff hp.ne_zero i
  left_inv t := funext fun i ↦ by simp [i.ne_zero]
  right_inv φ := by
    obtain ⟨φ, hstrict, hφ⟩ := φ
    refine Subtype.ext (inv_injective ?_)
    ext1
    -- `φ⁻¹` is a `p`-typical curve on `F`, so it is the sum of its expansion
    have hγ : (φ⁻¹.toCurve F).IsPTypical p := by
      rwa [← isPTypical_inv_smul_iff, inv_inv]
    have ht : (fun n ↦ if n = 0 then 1 else (φ⁻¹.toCurve F).pTypicalCoeff hp.ne_zero
        n.toPNat') = (φ⁻¹.toCurve F).pTypicalCoeff hp.ne_zero := by
      funext n
      split_ifs with hn
      · subst hn
        rw [Curve.pTypicalCoeff_zero, TauCeti.FormalCoordinate.toPowerSeries_toCurve,
          ← TauCeti.FormalCoordinate.val_linearCoeff, map_inv, hstrict, inv_one, Units.val_one]
      · simp [Nat.toPNat'_coe, Nat.pos_of_ne_zero hn]
    rw [← TauCeti.FormalCoordinate.toPowerSeries_toCurve _ F,
      ← TauCeti.FormalCoordinate.toPowerSeries_toCurve φ⁻¹ F,
      inv_pTypicalStrictCoordinate_toCurve, ht, hγ.pTypicalSumCurve_pTypicalCoeff hF hp hunit]

/-- The bijection `pTypicalStrictCoordinateEquiv` sends `t` to `φ_t`. -/
@[simp]
theorem coe_pTypicalStrictCoordinateEquiv (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (t : ℕ+ → R) :
    (F.pTypicalStrictCoordinateEquiv hF hp hunit t).val = F.pTypicalStrictCoordinate hp.one_lt t :=
  (rfl)

/-- The inverse of `pTypicalStrictCoordinateEquiv` sends `φ` to the `p`-typical expansion
coefficients of `φ⁻¹` on `F`. -/
@[simp]
theorem pTypicalStrictCoordinateEquiv_symm_apply (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    (φ : {φ : TauCeti.FormalCoordinate R //
      TauCeti.FormalCoordinate.linearCoeff φ = 1 ∧ (φ • F).IsPTypical p}) (i : ℕ+) :
    (F.pTypicalStrictCoordinateEquiv hF hp hunit).symm φ i =
      (φ.val⁻¹.toCurve F).pTypicalCoeff hp.ne_zero i :=
  (rfl)

/-- A strict coordinate `φ` transporting a `p`-typical law `F` to a `p`-typical law is `φ_t` for
`t` the `p`-typical expansion coefficients of `φ⁻¹` on `F`, when every prime `q ≠ p` is
invertible. -/
theorem pTypicalStrictCoordinate_pTypicalCoeff (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {φ : TauCeti.FormalCoordinate R}
    (hstrict : TauCeti.FormalCoordinate.linearCoeff φ = 1) (hφ : (φ • F).IsPTypical p) :
    F.pTypicalStrictCoordinate hp.one_lt (fun i : ℕ+ ↦ (φ⁻¹.toCurve F).pTypicalCoeff hp.ne_zero i) =
      φ := by
  have h := congrArg Subtype.val
    ((F.pTypicalStrictCoordinateEquiv hF hp hunit).apply_symm_apply ⟨φ, hstrict, hφ⟩)
  have ht : (F.pTypicalStrictCoordinateEquiv hF hp hunit).symm ⟨φ, hstrict, hφ⟩ =
      fun i : ℕ+ ↦ (φ⁻¹.toCurve F).pTypicalCoeff hp.ne_zero i :=
    funext (F.pTypicalStrictCoordinateEquiv_symm_apply hF hp hunit _)
  rwa [ht, coe_pTypicalStrictCoordinateEquiv] at h

end FormalGroup

open MvPolynomial FormalGroup

namespace TauCeti

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

/-! ### The right unit and the counit -/

/-- `V[t₁, t₂, …] = ℤ[v₁, v₂, …][t₁, t₂, …]` embeds in the `ℚ`-algebra `ℚ[v₁, v₂, …][t₁, t₂, …]`. -/
private theorem injective_map_map_intCastRingHom :
    Function.Injective (MvPolynomial.map (σ := ℕ+)
      (MvPolynomial.map (σ := ℕ+) (Int.castRingHom ℚ))) :=
  MvPolynomial.map_injective _ (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

/-- The transport of the universal `p`-typical law along the universal strict coordinate `φ_t`
over `V[t₁, t₂, …]` is Hazewinkel's law at some family `w`, because it is `p`-typical and
`V[t₁, t₂, …]` embeds in a `ℚ`-algebra. -/
private theorem exists_hazewinkelIntegralFormalGroup_eq :
    ∃ w : ℕ+ → MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ), hazewinkelIntegralFormalGroup p w =
      ((universalHazewinkelIntegralFormalGroup p).map C).pTypicalStrictCoordinate hp.out.one_lt X •
        (universalHazewinkelIntegralFormalGroup p).map C := by
  obtain ⟨w, hw⟩ := (isPTypical_pTypicalStrictCoordinate_smul _
    ((isPTypical_universalHazewinkelIntegralFormalGroup p).map C) hp.out X)
    |>.exists_eq_hazewinkelIntegralFormalGroup_of_injective injective_map_map_intCastRingHom
  exact ⟨w, hw.symm⟩

/-- The **right unit** `η_R : V →+* V[t₁, t₂, …]` of `(V, VT)`, for `V = ℤ[v₁, v₂, …]`: the
homomorphism classifying the transport of the universal `p`-typical law along the universal strict
coordinate `φ_t`, `φ_t⁻¹(X) = ∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)`. -/
def typicalRightUnit : MvPolynomial ℕ+ ℤ →+* MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ) :=
  eval₂Hom (Int.castRingHom _) (exists_hazewinkelIntegralFormalGroup_eq p).choose

/-- The base change of the universal `p`-typical law along `η_R` is the transport of its base
change along `η_L = C` by the universal strict coordinate `φ_t`. -/
theorem map_typicalRightUnit :
    (universalHazewinkelIntegralFormalGroup p).map (typicalRightUnit p) =
      ((universalHazewinkelIntegralFormalGroup p).map C).pTypicalStrictCoordinate hp.out.one_lt X •
        (universalHazewinkelIntegralFormalGroup p).map C := by
  have h : ⇑(typicalRightUnit p) ∘ X = (exists_hazewinkelIntegralFormalGroup_eq p).choose :=
    funext fun i ↦ eval₂Hom_X' _ _ i
  rw [map_universalHazewinkelIntegralFormalGroup, h,
    (exists_hazewinkelIntegralFormalGroup_eq p).choose_spec]

/-- **The right unit classifies the target.** For every `f : V[t₁, t₂, …] →+* R`, the law
classified by `f ∘ η_R` is the transport of the law `F` classified by `f ∘ η_L` along the strict
coordinate `φ_(f t)` of `F`. -/
theorem map_comp_typicalRightUnit (f : MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ) →+* R) :
    (universalHazewinkelIntegralFormalGroup p).map (f.comp (typicalRightUnit p)) =
      ((universalHazewinkelIntegralFormalGroup p).map (f.comp C)).pTypicalStrictCoordinate
        hp.out.one_lt (f ∘ X) • (universalHazewinkelIntegralFormalGroup p).map (f.comp C) := by
  rw [← FormalGroup.map_comp, map_typicalRightUnit, FormalGroup.map_smul,
    map_pTypicalStrictCoordinate]
  simp only [FormalGroup.map_comp]

/-- The **counit** `ε : V[t₁, t₂, …] →+* V`, classifying the identity isomorphism of the universal
`p`-typical law. It sends every `tᵢ` to `0`. -/
def typicalCounit : MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ) →+* MvPolynomial ℕ+ ℤ :=
  eval₂Hom (RingHom.id _) 0

/-- The counit is the identity on `V`. -/
@[simp]
theorem typicalCounit_C (r : MvPolynomial ℕ+ ℤ) : typicalCounit (C r) = r :=
  eval₂Hom_C _ _ r

/-- The counit sends every `tᵢ` to `0`. -/
@[simp]
theorem typicalCounit_X (i : ℕ+) : typicalCounit (X i) = 0 :=
  eval₂Hom_X' _ _ i

/-- The counit is a retraction of the left unit `η_L = C`. -/
@[simp]
theorem typicalCounit_comp_C : typicalCounit.comp C = RingHom.id (MvPolynomial ℕ+ ℤ) :=
  RingHom.ext typicalCounit_C

/-- The counit is a retraction of the right unit `η_R`: transporting along the identity
coordinate `φ_0` does not change a law. -/
@[simp]
theorem typicalCounit_comp_typicalRightUnit :
    typicalCounit.comp (typicalRightUnit p) = RingHom.id (MvPolynomial ℕ+ ℤ) := by
  refine ringHom_ext_universalHazewinkelIntegralFormalGroup (p := p) ?_
  have h : ⇑typicalCounit ∘ X = (0 : ℕ+ → MvPolynomial ℕ+ ℤ) := funext typicalCounit_X
  rw [map_comp_typicalRightUnit, h, typicalCounit_comp_C, pTypicalStrictCoordinate_zero, one_smul]

/-! ### `V[t₁, t₂, …]` classifies strict isomorphisms of `p`-typical laws -/

/-- Over a fixed `p`-typical law `F`, the strict coordinates `φ` with `φ • F` `p`-typical
correspond to families `t = (t₁, t₂, …)`. -/
private def typicalCoordinateChangeFiberEquiv
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    (F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) :
    {φ : FormalCoordinate R // FormalCoordinate.linearCoeff φ = 1 ∧
      ∃ (_ : (φ • F.val).IsComm), (φ • F.val).IsPTypical p} ≃ (ℕ+ → R) :=
  have := F.property.fst
  (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun h ↦ ⟨h.1, h.2.snd⟩, fun h ↦ ⟨h.1, inferInstance, h.2⟩⟩).trans
    (F.val.pTypicalStrictCoordinateEquiv F.property.snd hp.out hunit).symm

/-- **Strict isomorphisms of `p`-typical laws are representable** (Ravenel, the paragraph after
Lemma A2.1.26). If every prime `q ≠ p` is invertible in `R`, pairs of a commutative `p`-typical
formal group law `F` over `R` and a strict coordinate `φ` with `φ • F` `p`-typical, that is, strict
isomorphisms `φ : F → φ • F` of `p`-typical laws, correspond to ring homomorphisms
`V[t₁, t₂, …] →+* R`. The homomorphism attached to `(F, φ)` restricts along `η_L = C` to the
homomorphism classifying `F` and sends `tᵢ` to the `i`-th `p`-typical expansion coefficient of
`φ⁻¹` on `F`. -/
def typicalCoordinateChangeLift (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    ((F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) ×
      {φ : FormalCoordinate R // FormalCoordinate.linearCoeff φ = 1 ∧
        ∃ (_ : (φ • F.val).IsComm), (φ • F.val).IsPTypical p}) ≃
      (MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ) →+* R) :=
  (Equiv.sigmaCongrRight (typicalCoordinateChangeFiberEquiv p hunit)).trans <|
    (Equiv.sigmaEquivProd _ _).trans <|
    ((hazewinkelLift p hunit).prodCongr FormalCoordinate.strictCoeffsEquiv).trans
    FormalCoordinate.strictLift

variable (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))

/-- The homomorphism classifying `(F, φ)` is the homomorphism out of `V[t₁, t₂, …]` attached by
`FormalCoordinate.strictLift` to the classifying map of `F` and to the strict coordinate whose
coefficients are the `p`-typical expansion coefficients of `φ⁻¹` on `F`. -/
theorem typicalCoordinateChangeLift_apply
    (q : (F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) ×
      {φ : FormalCoordinate R // FormalCoordinate.linearCoeff φ = 1 ∧
        ∃ (_ : (φ • F.val).IsComm), (φ • F.val).IsPTypical p}) :
    typicalCoordinateChangeLift p hunit q = FormalCoordinate.strictLift
      (hazewinkelLift p hunit q.1, FormalCoordinate.strictCoeffsEquiv
        fun i : ℕ+ ↦ (q.2.val⁻¹.toCurve q.1.val).pTypicalCoeff hp.out.ne_zero i) :=
  (rfl)

/-- The homomorphism classifying `(F, φ)` restricts along `η_L = C` to the homomorphism classifying
the source `F`. -/
@[simp]
theorem typicalCoordinateChangeLift_comp_C
    (q : (F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) ×
      {φ : FormalCoordinate R // FormalCoordinate.linearCoeff φ = 1 ∧
        ∃ (_ : (φ • F.val).IsComm), (φ • F.val).IsPTypical p}) :
    (typicalCoordinateChangeLift p hunit q).comp C = hazewinkelLift p hunit q.1 := by
  rw [typicalCoordinateChangeLift_apply, FormalCoordinate.strictLift_comp_C]

/-- The homomorphism classifying `(F, φ)` agrees on constants with the homomorphism classifying the
source `F`. -/
@[simp]
theorem typicalCoordinateChangeLift_C
    (q : (F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) ×
      {φ : FormalCoordinate R // FormalCoordinate.linearCoeff φ = 1 ∧
        ∃ (_ : (φ • F.val).IsComm), (φ • F.val).IsPTypical p}) (r : MvPolynomial ℕ+ ℤ) :
    typicalCoordinateChangeLift p hunit q (C r) = hazewinkelLift p hunit q.1 r := by
  rw [typicalCoordinateChangeLift_apply, FormalCoordinate.strictLift_C]

/-- The homomorphism classifying `(F, φ)` sends `tᵢ` to the `i`-th `p`-typical expansion
coefficient of `φ⁻¹` on `F`. -/
@[simp]
theorem typicalCoordinateChangeLift_X
    (q : (F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) ×
      {φ : FormalCoordinate R // FormalCoordinate.linearCoeff φ = 1 ∧
        ∃ (_ : (φ • F.val).IsComm), (φ • F.val).IsPTypical p}) (i : ℕ+) :
    typicalCoordinateChangeLift p hunit q (X i) =
      (q.2.val⁻¹.toCurve q.1.val).pTypicalCoeff hp.out.ne_zero i := by
  rw [typicalCoordinateChangeLift_apply, FormalCoordinate.strictLift_X,
    FormalCoordinate.coe_strictCoeffsEquiv_apply, FormalCoordinate.coeff_succ_ofStrictCoeffs]

/-- The source law classified by `f : V[t₁, t₂, …] →+* R` is the law classified by `f ∘ η_L`. -/
@[simp]
theorem typicalCoordinateChangeLift_symm_apply_fst
    (f : MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ) →+* R) :
    ((typicalCoordinateChangeLift p hunit).symm f).1 =
      (hazewinkelLift p hunit).symm (f.comp C) := by
  simp only [typicalCoordinateChangeLift, Equiv.symm_trans, Equiv.prodCongr_symm,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.sigmaEquivProd_symm_apply, Prod.map_fst,
    Prod.map_snd, FormalCoordinate.strictLift_symm_apply_fst, Equiv.sigmaCongrRight_symm,
    Equiv.sigmaCongrRight_apply]

/-- The strict coordinate classified by `f : V[t₁, t₂, …] →+* R` is `φ_(f t)` for the law
classified by `f ∘ η_L`. -/
@[simp]
theorem coe_typicalCoordinateChangeLift_symm_apply_snd
    (f : MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ) →+* R) :
    ((typicalCoordinateChangeLift p hunit).symm f).2.val =
      (hazewinkelIntegralFormalGroup p (f.comp C ∘ X)).pTypicalStrictCoordinate hp.out.one_lt
        (f ∘ X) := by
  set q := (typicalCoordinateChangeLift p hunit).symm f with hq
  have := q.1.property.fst
  have hF : q.1.val = hazewinkelIntegralFormalGroup p (f.comp C ∘ X) := by
    rw [hq, typicalCoordinateChangeLift_symm_apply_fst, coe_hazewinkelLift_symm]
  -- `f` classifies `q`, so it sends `tᵢ` to the expansion coefficients of `φ⁻¹`
  have ht : ⇑f ∘ X = fun i : ℕ+ ↦ (q.2.val⁻¹.toCurve q.1.val).pTypicalCoeff hp.out.ne_zero i :=
    funext fun i ↦ by
      rw [Function.comp_apply, ← typicalCoordinateChangeLift_X p hunit q, hq,
        Equiv.apply_symm_apply]
  rw [ht, ← pTypicalStrictCoordinate_congr _ hF, pTypicalStrictCoordinate_pTypicalCoeff _
    q.1.property.snd hp.out hunit q.2.property.1 q.2.property.2.snd]

/-- **The right unit classifies the target of the classified strict isomorphism**: the
homomorphism classifying `(F, φ)` restricts along `η_R` to the homomorphism classifying `φ • F`. -/
@[simp]
theorem typicalCoordinateChangeLift_comp_typicalRightUnit
    (q : (F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) ×
      {φ : FormalCoordinate R // FormalCoordinate.linearCoeff φ = 1 ∧
        ∃ (_ : (φ • F.val).IsComm), (φ • F.val).IsPTypical p}) :
    (typicalCoordinateChangeLift p hunit q).comp (typicalRightUnit p) =
      hazewinkelLift p hunit ⟨q.2.val • q.1.val, q.2.property.2⟩ := by
  have hU (F : {F : FormalGroup R // ∃ (_ : F.IsComm), F.IsPTypical p}) :
      (universalHazewinkelIntegralFormalGroup p).map (hazewinkelLift p hunit F) = F.val := by
    rw [map_universalHazewinkelIntegralFormalGroup,
      hazewinkelIntegralFormalGroup_hazewinkelLift_comp_X]
  have hF : (universalHazewinkelIntegralFormalGroup p).map
      ((typicalCoordinateChangeLift p hunit q).comp C) = q.1.val := by
    rw [typicalCoordinateChangeLift_comp_C, hU]
  have ht : ⇑(typicalCoordinateChangeLift p hunit q) ∘ X =
      fun i : ℕ+ ↦ (q.2.val⁻¹.toCurve q.1.val).pTypicalCoeff hp.out.ne_zero i :=
    funext (typicalCoordinateChangeLift_X p hunit q)
  have := q.1.property.fst
  refine ringHom_ext_universalHazewinkelIntegralFormalGroup (p := p) ?_
  rw [map_comp_typicalRightUnit, hU, pTypicalStrictCoordinate_congr _ hF, ht, hF,
    pTypicalStrictCoordinate_pTypicalCoeff _ q.1.property.snd hp.out hunit q.2.property.1
      q.2.property.2.snd]

/-! ### The right unit on the logarithm -/

/-- **Ravenel's formula for the right unit** (Theorem A2.1.27):
`η_R(ℓₙ) = ∑_{i ≤ n} ℓᵢ t_(n - i) ^ (p ^ i)`, where `ℓₙ` are Hazewinkel's logarithm coefficients
and `t₀ = 1`. It is stated after any ring homomorphism `f` from `V[t₁, t₂, …]` to a `ℚ`-algebra,
where the `ℓₙ` live: the logarithm coefficients of the law classified by `f ∘ η_R` are those of
the law classified by `f ∘ η_L` corrected by the `f(tᵢ)`. -/
theorem hazewinkelLogCoeff_comp_typicalRightUnit {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ) →+* K) (n : ℕ) :
    hazewinkelLogCoeff p (fun i ↦ f (typicalRightUnit p (X i))) n =
      hazewinkelLogCoeff p (fun i ↦ f (C (X i))) n + ∑ i ∈ range n,
        hazewinkelLogCoeff p (fun i ↦ f (C (X i))) i * f (X (n - i).toPNat') ^ p ^ i := by
  have h := coeff_log_pTypicalStrictCoordinate_smul
    ((universalHazewinkelIntegralFormalGroup p).map (f.comp C)) hp.out.one_lt (f ∘ X) n
  rw [← map_comp_typicalRightUnit] at h
  simpa only [map_universalHazewinkelIntegralFormalGroup,
    hazewinkelIntegralFormalGroup_eq_hazewinkelFormalGroup, log_hazewinkelFormalGroup,
    coeff_hazewinkelLog_pow _ hp.out.one_lt, Function.comp_def, RingHom.comp_apply] using h

/-- **The right unit on the first generator**: `η_R(v₁) = v₁ + p t₁` (Ravenel, Theorem A2.1.27),
so the right unit `η_R` differs from the left unit `η_L = C`. -/
theorem typicalRightUnit_X_one :
    typicalRightUnit p (X 1) = C (X 1) + (p : MvPolynomial ℕ+ (MvPolynomial ℕ+ ℤ)) * X 1 := by
  let ι := MvPolynomial.map (σ := ℕ+) (MvPolynomial.map (σ := ℕ+) (Int.castRingHom ℚ))
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h := congrArg ((p : ℚ) • ·) (hazewinkelLogCoeff_comp_typicalRightUnit p ι 1)
  simp only [hazewinkelLogCoeff_one, sum_range_one, hazewinkelLogCoeff_zero, pow_zero, pow_one,
    one_mul, smul_add, smul_smul, mul_inv_cancel₀ hp0, one_smul] at h
  refine injective_map_map_intCastRingHom ?_
  have h1 : (1 - 0 : ℕ).toPNat' = 1 := PNat.eq (by simp)
  rw [h, h1, map_add, map_mul, map_natCast, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul]

end TauCeti
