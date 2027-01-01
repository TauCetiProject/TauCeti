/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import TauCeti.RingTheory.Robba.Derivative

/-!
# Laurent series converging on a set of radii

For a set `I` of real numbers, `LaurentOn R I` is the ring of Laurent series `∑_{n ∈ ℤ} aₙ tⁿ` with
coefficients in `R` that converge on the circle `|t| = ρ` for every positive `ρ ∈ I`, under the
convolution product. For `I = (r, s)` with `0 ≤ r < s ≤ ∞` it is the ring of analytic functions on
the open annulus `r < |t| < s`. The radii `r` and `s` are arbitrary: they need not be absolute
values of elements of `R`, so these annuli cannot in general be rescaled to have outer radius `1`.
The rings of the annuli `max r 0 < |t| < 1` for `r < 1`, whose union is the Robba ring, are the case
`I = (r, 1)` (`TauCeti.annularCoeff_eq_laurentOnCoeff`).

The ring structure requires `R` to be a complete ultrametric normed ring, and `I` to contain some
positive radius; the latter is recorded by a `Fact`. When `R` is commutative, `LaurentOn R I` is a
commutative `R`-algebra. The file constructs restriction to smaller sets of radii, extension of the
coefficients along an isometric ring homomorphism, the changes of coordinate `t ↦ c t` and
`t ↦ t⁻¹`, the derivation `d / dt` and the residue. The residue of `f df` vanishes, and inverting
the coordinate, which reverses the orientation of an annulus, negates residues. Over a field of
characteristic zero and an open set of radii, every series is its residue times `t⁻¹` plus a
derivative.

## Main definitions

* `TauCeti.laurentOnCoeff`, `TauCeti.LaurentOn`: the module of coefficient families converging at
  the positive radii of `I`, and the ring of the corresponding series.
* `TauCeti.LaurentOn.restrict`: restriction to a smaller set of radii.
* `TauCeti.LaurentOn.map`: extension of coefficients along an isometric ring homomorphism.
* `TauCeti.LaurentOn.rescale`: the substitution `t ↦ c t`.
* `TauCeti.LaurentOn.invert`: the substitution `t ↦ t⁻¹`.
* `TauCeti.LaurentOn.derivative`: the derivation `d / dt`.
* `TauCeti.LaurentOn.residue`: the coefficient of `t⁻¹`.

## Main results

* `TauCeti.LaurentOn.restrict_map`, `TauCeti.LaurentOn.restrict_rescale`,
  `TauCeti.LaurentOn.rescale_restrict`, `TauCeti.LaurentOn.map_rescale`: restriction, extension of
  coefficients and `t ↦ c t` commute with each other.
* `TauCeti.LaurentOn.restrict_derivative`, `TauCeti.LaurentOn.map_derivative`,
  `TauCeti.LaurentOn.derivative_rescale`: compatibility of `d / dt` with these operations.
* `TauCeti.LaurentOn.derivative_ne_monomial_neg_one`: `c dt / t` is not exact for `c ≠ 0`.
* `TauCeti.LaurentOn.residue_mul_derivative_self`: `Res(f df) = 0`, over every commutative
  coefficient ring.
* `TauCeti.LaurentOn.derivative_invert`, `TauCeti.LaurentOn.residue_invert`,
  `TauCeti.LaurentOn.residue_monomial_neg_two_mul_invert`,
  `TauCeti.LaurentOn.residue_invert_mul_derivative_invert`: the chain rule for `t ↦ t⁻¹`, the
  residue of a substituted series, and the sign change of residues under it.
* `TauCeti.LaurentOn.exists_derivative_eq_iff`: a series on an open set of radii is a derivative
  exactly when its residue vanishes.
* `TauCeti.LaurentOn.exists_eq_residue_smul_add_derivative`: every series on an open set of radii
  is its residue times `t⁻¹` plus a derivative.
* `TauCeti.LaurentOn.residue_pullback`: a substitution satisfying the chain rule scales residues
  by the residue of the pullback of `dt / t`.

## References

* M. Lazard, *Les zéros des fonctions analytiques d'une variable sur un corps valué complet*,
  Publ. Math. IHÉS 14 (1962), §§1–2.
* K. S. Kedlaya, *p-adic differential equations*, Cambridge Studies in Advanced Mathematics 125
  (2010), Chapter 8.
-/

public section

open Filter Topology
open scoped DiscreteConvolution

namespace TauCeti

/-! ### The coefficient modules -/

section Coeff

variable (R : Type*) [SeminormedRing R]

/-- The `R`-module of coefficient families `a : ℤ → R` whose Laurent series converge on the circle
`|t| = ρ` for every positive `ρ ∈ I`. -/
def laurentOnCoeff (I : Set ℝ) : Submodule R (ℤ → R) where
  carrier := {a | ∀ ρ ∈ I, 0 < ρ → LaurentConvergesAt ρ a}
  zero_mem' _ _ _ := laurentConvergesAt_zero _
  add_mem' ha hb ρ hρ h₀ := (ha ρ hρ h₀).add (hb ρ hρ h₀)
  smul_mem' c _ ha ρ hρ h₀ := (ha ρ hρ h₀).smul c

variable {R} {I J : Set ℝ} {a : ℤ → R}

theorem mem_laurentOnCoeff :
    a ∈ laurentOnCoeff R I ↔ ∀ ρ ∈ I, 0 < ρ → LaurentConvergesAt ρ a :=
  (Iff.rfl)

/-- A series converging on a set of radii converges on every subset. -/
theorem laurentOnCoeff_anti (h : J ⊆ I) : laurentOnCoeff R I ≤ laurentOnCoeff R J :=
  fun _ ha ρ hρ ↦ ha ρ (h hρ)

/-- The coefficient module of the annulus `max r 0 < |t| < 1` is that of the interval of radii
`(r, 1)`. -/
theorem annularCoeff_eq_laurentOnCoeff (r : ℝ) :
    annularCoeff R r = laurentOnCoeff R (Set.Ioo r 1) := by
  ext a
  rw [mem_annularCoeff, mem_laurentOnCoeff]
  exact ⟨fun h ρ hρ h₀ ↦ h ρ h₀ hρ.1 hρ.2, fun h ρ h₀ hr h₁ ↦ h ρ ⟨hr, h₁⟩ h₀⟩

/-- The families converging on `I` form a ring under convolution as soon as `I` contains a positive
radius, at which the convolution sums converge. -/
instance [IsUltrametricDist R] [CompleteSpace R] [hI : Fact (I ∩ Set.Ioi 0).Nonempty] :
    IsConvolutionRing (laurentOnCoeff R I) where
  single_mem n c ρ _ _ := laurentConvergesAt_single ρ n c
  addRingConvolution_mem ha hb ρ hρ h₀ := (ha ρ hρ h₀).addRingConvolution h₀ (hb ρ hρ h₀)
  addConvolutionExists ha hb :=
    let ⟨ρ, hρ, h₀⟩ := hI.out
    (ha ρ hρ h₀).addConvolutionExists h₀ (hb ρ hρ h₀)
  summable_sigma_addFiber_mul_mul ha hb hc :=
    let ⟨ρ, hρ, h₀⟩ := hI.out
    (ha ρ hρ h₀).summable_sigma_addFiber_mul_mul h₀ (hb ρ hρ h₀) (hc ρ hρ h₀)

/-- The radii `r < ρ < s` of an open annulus include a positive one as soon as `r < s` and
`0 < s`. -/
theorem fact_nonempty_Ioo_inter_Ioi_zero {r s : ℝ} (hrs : r < s) (hs : 0 < s) :
    Fact (Set.Ioo r s ∩ Set.Ioi 0).Nonempty :=
  let ⟨ρ, hρ, hρs⟩ := exists_between (max_lt hrs hs)
  ⟨ρ, ⟨(le_max_left r 0).trans_lt hρ, hρs⟩, (le_max_right r 0).trans_lt hρ⟩

/-- The termwise derivative of a series converges on the same circles as the series. -/
theorem laurentDerivative_mem_laurentOnCoeff [IsUltrametricDist R]
    (ha : a ∈ laurentOnCoeff R I) : laurentDerivative R a ∈ laurentOnCoeff R I :=
  fun ρ hρ h₀ ↦ (ha ρ hρ h₀).laurentDerivative h₀

/-- Coefficient families in a ring without additive torsion have no additive torsion. -/
instance [IsAddTorsionFree R] : IsAddTorsionFree (laurentOnCoeff R I) :=
  inferInstanceAs (IsAddTorsionFree (laurentOnCoeff R I).toAddSubgroup)

end Coeff

/-- **The ring of Laurent series converging on a set of radii**: the series `∑_{n ∈ ℤ} aₙ tⁿ` with
coefficients in `R` that converge on `|t| = ρ` for every positive `ρ ∈ I`. For `I = (r, s)` these
are the analytic functions on the open annulus `max r 0 < |t| < s`. -/
abbrev LaurentOn (R : Type*) [SeminormedRing R] (I : Set ℝ) : Type _ :=
  laurentOnCoeff R I

namespace LaurentOn

open IsConvolutionRing

section Radius

open scoped ENNReal NNReal

variable {K L : Type*} [NormedField K] [NontriviallyNormedField L] [NormedAlgebra K L]
  {I : Set ℝ}

/-- A positive convergence radius of a Laurent series is a lower bound for the radius of its
power series of nonnegative powers. -/
theorem radius_posPart (f : LaurentOn K I) {r : ℝ≥0} (hr : (r : ℝ) ∈ I)
    (h : 0 < r) :
    (r : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars L (fun n : ℕ ↦ algebraMap K L (f.val n))).radius := by
  have hb := (mem_laurentOnCoeff.1 f.property r hr h).bddAbove
  refine FormalMultilinearSeries.le_radius_of_bound _
    (laurentGaussNorm r f.val) fun n ↦ ?_
  simpa only [FormalMultilinearSeries.ofScalars_norm, norm_algebraMap', zpow_natCast]
    using le_laurentGaussNorm hb (n : ℤ)

/-- The inverse of a positive convergence radius of a Laurent series is a lower bound for the
radius of its power series of nonpositive powers in the inverse coordinate. This series includes
the constant coefficient. -/
theorem radius_negPart (f : LaurentOn K I) {r : ℝ≥0} (hr : (r : ℝ) ∈ I)
    (h : 0 < r) :
    ((r⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars L (fun n : ℕ ↦ algebraMap K L (f.val (-n)))).radius := by
  have hb := (mem_laurentOnCoeff.1 f.property r hr h).bddAbove
  refine FormalMultilinearSeries.le_radius_of_bound _
    (laurentGaussNorm r f.val) fun n ↦ ?_
  simpa only [FormalMultilinearSeries.ofScalars_norm, norm_algebraMap', zpow_neg, zpow_natCast,
    NNReal.coe_inv, inv_pow] using le_laurentGaussNorm hb (-(n : ℤ))

end Radius

/-! ### Residues and extension of coefficients -/

section Residue

variable {R : Type*} [SeminormedRing R] {I : Set ℝ}

variable (R I) in
/-- **The residue** of the differential `f dt`: the coefficient of `t⁻¹` in `f`. -/
def residue : LaurentOn R I →ₗ[R] R :=
  (LinearMap.proj (-1)).comp (laurentOnCoeff R I).subtype

theorem residue_apply (f : LaurentOn R I) : residue R I f = (f : ℤ → R) (-1) :=
  (rfl)

/-- The differential `c t⁻¹ dt` has residue `c`. -/
@[simp]
theorem residue_monomial_neg_one [IsUltrametricDist R] [CompleteSpace R]
    [Fact (I ∩ Set.Ioi 0).Nonempty] (c : R) : residue R I (monomial (-1) c) = c := by
  simp [residue_apply]

end Residue

section Map

variable {R S : Type*} [NormedRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedRing S] [IsUltrametricDist S] [CompleteSpace S]
  {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty]

/-- Extension of coefficients along an isometric ring homomorphism `σ`, applied to every
coefficient. -/
noncomputable def map (σ : R →+* S) (hσ : Isometry σ) : LaurentOn R I →+* LaurentOn S I where
  toFun f := ⟨fun n ↦ σ ((f : ℤ → R) n), fun ρ hρ h₀ ↦ laurentConvergesAt_iff.2 <| by
    simpa only [hσ.norm_map_of_map_zero (map_zero σ)] using
      laurentConvergesAt_iff.1 (mem_laurentOnCoeff.1 f.property ρ hρ h₀)⟩
  map_one' := Subtype.ext <| funext fun n ↦ by
    simpa using Pi.apply_single (fun _ : ℤ ↦ σ) (fun _ ↦ map_zero σ) 0 1 n
  map_mul' f g := Subtype.ext <| funext fun n ↦ by
    refine ((hasSum_coeff_mul f g n).map σ hσ.continuous).unique ?_
    simpa only [Function.comp_def, map_mul] using hasSum_coeff_mul (S := laurentOnCoeff S I) _ _ n
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero σ
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add σ _ _

variable {σ : R →+* S} (hσ : Isometry σ)

@[simp]
theorem coe_map_apply (f : LaurentOn R I) (n : ℤ) :
    (map σ hσ f : ℤ → S) n = σ ((f : ℤ → R) n) :=
  (rfl)

@[simp]
theorem map_monomial (n : ℤ) (c : R) :
    map σ hσ (monomial n c : LaurentOn R I) = monomial n (σ c) :=
  Subtype.ext <| funext fun m ↦ by
    simpa using Pi.apply_single (fun _ : ℤ ↦ σ) (fun _ ↦ map_zero σ) n c m

theorem map_injective : Function.Injective (map (I := I) σ hσ) := fun _ _ h ↦
  IsConvolutionRing.ext fun n ↦ hσ.injective <| by
    simpa using congrArg (fun f : LaurentOn S I ↦ (f : ℤ → S) n) h

/-- Extension of coefficients along `σ` is `σ`-semilinear. -/
@[simp]
protected theorem map_smul (c : R) (f : LaurentOn R I) :
    map σ hσ (c • f) = σ c • map σ hσ f :=
  IsConvolutionRing.ext fun _ ↦ by simp

@[simp]
theorem map_id : map (RingHom.id R) isometry_id = RingHom.id (LaurentOn R I) :=
  (rfl)

@[simp]
theorem map_map {T : Type*} [NormedRing T] [IsUltrametricDist T] [CompleteSpace T] {τ : S →+* T}
    (hτ : Isometry τ) (f : LaurentOn R I) :
    map τ hτ (map σ hσ f) = map (τ.comp σ) (hτ.comp hσ) f :=
  (rfl)

/-- The residue commutes with extension of coefficients. -/
@[simp]
theorem residue_map (f : LaurentOn R I) :
    residue S I (map σ hσ f) = σ (residue R I f) :=
  (rfl)

end Map

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty]

/-! ### Restriction -/

/-- Restriction to a smaller set of radii; it does not change the coefficients. -/
noncomputable def restrict (h : J ⊆ I) : LaurentOn R I →ₐ[R] LaurentOn R J where
  toFun := Submodule.inclusion (laurentOnCoeff_anti h)
  map_one' := Subtype.ext <| coe_one.trans coe_one.symm
  map_mul' f g := Subtype.ext <| (coe_mul f g).trans (coe_mul _ _).symm
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := Subtype.ext <| by simp

@[simp]
theorem coe_restrict (h : J ⊆ I) (f : LaurentOn R I) : (restrict h f : ℤ → R) = f :=
  (rfl)

@[simp]
theorem restrict_monomial (h : J ⊆ I) (n : ℤ) (c : R) :
    restrict h (monomial n c : LaurentOn R I) = monomial n c :=
  Subtype.ext <| by simp

theorem restrict_injective (h : J ⊆ I) : Function.Injective (restrict (R := R) h) :=
  Submodule.inclusion_injective (laurentOnCoeff_anti h)

@[simp]
theorem restrict_refl : restrict (R := R) (Set.Subset.refl I) = AlgHom.id R (LaurentOn R I) :=
  (rfl)

@[simp]
theorem restrict_restrict {I' : Set ℝ} [Fact (I' ∩ Set.Ioi 0).Nonempty] (h : J ⊆ I) (h' : I' ⊆ J)
    (f : LaurentOn R I) : restrict h' (restrict h f) = restrict (h'.trans h) f :=
  (rfl)

/-- Extension of coefficients along `σ` acts on the constants as `σ`. -/
@[simp]
theorem map_algebraMap {σ : R →+* S} (hσ : Isometry σ) (c : R) :
    map σ hσ (algebraMap R (LaurentOn R I) c) = algebraMap S (LaurentOn S I) (σ c) := by
  simp only [← IsConvolutionRing.monomial_zero_left, map_monomial]

/-- Extension of coefficients commutes with restriction. -/
theorem restrict_map {σ : R →+* S} (hσ : Isometry σ) (h : J ⊆ I) (f : LaurentOn R I) :
    restrict h (map σ hσ f) = map σ hσ (restrict h f) :=
  (rfl)

/-! ### The derivation -/

variable (R I) in
/-- **The derivation `d / dt`** of the ring of Laurent series converging on `I`. -/
noncomputable abbrev derivative : Derivation R (LaurentOn R I) (LaurentOn R I) :=
  IsConvolutionRing.derivative fun _ ↦ laurentDerivative_mem_laurentOnCoeff

/-- `d / dt` commutes with restriction. -/
theorem restrict_derivative (h : J ⊆ I) (f : LaurentOn R I) :
    restrict h (derivative R I f) = derivative R J (restrict h f) :=
  Subtype.ext <| by simp

/-- `d / dt` commutes with extension of coefficients. -/
theorem map_derivative {σ : R →+* S} (hσ : Isometry σ) (f : LaurentOn R I) :
    map σ hσ (derivative R I f) = derivative S I (map σ hσ f) :=
  IsConvolutionRing.ext fun n ↦ by simp

/-- An exact differential has residue zero. -/
@[simp]
theorem residue_derivative (f : LaurentOn R I) : residue R I (derivative R I f) = 0 := by
  simp [residue_apply]

/-- **The differential `c dt / t` is not exact** for `c ≠ 0`, since its residue is `c`. -/
theorem derivative_ne_monomial_neg_one {c : R} (hc : c ≠ 0) (f : LaurentOn R I) :
    derivative R I f ≠ monomial (-1) c :=
  fun h ↦ hc <| by simpa using (congrArg (residue R I) h).symm

/-- The residue is unchanged by restriction. -/
@[simp]
theorem residue_restrict (h : J ⊆ I) (f : LaurentOn R I) :
    residue R J (restrict h f) = residue R I f :=
  (rfl)

/-- **The residue of `f df` vanishes**: `Res(f f' dt) = 0`, over every complete ultrametric
commutative coefficient ring, without a 2-torsion hypothesis. In the setting of
`TauCeti.LaurentOn.exists_derivative_eq_iff` this makes `f df` exact. -/
@[simp]
theorem residue_mul_derivative_self (f : LaurentOn R I) :
    residue R I (f * derivative R I f) = 0 := by
  set a : ℤ → R := (f : ℤ → R)
  -- The residue is the sum of the odd function `k ↦ a₋ₖ (k aₖ)`.
  have hsum : HasSum (fun k : ℤ ↦ a (-k) * (k • a k)) (residue R I (f * derivative R I f)) := by
    rw [residue_apply]
    convert (Equiv.subRight (1 : ℤ)).hasSum_iff.2 (hasSum_coeff_mul f (derivative R I f) (-1))
      using 2 with k
    simp only [Function.comp_apply, Equiv.subRight_apply, coe_derivative, laurentDerivative_apply,
      sub_add_cancel, a]
    rw [show -1 - (k - 1) = -k by ring]
  have hodd (k : ℤ) : a (-k) * (k • a k) + a (-(-k)) * ((-k) • a (-k)) = 0 := by
    rw [neg_neg, neg_smul, mul_neg, mul_smul_comm, mul_smul_comm, mul_comm (a k), add_neg_cancel]
  have := hsum.nat_add_neg
  simp only [hodd, neg_zero, zero_smul, mul_zero, add_zero] at this
  exact (hasSum_zero.unique this).symm

/-- The residue of `c f dt / t` is `c` times the constant coefficient of `f`. -/
@[simp]
theorem residue_mul_monomial_neg_one (f : LaurentOn R I) (c : R) :
    residue R I (f * monomial (-1) c) = (f : ℤ → R) 0 * c := by
  rw [residue_apply, mul_comm, coe_monomial_mul_apply, sub_neg_eq_add, neg_add_cancel, mul_comm]

/-! ### Inversion of the coordinate -/

/-- **The substitution `t ↦ t⁻¹`**, which reverses the orientation of an annulus. It sends series
converging on `I` to series converging on any `J` whose positive radii have inverses in `I`, and
moves the coefficient of `t⁻ⁿ` to `tⁿ`. For `I = (r, s)` with `0 < r < s` it maps the functions on
the annulus `r < |t| < s` to those on `s⁻¹ < |t| < r⁻¹`. -/
noncomputable def invert (h : ∀ ρ ∈ J, 0 < ρ → ρ⁻¹ ∈ I) : LaurentOn R I →ₐ[R] LaurentOn R J where
  toFun f := ⟨fun n ↦ (f : ℤ → R) (-n), fun ρ hρ h₀ ↦ laurentConvergesAt_iff.2 <| by
    simpa [Function.comp_def, inv_zpow'] using (laurentConvergesAt_iff.1 (mem_laurentOnCoeff.1
      f.property _ (h ρ hρ h₀) (inv_pos.2 h₀))).comp neg_injective.tendsto_cofinite⟩
  map_one' := IsConvolutionRing.ext fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn]
  map_mul' f g := IsConvolutionRing.ext fun n ↦ by
    rw [mul_comm f g]
    simp only [coe_mul]
    exact DiscreteConvolution.addRingConvolution_apply_neg (g : ℤ → R) (f : ℤ → R) n
  map_zero' := IsConvolutionRing.ext fun n ↦ by simp
  map_add' f g := IsConvolutionRing.ext fun n ↦ by simp
  commutes' c := IsConvolutionRing.ext fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn]

section Invert

variable (h : ∀ ρ ∈ J, 0 < ρ → ρ⁻¹ ∈ I)

@[simp]
theorem coe_invert_apply (f : LaurentOn R I) (n : ℤ) :
    (invert h f : ℤ → R) n = (f : ℤ → R) (-n) :=
  (rfl)

@[simp]
theorem invert_monomial (n : ℤ) (c : R) :
    invert h (monomial n c : LaurentOn R I) = monomial (-n) c :=
  IsConvolutionRing.ext fun m ↦ by
    by_cases hm : m = -n <;> simp [hm, neg_eq_iff_eq_neg]

/-- Inverting the coordinate twice is restriction. -/
@[simp]
theorem invert_invert {I' : Set ℝ} [Fact (I' ∩ Set.Ioi 0).Nonempty]
    (h' : ∀ ρ ∈ I', 0 < ρ → ρ⁻¹ ∈ J) (f : LaurentOn R I) (hsub : I' ⊆ I) :
    invert h' (invert h f) = restrict hsub f :=
  IsConvolutionRing.ext fun n ↦ by
    rw [coe_invert_apply, coe_invert_apply, neg_neg, coe_restrict]

/-- The substitution `t ↦ t⁻¹` commutes with restriction after it. -/
@[simp]
theorem restrict_invert {I' : Set ℝ} [Fact (I' ∩ Set.Ioi 0).Nonempty] (h' : I' ⊆ J)
    (f : LaurentOn R I) :
    restrict h' (invert h f) = invert (fun ρ hρ ↦ h ρ (h' hρ)) f :=
  (rfl)

/-- The substitution `t ↦ t⁻¹` commutes with restriction before it. -/
@[simp]
theorem invert_restrict {I' : Set ℝ} [Fact (I' ∩ Set.Ioi 0).Nonempty] (h' : I ⊆ I')
    (f : LaurentOn R I') :
    invert h (restrict h' f) = invert (fun ρ hρ h₀ ↦ h' (h ρ hρ h₀)) f :=
  IsConvolutionRing.ext fun n ↦ by
    rw [coe_invert_apply, coe_restrict, coe_invert_apply]

/-- The substitution `t ↦ t⁻¹` commutes with extension of coefficients. -/
theorem map_invert {σ : R →+* S} (hσ : Isometry σ) (f : LaurentOn R I) :
    map σ hσ (invert h f) = invert h (map σ hσ f) :=
  (rfl)

/-- **The chain rule for `t ↦ t⁻¹`**: the derivative of `f(t⁻¹)` is `-t⁻² f'(t⁻¹)`. -/
theorem derivative_invert (f : LaurentOn R I) :
    derivative R J (invert h f) = monomial (-2) (-1) * invert h (derivative R I f) :=
  IsConvolutionRing.ext fun n ↦ by
    simp only [coe_derivative, laurentDerivative_apply, coe_invert_apply, coe_monomial_mul_apply]
    rw [show -(n - -2) + 1 = -(n + 1) by ring, neg_one_mul, ← neg_smul, neg_neg]

/-- The coefficient of `t⁻¹` in `f(t⁻¹)` is the coefficient of `t` in `f`. -/
@[simp]
theorem residue_invert (f : LaurentOn R I) : residue R J (invert h f) = (f : ℤ → R) 1 :=
  (rfl)

/-- **The residue under `t ↦ t⁻¹`**: the coefficient of `t⁻¹` in `c t⁻² w(t⁻¹)` is `c` times the
residue of `w`. With `c = -1` this says that the differential `w(t⁻¹) d(t⁻¹)` obtained from
`w dt` by the substitution `t ↦ t⁻¹` has residue `-Res(w dt)`. -/
theorem residue_monomial_neg_two_mul_invert (c : R) (w : LaurentOn R I) :
    residue R J (monomial (-2) c * invert h w) = c * residue R I w := by
  rw [residue_apply, IsConvolutionRing.coe_monomial_mul_apply, coe_invert_apply, residue_apply]
  norm_num

/-- **Inverting the coordinate negates residues**: the differential `f(t⁻¹) d(t⁻¹)` obtained from
`f dt` by the substitution `t ↦ t⁻¹` has residue `-Res(f dt)`. -/
theorem residue_invert_mul_derivative_invert (f : LaurentOn R I) :
    residue R J (invert h f * derivative R J (invert h (monomial 1 1))) = -residue R I f := by
  rw [derivative_invert, IsConvolutionRing.derivative_monomial, mul_left_comm, ← map_mul,
    residue_monomial_neg_two_mul_invert]
  simp

end Invert

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-! ### Change of coordinate by a scalar -/

/-- **The substitution `t ↦ c t`** for a nonzero scalar `c`. It sends series converging on `I` to
series converging on every set `J` of radii with `‖c‖ J ⊆ I`, and multiplies the coefficient of
`tⁿ` by `cⁿ`. -/
noncomputable def rescale (c : Kˣ) (h : ∀ ρ ∈ J, ‖(c : K)‖ * ρ ∈ I) :
    LaurentOn K I →ₐ[K] LaurentOn K J where
  toFun f := ⟨fun n ↦ (c : K) ^ n * (f : ℤ → K) n, fun ρ hρ h₀ ↦ laurentConvergesAt_iff.2 <| by
    refine (laurentConvergesAt_iff.1 (mem_laurentOnCoeff.1 f.property _ (h ρ hρ)
      (mul_pos (norm_pos_iff.2 c.ne_zero) h₀))).congr fun n ↦ ?_
    rw [norm_mul, norm_zpow, mul_zpow]
    ring⟩
  map_one' := IsConvolutionRing.ext fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn]
  map_mul' f g := IsConvolutionRing.ext fun n ↦ by
    refine ((hasSum_coeff_mul f g n).mul_left ((c : K) ^ n)).unique ?_
    convert hasSum_coeff_mul (S := laurentOnCoeff K J) _ _ n using 2 with m
    rw [show (c : K) ^ n = c ^ (n - m) * c ^ m by rw [← zpow_add₀ c.ne_zero, sub_add_cancel]]
    ring
  map_zero' := IsConvolutionRing.ext fun n ↦ by simp
  map_add' f g := IsConvolutionRing.ext fun n ↦ by simp [mul_add]
  commutes' a := IsConvolutionRing.ext fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn]

section Rescale

variable (c : Kˣ) (h : ∀ ρ ∈ J, ‖(c : K)‖ * ρ ∈ I)

@[simp]
theorem coe_rescale_apply (f : LaurentOn K I) (n : ℤ) :
    (rescale c h f : ℤ → K) n = (c : K) ^ n * (f : ℤ → K) n :=
  (rfl)

@[simp]
theorem rescale_monomial (n : ℤ) (a : K) :
    rescale c h (monomial n a) = monomial n ((c : K) ^ n * a) :=
  IsConvolutionRing.ext fun m ↦ by
    by_cases hm : m = n <;> simp [hm]

/-- The substitution `t ↦ t` is restriction. -/
@[simp]
theorem rescale_one (h : ∀ ρ ∈ J, ‖((1 : Kˣ) : K)‖ * ρ ∈ I) :
    rescale 1 h = restrict (R := K) (by simpa [Set.subset_def] using h : J ⊆ I) :=
  AlgHom.ext fun _ ↦ IsConvolutionRing.ext fun _ ↦ by simp

/-- Substituting `t ↦ c t` and then `t ↦ d t` is the substitution `t ↦ c d t`. -/
@[simp]
theorem rescale_rescale {I' : Set ℝ} [Fact (I' ∩ Set.Ioi 0).Nonempty] (d : Kˣ)
    (h' : ∀ ρ ∈ I', ‖(d : K)‖ * ρ ∈ J) (f : LaurentOn K I) :
    rescale d h' (rescale c h f) =
      rescale (c * d) (fun ρ hρ ↦ by simpa [mul_assoc] using h _ (h' ρ hρ)) f :=
  IsConvolutionRing.ext fun n ↦ by simp [mul_zpow, mul_left_comm, mul_assoc]

/-- The substitution `t ↦ c t` commutes with restriction after it. -/
@[simp]
theorem restrict_rescale {I' : Set ℝ} [Fact (I' ∩ Set.Ioi 0).Nonempty] (h' : I' ⊆ J)
    (f : LaurentOn K I) :
    restrict h' (rescale c h f) = rescale c (fun ρ hρ ↦ h ρ (h' hρ)) f :=
  (rfl)

/-- The substitution `t ↦ c t` commutes with restriction before it. -/
@[simp]
theorem rescale_restrict {I' : Set ℝ} [Fact (I' ∩ Set.Ioi 0).Nonempty] (h' : I ⊆ I')
    (f : LaurentOn K I') :
    rescale c h (restrict h' f) = rescale c (fun ρ hρ ↦ h' (h ρ hρ)) f :=
  (rfl)

/-- Extension of coefficients carries the substitution `t ↦ c t` to `t ↦ σ(c) t`. -/
theorem map_rescale {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    {σ : K →+* L} (hσ : Isometry σ) (f : LaurentOn K I) :
    map σ hσ (rescale c h f) =
      rescale (Units.map (σ : K →* L) c)
        (fun ρ hρ ↦ by simpa [hσ.norm_map_of_map_zero (map_zero σ)] using h ρ hρ) (map σ hσ f) :=
  IsConvolutionRing.ext fun n ↦ by simp

/-- **The chain rule for `t ↦ c t`.** -/
theorem derivative_rescale (f : LaurentOn K I) :
    derivative K J (rescale c h f) = (c : K) • rescale c h (derivative K I f) :=
  IsConvolutionRing.ext fun n ↦ by
    simp only [coe_derivative, laurentDerivative_apply, coe_rescale_apply, Submodule.coe_smul,
      Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, zpow_add_one₀ c.ne_zero]
    ring

/-- The residue of `f(c t) dt` is `c⁻¹` times that of `f dt`: the differential `f(c t) c dt`
obtained by substitution has the same residue as `f dt`. -/
@[simp]
theorem residue_rescale (f : LaurentOn K I) :
    residue K J (rescale c h f) = (c : K)⁻¹ * residue K I f := by
  simp [residue_apply]

end Rescale

/-! ### Exactness of differentials -/

variable [CharZero K]

/-- **Exactness of differentials on an annulus**: over a complete ultrametric field of
characteristic zero, a Laurent series converging on an open set of radii is the derivative of
another one exactly when its residue vanishes. -/
theorem exists_derivative_eq_iff (hI : IsOpen I) {f : LaurentOn K I} :
    (∃ g, derivative K I g = f) ↔ residue K I f = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ by rw [← hg, residue_derivative], fun h ↦ ?_⟩
  obtain ⟨g, hgI, hg⟩ := (exists_laurentDerivative_eq_iff (K := K) (I := I ∩ Set.Ioi 0)
    (hI.inter isOpen_Ioi) Set.inter_subset_right
    fun ρ hρ ↦ mem_laurentOnCoeff.1 f.property ρ hρ.1 hρ.2).2 h
  exact ⟨⟨g, fun ρ hρ h₀ ↦ hgI ρ ⟨hρ, h₀⟩⟩, Subtype.ext <| by rw [coe_derivative]; exact hg⟩

/-- Every Laurent series on an open set of radii is its residue times `t⁻¹` plus a derivative. -/
theorem exists_eq_residue_smul_add_derivative (hI : IsOpen I) (f : LaurentOn K I) :
    ∃ g, f = residue K I f • monomial (-1) 1 + derivative K I g := by
  obtain ⟨g, hg⟩ := (exists_derivative_eq_iff hI
    (f := f - residue K I f • monomial (-1) 1)).2 (by simp)
  exact ⟨g, by rw [hg, add_sub_cancel]⟩

/-- Over a characteristic-zero field, if the source radii `I` form an open set and the
substitution satisfies the chain rule, the pullback of `dt / t` determines the residue factor. -/
theorem residue_pullback {ψ : LaurentOn K I →ₐ[K] LaurentOn K J} {d : LaurentOn K J}
    (hI : IsOpen I)
    (hψ : ∀ f, derivative K J (ψ f) = ψ (derivative K I f) * d) (w : LaurentOn K I) :
    residue K J (ψ w * d) = residue K J (ψ (monomial (-1) 1) * d) * residue K I w := by
  obtain ⟨g, hg⟩ := exists_eq_residue_smul_add_derivative hI w
  calc
    _ = residue K J (residue K I w • (ψ (monomial (-1) 1) * d) + derivative K J (ψ g)) := by
      conv_lhs => rw [hg]
      simp only [map_add, map_smul, add_mul, Algebra.smul_mul_assoc (residue K I w) _ d, hψ]
    _ = _ := by simp [mul_comm]

end Field

end LaurentOn

end TauCeti
