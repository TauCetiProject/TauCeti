/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CharTwist
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.BrauerNesbitt.TwistSeparation
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
import TauCeti.RepresentationTheory.Continuous.Semisimplification
import TauCeti.RepresentationTheory.OfGL.Charpoly
import TauCeti.RepresentationTheory.Semisimple.CharacterTwist
import TauCeti.RingTheory.Polynomial.MovingFactor
import TauCeti.RingTheory.Polynomial.ScaleRoots
import TauCeti.Topology.Instances.Matrix

/-!
# Separating two continuous representations from their twisted sums

Let `μ` be a continuous character of a topological monoid `G` with values in a Hausdorff topological
field `K`, and let `D` be a dense subset of `G` at whose points `μ` has infinite order. The main
result, `TauCeti.exists_charpoly_eq_prod_of_charpoly_eq_prod_mul_prod_zpow`, produces two continuous
representations `r₁` and `r₂` from continuous representations `R m` that look on `D` like the sums
`r₁ ⊕ r₂ ⊗ μ ^ m`, for infinitely many integers `m`. The input for `r₁` and `r₂` consists only of
the candidate eigenvalues at the points of `D`.

This is Proposition 7.12 of Harris, Lan, Taylor and Thorne, where `G` is a topological group, `K` is
algebraically closed of characteristic zero, the representations `R m` are semisimple and `r₁` and
`r₂` have the same dimension. The proof given here needs none of these restrictions:

* the characteristic polynomials of the `R m` satisfy a three-term relation on `D`, which extends to
  `G` by continuity;
* this relation gives semisimple representations `σ` and `τ` such that `R m` has the characteristic
  polynomials of `σ ⊕ τ ⊗ μ ^ m` everywhere
  (`Representation.exists_charpoly_eq_mul_charpoly_charTwist_zpow`);
* at a point of `D` the two factors are determined by the products for infinitely many `m`
  (`Polynomial.eq_and_eq_of_mul_scaleRoots_zpow_eq`);
* `σ ⊕ τ ⊗ μ ^ m` is the semisimplification of the continuous representation `R m`, hence
  continuous.

The hypothesis on `μ` cannot be dropped: if `μ` is trivial, then the `R m` only determine the
product of the two characteristic polynomials.

## References

* M. Harris, K.-W. Lan, R. Taylor, J. Thorne, *On the rigid cohomology of certain Shimura
  varieties*, Res. Math. Sci. 3 (2016), Paper No. 37, Proposition 7.12.
-/

public section

open Polynomial Matrix Module

open scoped MatrixGroups

namespace TauCeti

variable {G K ι : Type*} [Monoid G] [TopologicalSpace G] [Field K] [TopologicalSpace K]
  [IsTopologicalRing K] [Fintype ι] [DecidableEq ι]

/-- A matrix representation with continuous matrix entries is a continuous homomorphism to `GL_n(K)`
if its determinant divides a continuous function `u` to `Kˣ`, with continuous quotient `x`. This
condition makes the inverse matrices continuous; inversion on `K` itself need not be. -/
private theorem exists_continuous_ofGL_eq {n : ℕ} (σ : Representation K G (Fin n → K))
    (hσ : Continuous fun g ↦ LinearMap.toMatrix' (σ g)) {u : G → Kˣ} (hu : Continuous u)
    {x : G → K} (hx : Continuous x) (h : ∀ g, LinearMap.det (σ g) * x g = u g) :
    ∃ r : G →* GL (Fin n) K, Continuous r ∧ Representation.ofGL r = σ := by
  let A (g : G) := LinearMap.toMatrix' (σ g)
  have hinv (g : G) : A g * ((((u g)⁻¹ : Kˣ) * x g : K) • (A g).adjugate) = 1 := by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, LinearMap.det_toMatrix', mul_assoc,
      mul_comm (x g), h, Units.inv_mul, one_smul]
  let r : G →* GL (Fin n) K :=
    { toFun g := ⟨A g, _, hinv g, mul_eq_one_comm.mp (hinv g)⟩
      map_one' := Units.ext (by simp [A])
      map_mul' g h := Units.ext (by simp [A, LinearMap.toMatrix'_mul]) }
  refine ⟨r, Units.continuous_iff.mpr ⟨hσ, ?_⟩, MonoidHom.ext fun g ↦ ?_⟩
  · exact ((Units.continuous_val.comp hu.inv).mul hx).smul hσ.matrix_adjugate
  · rw [Representation.ofGL_apply]
    exact LinearMap.mulVecLin_toMatrix' (σ g)

/-- If the semisimplification of a continuous matrix representation `R` is a direct sum `σ ⊕ τ`,
then `σ` and `τ` are continuous matrix representations. -/
private theorem exists_continuous_ofGL_eq_of_charpoly_eq_mul {R : G →* GL ι K} (hR : Continuous R)
    {a b : ℕ} (σ : Representation K G (Fin a → K)) (τ : Representation K G (Fin b → K))
    [σ.IsSemisimpleRepresentation] [τ.IsSemisimpleRepresentation]
    (h : ∀ g, (R g : Matrix ι ι K).charpoly = (σ g).charpoly * (τ g).charpoly) :
    (∃ r : G →* GL (Fin a) K, Continuous r ∧ Representation.ofGL r = σ) ∧
      ∃ r : G →* GL (Fin b) K, Continuous r ∧ Representation.ofGL r = τ := by
  let ρ := ContinuousRep.ofFramed ⟨R, hR⟩
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
    ρ.semisimplification.toRepresentation (σ.prod τ) fun g ↦ by
      rw [Representation.charpoly_prod_apply, ← h]
      exact (ρ.charpoly_semisimplification_apply g).trans
        (ContinuousRep.charpoly_ofFramed_apply _ g)
  have he (g : G) (v : (Fin a → K) × (Fin b → K)) :
      e (ρ.semisimplification g (e.symm v)) = (σ g v.1, τ g v.2) := by
    simpa using Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (e.symm v)
  -- The matrix entries of `σ` and `τ` are matrix coefficients of the semisimplification of `R`.
  have hσ : Continuous fun g ↦ LinearMap.toMatrix' (σ g) := continuous_matrix fun i j ↦
    (ρ.semisimplification.continuous_matrixCoeff
      (LinearMap.proj i ∘ₗ LinearMap.fst K _ _ ∘ₗ e.toLinearMap)
      (e.symm (Pi.single j 1, 0))).congr fun g ↦
        (congrFun (congrArg Prod.fst (he g _)) i).trans (LinearMap.toMatrix'_apply ..).symm
  have hτ : Continuous fun g ↦ LinearMap.toMatrix' (τ g) := continuous_matrix fun i j ↦
    (ρ.semisimplification.continuous_matrixCoeff
      (LinearMap.proj i ∘ₗ LinearMap.snd K _ _ ∘ₗ e.toLinearMap)
      (e.symm (0, Pi.single j 1))).congr fun g ↦
        (congrFun (congrArg Prod.snd (he g _)) i).trans (LinearMap.toMatrix'_apply ..).symm
  have hdet (g : G) : LinearMap.det (σ g) * LinearMap.det (τ g) =
      (GeneralLinearGroup.det (R g) : K) := by
    rw [← LinearMap.det_prodMap]
    refine (e.det_apply_eq g).symm.trans ((ρ.det_semisimplification_apply g).trans ?_)
    simp only [ρ, ContinuousRep.ofFramed_apply_eq_toLin', Matrix.toLin'_apply',
      Matrix.det_mulVecLin, GeneralLinearGroup.val_det_apply]
    rfl
  have hu : Continuous fun g ↦ GeneralLinearGroup.det (R g) :=
    GeneralLinearGroup.continuous_det.comp hR
  refine ⟨exists_continuous_ofGL_eq σ hσ hu
    (hτ.matrix_det.congr fun g ↦ LinearMap.det_toMatrix' _) hdet, exists_continuous_ofGL_eq τ hτ hu
      (hσ.matrix_det.congr fun g ↦ LinearMap.det_toMatrix' _) fun g ↦ ?_⟩
  rw [mul_comm, hdet]

omit [Monoid G] in
/-- Coefficientwise continuity of polynomial-valued functions is stable under products. -/
private theorem continuous_coeff_mul {P Q : G → K[X]}
    (hP : ∀ i, Continuous fun g ↦ (P g).coeff i) (hQ : ∀ i, Continuous fun g ↦ (Q g).coeff i)
    (i : ℕ) : Continuous fun g ↦ (P g * Q g).coeff i := by
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun j _ ↦ (hP j.1).mul (hQ j.2)

/-- The three-term relation between the characteristic polynomials of the twists of the `R m`
holds everywhere, because it holds on a dense set. -/
private theorem charpoly_smul_threeTerm [T2Space K] {a b : ℕ} {D : Set G} (hD : Dense D)
    {μ : G →* Kˣ} (hμ : Continuous μ) (α : D → Fin a → K) (β : D → Fin b → K) {M : Set ℤ}
    (R : M → G →* GL ι K) (hR : ∀ m, Continuous (R m))
    (hpoly : ∀ (m : M) (g : D), (R m g : Matrix ι ι K).charpoly =
      (∏ i, (X - C (α g i))) * ∏ i, (X - C (β g i * (μ g ^ (m : ℤ) : Kˣ))))
    (m p q : M) (g : G) :
    (((μ g ^ (q : ℤ) : Kˣ) : K) • (R m g : Matrix ι ι K)).charpoly *
          (((μ g ^ (m : ℤ) : Kˣ) : K) • (R p g : Matrix ι ι K)).charpoly *
        (((μ g ^ (p : ℤ) : Kˣ) : K) • (R q g : Matrix ι ι K)).charpoly =
      (((μ g ^ (p : ℤ) : Kˣ) : K) • (R m g : Matrix ι ι K)).charpoly *
          (((μ g ^ (q : ℤ) : Kˣ) : K) • (R p g : Matrix ι ι K)).charpoly *
        (((μ g ^ (m : ℤ) : Kˣ) : K) • (R q g : Matrix ι ι K)).charpoly := by
  have hcont (n : ℤ) (m : M) (i : ℕ) : Continuous fun g ↦
      (((μ g ^ n : Kˣ) : K) • (R m g : Matrix ι ι K)).charpoly.coeff i :=
    (continuous_charpoly_coeff i).comp
      ((Units.continuous_val.comp (hμ.zpow n)).smul (Units.continuous_val.comp (hR m)))
  have hval (n : ℤ) (m : M) (g : D) : (((μ g ^ n : Kˣ) : K) • (R m g : Matrix ι ι K)).charpoly =
      (∏ i, (X - C (α g i * (μ g ^ n : Kˣ)))) * ∏ i, (X - C (β g i * (μ g ^ (m + n) : Kˣ))) := by
    simp only [Matrix.charpoly_smul_eq_scaleRoots, hpoly, mul_scaleRoots_of_noZeroDivisors,
      prod_scaleRoots, X_sub_C_scaleRoots, mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  ext i
  refine congrFun ((continuous_coeff_mul (continuous_coeff_mul (hcont _ _) (hcont _ _))
    (hcont _ _) i).ext_on hD (continuous_coeff_mul (continuous_coeff_mul (hcont _ _) (hcont _ _))
    (hcont _ _) i) fun g hg ↦ ?_) g
  simp only [hval _ _ ⟨g, hg⟩]
  rw [add_comm (p : ℤ) m, add_comm (q : ℤ) p, add_comm (q : ℤ) m]
  exact congrArg (fun P : K[X] ↦ P.coeff i) (by ring)

/-- The algebraic part of the separation theorem: semisimple representations `σ` and `τ` with the
prescribed characteristic polynomials on `D`, for which `R m` has the characteristic polynomials of
`σ ⊕ τ ⊗ μ ^ m` everywhere. -/
private theorem exists_representation_charpoly_eq [T2Space K] {a b : ℕ} {D : Set G} (hD : Dense D)
    {μ : G →* Kˣ} (hμ : Continuous μ) (hμD : ∀ g ∈ D, ¬ IsOfFinOrder (μ g))
    (α : D → Fin a → K) (β : D → Fin b → K) {M : Set ℤ} (hM : M.Infinite)
    (R : M → G →* GL ι K) (hR : ∀ m, Continuous (R m))
    (hpoly : ∀ (m : M) (g : D), (R m g : Matrix ι ι K).charpoly =
      (∏ i, (X - C (α g i))) * ∏ i, (X - C (β g i * (μ g ^ (m : ℤ) : Kˣ)))) :
    ∃ (σ : Representation K G (Fin a → K)) (τ : Representation K G (Fin b → K)),
      σ.IsSemisimpleRepresentation ∧ τ.IsSemisimpleRepresentation ∧
      (∀ (m : M) (g : G), (R m g : Matrix ι ι K).charpoly =
        (σ g).charpoly * (Representation.charTwist (μ ^ (m : ℤ)) τ g).charpoly) ∧
      ∀ g : D, (σ g).charpoly = ∏ i, (X - C (α g i)) ∧ (τ g).charpoly = ∏ i, (X - C (β g i)) := by
  obtain ⟨g₀, hg₀⟩ := hD.nonempty
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  obtain ⟨a', b', σ, τ, hσ, hτ, hστ⟩ :=
    Representation.exists_charpoly_eq_mul_charpoly_charTwist_zpow
      (fun h ↦ hμD g₀ hg₀ ((MonoidHom.eval g₀).isOfFinOrder h)) hM
      (fun m ↦ Representation.ofGL (R m)) (fun m ↦ Representation.isUnit_ofGL_apply (R m))
      fun m p q g ↦ by
        simpa only [Representation.charTwist_apply, LinearMap.charpoly_smul_eq_scaleRoots,
          Representation.charpoly_ofGL_apply, pow_apply, Matrix.charpoly_smul_eq_scaleRoots] using
          charpoly_smul_threeTerm hD hμ α β R hR hpoly m p q g
  simp only [Representation.charpoly_ofGL_apply] at hστ
  -- Compare the two factorizations at the points of `D`.
  have hD' (g : D) : (σ g).charpoly = ∏ i, (X - C (α g i)) ∧
      (τ g).charpoly = ∏ i, (X - C (β g i)) := by
    have h₀ : (R ⟨m₀, hm₀⟩ g : Matrix ι ι K).charpoly.coeff 0 ≠ 0 := by
      rw [← Representation.charpoly_ofGL_apply]
      exact LinearMap.isUnit_iff_coeff_zero_charpoly_ne_zero.mp
        (Representation.isUnit_ofGL_apply _ _)
    have h (m) (hm : m ∈ M) : (R ⟨m, hm⟩ g : Matrix ι ι K).charpoly =
        (σ g).charpoly * (τ g).charpoly.scaleRoots ((μ g ^ m : Kˣ) : K) := by
      rw [hστ, Representation.charTwist_apply, LinearMap.charpoly_smul_eq_scaleRoots, pow_apply]
    have h' (m) (hm : m ∈ M) : (R ⟨m, hm⟩ g : Matrix ι ι K).charpoly =
        (∏ i, (X - C (α g i))) * (∏ i, (X - C (β g i))).scaleRoots ((μ g ^ m : Kˣ) : K) := by
      simp only [hpoly, prod_scaleRoots, X_sub_C_scaleRoots]
    refine eq_and_eq_of_mul_scaleRoots_zpow_eq (LinearMap.charpoly_monic _)
      (monic_prod_X_sub_C _ _) (fun hP ↦ h₀ ?_) (fun hP ↦ h₀ ?_)
      (LinearMap.charpoly_monic _).ne_zero (hμD g g.property) hM
      fun m hm ↦ (h m hm).symm.trans (h' m hm)
    · rw [h, mul_coeff_zero, hP, zero_mul]
    · rw [h', mul_coeff_zero, hP, zero_mul]
  obtain rfl : a' = a := by
    simpa [LinearMap.charpoly_natDegree] using congrArg natDegree (hD' ⟨g₀, hg₀⟩).1
  obtain rfl : b' = b := by
    simpa [LinearMap.charpoly_natDegree] using congrArg natDegree (hD' ⟨g₀, hg₀⟩).2
  exact ⟨σ, τ, hσ, hτ, hστ, hD'⟩

/-- **Separation of the factors of a family of twisted sums.** Let `μ` be a continuous character of
`G` with values in a Hausdorff topological field `K`, of infinite order at every point of a dense
set `D`. Suppose that for infinitely many integers `m` there is a continuous matrix representation
`R m` whose characteristic polynomial at each `g ∈ D` is
`∏ i, (X - α g i) * ∏ i, (X - β g i * μ g ^ m)`, with `α` and `β` independent of `m`. Then there
are continuous semisimple matrix representations `r₁` and `r₂` whose characteristic polynomials at
each `g ∈ D` are `∏ i, (X - α g i)` and `∏ i, (X - β g i)`.

This generalizes Proposition 7.12 of Harris, Lan, Taylor and Thorne. -/
theorem exists_charpoly_eq_prod_of_charpoly_eq_prod_mul_prod_zpow [T2Space K] {a b : ℕ} {D : Set G}
    (hD : Dense D) {μ : G →* Kˣ} (hμ : Continuous μ) (hμD : ∀ g ∈ D, ¬ IsOfFinOrder (μ g))
    (α : D → Fin a → K) (β : D → Fin b → K) {M : Set ℤ} (hM : M.Infinite)
    (R : M → G →* GL ι K) (hR : ∀ m, Continuous (R m))
    (hpoly : ∀ (m : M) (g : D), (R m g : Matrix ι ι K).charpoly =
      (∏ i, (X - C (α g i))) * ∏ i, (X - C (β g i * (μ g ^ (m : ℤ) : Kˣ)))) :
    ∃ (r₁ : G →* GL (Fin a) K) (r₂ : G →* GL (Fin b) K), Continuous r₁ ∧ Continuous r₂ ∧
      (Representation.ofGL r₁).IsSemisimpleRepresentation ∧
      (Representation.ofGL r₂).IsSemisimpleRepresentation ∧
      ∀ g : D, (r₁ g : Matrix (Fin a) (Fin a) K).charpoly = ∏ i, (X - C (α g i)) ∧
        (r₂ g : Matrix (Fin b) (Fin b) K).charpoly = ∏ i, (X - C (β g i)) := by
  obtain ⟨σ, τ, hσ, hτ, hστ, hD'⟩ :=
    exists_representation_charpoly_eq hD hμ hμD α β hM R hR hpoly
  obtain ⟨m, hm⟩ := hM.nonempty
  obtain ⟨⟨r₁, hr₁, rfl⟩, r, hr, hrτ⟩ := exists_continuous_ofGL_eq_of_charpoly_eq_mul (hR ⟨m, hm⟩) σ
    (Representation.charTwist (μ ^ m) τ) (hστ ⟨m, hm⟩)
  -- Undo the twist by `μ ^ m` in the second representation.
  have hr₂ : Representation.ofGL ((μ ^ m)⁻¹.charTwist r) = τ := by
    rw [Representation.ofGL_charTwist, hrτ, Representation.charTwist_inv_charTwist]
  subst hr₂
  simp only [Representation.charpoly_ofGL_apply] at hD'
  have hscalar : Continuous (GeneralLinearGroup.scalar (R := K) (Fin b)) :=
    Continuous.units_map _ (continuous_pi fun _ ↦ continuous_id).matrix_diagonal
  refine ⟨r₁, _, hr₁, ?_, hσ, hτ, hD'⟩
  rw [MonoidHom.coe_charTwist]
  exact (hscalar.comp (hμ.zpow m).inv).mul hr

end TauCeti
