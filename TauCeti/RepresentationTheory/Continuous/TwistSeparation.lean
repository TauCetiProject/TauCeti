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
import TauCeti.RepresentationTheory.BrauerNesbitt.TwistSeparation
import TauCeti.RepresentationTheory.Continuous.BrauerNesbitt
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly.Twist
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
import TauCeti.RepresentationTheory.Semisimple.CharacterTwist
import TauCeti.RingTheory.Polynomial.MovingFactor
import TauCeti.RingTheory.Polynomial.ScaleRoots
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Separating two continuous representations from their twisted sums

Let `μ` be a continuous character of a topological monoid `G` with values in a Hausdorff topological
field `K`, and let `D` be a dense subset of `G` at whose points `μ` has infinite order. The main
result, `Dense.exists_charpoly_eq_prod_of_charpoly_eq_prod_mul_prod_zpow`, produces two continuous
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
  (`Polynomial.Monic.eq_and_eq_of_mul_scaleRoots_zpow_eq`);
* `σ ⊕ τ ⊗ μ ^ m` is the semisimplification of the continuous representation `R m`, hence
  continuous (`ContinuousMonoidHom.exists_ofGL_eq_of_charpoly_eq_mul`).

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

/-- The integer powers of a continuous character are continuous. -/
private theorem continuous_coe_zpow {μ : G →* Kˣ} (hμ : Continuous μ) (n : ℤ) :
    Continuous ⇑(μ ^ n) :=
  (hμ.zpow n).congr fun _ ↦ (Pi.pow_apply ..).trans (pow_apply ..).symm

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
  -- `ρ m n` is the continuous representation `R m ⊗ μ ^ n`
  let ρ (m : M) (n : ℤ) : ContinuousRep G K (ι → K) :=
    (ContinuousRep.ofFramed ⟨R m, hR m⟩).twist ⟨μ ^ n, continuous_coe_zpow hμ n⟩
  have hρ (n : ℤ) (m : M) (g : G) :
      (ρ m n g).charpoly = (((μ g ^ n : Kˣ) : K) • (R m g : Matrix ι ι K)).charpoly := by
    rw [ContinuousRep.charpoly_twist_apply, ContinuousRep.charpoly_ofFramed_apply,
      Matrix.charpoly_smul_eq_scaleRoots, ContinuousMonoidHom.coe_mk, ContinuousMonoidHom.coe_mk,
      pow_apply]
  have hval (n : ℤ) (m : M) (g : D) : (((μ g ^ n : Kˣ) : K) • (R m g : Matrix ι ι K)).charpoly =
      (∏ i, (X - C (α g i * (μ g ^ n : Kˣ)))) * ∏ i, (X - C (β g i * (μ g ^ (m + n) : Kˣ))) := by
    simp only [Matrix.charpoly_smul_eq_scaleRoots, hpoly, mul_scaleRoots_of_noZeroDivisors,
      prod_scaleRoots, X_sub_C_scaleRoots, mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  have h := ContinuousRep.charpoly_eq_of_dense (((ρ m q).prod (ρ p m)).prod (ρ q p))
    (((ρ m p).prod (ρ p q)).prod (ρ q m)) hD (fun g hg ↦ ?_) g
  · simpa only [ContinuousRep.charpoly_prod_apply, hρ] using h
  · simp only [ContinuousRep.charpoly_prod_apply, hρ, hval _ _ ⟨g, hg⟩]
    rw [add_comm (p : ℤ) m, add_comm (q : ℤ) p, add_comm (q : ℤ) m]
    ring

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
  have hμ₀ : ¬ IsOfFinOrder μ := fun h ↦ hμD g₀ hg₀ <| by
    simpa only [MonoidHom.eval_apply_apply] using (MonoidHom.eval g₀).isOfFinOrder h
  obtain ⟨a', b', σ, τ, hσ, hτ, hστ⟩ :=
    Representation.exists_charpoly_eq_mul_charpoly_charTwist_zpow hμ₀ hM
      (fun m ↦ Representation.ofGL (R m)) (fun m g ↦ by simp [Representation.ofGL_apply])
      fun m p q g ↦ by
        simpa only [Representation.charTwist_apply, LinearMap.charpoly_smul_eq_scaleRoots,
          Representation.ofGL_apply, toLin'_apply', charpoly_mulVecLin, pow_apply,
          Matrix.charpoly_smul_eq_scaleRoots] using
          charpoly_smul_threeTerm hD hμ α β R hR hpoly m p q g
  simp only [Representation.ofGL_apply, toLin'_apply', charpoly_mulVecLin] at hστ
  -- Compare the two factorizations at the points of `D`.
  have hD' (g : D) : (σ g).charpoly = ∏ i, (X - C (α g i)) ∧
      (τ g).charpoly = ∏ i, (X - C (β g i)) := by
    have h₀ : (R ⟨m₀, hm₀⟩ g : Matrix ι ι K).charpoly.coeff 0 ≠ 0 := by
      rw [← charpoly_mulVecLin]
      exact LinearMap.isUnit_iff_coeff_zero_charpoly_ne_zero.mp
        (isUnit_mulVecLin_iff.mpr (R ⟨m₀, hm₀⟩ g).isUnit)
    have h (m) (hm : m ∈ M) : (R ⟨m, hm⟩ g : Matrix ι ι K).charpoly =
        (σ g).charpoly * (τ g).charpoly.scaleRoots ((μ g ^ m : Kˣ) : K) := by
      rw [hστ, Representation.charTwist_apply, LinearMap.charpoly_smul_eq_scaleRoots, pow_apply]
    have h' (m) (hm : m ∈ M) : (R ⟨m, hm⟩ g : Matrix ι ι K).charpoly =
        (∏ i, (X - C (α g i))) * (∏ i, (X - C (β g i))).scaleRoots ((μ g ^ m : Kˣ) : K) := by
      simp only [hpoly, prod_scaleRoots, X_sub_C_scaleRoots]
    refine (LinearMap.charpoly_monic _).eq_and_eq_of_mul_scaleRoots_zpow_eq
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
theorem _root_.Dense.exists_charpoly_eq_prod_of_charpoly_eq_prod_mul_prod_zpow [T2Space K]
    {a b : ℕ} {D : Set G} (hD : Dense D) {μ : G →* Kˣ} (hμ : Continuous μ)
    (hμD : ∀ g ∈ D, ¬ IsOfFinOrder (μ g))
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
  obtain ⟨r, hrτ⟩ := ContinuousMonoidHom.exists_ofGL_eq_of_charpoly_eq_mul
    ⟨R ⟨m, hm⟩, hR ⟨m, hm⟩⟩ (Representation.charTwist (μ ^ m) τ) σ
    fun g ↦ (hστ ⟨m, hm⟩ g).trans (mul_comm _ _)
  obtain ⟨r₁, rfl⟩ := ContinuousMonoidHom.exists_ofGL_eq_of_charpoly_eq_mul
    ⟨R ⟨m, hm⟩, hR ⟨m, hm⟩⟩ σ (Representation.charTwist (μ ^ m) τ) (hστ ⟨m, hm⟩)
  -- Undo the twist by `μ ^ m` in the second representation.
  have hr₂ : Representation.ofGL ((μ ^ m)⁻¹.charTwist (r : G →* GL (Fin b) K)) = τ := by
    rw [Representation.ofGL_charTwist, hrτ, Representation.charTwist_inv_charTwist]
  subst hr₂
  simp only [Representation.ofGL_apply, toLin'_apply', charpoly_mulVecLin] at hD'
  refine ⟨r₁, _, r₁.continuous, ?_, hσ, hτ, hD'⟩
  rw [MonoidHom.coe_charTwist, FunLike.coe_inv]
  exact (GeneralLinearGroup.continuous_scalar.comp (continuous_coe_zpow hμ m).inv).mul r.continuous

end TauCeti
