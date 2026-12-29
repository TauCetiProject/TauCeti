/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.Algebra.GroupAction.TorsionOnStabilizers
public import TauCeti.Topology.VectorBundle.Associated.Circle.OrbitSpace.FirstChernClass

/-!
# The rational first Chern class of a character over an orbit space

Let a compact group `G` act continuously on a normal Hausdorff space `X`, for instance locally
freely on a compact manifold, so that `X ⧸ G` is an orbifold. A character `χ : G → U(1)` defines an
orbifold line bundle `X ×_χ ℂ` over `X ⧸ G`. When `χ` is not trivial on the stabilizers this is not
a line bundle over the space `X ⧸ G`, and it has no first Chern class in `H²(X ⧸ G; ℤ)`. If however
some power `χⁿ`, `n ≠ 0`, is trivial on every stabilizer, then the `n`-th tensor power of the line
descends, and

`c₁^ℚ(X, χ) = (1/n) c₁(X, χⁿ) ∈ H²(X ⧸ G; ℚ)`

is the *rational first Chern class* of the orbifold line bundle. This file defines it and proves
that it does not depend on `n`.

The hypothesis on `χ` is `TauCeti.IsTorsionOnStabilizers`. It holds for every character when `X` is
compact and the stabilizers are finite (`TauCeti.IsTorsionOnStabilizers.of_finite_stabilizer`).

The class is justified by its pullbacks. If `P → B` is a principal `G`-bundle with an equivariant
map `P → X`, then the induced map `B → X ⧸ G` pulls `c₁^ℚ(X, χ)` back to the rational image of the
integral first Chern class of the honest line bundle `P ×_χ ℂ`
(`TauCeti.OrbitCircle.singularCohomologyMap_rationalFirstChernClass_eq_characterFirstChernClass`).

## Main definitions and results

* `TauCeti.OrbitCircle.rationalFirstChernClass`: the rational first Chern class.
* `TauCeti.OrbitCircle.natCast_smul_rationalFirstChernClass`,
  `TauCeti.OrbitCircle.rationalFirstChernClass_eq_inv_smul`: `n c₁^ℚ(X, χ) = c₁(X, χⁿ)` for every
  `n` such that `χⁿ` is trivial on the stabilizers.
* `TauCeti.OrbitCircle.rationalFirstChernClass_eq_of_forall_eq_one`: for `χ` trivial on the
  stabilizers it is the image of the integral class.
* `TauCeti.OrbitCircle.rationalFirstChernClass_mul`: multiplicativity in the character.
* `TauCeti.OrbitCircle.singularCohomologyMap_rationalFirstChernClass`: naturality in `X`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 2 (orbifold bundles and their classes).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory MulAction MulOpposite

namespace TauCeti

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type} [TopologicalSpace X] [NormalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {χ ψ : G →ₜ* Circle}

namespace OrbitCircle

/-- **The rational first Chern class of a character over an orbit space.** If `χⁿ`, `n ≠ 0`, is
trivial on the stabilizers of `X`, this is the class `(1/n) c₁(X, χⁿ) ∈ H²(X ⧸ G; ℚ)`, the rational
first Chern class of the orbifold line bundle `X ×_χ ℂ` over `X ⧸ G`. It does not depend on `n`
(`TauCeti.OrbitCircle.natCast_smul_rationalFirstChernClass`,
`TauCeti.OrbitCircle.rationalFirstChernClass_eq_inv_smul`). -/
def rationalFirstChernClass (hχ : IsTorsionOnStabilizers X χ) :
    (TopCat.of (orbitRel.Quotient G X)).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ)) 2 :=
  (hχ.exists_pow.choose : ℚ)⁻¹ •
    (TopCat.of (orbitRel.Quotient G X)).singularCohomologyRingCoefficientMap (Int.castRingHom ℚ) 2
      (TopCat.uliftIntegralCohomologyEquiv _ 2 (firstChernClass hχ.exists_pow.choose_spec.2))

/-- **Every admissible power computes the rational first Chern class.** If `χⁿ` is trivial on the
stabilizers, then `n c₁^ℚ(X, χ)` is the rational image of the integral class `c₁(X, χⁿ)`. -/
theorem natCast_smul_rationalFirstChernClass (hχ : IsTorsionOnStabilizers X χ) {n : ℕ}
    (h : ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ n) s = 1) :
    (n : ℚ) • rationalFirstChernClass hχ =
      (TopCat.of (orbitRel.Quotient G X)).singularCohomologyRingCoefficientMap
        (Int.castRingHom ℚ) 2 (TopCat.uliftIntegralCohomologyEquiv _ 2 (firstChernClass h)) := by
  rw [rationalFirstChernClass, smul_comm,
    inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 hχ.exists_pow.choose_spec.1), Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]
  simp only [← map_nsmul]
  rw [nsmul_firstChernClass_pow_comm hχ.exists_pow.choose_spec.2 h]

/-- **The defining formula** `c₁^ℚ(X, χ) = (1/n) c₁(X, χⁿ)`, for any `n ≠ 0` such that `χⁿ` is
trivial on the stabilizers. -/
theorem rationalFirstChernClass_eq_inv_smul (hχ : IsTorsionOnStabilizers X χ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ n) s = 1) :
    rationalFirstChernClass hχ = (n : ℚ)⁻¹ •
      (TopCat.of (orbitRel.Quotient G X)).singularCohomologyRingCoefficientMap
        (Int.castRingHom ℚ) 2 (TopCat.uliftIntegralCohomologyEquiv _ 2 (firstChernClass h)) := by
  rw [← natCast_smul_rationalFirstChernClass hχ h, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn)]

/-- For a character trivial on the stabilizers, the rational first Chern class is the image of the
integral one. -/
theorem rationalFirstChernClass_eq_of_forall_eq_one (hχ : IsTorsionOnStabilizers X χ)
    (h : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) :
    rationalFirstChernClass hχ =
      (TopCat.of (orbitRel.Quotient G X)).singularCohomologyRingCoefficientMap
        (Int.castRingHom ℚ) 2 (TopCat.uliftIntegralCohomologyEquiv _ 2 (firstChernClass h)) := by
  have h1 := natCast_smul_rationalFirstChernClass hχ (n := 1) (by simpa only [pow_one] using h)
  simpa only [Nat.cast_one, one_smul, pow_one] using h1

/-- **Multiplicativity.** The rational first Chern class of a product of characters is the sum of
their rational first Chern classes. -/
theorem rationalFirstChernClass_mul (hχ : IsTorsionOnStabilizers X χ)
    (hψ : IsTorsionOnStabilizers X ψ) (hχψ : IsTorsionOnStabilizers X (χ * ψ)) :
    rationalFirstChernClass hχψ = rationalFirstChernClass hχ + rationalFirstChernClass hψ := by
  obtain ⟨m, hm, hmχ⟩ := hχ.exists_pow
  obtain ⟨n, hn, hnψ⟩ := hψ.exists_pow
  have h₁ := forall_mem_stabilizer_pow_apply_eq_one_of_dvd hmχ (dvd_mul_right m n)
  have h₂ := forall_mem_stabilizer_pow_apply_eq_one_of_dvd hnψ (dvd_mul_left n m)
  have h₃ : ∀ x : X, ∀ s ∈ stabilizer G x, ((χ * ψ) ^ (m * n)) s = 1 := by
    simpa only [mul_pow] using forall_mem_stabilizer_mul_apply_eq_one h₁ h₂
  refine smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 (mul_ne_zero hm hn)) ?_
  simp only [smul_add]
  rw [natCast_smul_rationalFirstChernClass hχψ h₃, natCast_smul_rationalFirstChernClass hχ h₁,
    natCast_smul_rationalFirstChernClass hψ h₂, ← map_add, ← map_add]
  congr 2
  simp only [mul_pow]
  exact firstChernClass_mul h₁ h₂ _

/-- The rational first Chern class of the trivial character is zero. -/
@[simp]
theorem rationalFirstChernClass_one (h : IsTorsionOnStabilizers X (1 : G →ₜ* Circle)) :
    rationalFirstChernClass h = 0 := by
  rw [rationalFirstChernClass_eq_of_forall_eq_one h (by simp), firstChernClass_one, map_zero,
    map_zero]

/-- The rational first Chern class of the inverse character is the negative. -/
theorem rationalFirstChernClass_inv (hχ : IsTorsionOnStabilizers X χ)
    (hχi : IsTorsionOnStabilizers X χ⁻¹) :
    rationalFirstChernClass hχi = -rationalFirstChernClass hχ := by
  rw [eq_neg_iff_add_eq_zero, ← rationalFirstChernClass_mul hχi hχ (hχi.mul hχ)]
  simp only [inv_mul_cancel, rationalFirstChernClass_one]

/-- The rational first Chern class of the `k`-th power of a character is `k` times its own. -/
theorem rationalFirstChernClass_pow (hχ : IsTorsionOnStabilizers X χ) (k : ℕ)
    (hχk : IsTorsionOnStabilizers X (χ ^ k)) :
    rationalFirstChernClass hχk = k • rationalFirstChernClass hχ := by
  induction k with
  | zero => simp only [pow_zero, rationalFirstChernClass_one, zero_smul]
  | succ k ih =>
    simp only [pow_succ, succ_nsmul, rationalFirstChernClass_mul (hχ.pow k) hχ, ih (hχ.pow k)]

/-- **Naturality.** The rational first Chern class of `χ` over `X ⧸ G` pulls back, along the map of
orbit spaces induced by a continuous equivariant map `Y → X`, to that over `Y ⧸ G`. -/
theorem singularCohomologyMap_rationalFirstChernClass {Y : Type} [TopologicalSpace Y]
    [NormalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] (a : Y →[G] X)
    (ha : Continuous a) (hχ : IsTorsionOnStabilizers X χ) (hχY : IsTorsionOnStabilizers Y χ) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨_, a.continuous_orbitRelQuotientMap ha⟩) 2
      (rationalFirstChernClass hχ) = rationalFirstChernClass hχY := by
  obtain ⟨n, hn, h⟩ := hχ.exists_pow
  refine smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 hn) ?_
  simp only
  rw [← map_smul, natCast_smul_rationalFirstChernClass hχ h,
    natCast_smul_rationalFirstChernClass hχY
      (forall_mem_stabilizer_apply_eq_one_of_mulActionHom a h),
    ← TopCat.singularCohomologyRingCoefficientMap_naturality,
    ← TopCat.uliftIntegralCohomologyEquiv_naturality, singularCohomologyMap_firstChernClass a ha]

/-- **The rational first Chern class pulls back to an integral class on principal bundles.** Let `P`
be a principal `G`-bundle over `B`, let `F : P → X` be continuous with `F(p · g) = g⁻¹ • F(p)`, and
let `f : B → X ⧸ G` be the map it induces. Then `f` pulls the rational first Chern class of `χ` over
`X ⧸ G` back to the rational image of the first Chern class of the line bundle `P ×_χ ℂ`. -/
theorem singularCohomologyMap_rationalFirstChernClass_eq_characterFirstChernClass
    (hχ : IsTorsionOnStabilizers X χ) {B : Type} [TopologicalSpace B]
    (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    (f : C(B, orbitRel.Quotient G X)) {F : TotalSpace G P → X} (hF : Continuous F)
    (hFG : ∀ (g : G) p, F (op g • p) = g⁻¹ • F p) (hFf : ∀ p, Quotient.mk _ (F p) = f p.proj) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (rationalFirstChernClass hχ) =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom ℚ) 2
        (TopCat.uliftIntegralCohomologyEquiv _ 2
          (PrincipalBundle.characterFirstChernClass P χ)) := by
  obtain ⟨n, hn, h⟩ := hχ.exists_pow
  refine smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 hn) ?_
  simp only
  rw [← map_smul, natCast_smul_rationalFirstChernClass hχ h,
    ← TopCat.singularCohomologyRingCoefficientMap_naturality,
    ← TopCat.uliftIntegralCohomologyEquiv_naturality,
    singularCohomologyMap_firstChernClass_eq_characterFirstChernClass h P f hF hFG hFf,
    PrincipalBundle.characterFirstChernClass_pow, map_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

end OrbitCircle
end TauCeti
