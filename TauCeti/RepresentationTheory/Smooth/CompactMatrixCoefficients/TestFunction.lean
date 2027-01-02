/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Hecke.CentralCharacter

/-!
# Matrix coefficients as test functions with a central character

Let `G` be a topological group with centre `Z`, and let `ρ` be a smooth representation of `G` on an
`A`-module `V` on which `Z` acts through a character `ω`. Suppose that the matrix coefficients of
`ρ` have compact support modulo `Z`. For a smooth linear form `l` and a vector `v`, the function

`f_{l,v}(g) = l(ρ(g⁻¹) v)`

is then a test function with central character `ω⁻¹`. So it acts on every smooth representation `σ`
with central character `ω`, by `σ(f) w = ∫_{G ⧸ Z} f(g) σ(g) w dμ`. This file computes the action.

For fixed `l` and `w`, the map `v ↦ σ(f_{l,v}) w` intertwines `ρ` and `σ`. Hence `σ(f_{l,v}) = 0`
if there is no nonzero intertwining map, for instance if `ρ` and `σ` are irreducible and not
equivalent. If `ρ = σ` has only scalar endomorphisms over a field, then `ρ(f_{l,v})` is an operator
`u ↦ c(u) v` of rank at most one, with a linear form `c` that depends only on `l`.

The value `c(v)` is computed for a pair `l`, `v` that satisfies the normalised orthogonality
relation `∑_x l(ρ(x⁻¹) v) ρ(x) v = v`. Here `x` runs over `G ⧸ H`, for an open subgroup `H` that
contains `Z` and is compact modulo `Z`, such that every `h ∈ H` has a scalar `a` with
`l(ρ(h) w) = a l(w)` for all `w` and `ρ(h) v = a v`. Then `c(v) = μ(H ⧸ Z)`.

## Main definitions

* `Representation.matrixCoefficientInvMod ρ hρ l v`: the test function `f_{l,v}`.
* `Representation.matrixCoefficientInvModIntertwiningMap ρ hρ μ hσ l w`: the intertwining map
  `v ↦ σ(f_{l,v}) w`.

## Main results

* `Representation.integratedActionMod_matrixCoefficientInvMod_eq_zero`: `f_{l,v}` acts by zero on
  `σ` if every intertwining map from `ρ` to `σ` is zero.
* `Representation.exists_integratedActionMod_matrixCoefficientInvMod_eq_smulRight`: `f_{l,v}` acts
  on `ρ` by an operator of rank at most one.
* `Representation.integratedActionMod_matrixCoefficientInvMod_apply_eq_smul`: the value of this
  operator at `v`, for a normalised pair.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §7 and §15.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §10.
-/

public section

open Function LocallyConstant Module TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

section Semiring

variable {A G V W : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ω : Subgroup.center G →* Aˣ} (ρ : Representation A G V)
  [ρ.HasCompactMatrixCoefficientsModCenter]
  (hρ : ∀ (z : Subgroup.center G) v, ρ z v = ω z • v)

open HasCompactMatrixCoefficientsModCenter in
/-- The matrix coefficient `g ↦ l(ρ(g⁻¹) v)` of a representation with central character `ω` that is
compact modulo the centre, as a test function with central character `ω⁻¹`. It is bilinear in the
smooth linear form `l` and the vector `v`. -/
noncomputable def matrixCoefficientInvMod :
    ρ.dual.smoothVectors.toSubmodule →ₗ[A] V →ₗ[A] compactlySupportedMod ω⁻¹ :=
  LinearMap.mk₂ A
    (fun l v ↦
      let f : LocallyConstant G A := ⟨fun g ↦ (l : Dual A V) (ρ g⁻¹ v), by
        simpa [Function.comp_def, matrixCoefficient_apply] using
          (ρ.isLocallyConstant_matrixCoefficient l v).comp_continuous continuous_inv⟩
      have hf : HasCentralCharacter (Subgroup.center G) ω⁻¹ f :=
        hasCentralCharacter_iff.2 fun z g ↦ by
          have h := hρ z⁻¹ (ρ g⁻¹ v)
          simp only [InvMemClass.coe_inv, map_inv, Units.smul_def] at h
          simp [f, h]
      ⟨f, mem_compactlySupportedMod.2 ⟨hf, by
        refine (isCompact_closure_image_support_matrixCoefficient l.property v).inv
          |>.of_isClosed_subset hf.isClopen_image_support.isClosed ?_
        rintro _ ⟨g, hg, rfl⟩
        exact subset_closure ⟨g⁻¹, by simpa [f, matrixCoefficient_apply] using hg, rfl⟩⟩⟩)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

/-- The value of the test function at `g` is `l(ρ(g⁻¹) v)`. -/
@[simp]
theorem matrixCoefficientInvMod_apply (l : ρ.dual.smoothVectors.toSubmodule) (v : V) (g : G) :
    (ρ.matrixCoefficientInvMod hρ l v : LocallyConstant G A) g = (l : Dual A V) (ρ g⁻¹ v) :=
  (rfl)

/-- Left translation of the test function by `g` is the action of `g` on the vector. -/
theorem compactlySupportedModRep_matrixCoefficientInvMod (l : ρ.dual.smoothVectors.toSubmodule)
    (v : V) (g : G) :
    compactlySupportedModRep ω⁻¹ g (ρ.matrixCoefficientInvMod hρ l v) =
      ρ.matrixCoefficientInvMod hρ l (ρ g v) := by
  ext x
  simp [← mul_apply_eq_comp, ← map_mul]

variable [T2Space (G ⧸ Subgroup.center G)] (μ : HaarMeasureWithValues A (G ⧸ Subgroup.center G))
  {σ : Representation A G W} [σ.IsSmooth] (hσ : ∀ (z : Subgroup.center G) w, σ z w = ω z • w)

/-- For a second smooth representation `σ` with central character `ω`, a smooth linear form `l` on
`ρ` and a vector `w` of `σ`, the map `v ↦ σ(f_{l,v}) w` intertwines `ρ` and `σ`, where
`f_{l,v}(g) = l(ρ(g⁻¹) v)`. -/
noncomputable def matrixCoefficientInvModIntertwiningMap (l : ρ.dual.smoothVectors.toSubmodule)
    (w : W) : ρ.IntertwiningMap σ where
  toLinearMap := (μ.integratedActionMod σ hσ).flip w ∘ₗ ρ.matrixCoefficientInvMod hρ l
  isIntertwining' g := by
    ext v
    simp [← compactlySupportedModRep_matrixCoefficientInvMod,
      integratedActionMod_compactlySupportedModRep]

/-- The value of the intertwining map at `v` is `σ(f_{l,v}) w`. -/
@[simp]
theorem matrixCoefficientInvModIntertwiningMap_apply (l : ρ.dual.smoothVectors.toSubmodule)
    (w : W) (v : V) : ρ.matrixCoefficientInvModIntertwiningMap hρ μ hσ l w v =
      μ.integratedActionMod σ hσ (ρ.matrixCoefficientInvMod hρ l v) w :=
  (rfl)

/-- **Orthogonality of matrix coefficients.** If every intertwining map from `ρ` to `σ` is zero,
then the matrix coefficients `g ↦ l(ρ(g⁻¹) v)` of `ρ` act by zero on `σ`. This applies to
irreducible representations `ρ` and `σ` that are not equivalent. -/
theorem integratedActionMod_matrixCoefficientInvMod_eq_zero [Subsingleton (ρ.IntertwiningMap σ)]
    (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    μ.integratedActionMod σ hσ (ρ.matrixCoefficientInvMod hρ l v) = 0 := by
  ext w
  simpa using DFunLike.congr_fun
    (Subsingleton.elim (ρ.matrixCoefficientInvModIntertwiningMap hρ μ hσ l w) 0) v

omit [T2Space (G ⧸ Subgroup.center G)] in
/-- **The action of a normalised matrix coefficient.** Let `H` be an open subgroup that contains the
centre `Z` and is compact modulo `Z`. Let `l` be a smooth linear form and `v` a vector, and suppose
that every `h ∈ H` has a scalar `a` with `l(ρ(h) u) = a l(u)` for all `u` and `ρ(h) v = a v`. If `w`
satisfies the orthogonality relation `∑_x l(ρ(x⁻¹) w) ρ(x) v = w`, where `x` runs over `G ⧸ H`, then
the matrix coefficient `g ↦ l(ρ(g⁻¹) w)` sends `v` to `μ(H ⧸ Z) w`. -/
theorem integratedActionMod_matrixCoefficientInvMod_apply_eq_smul (H : OpenSubgroup G)
    (hZ : Subgroup.center G ≤ H)
    (hH : IsCompact
      (Subgroup.quotientOpenSubgroup (Subgroup.center G) H : Set (G ⧸ Subgroup.center G)))
    (l : ρ.dual.smoothVectors.toSubmodule) {v : V}
    (hlv : ∀ h ∈ H, ∃ a : A, (∀ w, (l : Dual A V) (ρ h w) = a * (l : Dual A V) w) ∧ ρ h v = a • v)
    {w : V} (hw : ∑ᶠ x : G ⧸ (H : Subgroup G), (l : Dual A V) (ρ x.out⁻¹ w) • ρ x.out v = w) :
    μ.integratedActionMod ρ hρ (ρ.matrixCoefficientInvMod hρ l w) v =
      μ ((Subgroup.quotientOpenSubgroup (Subgroup.center G) H).toCompactOpens hH) • w := by
  rw [integratedActionMod_apply, μ.integral_quotient_eq_smul_finsum H hZ hH _ fun h hh x ↦ ?_]
  · simp [hw]
  · obtain ⟨a, hla, hva⟩ := hlv h hh
    have := hla (ρ h⁻¹ (ρ x⁻¹ w))
    rw [self_inv_apply] at this
    simp only [orbitIntegrandMod_apply_mk, matrixCoefficientInvMod_apply, mul_inv_rev, map_mul,
      mul_apply_eq_comp, hva, map_smul, smul_smul]
    rw [this, mul_comm]

end Semiring

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] {ω : Subgroup.center G →* kˣ} {ρ : Representation k G V}
  [ρ.HasCompactMatrixCoefficientsModCenter] [T2Space (G ⧸ Subgroup.center G)]
  (hρ : ∀ (z : Subgroup.center G) v, ρ z v = ω z • v)
  (μ : HaarMeasureWithValues k (G ⧸ Subgroup.center G))

/-- **Matrix coefficients act by operators of rank at most one.** Let the scalars be a field and
suppose that the endomorphisms of `ρ` are scalars. For every smooth linear form `l` there is a
linear form `c` such that, for all `v`, the matrix coefficient `g ↦ l(ρ(g⁻¹) v)` acts on `ρ` by
`u ↦ c(u) v`. -/
theorem exists_integratedActionMod_matrixCoefficientInvMod_eq_smulRight
    (hEnd : Surjective (algebraMap k (ρ.IntertwiningMap ρ)))
    (l : ρ.dual.smoothVectors.toSubmodule) :
    ∃ c : Dual k V, ∀ v,
      μ.integratedActionMod ρ hρ (ρ.matrixCoefficientInvMod hρ l v) = c.smulRight v := by
  cases subsingleton_or_nontrivial V
  · exact ⟨0, fun v ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨ξ, hξ⟩ := Projective.exists_dual_eq_one k hv₀
  refine ⟨ξ ∘ₗ μ.integratedActionMod ρ hρ (ρ.matrixCoefficientInvMod hρ l v₀), fun v ↦
    LinearMap.ext fun u ↦ ?_⟩
  obtain ⟨c, hc⟩ := hEnd (ρ.matrixCoefficientInvModIntertwiningMap hρ μ hρ l u)
  have h (w : V) : μ.integratedActionMod ρ hρ (ρ.matrixCoefficientInvMod hρ l w) u = c • w := by
    simpa [IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hc w).symm
  simp [h, hξ]

end Field

end Representation
