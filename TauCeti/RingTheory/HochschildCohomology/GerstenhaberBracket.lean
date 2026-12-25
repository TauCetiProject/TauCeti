/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Comp.Gerstenhaber
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Quotient.Lift
import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedCommutative

/-!
# The Gerstenhaber bracket on Hochschild cohomology

Let `A` be an algebra over a commutative ring `R`, and let `f ∈ Cᵖ(A, A)` and `g ∈ C^q(A, A)` be
Hochschild cochains with coefficients in `A`. Their Gerstenhaber bracket
(`MultilinearMap.gerstenhaberBracket`) is the `(p + q - 1)`-cochain

`{f, g} = f ∘ g - (-1)^{(p - 1)(q - 1)} g ∘ f`.

Adding `(-1)^{pq}` times Gerstenhaber's homotopy formula for `(g, f)` to the formula for `(f, g)`
(`TauCeti.hochschildCupProduct_sub_smul_hochschildCupProduct`) cancels the cup products. What is
left is the **Leibniz rule** for the Hochschild coboundary `δ`

`δ{f, g} = {f, δg} - (-1)^q {δf, g}`

(`TauCeti.hochschildBimoduleCoboundary_gerstenhaberBracket`). So the bracket of two cocycles is a
cocycle and the bracket of a cocycle with a coboundary is a coboundary, and the bracket descends to
an `R`-bilinear, graded antisymmetric bracket `HHᵖ(A, A) × HH^q(A, A) → HH^{p+q-1}(A, A)`.

As for Gerstenhaber's composition, the number of arguments `n` of the bracket is given by a proof of
`p + q = n + 1`. For `p = q = 0` the bracket has no meaningful number of arguments, but the right
side of the Leibniz rule still makes sense, and vanishes
(`TauCeti.gerstenhaberBracket_hochschildBimoduleCoboundary_zero_zero`).

## Main definitions

* `TauCeti.hochschildBimoduleCohomology.bracket`: the Gerstenhaber bracket on Hochschild
  cohomology.

## Main results

* `TauCeti.hochschildBimoduleCoboundary_gerstenhaberBracket`: the Leibniz rule.
* `TauCeti.gerstenhaberBracket_mem_hochschildBimoduleCocycles`: cocycles are closed under the
  bracket.
* `TauCeti.gerstenhaberBracket_mem_hochschildBimoduleCoboundaries_of_left`,
  `TauCeti.gerstenhaberBracket_mem_hochschildBimoduleCoboundaries_of_right`: the bracket of a
  coboundary with a cocycle, in either order, is a coboundary.
* `TauCeti.hochschildBimoduleCohomology.bracket_mk_mk`: the bracket of the classes of two cocycles
  is the class of their bracket.
* `TauCeti.hochschildBimoduleCohomology.bracket_swap`: the bracket on cohomology is graded
  antisymmetric.

## References

* M. Gerstenhaber, *The cohomology structure of an associative ring*, Annals of Mathematics 78
  (1963), 267--288, §7.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §6.6.
-/

public section

open MultilinearMap

namespace TauCeti

section Cochain

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {p q n : ℕ}

/-- **The Leibniz rule for the Gerstenhaber bracket**: for a `p`-cochain `f` and a `q`-cochain `g`
of an algebra `A` with coefficients in `A`, with `p + q ≥ 1`,
`δ{f, g} = {f, δg} - (-1)^q {δf, g}`. For `p = q = 0` see
`TauCeti.gerstenhaberBracket_hochschildBimoduleCoboundary_zero_zero`. -/
theorem hochschildBimoduleCoboundary_gerstenhaberBracket (f : (Fin p → A) →ₘₗ[R] A)
    (g : (Fin q → A) →ₘₗ[R] A) (h : p + q = n + 1) :
    hochschildBimoduleCoboundary R A A n (f.gerstenhaberBracket g h) =
      f.gerstenhaberBracket (hochschildBimoduleCoboundary R A A q g) (by omega) -
        (-1 : ℤ) ^ q •
          (hochschildBimoduleCoboundary R A A p f).gerstenhaberBracket g (by omega) := by
  have hfg := hochschildCupProduct_sub_smul_hochschildCupProduct f g h
  have hgf := hochschildCupProduct_sub_smul_hochschildCupProduct g f ((add_comm q p).trans h)
  rw [Nat.mul_comm q p] at hgf
  simp only [gerstenhaberBracket_def, map_sub, map_zsmul]
  -- Write every sign in terms of `(-1)^p`, `(-1)^q` and `(-1)^{pq}`, which are `1` or `-1`.
  have h₁ : (-1 : ℤ) ^ ((p + 1) * (q + 1)) = -((-1) ^ (p * q) * (-1) ^ p * (-1) ^ q) := by ring
  have h₂ : (-1 : ℤ) ^ ((p + 1) * (q + 1 + 1)) =
      (-1) ^ (p * q) * ((-1) ^ p * (-1) ^ p) * (-1) ^ q := by ring
  have h₃ : (-1 : ℤ) ^ ((p + 1 + 1) * (q + 1)) =
      (-1) ^ (p * q) * (-1) ^ p * ((-1) ^ q * (-1) ^ q) := by ring
  rw [h₁, h₂, h₃]
  linear_combination (norm := skip)
    (-(-1 : ℤ) ^ q) • hfg - ((-1 : ℤ) ^ q * (-1) ^ (p * q)) • hgf
  rcases neg_one_pow_eq_or ℤ p with hp | hp <;> rcases neg_one_pow_eq_or ℤ q with hq | hq <;>
    rcases neg_one_pow_eq_or ℤ (p * q) with hpq | hpq <;> rw [hp, hq, hpq] <;> module

/-- The case `p = q = 0` of the Leibniz rule for the Gerstenhaber bracket, where `{f, g}` is absent:
`{f, δg} = {δf, g}` for degree-zero cochains `f` and `g`. -/
theorem gerstenhaberBracket_hochschildBimoduleCoboundary_zero_zero (f g : (Fin 0 → A) →ₘₗ[R] A) :
    f.gerstenhaberBracket (hochschildBimoduleCoboundary R A A 0 g) rfl =
      (hochschildBimoduleCoboundary R A A 0 f).gerstenhaberBracket g rfl := by
  have hfg := hochschildCupProduct_zero_zero_sub f g
  have hgf := hochschildCupProduct_zero_zero_sub g f
  simp only [gerstenhaberBracket_def, gerstenhaberComp_of_arity_zero]
  linear_combination (norm := module) hfg + hgf

/-- The Gerstenhaber bracket of two Hochschild cocycles is a cocycle. -/
theorem gerstenhaberBracket_mem_hochschildBimoduleCocycles (h : p + q = n + 1)
    {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCocycles R A A p) (hg : g ∈ hochschildBimoduleCocycles R A A q) :
    f.gerstenhaberBracket g h ∈ hochschildBimoduleCocycles R A A n := by
  rw [mem_hochschildBimoduleCocycles_iff] at hf hg ⊢
  rw [hochschildBimoduleCoboundary_gerstenhaberBracket, hf, hg, gerstenhaberBracket_zero_left,
    gerstenhaberBracket_zero_right, smul_zero, sub_zero]

/-- The Gerstenhaber bracket of a Hochschild cocycle with a coboundary is a coboundary:
`{f, δg} = δ{f, g}` for a cocycle `f`. -/
theorem gerstenhaberBracket_mem_hochschildBimoduleCoboundaries_of_right (h : p + q = n + 1)
    {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCocycles R A A p)
    (hg : g ∈ hochschildBimoduleCoboundaries R A A q) :
    f.gerstenhaberBracket g h ∈ hochschildBimoduleCoboundaries R A A n := by
  rw [mem_hochschildBimoduleCocycles_iff] at hf
  cases q with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hg
    rw [hg, gerstenhaberBracket_zero_right]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨φ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hg
    cases n with
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      rw [gerstenhaberBracket_hochschildBimoduleCoboundary_zero_zero, hf,
        gerstenhaberBracket_zero_left]
      exact Submodule.zero_mem _
    | succ n =>
      refine mem_hochschildBimoduleCoboundaries_succ_iff.2
        ⟨f.gerstenhaberBracket φ (by omega), ?_⟩
      rw [hochschildBimoduleCoboundary_gerstenhaberBracket, hf, gerstenhaberBracket_zero_left,
        smul_zero, sub_zero]

/-- Integer multiples of Hochschild coboundaries are coboundaries. Over a semiring `R` this is not
an instance of `zsmul_mem`, since a submodule need not be closed under negation. -/
private theorem zsmul_mem_hochschildBimoduleCoboundaries (z : ℤ) {f : (Fin n → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCoboundaries R A A n) :
    z • f ∈ hochschildBimoduleCoboundaries R A A n := by
  cases n with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hf ⊢
    rw [hf, smul_zero]
  | succ n =>
    obtain ⟨φ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hf
    exact mem_hochschildBimoduleCoboundaries_succ_iff.2 ⟨z • φ, map_zsmul _ z φ⟩

/-- The Gerstenhaber bracket of a Hochschild coboundary with a cocycle is a coboundary:
`{δf, g} = -(-1)^q δ{f, g}` for a `q`-cocycle `g`. -/
theorem gerstenhaberBracket_mem_hochschildBimoduleCoboundaries_of_left (h : p + q = n + 1)
    {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCoboundaries R A A p)
    (hg : g ∈ hochschildBimoduleCocycles R A A q) :
    f.gerstenhaberBracket g h ∈ hochschildBimoduleCoboundaries R A A n := by
  rw [gerstenhaberBracket_swap g f ((Nat.add_comm q p).trans h), ← neg_smul]
  exact zsmul_mem_hochschildBimoduleCoboundaries _
    (gerstenhaberBracket_mem_hochschildBimoduleCoboundaries_of_right _ hg hf)

end Cochain

namespace hochschildBimoduleCohomology

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {p q n : ℕ}

/-- The Gerstenhaber bracket as a bilinear map on Hochschild cocycles. -/
private def bracketCocycles (h : p + q = n + 1) :
    hochschildBimoduleCocycles R A A p →ₗ[R] hochschildBimoduleCocycles R A A q →ₗ[R]
      hochschildBimoduleCocycles R A A n :=
  LinearMap.mk₂ R
    (fun f g ↦ ⟨(f : (Fin p → A) →ₘₗ[R] A).gerstenhaberBracket (g : (Fin q → A) →ₘₗ[R] A) h,
      gerstenhaberBracket_mem_hochschildBimoduleCocycles h f.property g.property⟩)
    (fun _ _ _ ↦ Subtype.ext (gerstenhaberBracket_add_left ..))
    (fun _ _ _ ↦ Subtype.ext (gerstenhaberBracket_smul_left ..))
    (fun _ _ _ ↦ Subtype.ext (gerstenhaberBracket_add_right ..))
    (fun _ _ _ ↦ Subtype.ext (gerstenhaberBracket_smul_right ..))

variable (R A) in
/-- **The Gerstenhaber bracket on Hochschild cohomology**
`HHᵖ(A, A) × HH^q(A, A) → HHⁿ(A, A)`, for `p + q = n + 1`: the class of the bracket of representing
cocycles (`TauCeti.hochschildBimoduleCohomology.bracket_mk_mk`). -/
noncomputable def bracket (p q n : ℕ) (h : p + q = n + 1) :
    hochschildBimoduleCohomology R A A p →ₗ[R] hochschildBimoduleCohomology R A A q →ₗ[R]
      hochschildBimoduleCohomology R A A n :=
  LinearMap.liftOfSurjective₂ (mk R A A p) (mk_surjective R A A p) (mk R A A q)
    (mk_surjective R A A q) ((bracketCocycles h).compr₂ (mk R A A n))
    (fun f hf ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun g ↦ (mk_eq_zero_iff R A A n _).2
      (gerstenhaberBracket_mem_hochschildBimoduleCoboundaries_of_left h
        ((mk_eq_zero_iff R A A p f).1 (LinearMap.mem_ker.1 hf)) g.property))
    (fun g hg ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun f ↦ (mk_eq_zero_iff R A A n _).2
      (gerstenhaberBracket_mem_hochschildBimoduleCoboundaries_of_right h f.property
        ((mk_eq_zero_iff R A A q g).1 (LinearMap.mem_ker.1 hg))))

/-- **The Gerstenhaber bracket on classes**: the bracket of the classes of two cocycles is the class
of their bracket. -/
@[simp]
theorem bracket_mk_mk (h : p + q = n + 1) (f : hochschildBimoduleCocycles R A A p)
    (g : hochschildBimoduleCocycles R A A q) :
    bracket R A p q n h (mk R A A p f) (mk R A A q g) =
      mk R A A n ⟨(f : (Fin p → A) →ₘₗ[R] A).gerstenhaberBracket (g : (Fin q → A) →ₘₗ[R] A) h,
        gerstenhaberBracket_mem_hochschildBimoduleCocycles h f.property g.property⟩ := by
  rw [bracket, LinearMap.liftOfSurjective₂_apply, LinearMap.compr₂_apply, bracketCocycles,
    LinearMap.mk₂_apply]

/-- **Graded antisymmetry** of the Gerstenhaber bracket on Hochschild cohomology:
`{β, α} = -(-1)^{(p - 1)(q - 1)} {α, β}` for `α ∈ HHᵖ(A, A)` and `β ∈ HH^q(A, A)`. -/
theorem bracket_swap (h : p + q = n + 1) (α : hochschildBimoduleCohomology R A A p)
    (β : hochschildBimoduleCohomology R A A q) :
    bracket R A q p n ((add_comm q p).trans h) β α =
      -((-1 : ℤ) ^ ((p + 1) * (q + 1)) • bracket R A p q n h α β) := by
  obtain ⟨f, rfl⟩ := mk_surjective R A A p α
  obtain ⟨g, rfl⟩ := mk_surjective R A A q β
  rw [bracket_mk_mk, bracket_mk_mk, ← map_zsmul, ← map_neg]
  exact congrArg _ (Subtype.ext (gerstenhaberBracket_swap _ _ h))

end hochschildBimoduleCohomology

end TauCeti
