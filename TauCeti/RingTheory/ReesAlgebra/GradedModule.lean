/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators

/-!
# Finitely generated graded modules over the Rees algebra

Let `I` be an ideal of a commutative ring `R` and `R[It] = ⨁ₙ Iⁿ tⁿ` its Rees algebra, graded by
`reesAlgebra.grade I`. The Rees algebra is generated in degree one in the strong sense that
`Iⁿ⁺¹ tⁿ⁺¹ = (I t) · (Iⁿ tⁿ)` (`reesAlgebra.grade_one_mul_grade`). Consequently a finitely
generated graded `R[It]`-module `M = ⨁ₖ Mₖ` is eventually generated in degree one: there is `d`
such that `Mₖ₊₁ = (I t) • Mₖ` for every `k ≥ d`
(`reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul`). Every element of `Mₖ₊₁` is
then a sum of products `(a t) • x` with `a ∈ I` and `x ∈ Mₖ`.

For a graded submodule of `M[t]` coming from a filtration of a fixed module `M`, this is the
Rees-algebra criterion for stable filtrations, Mathlib's
`Ideal.Filtration.submodule_fg_iff_stable`. Here the graded pieces are arbitrary modules, not
submodules of a fixed one. Cohomology modules `Hᵖ(Y, Iᵏ𝒢)` are of this kind: the maps between
them induced by the inclusions `Iᵏ⁺¹𝒢 ⊆ Iᵏ𝒢` need not be injective. Their direct sum is a finitely
generated module over the Rees algebra when `Y` is proper over a noetherian ring (EGA III, 3.3.2).
The eventual generation in degree one is what makes the transitions of the tower `k ↦ Hᵖ(Y, Iᵏ𝒢)`
land in `I` times their targets, the hypothesis of
`TauCeti.ModuleTower.isProZero_of_range_transition_le_smul_top`.

## Main results

* `reesAlgebra.grade_one_mul_grade`: `grade I 1 * grade I n = grade I (n + 1)`.
* `reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul`: a finitely generated graded
  module over the Rees algebra satisfies `Mₖ₊₁ = (I t) • Mₖ` for all large `k`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique III*, Publ. Math. IHÉS 11 (1961),
  Ch. 0, (13.7.4) and Ch. III, (3.3.1).
* The Stacks Project, [Tag 00JM](https://stacks.math.columbia.edu/tag/00JM), for the filtration
  case.
-/

public section

open Polynomial DirectSum

namespace reesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- **Generation in degree one, degreewise.** The degree `n + 1` piece `Iⁿ⁺¹ tⁿ⁺¹` of the Rees
algebra is the product of its degree one piece `I t` and its degree `n` piece `Iⁿ tⁿ`. -/
theorem grade_one_mul_grade (n : ℕ) : grade I 1 * grade I n = grade I (n + 1) := by
  refine le_antisymm (Submodule.mul_le.mpr fun a ha b hb ↦ ?_) fun f hf ↦ ?_
  · rw [add_comm]
    exact SetLike.mul_mem_graded ha hb
  obtain ⟨r, hr, hrf⟩ := mem_grade_iff.mp hf
  have hmem {x : R} (hx : x ∈ I * I ^ n) : monomial (n + 1) x ∈ reesAlgebra I :=
    monomial_mem.mpr (by rwa [pow_succ'])
  suffices ∀ x (hx : x ∈ I * I ^ n),
      (⟨monomial (n + 1) x, hmem hx⟩ : reesAlgebra I) ∈ grade I 1 * grade I n by
    have hfr : (⟨monomial (n + 1) r, hmem (by rwa [← pow_succ'])⟩ : reesAlgebra I) = f :=
      Subtype.ext hrf
    exact hfr ▸ this r (by rwa [← pow_succ'])
  intro x hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha s hs =>
    convert Submodule.mul_mem_mul (monomialDegreeOne_mem_grade ha)
      (monomial_mem_grade (I := I) hs) using 1
    ext1
    simp [monomial_mul_monomial, add_comm n 1]
  | add x y hx' hy' hx hy =>
    convert add_mem hx hy using 1
    ext1
    simp

variable {I} {M : Type*} [AddCommMonoid M] [Module R M] [Module (reesAlgebra I) M]
  [IsScalarTower R (reesAlgebra I) M] (ℳ : ℕ → Submodule R M)

/-- In a graded module over the Rees algebra, a scalar of degree `n + 1` sends `ℳ j` into
`(I t) • ℳ (j + n)`. -/
private theorem smul_mem_grade_one_smul
    (hℳ : ∀ (i j : ℕ) (b : reesAlgebra I), b ∈ grade I i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + i))
    {n j : ℕ} {b : reesAlgebra I} (hb : b ∈ grade I (n + 1)) {m : M} (hm : m ∈ ℳ j) :
    b • m ∈ grade I 1 • ℳ (j + n) := by
  rw [← grade_one_mul_grade] at hb
  refine Submodule.mul_induction_on hb (fun a ha c hc ↦ ?_) fun x y hx hy ↦ ?_
  · rw [mul_smul]
    exact Submodule.smul_mem_smul ha (hℳ n j c hc m hm)
  · rw [add_smul]
    exact add_mem hx hy

/-- **Eventual generation in degree one.** Let `ℳ` be a grading of a finitely generated module
`M` over the Rees algebra `R[It]` by `R`-submodules, so that a scalar of degree `i` sends `ℳ j`
into `ℳ (j + i)`. Then there is `d` such that `ℳ (k + 1) = (I t) • ℳ k` for all `k ≥ d`. -/
theorem exists_forall_ge_piece_add_one_eq_grade_one_smul [Decomposition ℳ]
    [Module.Finite (reesAlgebra I) M]
    (hℳ : ∀ (i j : ℕ) (b : reesAlgebra I), b ∈ grade I i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + i)) :
    ∃ d, ∀ k ≥ d, ℳ (k + 1) = grade I 1 • ℳ k := by
  classical
  obtain ⟨G, hGmem, hGspan⟩ :=
    TauCeti.GradedModule.exists_finset_homogeneous_span (B := reesAlgebra I) ℳ
  obtain ⟨d, hd⟩ := (G.image Prod.fst).exists_le
  refine ⟨d, fun k hk ↦ le_antisymm (fun m hm ↦ ?_)
    (Submodule.smul_le.mpr fun b hb x hx ↦ by simpa [add_comm] using hℳ 1 k b hb x hx)⟩
  -- Expand `m` in the homogeneous generators and keep its component of degree `k + 1`.
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (reesAlgebra I)).mp
    (hGspan ▸ Submodule.mem_top : m ∈ Submodule.span (reesAlgebra I) _)
  rw [← decompose_of_mem_same ℳ hm, coe_decompose_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  have hp : p.val.1 ≤ d := hd _ (Finset.mem_image_of_mem Prod.fst p.property)
  have hsum := decompose_map_eq_sum (grade I) ℳ ((smulAddHom _ M).flip p.val.2)
    (fun i ↦ p.val.1 + i) (fun i b hb ↦ hℳ i _ b hb _ (hGmem p.val p.property)) (c p) (k + 1)
  simp only [AddMonoidHom.flip_apply, smulAddHom_apply] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  -- The coefficient of the generator has degree `k + 1 - deg p ≥ 1`.
  have hik : p.val.1 + i = k + 1 := (Finset.mem_filter.mp hi).2
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hnk : p.val.1 + n = k := by omega
  simpa [hnk] using smul_mem_grade_one_smul ℳ hℳ (decompose (grade I) (c p) (n + 1)).property
    (hGmem p.val p.property)

end reesAlgebra
