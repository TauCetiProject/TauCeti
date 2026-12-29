/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Algebra.MvPolynomial.SignSets
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.RingTheory.MvPolynomial.Bezout.Points
import TauCeti.RingTheory.MvPolynomial.Line.Restriction

/-!
# Lines and the zero set of a polynomial

Over a field, a line that is not contained in the zero set of a polynomial `f` meets it in at most
`deg f` points. In the plane every line is itself the zero set of an irreducible polynomial of
degree `1`, and over an infinite field the zero set of a nonzero polynomial `f` contains at most
`deg f` lines. The same holds for the lines of any plane of `σ → K` that is not contained in the
zero set of `f`, as the restriction of `f` to such a plane is a nonzero polynomial in two variables
of degree at most `deg f`.

## Main results

* `MvPolynomial.encard_line_inter_zeroSet_le`: a line not contained in the zero set of `f` meets it
  in at most `deg f` points, over any field and in any number of variables.
* `AffineSubspace.exists_irreducible_zeroSet_eq`: a line of the plane is the zero set of an
  irreducible polynomial of degree `1`.
* `MvPolynomial.card_lines_le_totalDegree`: over an infinite field, at most `deg f` lines of the
  plane lie in the zero set of `f ≠ 0`.
* `MvPolynomial.card_lines_le_totalDegree_of_not_subset_zeroLocus`: over an infinite field, at
  most `deg f` lines of a plane of `σ → K` that is not contained in the zero set of `f` lie in that
  zero set.

## Implementation notes

A line is an affine subspace `ℓ` whose direction has dimension `1`. In
`MvPolynomial.encard_line_inter_zeroSet_le` and `MvPolynomial.card_lines_le_totalDegree` it is a
line of any affine space `P`, and a polynomial is evaluated at a point of `P` through the
coordinates of the point, an affine map `φ : P →ᵃ[K] (σ → K)` or, for the plane, an affine
equivalence `φ : P ≃ᵃ[K] (Fin 2 → K)`. So these statements apply to lines of `σ → K`, with `φ` the
identity, and to lines of `EuclideanSpace ℝ σ`, with `φ` the map to the coordinate function.

A plane of `σ → K` is an affine subspace whose direction has dimension `2`. For lines in a plane
of `σ → K`, the zero set of `f` is Mathlib's `MvPolynomial.zeroLocus` of the ideal `(f)`, as in the
Bézout bound for lines `MvPolynomial.card_lines_subset_inter_le`.

## References

* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517, Lemma 2.1 and Lemma 2.2, for polynomials in two variables.
-/

public section

open Module Set
open scoped Finset

namespace MvPolynomial

variable {K V P σ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- A line that is not contained in the zero set of a polynomial `f` meets it in at most `deg f`
points. The line is a line `ℓ` of an affine space with coordinates `φ`. -/
theorem encard_line_inter_zeroSet_le (φ : P →ᵃ[K] (σ → K)) {ℓ : AffineSubspace K P}
    (hℓ : finrank K ℓ.direction = 1) {f : MvPolynomial σ K}
    (hf : ¬ (ℓ : Set P) ⊆ φ ⁻¹' zeroSet f) :
    ((ℓ : Set P) ∩ φ ⁻¹' zeroSet f).encard ≤ f.totalDegree := by
  classical
  obtain ⟨p, v, -, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton hℓ
  obtain ⟨g, hgdeg, hg⟩ := exists_polynomial_eval_eq_eval_line φ p v f
  have hg0 : g ≠ 0 := by
    rintro rfl
    refine hf fun q hq => ?_
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
    exact mem_zeroSet.2 ((hg t).symm.trans Polynomial.eval_zero)
  have hsub : ((AffineSubspace.mk' p (K ∙ v) : Set P) ∩ φ ⁻¹' zeroSet f) ⊆
      (fun t : K => t • v +ᵥ p) '' (g.roots.toFinset : Set K) := by
    rintro q ⟨hq, hqf⟩
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
    exact ⟨t, by simpa [hg0, hg] using hqf, rfl⟩
  calc _ ≤ (g.roots.toFinset : Set K).encard := (encard_le_encard hsub).trans (encard_image_le _ _)
    _ ≤ f.totalDegree := by
      rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans hgdeg)

/-- The equation `a * (x₀ - b) - a' * (x₁ - b') = 0` of a line of the plane, with `a` and `a'` not
both zero, has total degree `1`. -/
private theorem totalDegree_C_mul_X_sub_C_sub_eq_one {a a' : K} (b b' : K)
    (h : a ≠ 0 ∨ a' ≠ 0) :
    (C a * (X 0 - C b) - C a' * (X 1 - C b') : MvPolynomial (Fin 2) K).totalDegree = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  · have hle (a b : K) (i : Fin 2) : (C a * (X i - C b)).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by
        simpa using (totalDegree_sub_C_le (X i : MvPolynomial (Fin 2) K) b).trans
          (TauCeti.totalDegree_X_le i))
    exact (totalDegree_sub _ _).trans (max_le (hle _ _ _) (hle _ _ _))
  · -- A constant polynomial takes the same value at `(b, b')`, `(b + 1, b')` and `(b, b' + 1)`.
    obtain ⟨k, hk⟩ : ∃ k : K,
        (C a * (X 0 - C b) - C a' * (X 1 - C b') : MvPolynomial (Fin 2) K) = C k :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 h0⟩
    have h₀ : 0 = k := by simpa using congrArg (eval ![b, b']) hk
    have h₁ : a = k := by simpa using congrArg (eval ![b + 1, b']) hk
    have h₂ : -a' = k := by simpa using congrArg (eval ![b, b' + 1]) hk
    exact h.elim (fun h => h (h₁.trans h₀.symm)) fun h => h (neg_eq_zero.1 (h₂.trans h₀.symm))

/-- Every line of the plane `K²` is the zero set of an irreducible polynomial of degree `1`. -/
theorem _root_.AffineSubspace.exists_irreducible_zeroSet_eq
    (ℓ : AffineSubspace K (Fin 2 → K)) (hℓ : finrank K ℓ.direction = 1) :
    ∃ L : MvPolynomial (Fin 2) K, Irreducible L ∧ L.totalDegree = 1 ∧ zeroSet L = ℓ := by
  obtain ⟨p, v, hv, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton hℓ
  let L : MvPolynomial (Fin 2) K := C (v 1) * (X 0 - C (p 0)) - C (v 0) * (X 1 - C (p 1))
  have hL (x : Fin 2 → K) : eval x L = v 1 * (x 0 - p 0) - v 0 * (x 1 - p 1) := by simp [L]
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    contrapose! hv
    exact _root_.funext (Fin.forall_fin_two.2 hv)
  have hdeg : L.totalDegree = 1 := totalDegree_C_mul_X_sub_C_sub_eq_one _ _ hv'.symm
  refine ⟨L, irreducible_of_totalDegree_eq_one hdeg fun x hx => ?_, hdeg, ?_⟩
  · refine isUnit_iff_ne_zero.2 ?_
    rintro rfl
    have : L = 0 := MvPolynomial.ext _ _ fun m => by simpa using hx m
    simp [this] at hdeg
  · ext x
    rw [mem_zeroSet, hL, SetLike.mem_coe, AffineSubspace.mem_mk'_span_singleton_iff]
    constructor
    · intro hx
      rcases hv' with h | h
      · have h0 : (x 0 - p 0) / v 0 * v 0 + p 0 = x 0 := by rw [div_mul_cancel₀ _ h]; ring
        have h1 : (x 0 - p 0) / v 0 * v 1 + p 1 = x 1 := by field_simp; linear_combination hx
        exact ⟨(x 0 - p 0) / v 0, _root_.funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)⟩
      · have h0 : (x 1 - p 1) / v 1 * v 0 + p 0 = x 0 := by field_simp; linear_combination -hx
        have h1 : (x 1 - p 1) / v 1 * v 1 + p 1 = x 1 := by rw [div_mul_cancel₀ _ h]; ring
        exact ⟨(x 1 - p 1) / v 1, _root_.funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)⟩
    · rintro ⟨t, rfl⟩
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- Over an infinite field, at most `deg f` lines of the plane lie in the zero set of a nonzero
polynomial `f`. The plane is an affine space with coordinates `φ`. -/
theorem card_lines_le_totalDegree [Infinite K] (φ : P ≃ᵃ[K] (Fin 2 → K))
    {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) {S : Finset (AffineSubspace K P)}
    (hS : ∀ ℓ ∈ S, finrank K ℓ.direction = 1)
    (hSf : ∀ ℓ ∈ S, (ℓ : Set P) ⊆ φ ⁻¹' zeroSet f) : #S ≤ f.totalDegree := by
  have h (ℓ : AffineSubspace K P) (hℓ : ℓ ∈ S) : ∃ L : MvPolynomial (Fin 2) K,
      Irreducible L ∧ L.totalDegree = 1 ∧ zeroSet L = φ '' ℓ := by
    have hfin : finrank K (ℓ.map (φ : P →ᵃ[K] (Fin 2 → K))).direction = 1 := by
      rw [AffineSubspace.map_direction, AffineEquiv.coe_linear, LinearEquiv.finrank_map_eq, hS ℓ hℓ]
    simpa using AffineSubspace.exists_irreducible_zeroSet_eq _ hfin
  choose! L hLirr hLdeg hL using h
  have hinf (ℓ) (hℓ : ℓ ∈ S) : (zeroSet (L ℓ)).Infinite := by
    rw [hL ℓ hℓ, infinite_image_iff φ.injective.injOn]
    obtain ⟨p, v, hv, h⟩ := AffineSubspace.exists_eq_mk'_span_singleton (hS ℓ hℓ)
    refine (infinite_range_of_injective (TauCeti.smul_vadd_left_injective (k := K) hv p)).mono ?_
    rintro _ ⟨t, rfl⟩
    rw [h]
    exact AffineSubspace.mem_mk'_span_singleton_iff.2 ⟨t, rfl⟩
  have key := sum_totalDegree_le_of_zeroSet_subset hf hLirr hinf (fun ℓ hℓ ℓ' hℓ' h => by
    refine SetLike.coe_injective (φ.injective.image_injective ?_)
    simpa only [hL ℓ hℓ, hL ℓ' hℓ'] using h) fun ℓ hℓ => by
      rw [hL ℓ hℓ]
      exact image_subset_iff.2 (hSf ℓ hℓ)
  rwa [Finset.sum_congr rfl hLdeg, Finset.sum_const, smul_eq_mul, mul_one] at key

/-- Over an infinite field, a plane `s` of `σ → K`, an affine subspace whose direction has
dimension `2`, that is not contained in the zero set of a polynomial `f` contains at most `deg f`
lines lying in that zero set. -/
theorem card_lines_le_totalDegree_of_not_subset_zeroLocus [Infinite K]
    {s : AffineSubspace K (σ → K)} (hs : finrank K s.direction = 2) {f : MvPolynomial σ K}
    (hf : ¬ (s : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {f}))
    {S : Finset (AffineSubspace K (σ → K))} (hS : ∀ ℓ ∈ S, finrank K ℓ.direction = 1)
    (hSs : ∀ ℓ ∈ S, ℓ ≤ s) (hSf : ∀ ℓ ∈ S, (ℓ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {f})) :
    #S ≤ f.totalDegree := by
  classical
  have : Module.Finite K s.direction := Module.finite_of_finrank_eq_succ hs
  obtain ⟨x₀, hx₀, hfx₀⟩ := not_subset.1 hf
  -- Coordinates on `s`: `A w = g w + x₀` with `g` onto the direction of `s`, and its inverse
  -- `B x = π (x - x₀)` on `s`, with `π ∘ g = id`.
  obtain ⟨g, π, hg, hπ⟩ : ∃ (g : (Fin 2 → K) →ₗ[K] (σ → K)) (π : (σ → K) →ₗ[K] Fin 2 → K),
      LinearMap.range g = s.direction ∧ π ∘ₗ g = LinearMap.id :=
    hs ▸ s.direction.exists_range_eq_and_comp_eq_id
  let A : (Fin 2 → K) →ᵃ[K] (σ → K) := g.toAffineMap + AffineMap.const K _ x₀
  let B : (σ → K) →ᵃ[K] (Fin 2 → K) := π.toAffineMap - AffineMap.const K _ (π x₀)
  have hAB (x) (hx : x ∈ s) : A (B x) = x := by
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (hg.ge (s.vsub_mem_direction hx hx₀))
    have hπw : π (g w) = w := LinearMap.congr_fun hπ w
    have hBx : B x = π (x - x₀) := by simp [B]
    rw [hBx, ← vsub_eq_sub, ← hw, hπw]
    simp [A, hw]
  have hmap (ℓ) (hℓ : ℓ ≤ s) : (ℓ.map B).map A = ℓ := by
    rw [AffineSubspace.map_map]
    ext x
    refine ⟨?_, fun hx ↦ ⟨x, hx, hAB x (hℓ hx)⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [AffineMap.coe_comp, Function.comp_apply, hAB y (hℓ hy)]
  -- The restriction `F = f ∘ A` of `f` to `s` is a nonzero polynomial of degree at most `deg f`.
  set F := A.compMvPolynomial f
  have hFf (x) (hx : x ∈ s) : eval (B x) F = eval x f := by
    rw [AffineMap.eval_compMvPolynomial, hAB x hx]
  have hF : F ≠ 0 := fun hF ↦ hfx₀ (by simp [zeroLocus_span, ← hFf x₀ hx₀, hF])
  calc #S = #(S.image fun ℓ ↦ ℓ.map B) := by
        refine (Finset.card_image_of_injOn fun ℓ hℓ ℓ' hℓ' h ↦ ?_).symm
        rw [← hmap ℓ (hSs ℓ hℓ), ← hmap ℓ' (hSs ℓ' hℓ')]
        exact congrArg (AffineSubspace.map A) h
    _ ≤ F.totalDegree := by
        refine card_lines_le_totalDegree (AffineEquiv.refl K (Fin 2 → K)) hF ?_ ?_ <;>
          simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        · intro ℓ hℓ
          have h₁ : finrank K (ℓ.map B).direction ≤ 1 := by
            have := Module.finite_of_finrank_eq_succ (hS ℓ hℓ)
            rw [AffineSubspace.map_direction, ← hS ℓ hℓ]
            exact Submodule.finrank_map_le _ _
          have h₂ : 1 ≤ finrank K (ℓ.map B).direction := by
            conv_lhs => rw [← hS ℓ hℓ, ← hmap ℓ (hSs ℓ hℓ), AffineSubspace.map_direction]
            exact Submodule.finrank_map_le _ _
          omega
        · rintro ℓ hℓ _ ⟨x, hx, rfl⟩
          rw [AffineEquiv.coe_refl, preimage_id, mem_zeroSet, hFf x (hSs ℓ hℓ hx)]
          simpa [zeroLocus_span] using hSf ℓ hℓ hx
    _ ≤ f.totalDegree := AffineMap.totalDegree_compMvPolynomial_le A f

end MvPolynomial
