/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.Polynomial.Resultant.Bezout.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.HermiteMatrix
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The rank of the Bézout matrix

Let `f, g` be polynomials over a field `K` with `deg g ≤ deg f = n`. The Bézout matrix of `f` and
`g` at size `n` has rank `n - deg gcd(f, g)`: its corank is the degree of the gcd. Along the
Euclidean algorithm the rank drops by the degree gap of each step: the rank for `f, g` is
`deg f - deg g` plus the rank for `g, -(f % g)` at size `deg g`.

## Main results

* `Polynomial.rank_bezout`: if `deg g ≤ deg f`, the Bézout matrix of `f, g` at size `deg f` has
  rank `deg f - deg gcd(f, g)`.
* `Polynomial.rank_bezout_eq_add_rank_bezout_neg_mod`: the Euclidean step, if `g ≠ 0` and
  `deg g ≤ deg f`, the rank for `f, g` at size `deg f` is `deg f - deg g` plus the rank for
  `g, -(f % g)` at size `deg g`.

## Implementation notes

Column `j` of the Bézout matrix holds the coefficients of `divX^[j + 1] f * g % f`
(`Polynomial.bezout_apply_eq_coeff_mul_mod`), so the Bézout matrix is the matrix of the
multiplication by `g` modulo `f` on the polynomials of degree less than `n`, in the basis of
monomials, times the Horner matrix of `f`, whose column `j` holds the coefficients of
`divX^[j + 1] f` and whose determinant is `± lc(f)ⁿ ≠ 0` (`Polynomial.det_hornerMatrix_ne_zero`).
The range of the multiplication by `g` modulo `f` consists of the polynomials of degree less than
`n` divisible by `d = gcd(f, g)`, because `d` is a combination of `f` and `g`; these are the
multiples `d s` with `deg s < n - deg d`, a space of dimension `n - deg d`. The Euclidean step
follows from the rank formula, because `gcd(g, -(f % g)) = gcd(f, g)`.

Basu–Pollack–Roy prove the Euclidean step first, by a congruence that makes the Bézout matrix
block diagonal, and derive the rank formula by induction along the Euclidean algorithm. The
congruence also carries the signature, which the rank argument here does not see.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), §9.1.2, Theorem 9.4 (p. 327) and Lemma 9.7 (p. 328).
-/

public section

namespace Polynomial

variable {K : Type*} [Field K]

section MulMod

variable {f : K[X]} (hf : f ≠ 0) (g : K[X])

/-- Multiplication by `g` modulo `f`, as a `K`-linear endomorphism of the polynomials of degree
less than `deg f`. -/
private noncomputable def mulMod : degreeLT K f.natDegree →ₗ[K] degreeLT K f.natDegree where
  toFun h := ⟨h * g % f, (mem_degreeLT_natDegree_iff hf).2 (degree_mod_lt _ hf)⟩
  map_add' h₁ h₂ := Subtype.ext (by simp only [Submodule.coe_add, add_mul, add_mod])
  map_smul' c h := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply, smul_mul_assoc, mod_def, smul_modByMonic])

private theorem coe_mulMod_apply (h : degreeLT K f.natDegree) :
    (mulMod hf g h : K[X]) = h * g % f :=
  rfl

/-- Multiplication by `d`, from the polynomials of degree less than `n - deg d` to those of degree
less than `n`. -/
private noncomputable def mulLeftDegreeLT (d : K[X]) (n : ℕ) :
    degreeLT K (n - d.natDegree) →ₗ[K] degreeLT K n where
  toFun s := ⟨d * s, mul_mem_degreeLT_of_natDegree_le le_rfl s.property⟩
  map_add' s₁ s₂ := Subtype.ext (by simp only [Submodule.coe_add, mul_add])
  map_smul' c s := Subtype.ext (by simp only [SetLike.val_smul, RingHom.id_apply, mul_smul_comm])

private theorem coe_mulLeftDegreeLT_apply (d : K[X]) (n : ℕ) (s : degreeLT K (n - d.natDegree)) :
    (mulLeftDegreeLT d n s : K[X]) = d * s :=
  rfl

private theorem mulLeftDegreeLT_injective {d : K[X]} (hd : d ≠ 0) (n : ℕ) :
    Function.Injective (mulLeftDegreeLT d n) := fun _ _ h ↦
  Subtype.ext (mul_left_cancel₀ hd (congrArg Subtype.val h))

/-- The range of the multiplication by `g` modulo `f` consists of the multiples of `gcd(f, g)` of
degree less than `deg f`. -/
private theorem range_mulMod [DecidableEq K] :
    LinearMap.range (mulMod hf g) = LinearMap.range (mulLeftDegreeLT (gcd f g) f.natDegree) := by
  have hd : gcd f g ≠ 0 := fun h ↦ hf ((gcd_eq_zero_iff f g).1 h).1
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    -- `h g % f = h g - f (h g / f)` is a multiple `d s` of `d = gcd(f, g)`.
    obtain ⟨s, hs⟩ : gcd f g ∣ (h : K[X]) * g % f := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact dvd_sub (dvd_mul_of_dvd_right (gcd_dvd_right f g) _)
        (dvd_mul_of_dvd_left (gcd_dvd_left f g) _)
    have hmem : gcd f g * s ∈ degreeLT K f.natDegree := hs ▸ (mulMod hf g h).property
    refine ⟨⟨s, (mul_mem_degreeLT_iff hd).1 hmem⟩, Subtype.ext ?_⟩
    rw [coe_mulLeftDegreeLT_apply, coe_mulMod_apply, hs]
  · rintro _ ⟨s, rfl⟩
    -- With `d = f x + g y`, the multiple `d s` is the image of `s y % f`.
    obtain ⟨x, y, hxy⟩ := exists_gcd_eq_mul_add_mul f g
    refine ⟨mulMod hf y ⟨s, degreeLT_mono (Nat.sub_le _ _) s.property⟩, Subtype.ext ?_⟩
    have hdvd : f ∣ (s * y % f) * g - gcd f g * s :=
      ⟨-(s * y / f * g + x * s), by
        rw [EuclideanDomain.mod_eq_sub_mul_div]
        linear_combination (-(s : K[X])) * hxy⟩
    have hdeg : (gcd f g * s).degree < f.degree := (mem_degreeLT_natDegree_iff hf).1
      (mul_mem_degreeLT_of_natDegree_le le_rfl s.property)
    rw [coe_mulMod_apply, coe_mulMod_apply, coe_mulLeftDegreeLT_apply, mod_eq_of_dvd_sub hdvd,
      (mod_eq_self_iff hf).2 hdeg]

/-- For `deg g ≤ deg f`, the Bézout matrix of `f, g` at size `deg f` is the matrix of the
multiplication by `g` modulo `f`, in the basis of monomials, times the Horner matrix of `f`. -/
private theorem bezout_eq_toMatrix_mulMod_mul_hornerMatrix (hg : g.natDegree ≤ f.natDegree) :
    bezout f g f.natDegree =
      LinearMap.toMatrix (degreeLT.basis K _) (degreeLT.basis K _) (mulMod hf g) *
        hornerMatrix f := by
  ext i j
  -- Column `j` of the Horner matrix holds the coordinates of `divX^[j + 1] f`.
  have hq : divX^[j + 1] f ∈ degreeLT K f.natDegree :=
    (mem_degreeLT_natDegree_iff hf).2 (degree_lt_degree
      ((natDegree_iterate_divX_le _ f).trans_lt (by omega)))
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (degreeLT.basis K _) (degreeLT.basis K _)
    (mulMod hf g) ⟨_, hq⟩) i
  simp only [Matrix.mulVec, dotProduct, degreeLT.basis_repr, coe_mulMod_apply] at h
  rw [bezout_apply_eq_coeff_mul_mod hg, ← h, Matrix.mul_apply]
  simp only [hornerMatrix_apply_eq_coeff_iterate_divX]

end MulMod

/-- **The rank of the Bézout matrix** (Basu–Pollack–Roy, Theorem 9.4, p. 327, for
`deg g < deg f`). If `deg g ≤ deg f`, the Bézout matrix of `f, g` at size `deg f` has rank
`deg f - deg gcd(f, g)`. -/
theorem rank_bezout [DecidableEq K] {f g : K[X]} (hg : g.natDegree ≤ f.natDegree) :
    (bezout f g f.natDegree).rank = f.natDegree - (gcd f g).natDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hd : gcd f g ≠ 0 := fun h ↦ hf ((gcd_eq_zero_iff f g).1 h).1
  rw [bezout_eq_toMatrix_mulMod_mul_hornerMatrix hf g hg,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (det_hornerMatrix_ne_zero f).isUnit,
    Matrix.rank_eq_finrank_range_toLin _ (degreeLT.basis K _) (degreeLT.basis K _),
    Matrix.toLin_toMatrix, range_mulMod, LinearMap.finrank_range_of_inj
      (mulLeftDegreeLT_injective hd _), finrank_degreeLT]

/-- **The Euclidean step for the rank of the Bézout matrix** (Basu–Pollack–Roy, Lemma 9.7,
p. 328). If `g ≠ 0` and `deg g ≤ deg f`, the rank of the Bézout matrix of `f, g` at size `deg f`
is `deg f - deg g` plus the rank of the Bézout matrix of `g, -(f % g)` at size `deg g`. -/
theorem rank_bezout_eq_add_rank_bezout_neg_mod {f g : K[X]} (hg0 : g ≠ 0)
    (hg : g.natDegree ≤ f.natDegree) :
    (bezout f g f.natDegree).rank =
      (f.natDegree - g.natDegree) + (bezout g (-(f % g)) g.natDegree).rank := by
  classical
  have hr : (-(f % g)).natDegree ≤ g.natDegree := by
    rw [natDegree_neg]
    exact natDegree_le_natDegree (degree_mod_lt f hg0).le
  -- `gcd(g, -(f % g)) = gcd(g, f % g) = gcd(f, g)`, since `f % g = f - g (f / g)`.
  have hgcd : gcd g (-(f % g)) = gcd f g := by
    rw [gcd_neg, gcd_comm f g]
    refine dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
      (dvd_gcd (gcd_dvd_left _ _) ?_) (dvd_gcd (gcd_dvd_left _ _) ?_)
    · have h := dvd_add (gcd_dvd_right g (f % g))
        (dvd_mul_of_dvd_left (gcd_dvd_left g (f % g)) (f / g))
      rwa [EuclideanDomain.mod_add_div] at h
    · rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact dvd_sub (gcd_dvd_right _ _) (dvd_mul_of_dvd_left (gcd_dvd_left _ _) _)
  have hd : (gcd f g).natDegree ≤ g.natDegree := natDegree_le_of_dvd (gcd_dvd_right f g) hg0
  rw [rank_bezout hg, rank_bezout hr, hgcd]
  omega

end Polynomial
