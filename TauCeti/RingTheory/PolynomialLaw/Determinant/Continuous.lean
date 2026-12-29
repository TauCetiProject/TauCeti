/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Mul
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Instances.Matrix
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import TauCeti.Topology.Instances.Matrix

/-!
# Continuous determinants

Let `G` be a monoid and `A` a commutative ring, each with a topology. A determinant `D` on the
monoid algebra `A[G]` is *continuous* if every coefficient of its characteristic polynomial
`g ↦ χ_D(g, X)` is a continuous function on `G`. When negation on `A` is continuous, for
instance over a topological ring, this is continuity of every characteristic coefficient
`g ↦ Λᵢ(g)`. When `A` is discrete, it is local constancy of `g ↦ χ_D(g, X)`.

Every determinant on a discrete monoid is continuous, and so is `det ∘ ρ` for a matrix
representation `ρ` continuous on `G`. Continuity is preserved by restriction along a continuous
monoid map, by direct sums, and by the twist by a continuous character.

A determinant on `A[G]` is determined, as a polynomial law, by its characteristic polynomials at
the elements of `G` (`TauCeti.Determinant.eq_of_charpoly_eq`). Hence two continuous determinants
with values in a Hausdorff ring that have the same characteristic polynomials on a dense subset
of `G` are equal. On a group the characteristic polynomial is a class function
(`TauCeti.Determinant.charpoly_of_mul_mul_inv`), so it is enough that they agree at a family of
elements whose conjugates are dense. This is the form in which
Frobenius elements, whose conjugacy classes are dense in a Galois group by Chebotarev's theorem,
determine a continuous determinant on that Galois group.

## Main declarations

* `TauCeti.Determinant.IsContinuous`: continuity of a determinant on `A[G]`, with
  `isContinuous_iff`, over a topological ring `isContinuous_iff_continuous_charCoeff`, and over a
  discrete ring `isContinuous_iff_isLocallyConstant_charpoly`.
* `TauCeti.Determinant.isContinuous_of_discreteTopology`,
  `TauCeti.Determinant.isContinuous_algHomDet`, `TauCeti.Determinant.IsContinuous.comap`,
  `TauCeti.Determinant.IsContinuous.mul`, `TauCeti.Determinant.IsContinuous.twist`: examples and
  closure properties.
* `TauCeti.Determinant.eq_of_charpoly_eq_of_dense`: continuous determinants agreeing on a dense
  subset are equal.
* `TauCeti.Determinant.eq_of_charpoly_frobenius`: continuous determinants on a group agreeing at
  a family of elements with dense conjugates are equal.
* `TauCeti.Determinant.eq_of_charpoly_frobenius_of_isLocallyConstant`: the same over a ring
  without topology, for determinants with locally constant characteristic coefficients.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §2.30 and Example 2.31](https://arxiv.org/abs/0809.0415)
* [P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), Corollary 5.1.10](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf)
-/

public section

universe u

open Polynomial

namespace TauCeti

namespace Determinant

variable {A : Type u} [CommRing A] [TopologicalSpace A] {G : Type*} [Monoid G]
  [TopologicalSpace G] {d : ℕ}

/-- A determinant on the monoid algebra `A[G]` is *continuous* if every coefficient of its
characteristic polynomial at `g ∈ G` is a continuous function of `g` (Chenevier, §2.30). -/
def IsContinuous (D : Determinant A (MonoidAlgebra A G) d) : Prop :=
  ∀ i, Continuous fun g : G ↦ (D.charpoly (MonoidAlgebra.of A G g)).coeff i

/-- Continuity of a determinant on `A[G]` unfolded: each coefficient of `g ↦ χ_D(g, X)` is
continuous. -/
theorem isContinuous_iff {D : Determinant A (MonoidAlgebra A G) d} :
    D.IsContinuous ↔ ∀ i, Continuous fun g : G ↦ (D.charpoly (MonoidAlgebra.of A G g)).coeff i :=
  Iff.rfl

/-- Every determinant on a discrete monoid is continuous. -/
theorem isContinuous_of_discreteTopology [DiscreteTopology G]
    (D : Determinant A (MonoidAlgebra A G) d) : D.IsContinuous :=
  isContinuous_iff.2 fun _ ↦ continuous_of_discreteTopology

/-- Restriction along a continuous monoid map `f : H →* G`, through `A[H] → A[G]`, preserves
continuity. -/
theorem IsContinuous.comap {D : Determinant A (MonoidAlgebra A G) d} (hD : D.IsContinuous)
    {H : Type*} [Monoid H] [TopologicalSpace H] {f : H →* G} (hf : Continuous f) :
    (D.comap (MonoidAlgebra.mapDomainAlgHom A A f)).IsContinuous :=
  isContinuous_iff.2 fun i ↦ by
    have hof (h : H) : MonoidAlgebra.mapDomainAlgHom A A f (MonoidAlgebra.of A H h) =
        MonoidAlgebra.of A G (f h) := by
      simp
    simp only [charpoly_comap, hof]
    exact (isContinuous_iff.1 hD i).comp hf

/-- When negation on `A` is continuous, in particular over a topological ring, a determinant on
`A[G]` is continuous iff each characteristic coefficient `g ↦ Λᵢ(g)` is continuous. -/
theorem isContinuous_iff_continuous_charCoeff [ContinuousNeg A]
    {D : Determinant A (MonoidAlgebra A G) d} :
    D.IsContinuous ↔ ∀ i, Continuous fun g : G ↦ D.charCoeff i (MonoidAlgebra.of A G g) := by
  -- Multiplication by a sign `(-1)ᵏ` is the identity or negation, hence continuous.
  have hsign {f : G → A} (hf : Continuous f) (k : ℕ) :
      Continuous fun g ↦ (-1 : A) ^ k * f g := by
    rcases neg_one_pow_eq_or A k with hk | hk <;> simp only [hk, one_mul, neg_one_mul]
    exacts [hf, hf.neg]
  rw [isContinuous_iff]
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · rcases le_or_gt i d with hi | hi
    · -- `Λᵢ(g) = (-1)ⁱ` times the coefficient of `X^(d - i)` in `χ(g, X)`.
      refine (hsign (h (d - i)) i).congr fun g ↦ ?_
      simp [coeff_charpoly, Nat.sub_sub_self hi, ← mul_assoc, ← mul_pow]
    · exact continuous_const.congr fun g ↦ (D.charCoeff_eq_zero hi _).symm
  · simp only [coeff_charpoly]
    split_ifs
    · exact hsign (h _) _
    · exact continuous_const

/-- Over a discrete ring, a determinant on `A[G]` is continuous if and only if its characteristic
polynomial `g ↦ χ_D(g, X)` is locally constant. -/
theorem isContinuous_iff_isLocallyConstant_charpoly [DiscreteTopology A]
    {D : Determinant A (MonoidAlgebra A G) d} :
    D.IsContinuous ↔ IsLocallyConstant fun g : G ↦ D.charpoly (MonoidAlgebra.of A G g) := by
  refine ⟨fun hD ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_, fun hD ↦
    isContinuous_iff.2 fun i ↦ (hD.comp fun p : A[X] ↦ p.coeff i).continuous⟩
  -- The coefficients of degree at most `d` are locally constant, and the others vanish.
  have hcoeff (i : ℕ) : ∀ᶠ g' in nhds g, (D.charpoly (MonoidAlgebra.of A G g')).coeff i =
      (D.charpoly (MonoidAlgebra.of A G g)).coeff i :=
    ((IsLocallyConstant.iff_continuous _).2 (isContinuous_iff.1 hD i)).eventually_eq g
  filter_upwards [(Finset.eventually_all (Finset.range (d + 1))).2 fun i _ ↦ hcoeff i]
    with g' hg'
  ext i
  rcases le_or_gt i d with hi | hi
  · exact hg' i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt ((D.charpoly_natDegree_le _).trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((D.charpoly_natDegree_le _).trans_lt hi)]

/-- The determinant `det ∘ ρ` of a matrix representation `ρ` of `A[G]` is continuous when
`g ↦ ρ g` is continuous for the entrywise topology on matrices. -/
theorem isContinuous_algHomDet [IsTopologicalRing A] {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : MonoidAlgebra A G →ₐ[A] Matrix n n A}
    (hρ : Continuous fun g : G ↦ ρ (MonoidAlgebra.of A G g)) : (algHomDet ρ).IsContinuous :=
  isContinuous_iff.2 fun i ↦ by
    simp only [charpoly_algHomDet]
    exact (Matrix.continuous_charpoly_coeff i).comp hρ

/-- The direct sum `D₁ D₂` of two continuous determinants is continuous. -/
theorem IsContinuous.mul [IsTopologicalSemiring A] {d₁ d₂ : ℕ}
    {D₁ : Determinant A (MonoidAlgebra A G) d₁} {D₂ : Determinant A (MonoidAlgebra A G) d₂}
    (hD₁ : D₁.IsContinuous) (hD₂ : D₂.IsContinuous) :
    (D₁.mul D₂).IsContinuous :=
  isContinuous_iff.2 fun i ↦ by
    simp only [charpoly_mul, coeff_mul]
    exact continuous_finsetSum _ fun p _ ↦
      (isContinuous_iff.1 hD₁ p.1).mul (isContinuous_iff.1 hD₂ p.2)

/-- The twist `D ⊗ θ` of a continuous determinant by a continuous character `θ : G →* Aˣ` is
continuous. -/
theorem IsContinuous.twist [ContinuousMul A] {D : Determinant A (MonoidAlgebra A G) d}
    (hD : D.IsContinuous) {θ : G →* Aˣ} (hθ : Continuous fun g ↦ (θ g : A)) :
    (D.twist θ).IsContinuous :=
  isContinuous_iff.2 fun j ↦ by
    -- The coefficient of `X ^ j` changes by the factor `θ(g)^(d - j)`.
    refine ((hθ.pow (d - j)).mul (isContinuous_iff.1 hD j)).congr fun g ↦ ?_
    simp only [Pi.mul_apply, Pi.pow_apply, coeff_charpoly, charCoeff_twist_of]
    split_ifs <;> ring

/-- Two continuous determinants on `A[G]`, with `A` Hausdorff, whose characteristic polynomials
agree on a dense subset of `G` are equal as polynomial laws (Chenevier, Example 2.31). -/
theorem eq_of_charpoly_eq_of_dense [T2Space A] (D E : Determinant A (MonoidAlgebra A G) d)
    (hD : D.IsContinuous) (hE : E.IsContinuous) {s : Set G} (hs : Dense s)
    (h : ∀ g ∈ s, D.charpoly (MonoidAlgebra.of A G g) = E.charpoly (MonoidAlgebra.of A G g)) :
    D = E :=
  D.eq_of_charpoly_eq E fun g ↦ by
    ext i
    exact congrFun ((isContinuous_iff.1 hD i).ext_on hs (isContinuous_iff.1 hE i)
      fun g hg ↦ by simp only [h g hg]) g

/-- **Uniqueness from Frobenius density.** Two continuous determinants on a group `G`, with values
in a Hausdorff ring, whose characteristic polynomials agree at every `Frob v` are equal, provided
the conjugates of the elements `Frob v` are dense in `G`. No compactness of `G` is needed
(Scholze, Corollary 5.1.10). -/
theorem eq_of_charpoly_frobenius {G V : Type*} [Group G] [TopologicalSpace G] [T2Space A]
    (Frob : V → G) (hdense : Dense {g : G | ∃ v h, g = h * Frob v * h⁻¹})
    (D E : Determinant A (MonoidAlgebra A G) d) (hD : D.IsContinuous) (hE : E.IsContinuous)
    (h : ∀ v, D.charpoly (MonoidAlgebra.of A G (Frob v)) =
      E.charpoly (MonoidAlgebra.of A G (Frob v))) :
    D = E := by
  refine D.eq_of_charpoly_eq_of_dense E hD hE hdense ?_
  rintro _ ⟨v, k, rfl⟩
  rw [charpoly_of_mul_mul_inv, charpoly_of_mul_mul_inv, h]

/-- **Uniqueness from Frobenius density over a discrete ring.** Two determinants on a group `G`,
with values in a ring `B` carrying no topology, whose characteristic coefficients are locally
constant functions on `G` and whose characteristic polynomials agree at every `Frob v` are equal,
provided the conjugates of the elements `Frob v` are dense in `G`. -/
theorem eq_of_charpoly_frobenius_of_isLocallyConstant {B G V : Type*} [CommRing B] [Group G]
    [TopologicalSpace G] (Frob : V → G) (hdense : Dense {g : G | ∃ v h, g = h * Frob v * h⁻¹})
    (D E : Determinant B (MonoidAlgebra B G) d)
    (hD : ∀ i, IsLocallyConstant fun g : G ↦ (D.charpoly (MonoidAlgebra.of B G g)).coeff i)
    (hE : ∀ i, IsLocallyConstant fun g : G ↦ (E.charpoly (MonoidAlgebra.of B G g)).coeff i)
    (h : ∀ v, D.charpoly (MonoidAlgebra.of B G (Frob v)) =
      E.charpoly (MonoidAlgebra.of B G (Frob v))) :
    D = E := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  exact eq_of_charpoly_frobenius Frob hdense D E (fun i ↦ (hD i).continuous)
    (fun i ↦ (hE i).continuous) h

end Determinant

end TauCeti
