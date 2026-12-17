/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Deviation
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Pow
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Abelianization
public import TauCeti.Topology.Algebra.Group.Profinite.Free.DegreeOneForm
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Graded
import TauCeti.Topology.Algebra.Group.Profinite.Hopfian

/-!
# Basis modifications of a free pro-`p` group and the maps `δ`

Let `F = freeProP p X` be the free pro-`p` group on a finite linearly ordered type `X`, with
canonical generators `x_i = freeProP.of i`, and let `λ_k = λ_k(F)` be its lower `p`-series. A
family `w : X → λ_m(F)` defines the **basis modification** `θ_w : F → F`, `x_i ↦ x_i * w_i`
(`TauCeti.freeProP.basisModification`). It is congruent to the identity modulo `λ_m`, so for a
relator `r ∈ λ_1(F)` it moves `r` inside its coset by the element `r⁻¹ * θ_w r ∈ λ_{m+1}(F)`,
whose class in `gr_{m+1}(F)` is the graded deviation `D_1 ρ` of `θ_w` (`TauCeti.gradedDeviation`)
on the class `ρ ∈ gr_1(F)` of `r`.

For `m ≥ 1` that class is given by the **basis-modification map**
`δ = TauCeti.freeProP.basisModificationDelta`: writing `ρ` in the standard basis
`TauCeti.freeProP.degreeOneBasis` as `ρ = Σ_i c_i π ξ_i + Σ_{i<k} a_{ik} [ξ_i, ξ_k]`, where
`ξ_i ∈ gr_0(F)` is the class of `x_i`, and writing `ω_i ∈ gr_m(F)` for the class of `w_i`, the
class of `r⁻¹ * θ_w r` in `gr_{m+1}(F)` is

  `δ(ω) = Σ_i c_i (π ω_i + (p choose 2) • [ω_i, ξ_i])
          + Σ_{i<k} a_{ik} ([ω_i, ξ_k] - [ω_k, ξ_i])`,

an `𝔽_p`-linear function of the classes `ω_i` alone, and `𝔽_p`-linear in `ρ` as well. The bracket
part is the derivative of the commutator part of `ρ` in the direction `ω`, and for odd `p` the
`p`-power part contributes `Σ_i c_i π ω_i`. For `p = 2` the `p`-power part contributes in addition
the brackets `Σ_i c_i [ω_i, ξ_i]`: the square of `x_i * w_i` is `x_i ^ 2 * w_i ^ 2 * ⁅w_i, x_i⁆`
up to `λ_{m+2}(F)`, and the commutator `⁅w_i, x_i⁆` lies in `λ_{m+1}(F)` and may have a nonzero
class in `gr_{m+1}(F)`. That term is the trace, in every degree, of the failure of additivity of
`π` on `gr_0(F)` at `p = 2`.

At level `m = 0`, where `θ_w` is an arbitrary continuous endomorphism of `F`, the class of
`r⁻¹ * θ_w r` in `gr_1(F)` is still a function of the classes `ω_i ∈ gr_0(F)` alone, but a
quadratic one; that map and its polarization identity are in
`TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.LevelZero`.

For `p = 2` the normal-form arguments compare `gr_j(F)` with the image of `δ` enlarged by the
span in `gr_j(F)` of the iterated `p`-powers `π^j ξ_i` over a set `S` of generators
(`TauCeti.freeProP.gradedPowIterSpan`). The **tail** `T_j(ρ)`
(`TauCeti.freeProP.basisModificationTail`) is the instance at the generators whose coefficient
`c_i` in `ρ` vanishes, which are the generators contributing no `π`-term to `δ`. For the dyadic
relator `x₁² x₂^{2^f} ⁅x₂, x₃⁆ ⋯` with `f ≥ 2` these are `x₂, …, x_n`; for the even-rank relator
`x₁^{2+α} ⁅x₁, x₂⁆ x₃^{2^f} ⋯` the right index set is instead the complement of `x₂`, which is not
a tail.

Collecting the brackets of `δ` by their degree-`m` entry gives the **partial derivatives**
`∂_i ρ ∈ gr_0(F)` (`TauCeti.freeProP.degreeOneDeriv`), the `i`-th row of the matrix
`(a_{ik})` completed skew-symmetrically with diagonal `(p choose 2) c_i`, and the formula
`δ_ρ(ω) = π (Σ_i c_i ω_i) + Σ_i [ω_i, ∂_i ρ]`. The image of `δ_ρ` is then computed under the
hypothesis that the derivatives `∂_i ρ` span `gr_0(F)`, which is the nondegeneracy of the form
`(a_{ik})` completed with that diagonal, and holds for every Demushkin relator in normal form: the
coordinates of `∂_i ρ` in the basis of generator classes form the `i`-th row of the matrix of the
degree-one form `TauCeti.freeProP.degreeOneForm ρ` in the dual basis of the generators, so the
derivatives span exactly when that form is nondegenerate.
The resulting image and span theorems are in
`TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.Range`.

## Main definitions

* `TauCeti.freeProP.basisModification`: the endomorphism `θ_w : F → F`, `x_i ↦ x_i * w_i`.
* `TauCeti.freeProP.basisModificationEquiv`: for `m ≥ 1` and finite `X`, the same map as a
  continuous automorphism of `F`.
* `TauCeti.freeProP.basisModificationDelta`: for `m ≥ 1`, the `𝔽_p`-bilinear map
  `δ : gr_1(F) → gr_m(F)^X → gr_{m+1}(F)`, `(ρ, ω) ↦ δ_ρ(ω)`.
* `TauCeti.freeProP.basisModificationTail`: the tail `T_j(ρ) ≤ gr_j(F)`, the span
  `TauCeti.freeProP.gradedPowIterSpan` of the `π^j ξ_i` with `c_i = 0`.
* `TauCeti.freeProP.degreeOneDeriv`: the partial derivative `∂_i : gr_1(F) →ₗ[𝔽_p] gr_0(F)`.

## Main results

* `TauCeti.freeProP.inv_mul_basisModification_mem_pLowerCentralSeries`: `θ_w` is congruent to the
  identity modulo `λ_m(F)`.
* `TauCeti.freeProP.toAdd_exponentSum_basisModification`: the exponent vector of `θ_w g` is
  `Σ_i (exponentSum g)_i • (e_i + exponentSum w_i)`.
* `TauCeti.freeProP.exponentSum_basisModification`: `θ_w` preserves the exponent vector of `g`
  when `w_i` lies in the closed commutator subgroup at every generator carrying a nonzero exponent
  of `g`.
* `TauCeti.freeProP.gradedDeviation_basisModification`,
  `TauCeti.freeProP.gradedMk_inv_mul_basisModification`: the class of `r⁻¹ * θ_w r` in
  `gr_{m+1}(F)` is `δ(ω)`; in particular it depends only on the classes `ω_i`.
* `TauCeti.freeProP.finrank_basisModificationTail`: `dim T_j(ρ)` is the number of indices `i`
  with `c_i = 0`.
* `TauCeti.freeProP.basisModificationTail_succ`: `π` carries `T_j(ρ)` onto `T_{j+1}(ρ)` for
  `j ≥ 1`.
* `TauCeti.freeProP.basisModificationDelta_eq_gradedPow_add_sum`,
  `TauCeti.freeProP.gradedPow_basisModificationDelta`:
  `δ_ρ(ω) = π (Σ_i c_i ω_i) + Σ_i [ω_i, ∂_i ρ]`, and `π (δ_ρ(ω)) = δ_ρ(π ω)`.
* `TauCeti.freeProP.exists_basisModificationDelta_smul_eq`,
  `TauCeti.freeProP.basisModificationDelta_smul_eq_gradedBracket_of_eq_zero`: on a family `b • v`
  proportional to one class, `δ_ρ(b • v) = c • π v + [v, y]` for `y` in the span of the
  derivatives, and `δ_ρ(b • v) = [v, Σ_i b_i • ∂_i ρ]` when `b` vanishes at the only generator
  carrying a `p`-power coefficient.
* `TauCeti.freeProP.degreeZeroBasis_repr_degreeOneDeriv`,
  `TauCeti.freeProP.span_range_degreeOneDeriv_eq_top_iff_nondegenerate_degreeOneForm`: the
  coordinates of `∂_i ρ` are the `i`-th row of the matrix of the degree-one form of `ρ`, so the
  derivatives span `gr_0(F)` exactly when that form is nondegenerate.

## References

* J. Labute, *Classification of Demushkin groups*, Canadian J. Math. 19 (1967), §3,
  Proposition 5 and the proof of Theorem 3.
-/

public section

namespace TauCeti.freeProP

open Subgroup Submodule
open scoped commutatorElement

universe u

variable {p : ℕ} {X : Type u} {m : ℕ}

/-! ### The basis modification `x_i ↦ x_i * w_i` -/

/-- **The basis modification** `θ_w : F → F`, `x_i ↦ x_i * w_i`, of the free pro-`p` group
`F = freeProP p X` by a family `w : X → λ_m(F)`. It is congruent to the identity modulo `λ_m(F)`
(`TauCeti.freeProP.inv_mul_basisModification_mem_pLowerCentralSeries`). -/
noncomputable def basisModification (w : X → pLowerCentralSeries p (freeProP p X) m) :
    freeProP p X →ₜ* freeProP p X :=
  lift (isProP_freeProP p X) fun i ↦ of i * (w i : freeProP p X)

@[simp]
theorem basisModification_of (w : X → pLowerCentralSeries p (freeProP p X) m) (i : X) :
    basisModification w (of i) = of i * (w i : freeProP p X) :=
  lift_of _ _ i

/-- **Every continuous endomorphism of `F` is a basis modification** at level `0`, by the family
`x_i⁻¹ * φ(x_i)`. -/
theorem eq_basisModification (φ : freeProP p X →ₜ* freeProP p X) :
    φ = basisModification fun i ↦
      (⟨(of i)⁻¹ * φ (of i), mem_pLowerCentralSeries_zero p _⟩ :
        pLowerCentralSeries p (freeProP p X) 0) :=
  hom_ext fun i ↦ by rw [basisModification_of, mul_inv_cancel_left]

/-- **The basis modification is congruent to the identity modulo `λ_m(F)`.** -/
theorem inv_mul_basisModification_mem_pLowerCentralSeries
    (w : X → pLowerCentralSeries p (freeProP p X) m) (g : freeProP p X) :
    g⁻¹ * basisModification w g ∈ pLowerCentralSeries p (freeProP p X) m := by
  -- The quotient by the closed subgroup `λ_m(F)` is Hausdorff, so two continuous homomorphisms
  -- into it agreeing on the generators are equal.
  have h : (⟨QuotientGroup.mk' (pLowerCentralSeries p (freeProP p X) m),
        QuotientGroup.continuous_mk⟩ : freeProP p X →ₜ* _).comp (basisModification w) =
      ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ :=
    hom_ext fun i ↦ by
      rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, basisModification_of]
      exact QuotientGroup.mk_mul_of_mem _ (w i).property
  have hg : ((basisModification w g : freeProP p X) :
      freeProP p X ⧸ pLowerCentralSeries p (freeProP p X) m) = g :=
    DFunLike.congr_fun h g
  exact QuotientGroup.eq.mp hg.symm

/-! ### The basis modification as an automorphism -/

section Equiv

variable [Fact p.Prime] [Finite X]

/-- **The basis modification `x_i ↦ x_i * w_i` by elements of `λ_m(F)`, `m ≥ 1`, as a continuous
automorphism** of the free pro-`p` group of finite rank `F`: the endomorphism `θ_w` is congruent to
the identity modulo `λ_1(F) = Φ(F)`, hence surjective by Burnside's criterion, hence bijective by
the Hopf property. Its underlying map is `θ_w`
(`TauCeti.freeProP.basisModificationEquiv_apply`). -/
noncomputable def basisModificationEquiv (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) : freeProP p X ≃ₜ* freeProP p X :=
  (isTopologicallyFinitelyGenerated_freeProP p X).continuousMulEquivOfSurjective
    (f := (basisModification w).toMonoidHom) (basisModification w).continuous
    ((isProP_freeProP p X).surjective_of_forall_inv_mul_mem_pLowerCentralSeries_one
      (basisModification w).continuous fun g ↦
        pLowerCentralSeries_antitone hm (inv_mul_basisModification_mem_pLowerCentralSeries w g))

@[simp]
theorem basisModificationEquiv_apply (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) (g : freeProP p X) :
    basisModificationEquiv hm w g = basisModification w g :=
  IsTopologicallyFinitelyGenerated.continuousMulEquivOfSurjective_apply _ _ _ g

/-- The inverse of the basis modification preserves every term of the lower `p`-series. -/
theorem basisModificationEquiv_symm_mem_pLowerCentralSeries (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) {k : ℕ} {g : freeProP p X}
    (hg : g ∈ pLowerCentralSeries p (freeProP p X) k) :
    (basisModificationEquiv hm w).symm g ∈ pLowerCentralSeries p (freeProP p X) k :=
  MonoidHom.map_pLowerCentralSeries_le
    ((basisModificationEquiv hm w).symm).toContinuousMonoidHom.toMonoidHom
    ((basisModificationEquiv hm w).symm).toContinuousMonoidHom.continuous k
    ⟨g, hg, rfl⟩

/-- **The inverse of the basis modification does not move the class of a relator in `gr_1(F)`**:
`θ_w⁻¹(r) ≡ r mod λ_2(F)` for `r ∈ λ_1(F)`, since `θ_w` is congruent to the identity modulo
`λ_1(F)` and hence to the identity modulo `λ_2(F)` on `λ_1(F)`. -/
theorem gradedMk_basisModificationEquiv_symm (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) (r : pLowerCentralSeries p (freeProP p X) 1) :
    gradedMk p (freeProP p X) 1 ⟨(basisModificationEquiv hm w).symm r,
        basisModificationEquiv_symm_mem_pLowerCentralSeries hm w r.property⟩ =
      gradedMk p (freeProP p X) 1 r := by
  rw [gradedMk_eq_gradedMk_iff]
  refine QuotientGroup.eq.2 ?_
  have h : (r : freeProP p X)⁻¹ * basisModification w r ∈
      pLowerCentralSeries p (freeProP p X) 2 :=
    pLowerCentralSeries_antitone (by omega) (inv_mul_apply_mem_pLowerCentralSeries
      (basisModification w).toMonoidHom (basisModification w).continuous
      (inv_mul_basisModification_mem_pLowerCentralSeries w) r.property)
  have h' : ((basisModificationEquiv hm w).symm r)⁻¹ * r =
      (basisModificationEquiv hm w).symm ((r : freeProP p X)⁻¹ * basisModification w r) := by
    rw [map_mul, map_inv, ← basisModificationEquiv_apply hm w,
      (basisModificationEquiv hm w).symm_apply_apply]
  rw [h']
  exact basisModificationEquiv_symm_mem_pLowerCentralSeries hm w h

end Equiv

/-- **The deviation of the basis modification on a generator class** is the class of the
modification: `D_0 ξ_i = ω_i` in `gr_m(F)`, where `ξ_i` and `ω_i` are the classes of `x_i` and
`w_i`. -/
theorem gradedDeviation_basisModification_gradedMkZero_of
    (w : X → pLowerCentralSeries p (freeProP p X) m) (i : X) :
    gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
        (inv_mul_basisModification_mem_pLowerCentralSeries w) 0
        (gradedMkZero p (freeProP p X) (of i)) =
      gradedMk p (freeProP p X) m (w i) := by
  rw [gradedDeviation_gradedMkZero]
  congr 1
  exact Subtype.ext (by simp)

section ExponentSum

variable [Fact p.Prime]

/-- **The exponent vector of a basis modification.** For `u = exponentSum g`, the exponent vector
of `θ_w g` is `Σ_i u_i • (e_i + exponentSum w_i)`: the generator `x_i` contributes `e_i` and its
correction `w_i` contributes `exponentSum w_i`, each `u_i` times. -/
@[simp]
theorem toAdd_exponentSum_basisModification [Fintype X] [DecidableEq X]
    (w : X → pLowerCentralSeries p (freeProP p X) m) (g : freeProP p X) :
    (exponentSum p X (basisModification w g)).toAdd =
      ∑ x, (exponentSum p X g).toAdd x • (Pi.single x 1 + (exponentSum p X (w x)).toAdd) := by
  have h := apply_eq_prod_padicPow_exponentSum p X (isProP_multiplicative_pi_padicInt p X)
    ((exponentSum p X).comp (basisModification w)) g
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply] at h
  rw [h, toAdd_prod]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Function.comp_apply, basisModification_of, map_mul, exponentSum_of,
    ← ofAdd_toAdd (exponentSum p X (w x)), ← ofAdd_add, IsProP.padicPow_ofAdd_pi, toAdd_ofAdd,
    toAdd_ofAdd]

/-- **A basis modification lying in the closed commutator subgroup at every generator carrying
a nonzero exponent preserves the exponent vector**: if `w_i ∈ closure [F, F]` for every `i` with
`(exponentSum g)_i ≠ 0`, then `exponentSum (θ_w g) = exponentSum g`. -/
@[simp]
theorem exponentSum_basisModification [Finite X] (w : X → pLowerCentralSeries p (freeProP p X) m)
    {g : freeProP p X} (hw : ∀ i, (exponentSum p X g).toAdd i ≠ 0 →
      (w i : freeProP p X) ∈ (commutator (freeProP p X)).topologicalClosure) :
    exponentSum p X (basisModification w g) = exponentSum p X g := by
  cases nonempty_fintype X
  classical
  refine Multiplicative.toAdd.injective ?_
  -- Every correction term `exponentSum w_i` of `toAdd_exponentSum_basisModification` vanishes
  -- where it is weighted by a nonzero exponent.
  rw [toAdd_exponentSum_basisModification]
  conv_rhs => rw [← Finset.univ_sum_single (exponentSum p X g).toAdd]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (exponentSum p X g).toAdd x = 0
  · rw [hx, zero_smul, Pi.single_zero]
  · rw [(exponentSum_eq_one_iff p X _).mpr (hw x hx), toAdd_one, add_zero, ← Pi.single_smul,
      smul_eq_mul, mul_one]

/-- **A continuous endomorphism moving each generator carrying a nonzero exponent by an element of
the closed commutator subgroup preserves the exponent vector**: if `x_i⁻¹ * φ(x_i) ∈ closure [F, F]`
for every `i` with `(exponentSum g)_i ≠ 0`, then `exponentSum (φ g) = exponentSum g`. -/
theorem exponentSum_apply_eq_of_forall_inv_mul_apply_mem [Finite X]
    (φ : freeProP p X →ₜ* freeProP p X) {g : freeProP p X}
    (hφ : ∀ i, (exponentSum p X g).toAdd i ≠ 0 →
      (of i)⁻¹ * φ (of i) ∈ (commutator (freeProP p X)).topologicalClosure) :
    exponentSum p X (φ g) = exponentSum p X g := by
  rw [congrArg (exponentSum p X) (DFunLike.congr_fun (eq_basisModification φ) g)]
  exact exponentSum_basisModification _ hφ

end ExponentSum

/-! ### The maps `δ` -/

section Delta

variable [Fact p.Prime] [LinearOrder X]

section

variable [Finite X]

variable (p X) in
/-- **The basis-modification map `δ`**, for `m ≥ 1`: the `𝔽_p`-bilinear map
`gr_1(F) → gr_m(F)^X → gr_{m+1}(F)` sending a class `ρ ∈ gr_1(F)` and a family `v` to

  `δ_ρ(v) = Σ_i c_i (π v_i + (p choose 2) • [v_i, ξ_i]) + Σ_{i<k} a_{ik} ([v_i, ξ_k] - [v_k, ξ_i])`

where `c_i` and `a_{ik}` are the coordinates of `ρ` in the standard basis
`TauCeti.freeProP.degreeOneBasis` of `gr_1(F)`, that is
`ρ = Σ_i c_i π ξ_i + Σ_{i<k} a_{ik} [ξ_i, ξ_k]` with `ξ_i ∈ gr_0(F)` the class of `x_i`. It is
defined by its values on that basis
(`TauCeti.freeProP.basisModificationDelta_degreeOneBasis_inl`,
`TauCeti.freeProP.basisModificationDelta_degreeOneBasis_inr`), and its value at a general `ρ` is
`TauCeti.freeProP.basisModificationDelta_apply`. For a relator `r ∈ λ_1(F)` with class `ρ`, and
`w : X → λ_m(F)` with classes `v_i = ω_i`, `δ_ρ(v)` is the class in `gr_{m+1}(F)` of
`r⁻¹ * θ_w r`, the amount by which the basis modification `θ_w` moves `r`
(`TauCeti.freeProP.gradedMk_inv_mul_basisModification`). -/
noncomputable def basisModificationDelta (hm : 1 ≤ m) :
    gradedPiece p (freeProP p X) 1 →ₗ[ZMod p]
      (X → gradedPiece p (freeProP p X) m) →ₗ[ZMod p] gradedPiece p (freeProP p X) (m + 1) :=
  (degreeOneBasis p X).constr (ZMod p) <| Sum.elim
    (fun i ↦ ((gradedPowAddMonoidHom p (freeProP p X) hm).toZModLinearMap p +
        p.choose 2 • (gradedBracketLinear p (freeProP p X) m 0).flip
          (gradedMkZero p (freeProP p X) (of i))) ∘ₗ
      LinearMap.proj i)
    fun ij ↦ (gradedBracketLinear p (freeProP p X) m 0).flip
        (gradedMkZero p (freeProP p X) (of ij.val.2)) ∘ₗ LinearMap.proj ij.val.1 -
      (gradedBracketLinear p (freeProP p X) m 0).flip
        (gradedMkZero p (freeProP p X) (of ij.val.1)) ∘ₗ LinearMap.proj ij.val.2

/-- **The value of `δ` on a `p`-power basis vector**:
`δ_{π ξ_i}(v) = π v_i + (p choose 2) • [v_i, ξ_i]`. -/
theorem basisModificationDelta_degreeOneBasis_inl (hm : 1 ≤ m) (i : X)
    (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm (degreeOneBasis p X (Sum.inl i)) v =
      gradedPow p (freeProP p X) m (v i) +
        p.choose 2 • gradedBracket p (freeProP p X) m 0 (v i)
          (gradedMkZero p (freeProP p X) (of i)) := by
  rw [basisModificationDelta, Module.Basis.constr_basis]
  simp

/-- **The value of `δ` on a bracket basis vector**:
`δ_{[ξ_i, ξ_k]}(v) = [v_i, ξ_k] - [v_k, ξ_i]`. -/
theorem basisModificationDelta_degreeOneBasis_inr (hm : 1 ≤ m)
    (ij : {ij : X × X // ij.1 < ij.2}) (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm (degreeOneBasis p X (Sum.inr ij)) v =
      gradedBracket p (freeProP p X) m 0 (v ij.val.1) (gradedMkZero p (freeProP p X)
          (of ij.val.2)) -
        gradedBracket p (freeProP p X) m 0 (v ij.val.2)
          (gradedMkZero p (freeProP p X) (of ij.val.1)) := by
  rw [basisModificationDelta, Module.Basis.constr_basis]
  simp

end

/-- **The value of `δ`**: with `ρ = Σ_i c_i π ξ_i + Σ_{i<k} a_{ik} [ξ_i, ξ_k]`,
`δ_ρ(v) = Σ_i c_i (π v_i + (p choose 2) • [v_i, ξ_i]) + Σ_{i<k} a_{ik} ([v_i, ξ_k] - [v_k, ξ_i])`.
-/
theorem basisModificationDelta_apply [Fintype X] (hm : 1 ≤ m) (ρ : gradedPiece p (freeProP p X) 1)
    (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ v =
      ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) •
          (gradedPow p (freeProP p X) m (v i) +
            p.choose 2 • gradedBracket p (freeProP p X) m 0 (v i)
              (gradedMkZero p (freeProP p X) (of i))) +
        ∑ ij : {ij : X × X // ij.1 < ij.2}, (degreeOneBasis p X).repr ρ (Sum.inr ij) •
          (gradedBracket p (freeProP p X) m 0 (v ij.val.1)
              (gradedMkZero p (freeProP p X) (of ij.val.2)) -
            gradedBracket p (freeProP p X) m 0 (v ij.val.2)
              (gradedMkZero p (freeProP p X) (of ij.val.1))) := by
  conv_lhs => rw [← (degreeOneBasis p X).sum_repr ρ]
  simp only [Fintype.sum_sum_type, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, basisModificationDelta_degreeOneBasis_inl,
    basisModificationDelta_degreeOneBasis_inr]

variable [Finite X] in
/-- **The class of the moved relator is `δ_ρ(ω)`.** For `m ≥ 1`, `w : X → λ_m(F)` and
`ρ ∈ gr_1(F)`, the graded deviation of the basis modification `θ_w` on `ρ` is `δ_ρ(ω)`, where
`ω_i ∈ gr_m(F)` is the class of `w_i`. -/
theorem gradedDeviation_basisModification (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) (ρ : gradedPiece p (freeProP p X) 1) :
    gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
        (inv_mul_basisModification_mem_pLowerCentralSeries w) 1 ρ =
      basisModificationDelta p X hm ρ fun i ↦ gradedMk p (freeProP p X) m (w i) := by
  -- Both sides are linear in `ρ`, and they agree on the standard basis of `gr_1(F)` by the
  -- Leibniz rule and the `π`-compatibility of the deviation.
  have key : (gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
      (inv_mul_basisModification_mem_pLowerCentralSeries w) 1).toZModLinearMap p =
        (basisModificationDelta p X hm).flip fun i ↦ gradedMk p (freeProP p X) m (w i) := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    rw [LinearMap.flip_apply, AddMonoidHom.coe_toZModLinearMap]
    rcases b with i | ij
    · rw [basisModificationDelta_degreeOneBasis_inl, degreeOneBasis_apply, degreeOneFamily_inl,
        gradedDeviation_gradedPow_zero, gradedDeviation_basisModification_gradedMkZero_of]
    · rw [basisModificationDelta_degreeOneBasis_inr, degreeOneBasis_apply, degreeOneFamily_inr,
        gradedDeviation_gradedBracket_zero _ _ _ hm,
        gradedDeviation_basisModification_gradedMkZero_of,
        gradedDeviation_basisModification_gradedMkZero_of]
  exact LinearMap.congr_fun key ρ

variable [Finite X] in
/-- **The basis modification `θ_w` moves a relator `r ∈ λ_1(F)` by `δ_ρ(ω)`**: the class in
`gr_{m+1}(F)` of `r⁻¹ * θ_w r` is `δ_ρ(ω)`, for `m ≥ 1`, where `ρ ∈ gr_1(F)` is the class of `r`
and `ω_i ∈ gr_m(F)` the class of `w_i`. In particular that class depends only on the classes
`ω_i` of the modifications. -/
@[simp]
theorem gradedMk_inv_mul_basisModification (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m)
    (r : pLowerCentralSeries p (freeProP p X) 1) :
    gradedMk p (freeProP p X) (m + 1) ⟨(r : freeProP p X)⁻¹ * basisModification w r,
        inv_mul_apply_mem_pLowerCentralSeries (basisModification w).toMonoidHom
          (basisModification w).continuous
          (inv_mul_basisModification_mem_pLowerCentralSeries w) r.property⟩ =
      basisModificationDelta p X hm (gradedMk p (freeProP p X) 1 r)
        fun i ↦ gradedMk p (freeProP p X) m (w i) := by
  have h := gradedDeviation_basisModification hm w (gradedMk p (freeProP p X) 1 r)
  rwa [gradedDeviation_gradedMk] at h

end Delta

/-! ### The partial derivatives `∂_i` -/

section Deriv

variable [Fact p.Prime] [LinearOrder X]

section

variable [Finite X]

variable (p X) in
/-- **The partial derivative `∂_i`** of a class in `gr_1(F)`: the `𝔽_p`-linear map
`gr_1(F) → gr_0(F)` given on the standard basis `TauCeti.freeProP.degreeOneBasis` by
`∂_i (π ξ_i) = (p choose 2) • ξ_i`, `∂_i (π ξ_j) = 0` for `j ≠ i`, `∂_i [ξ_i, ξ_k] = ξ_k`,
`∂_i [ξ_j, ξ_i] = -ξ_j` and `∂_i [ξ_j, ξ_k] = 0` when `i ∉ {j, k}`. For
`ρ = Σ_i c_i π ξ_i + Σ_{j<k} a_{jk} [ξ_j, ξ_k]` this is
`∂_i ρ = (p choose 2) c_i • ξ_i + Σ_{k>i} a_{ik} ξ_k - Σ_{j<i} a_{ji} ξ_j`, the `i`-th row of the
matrix of the form `(a_{jk})` completed skew-symmetrically, with diagonal `(p choose 2) c_i`,
read as a vector of `gr_0(F)`. The bracket terms of the basis-modification map are
`Σ_i [v_i, ∂_i ρ]` (`TauCeti.freeProP.basisModificationDelta_eq_gradedPow_add_sum`). -/
noncomputable def degreeOneDeriv (i : X) :
    gradedPiece p (freeProP p X) 1 →ₗ[ZMod p] gradedPiece p (freeProP p X) 0 :=
  (degreeOneBasis p X).constr (ZMod p) <| Sum.elim
    (fun j ↦ if j = i then p.choose 2 • gradedMkZero p (freeProP p X) (of i) else 0)
    fun jk ↦ (if jk.val.1 = i then gradedMkZero p (freeProP p X) (of jk.val.2) else 0) -
      if jk.val.2 = i then gradedMkZero p (freeProP p X) (of jk.val.1) else 0

/-- `∂_i` on the `p`-power basis vectors: `∂_i (π ξ_i) = (p choose 2) • ξ_i` and `∂_i (π ξ_j) = 0`
for `j ≠ i`. -/
theorem degreeOneDeriv_degreeOneBasis_inl (i j : X) :
    degreeOneDeriv p X i (degreeOneBasis p X (Sum.inl j)) =
      if j = i then p.choose 2 • gradedMkZero p (freeProP p X) (of i) else 0 := by
  rw [degreeOneDeriv, Module.Basis.constr_basis, Sum.elim_inl]

/-- `∂_i` on the bracket basis vectors: `∂_i [ξ_j, ξ_k] = ξ_k` if `j = i`, `-ξ_j` if `k = i`, and
`0` otherwise, for `j < k`. -/
theorem degreeOneDeriv_degreeOneBasis_inr (i : X) (jk : {ij : X × X // ij.1 < ij.2}) :
    degreeOneDeriv p X i (degreeOneBasis p X (Sum.inr jk)) =
      (if jk.val.1 = i then gradedMkZero p (freeProP p X) (of jk.val.2) else 0) -
        if jk.val.2 = i then gradedMkZero p (freeProP p X) (of jk.val.1) else 0 := by
  rw [degreeOneDeriv, Module.Basis.constr_basis, Sum.elim_inr]

/-- `∂_i (π ξ_i) = (p choose 2) • ξ_i`. -/
theorem degreeOneDeriv_gradedPow_gradedMkZero_of_self (i : X) :
    degreeOneDeriv p X i (gradedPow p (freeProP p X) 0 (gradedMkZero p (freeProP p X) (of i))) =
      p.choose 2 • gradedMkZero p (freeProP p X) (of i) := by
  have h := degreeOneDeriv_degreeOneBasis_inl (p := p) i i
  rwa [degreeOneBasis_apply, degreeOneFamily_inl, ite_eq_left rfl] at h

/-- `∂_i (π ξ_j) = 0` for `j ≠ i`. -/
theorem degreeOneDeriv_gradedPow_gradedMkZero_of_of_ne {i j : X} (hji : j ≠ i) :
    degreeOneDeriv p X i (gradedPow p (freeProP p X) 0 (gradedMkZero p (freeProP p X) (of j))) =
      0 := by
  have h := degreeOneDeriv_degreeOneBasis_inl (p := p) i j
  rwa [degreeOneBasis_apply, degreeOneFamily_inl, ite_eq_right hji] at h

/-- The derivative of a bracket of generator classes, in either order. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero (i j k : X) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of j)) (gradedMkZero p (freeProP p X) (of k))) =
      (if j = i then gradedMkZero p (freeProP p X) (of k) else 0) -
        (if k = i then gradedMkZero p (freeProP p X) (of j) else 0) := by
  have h (a b : X) (hab : a < b) := degreeOneDeriv_degreeOneBasis_inr (p := p) i ⟨(a, b), hab⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · simpa only [degreeOneBasis_apply, degreeOneFamily_inr] using h j k hjk
  · rw [gradedBracket_self, map_zero, sub_self]
  · have hs := gradedCast_gradedBracket_swap (gradedMkZero p (freeProP p X) (of k))
      (gradedMkZero p (freeProP p X) (of j))
    rw [gradedCast_rfl] at hs
    rw [hs, map_neg, neg_eq_iff_eq_neg, neg_sub]
    simpa only [degreeOneBasis_apply, degreeOneFamily_inr] using h k j hkj

/-- `∂_i [ξ_i, ξ_k] = ξ_k` for `i ≠ k`. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero_of_left {i k : X} (hik : i ≠ k) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of i)) (gradedMkZero p (freeProP p X) (of k))) =
      gradedMkZero p (freeProP p X) (of k) := by
  rw [degreeOneDeriv_gradedBracket_gradedMkZero,
    ite_eq_left rfl, ite_eq_right hik.symm, sub_zero]

/-- `∂_i [ξ_j, ξ_i] = -ξ_j` for `j ≠ i`. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero_of_right {i j : X} (hji : j ≠ i) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of j)) (gradedMkZero p (freeProP p X) (of i))) =
      -gradedMkZero p (freeProP p X) (of j) := by
  rw [degreeOneDeriv_gradedBracket_gradedMkZero,
    ite_eq_right hji, ite_eq_left rfl, zero_sub]

/-- `∂_i [ξ_j, ξ_k] = 0` for `i ∉ {j, k}`. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero_of_of_ne {i j k : X} (hj : j ≠ i)
    (hk : k ≠ i) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of j)) (gradedMkZero p (freeProP p X) (of k))) = 0 := by
  rw [degreeOneDeriv_gradedBracket_gradedMkZero,
    ite_eq_right hj, ite_eq_right hk, sub_zero]

/-- **A class with spanning derivatives, in rank two.** In `F = freeProP p (Fin 2)` the
derivatives of the bracket class `[ξ_0, ξ_1]` are `∂_0 = ξ_1` and `∂_1 = -ξ_0`, which span
`gr_0(F)`. This is the class of the surface relation `(x₁, x₂)` of `ℤ_p × ℤ_p`. -/
theorem span_range_degreeOneDeriv_gradedBracket_gradedMkZero_fin_two :
    span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p (Fin 2) i
      (gradedBracket p (freeProP p (Fin 2)) 0 0 (gradedMkZero p (freeProP p (Fin 2)) (of 0))
        (gradedMkZero p (freeProP p (Fin 2)) (of 1)))) = ⊤ := by
  have h0 := Submodule.subset_span (R := ZMod p) (Set.mem_range_self
    (f := fun i ↦ degreeOneDeriv p (Fin 2) i (gradedBracket p (freeProP p (Fin 2)) 0 0
      (gradedMkZero p (freeProP p (Fin 2)) (of 0)) (gradedMkZero p (freeProP p (Fin 2)) (of 1))))
    (1 : Fin 2))
  have h1 := Submodule.subset_span (R := ZMod p) (Set.mem_range_self
    (f := fun i ↦ degreeOneDeriv p (Fin 2) i (gradedBracket p (freeProP p (Fin 2)) 0 0
      (gradedMkZero p (freeProP p (Fin 2)) (of 0)) (gradedMkZero p (freeProP p (Fin 2)) (of 1))))
    (0 : Fin 2))
  rw [degreeOneDeriv_gradedBracket_gradedMkZero_of_right (show (0 : Fin 2) ≠ 1 by decide)] at h0
  rw [degreeOneDeriv_gradedBracket_gradedMkZero_of_left (show (0 : Fin 2) ≠ 1 by decide)] at h1
  rw [eq_top_iff, ← span_gradedMkZero_image_eq_top
    ((isTopologicallyFinitelyGenerated_freeProP p (Fin 2)).isOpen_pLowerCentralSeries Fact.out 1)
    (topologicalClosure_closure_range_of_eq_top p (Fin 2)), Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  revert i
  exact Fin.forall_fin_two.mpr ⟨neg_mem_iff.mp h0, h1⟩

end

/-- **The basis-modification map through the partial derivatives**: for `m ≥ 1`,
`δ_ρ(v) = π (Σ_i c_i • v_i) + Σ_i [v_i, ∂_i ρ]`, where `c_i` is the coefficient of `π ξ_i` in
`ρ`. The `p`-power part of `ρ` contributes the single `p`-power `π (Σ_i c_i v_i)`, and all
brackets are collected in the derivatives. -/
theorem basisModificationDelta_eq_gradedPow_add_sum [Fintype X] (hm : 1 ≤ m)
    (ρ : gradedPiece p (freeProP p X) 1) (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ v =
      gradedPow p (freeProP p X) m (∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) • v i) +
        ∑ i, gradedBracket p (freeProP p X) m 0 (v i) (degreeOneDeriv p X i ρ) := by
  -- Both sides are linear in `ρ`; compare them on the standard basis of `gr_1(F)`.
  have key : (basisModificationDelta p X hm).flip v =
      (gradedPowAddMonoidHom p (freeProP p X) hm).toZModLinearMap p ∘ₗ
          (∑ i, (FunLike.evalLinearMap _ _ (Sum.inl i) ∘ₗ (degreeOneBasis p
              X).repr.toLinearMap).smulRight
            (v i)) +
        ∑ i, gradedBracketLinear p (freeProP p X) m 0 (v i) ∘ₗ degreeOneDeriv p X i := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    simp only [LinearMap.flip_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
          FunLike.evalLinearMap_apply,
      AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply, gradedBracketLinear_apply,
      Finsupp.single_apply]
    rcases b with j | jk
    · rw [basisModificationDelta_degreeOneBasis_inl]
      simp only [Sum.inl.injEq, ite_smul, one_smul, zero_smul,
        degreeOneDeriv_degreeOneBasis_inl]
      congr 1
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij])
          (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl]
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij), map_zero])
          (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl, map_nsmul]
    · rw [basisModificationDelta_degreeOneBasis_inr]
      simp only [reduceCtorEq, ite_false, zero_smul, Finset.sum_const_zero, gradedPow_zero,
        zero_add, degreeOneDeriv_degreeOneBasis_inr, map_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single jk.val.1 (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij),
          map_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
      · rw [Finset.sum_eq_single jk.val.2 (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij),
          map_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  have h := LinearMap.congr_fun key ρ
  simpa only [LinearMap.flip_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply, gradedBracketLinear_apply]
    using h

/-- **`δ` on a family proportional to a single class**: for `b : X → 𝔽_p` and `v ∈ gr_m(F)`,
`δ_ρ(b • v) = (Σ_i b_i c_i) • π v + [v, Σ_i b_i • ∂_i ρ]`. -/
theorem basisModificationDelta_smul [Fintype X] (hm : 1 ≤ m) (ρ : gradedPiece p (freeProP p X) 1)
    (b : X → ZMod p) (v : gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ (fun i ↦ b i • v) =
      (∑ i, b i * (degreeOneBasis p X).repr ρ (Sum.inl i)) • gradedPow p (freeProP p X) m v +
        gradedBracket p (freeProP p X) m 0 v (∑ i, b i • degreeOneDeriv p X i ρ) := by
  rw [basisModificationDelta_eq_gradedPow_add_sum]
  congr 1
  · have h : ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) • b i • v =
        (∑ i, b i * (degreeOneBasis p X).repr ρ (Sum.inl i)) • v := by
      simp only [smul_smul, Finset.sum_smul, mul_comm]
    rw [h, ← gradedPowAddMonoidHom_apply hm, ← AddMonoidHom.coe_toZModLinearMap p,
      map_smul, AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply]
  · simp only [← gradedBracketLinear_apply, map_sum, map_smul, LinearMap.smul_apply]

variable [Finite X] in
/-- **`δ` on a family supported at one generator**: for `v ∈ gr_m(F)`,
`δ_ρ(single i v) = c_i • π v + [v, ∂_i ρ]`, where `c_i` is the coefficient of `π ξ_i` in `ρ`. -/
@[simp]
theorem basisModificationDelta_single [DecidableEq X] (hm : 1 ≤ m)
    (ρ : gradedPiece p (freeProP p X) 1) (i : X) (v : gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ (Pi.single i v) =
      (degreeOneBasis p X).repr ρ (Sum.inl i) • gradedPow p (freeProP p X) m v +
        gradedBracket p (freeProP p X) m 0 v (degreeOneDeriv p X i ρ) := by
  cases nonempty_fintype X
  -- `single i v` is the proportional family with indicator coefficients `single i 1`.
  have h : (Pi.single i v : X → gradedPiece p (freeProP p X) m) =
      fun j ↦ Pi.single (M := fun _ ↦ ZMod p) i 1 j • v := by
    funext j
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul]
  rw [h, basisModificationDelta_smul]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable [Finite X] in
/-- **`δ_ρ` realizes brackets with the span of the partial derivatives up to a multiple of `π v`.**
For `v ∈ gr_m(F)` and `y` in the span of the `∂_i ρ` there are coefficients `b : X → 𝔽_p` and a
scalar `c` with `δ_ρ(b • v) = c • π v + [v, y]`, namely `b` with `Σ_i b_i • ∂_i ρ = y` and
`c = Σ_i b_i c_i`. -/
theorem exists_basisModificationDelta_smul_eq (hm : 1 ≤ m) {ρ : gradedPiece p (freeProP p X) 1}
    (v : gradedPiece p (freeProP p X) m) {y : gradedPiece p (freeProP p X) 0}
    (hy : y ∈ span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ)) :
    ∃ (b : X → ZMod p) (c : ZMod p), basisModificationDelta p X hm ρ (fun i ↦ b i • v) =
      c • gradedPow p (freeProP p X) m v + gradedBracket p (freeProP p X) m 0 v y := by
  cases nonempty_fintype X
  obtain ⟨b, hb⟩ := (mem_span_range_iff_exists_fun (ZMod p)).mp hy
  exact ⟨b, _, by rw [basisModificationDelta_smul, hb]⟩

/-- **`δ_ρ` on a family proportional to `v` and vanishing at the `p`-power generator**: if `x_{i₀}`
is the only generator whose coefficient `c_i` of `π ξ_i` in `ρ` may be nonzero and `b i₀ = 0`, then
`δ_ρ(b • v) = [v, Σ_i b_i • ∂_i ρ]` has no `p`-power term. -/
theorem basisModificationDelta_smul_eq_gradedBracket_of_eq_zero [Fintype X] (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1} {i₀ : X}
    (hc : ∀ i, i ≠ i₀ → (degreeOneBasis p X).repr ρ (Sum.inl i) = 0) {b : X → ZMod p}
    (hb : b i₀ = 0) (v : gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ (fun i ↦ b i • v) =
      gradedBracket p (freeProP p X) m 0 v (∑ i, b i • degreeOneDeriv p X i ρ) := by
  rw [basisModificationDelta_smul, Finset.sum_eq_zero, zero_smul, zero_add]
  intro i _
  by_cases hi : i = i₀
  · rw [hi, hb, zero_mul]
  · rw [hc i hi, mul_zero]

variable [Finite X] in
/-- **Naturality of `δ` under `π`**: for `m ≥ 1`, `π (δ_ρ(v)) = δ_ρ(π v)`, where `δ_ρ` on the left
is the map in degree `m` and on the right the map in degree `m + 1`. -/
theorem gradedPow_basisModificationDelta (hm : 1 ≤ m)
    (ρ : gradedPiece p (freeProP p X) 1) (v : X → gradedPiece p (freeProP p X) m) :
    gradedPow p (freeProP p X) (m + 1) (basisModificationDelta p X hm ρ v) =
      basisModificationDelta p X (m := m + 1) (by omega) ρ
        fun i ↦ gradedPow p (freeProP p X) m (v i) := by
  cases nonempty_fintype X
  rw [basisModificationDelta_eq_gradedPow_add_sum, basisModificationDelta_eq_gradedPow_add_sum,
    gradedPow_add_of_one_le (by omega)]
  congr 1
  · congr 1
    rw [← gradedPowAddMonoidHom_apply hm, ← AddMonoidHom.coe_toZModLinearMap p, map_sum]
    simp only [map_smul, AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply]
  · rw [← gradedPowAddMonoidHom_apply (by omega : 1 ≤ m + 1), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradedPowAddMonoidHom_apply, gradedPow_gradedBracket_left_zero hm]

end Deriv

/-! ### The derivatives and the degree-one form -/

section DerivForm

variable [Fact p.Prime] [Finite X] [LinearOrder X]

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the continuous
-- dual is an additive group over the module structure of `ZMod p` on itself.
attribute [local instance 2000] Ring.toAddCommGroup

/-- **The coordinates of the partial derivatives are the matrix of the degree-one form**: the
`k`-th coordinate of `∂_i ρ` in the basis of generator classes of `gr_0(F)` is `B_ρ(χ_i, χ_k)`, the
`(i, k)` entry of the matrix of the degree-one form of `ρ` in the dual basis of the generators. -/
@[simp]
theorem degreeZeroBasis_repr_degreeOneDeriv (ρ : gradedPiece p (freeProP p X) 1) (i k : X) :
    (degreeZeroBasis p X).repr (degreeOneDeriv p X i ρ) k =
      degreeOneForm ρ (dualBasis p X i) (dualBasis p X k) := by
  -- Both sides are linear in `ρ`; compare them on the standard basis of `gr_1(F)`, where both are
  -- read off the coordinates of the basis vector.
  have key : (degreeZeroBasis p X).coord k ∘ₗ degreeOneDeriv p X i =
      ((degreeOneForm (p := p) (X := X)).flip (dualBasis p X i)).flip (dualBasis p X k) := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rcases b with j | ⟨⟨a, b⟩, hab⟩
    · rw [degreeOneDeriv_degreeOneBasis_inl]
      rcases lt_trichotomy i k with hik | rfl | hki
      · rw [degreeOneForm_dualBasis_of_lt _ hik, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;>
          simp_all [hik.ne]
      · rw [degreeOneForm_dualBasis_self, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;> simp_all
      · rw [degreeOneForm_dualBasis_of_gt _ hki, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;>
          simp_all [hki.ne']
    · dsimp only at hab
      rw [degreeOneDeriv_degreeOneBasis_inr, map_sub]
      simp only [Module.Basis.coord_apply]
      rcases lt_trichotomy i k with hik | rfl | hki
      · rw [degreeOneForm_dualBasis_of_lt _ hik, Module.Basis.repr_self]
        -- If `b = i` then `a < b = i < k`, so the coordinate of `ξ_a` at `k` vanishes.
        have hak : b = i → a ≠ k := fun hb ha ↦ ((hab.trans_eq hb).trans hik).ne ha
        split_ifs <;> subst_vars <;>
          simp_all [Finsupp.single_apply, hik.ne, @eq_comm _ k]
      · rw [degreeOneForm_dualBasis_self, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;> simp_all
      · rw [degreeOneForm_dualBasis_of_gt _ hki, Module.Basis.repr_self]
        -- If `a = i` then `k < i = a < b`, so the coordinate of `ξ_b` at `k` vanishes.
        have hbk : a = i → b ≠ k := fun ha hb ↦ ((hki.trans_eq ha.symm).trans hab).ne hb.symm
        split_ifs <;> subst_vars <;>
          simp_all [Finsupp.single_apply, hki.ne', @eq_comm _ k]
  have := LinearMap.congr_fun key ρ
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, Module.Basis.coord_apply] using this

/-- **The partial derivatives span `gr_0(F)` exactly when the degree-one form is nondegenerate.**
The coordinates of `∂_i ρ` form the `i`-th row of the matrix of `B_ρ` in the dual basis of the
generators, so the derivatives span exactly when that matrix is invertible. This is the spanning
hypothesis of the span statements below, and it holds for every Demushkin relator. -/
theorem span_range_degreeOneDeriv_eq_top_iff_nondegenerate_degreeOneForm
    (ρ : gradedPiece p (freeProP p X) 1) :
    span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ) = ⊤ ↔
      (degreeOneForm ρ).Nondegenerate := by
  cases nonempty_fintype X
  set M := LinearMap.BilinForm.toMatrix (dualBasis p X) (degreeOneForm ρ) with hM
  -- The derivatives span exactly when `b ↦ Σ_i b_i ∂_i ρ` is onto, and in the coordinates of the
  -- generator classes that map is `b ↦ b ᵥ* M`.
  have hD : ⇑(Fintype.linearCombination (ZMod p) fun i ↦ degreeOneDeriv p X i ρ) =
      (degreeZeroBasis p X).equivFun.symm ∘ M.vecMul := by
    funext b
    apply (degreeZeroBasis p X).equivFun.injective
    rw [Function.comp_apply, LinearEquiv.apply_symm_apply]
    ext k
    rw [Module.Basis.equivFun_apply, Fintype.linearCombination_apply, map_sum,
      sum_apply, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, degreeZeroBasis_repr_degreeOneDeriv, hM,
      LinearMap.BilinForm.toMatrix_apply]
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top, hD,
    Function.Surjective.of_comp_iff' (degreeZeroBasis p X).equivFun.symm.bijective,
    Matrix.vecMul_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (dualBasis p X)]

end DerivForm

/-! ### The tails `T_j` -/

section Tail

variable [Fact p.Prime] [Finite X] [LinearOrder X]

variable (p X) in
/-- **The tail `T_j(ρ)`** of a class `ρ ∈ gr_1(F)`: the span `TauCeti.freeProP.gradedPowIterSpan`
in `gr_j(F)` of the iterated `p`-powers `π^j ξ_i` of the generator classes `ξ_i ∈ gr_0(F)`, over
the indices `i` whose coefficient `c_i` of `π ξ_i` in `ρ`, in the standard basis
`TauCeti.freeProP.degreeOneBasis`, vanishes. For the class `ρ` of a relator these are the
generators contributing no `π`-term to the basis-modification map
`TauCeti.freeProP.basisModificationDelta`. The vectors `π^j ξ_i` are linearly independent, so
`T_j(ρ)` has dimension the number of such indices
(`TauCeti.freeProP.finrank_basisModificationTail`), and above degree zero `π` carries `T_j(ρ)`
onto `T_{j+1}(ρ)` (`TauCeti.freeProP.basisModificationTail_succ`). -/
noncomputable def basisModificationTail (ρ : gradedPiece p (freeProP p X) 1) (j : ℕ) :
    Submodule (ZMod p) (gradedPiece p (freeProP p X) j) :=
  gradedPowIterSpan p X {i | (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} j

/-- The defining equation of `TauCeti.freeProP.basisModificationTail`: the tail is the span of the
`p`-power classes over the indices whose coefficient in `ρ` vanishes. -/
theorem basisModificationTail_def (ρ : gradedPiece p (freeProP p X) 1) (j : ℕ) :
    basisModificationTail p X ρ j =
      gradedPowIterSpan p X {i | (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} j :=
  (rfl)

/-- An iterated power `π^j ξ_i` belongs to `T_j(ρ)` when its coefficient `c_i` in `ρ`
vanishes. -/
theorem gradedPowIter_mem_basisModificationTail {ρ : gradedPiece p (freeProP p X) 1} {i : X}
    (hi : (degreeOneBasis p X).repr ρ (Sum.inl i) = 0) (j : ℕ) :
    gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) ∈
      basisModificationTail p X ρ j := by
  rw [basisModificationTail_def]
  exact gradedPowIter_mem_gradedPowIterSpan_iff.2 hi

/-- A submodule contains `T_j(ρ)` if and only if it contains every generator `π^j ξ_i`
whose coefficient `c_i` in `ρ` vanishes. -/
@[simp]
theorem basisModificationTail_le_iff {ρ : gradedPiece p (freeProP p X) 1} {j : ℕ}
    {W : Submodule (ZMod p) (gradedPiece p (freeProP p X) j)} :
    basisModificationTail p X ρ j ≤ W ↔ ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0 →
      gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) ∈ W := by
  simp only [basisModificationTail_def, gradedPowIterSpan_le_iff, Set.mem_ofPred_eq]

section

attribute [local instance] Fintype.ofFinite

/-- **Membership in the tail**: the elements of `T_j(ρ)` are the linear combinations of the
`π^j ξ_i` over the indices `i` with `c_i = 0`, the instance of
`TauCeti.freeProP.mem_gradedPowIterSpan_iff` at the index set of the tail. -/
theorem mem_basisModificationTail_iff {ρ : gradedPiece p (freeProP p X) 1} {j : ℕ}
    {v : gradedPiece p (freeProP p X) j} :
    v ∈ basisModificationTail p X ρ j ↔
      ∃ c : {i : X // (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} → ZMod p,
        ∑ i, c i • gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of (i : X))) =
          v := by
  rw [basisModificationTail_def]
  exact mem_gradedPowIterSpan_iff (p := p) (S := {i | (degreeOneBasis p X).repr ρ (Sum.inl i) = 0})

end

/-- **`π` carries the tail onto the next tail above degree zero**: for `j ≥ 1`,
`T_{j+1}(ρ) = π(T_j(ρ))`, since `π` is additive on `gr_j(F)` and `π (π^j ξ_i) = π^{j+1} ξ_i`. -/
theorem basisModificationTail_succ (ρ : gradedPiece p (freeProP p X) 1) {j : ℕ} (hj : 1 ≤ j) :
    basisModificationTail p X ρ (j + 1) =
      (basisModificationTail p X ρ j).map
        ((gradedPowAddMonoidHom p (freeProP p X) hj).toZModLinearMap p) := by
  rw [basisModificationTail_def, basisModificationTail_def]
  exact gradedPowIterSpan_succ _ hj

/-- **The dimension of the tail**: `dim T_j(ρ)` is the number of indices `i` whose coefficient
`c_i` of `π ξ_i` in `ρ` vanishes, because the `π^j ξ_i` are linearly independent
(`TauCeti.freeProP.linearIndependent_gradedPowIter_gradedMkZero_of`). -/
theorem finrank_basisModificationTail (ρ : gradedPiece p (freeProP p X) 1) (j : ℕ) :
    Module.finrank (ZMod p) (basisModificationTail p X ρ j) =
      Nat.card {i : X // (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} := by
  rw [basisModificationTail_def]
  exact finrank_gradedPowIterSpan _ j

end Tail

end TauCeti.freeProP
