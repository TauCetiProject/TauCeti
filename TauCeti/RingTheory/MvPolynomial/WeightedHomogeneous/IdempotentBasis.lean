/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.ConstantCoeffReduction
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.FiniteType
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous bases of images of degree-zero idempotents

Let `Λ = R[X_i : i ∈ σ]` be graded by positive integer weights `w`, over a principal ideal
domain `R`. The finite sum of shifted copies `⊕_{j ∈ ι} Λ{s j}` is modelled on `ι → Λ` (or
`ι →₀ Λ`): a vector has degree `d` when its coordinate `j` is weighted homogeneous of weight
`d - s j`, so the `j`-th basis vector has degree `s j`. A linear idempotent `p` of degree zero maps
vectors of degree `d` to vectors of degree `d`. Its image is a graded direct summand, and this file
proves that it is graded free: it has a finite basis of homogeneous vectors
(`TauCeti.exists_homogeneous_basis_range_idempotent`, and
`TauCeti.exists_homogeneous_basis_range_idempotent_finsupp` for `ι →₀ Λ`).

The proof reduces modulo the variables. The reduction `p₀` of `p` is an idempotent of `ι →₀ R`
preserving each block `{j | s j = d}` of generators of one degree. On a block, the image and the
kernel of `p₀` are submodules of a finite free module over a principal ideal domain, hence free,
and their ranks add up to the size of the block. Lifting the basis vectors of the images to `Λ`
and applying `p` gives homogeneous vectors in the image of `p`. They span it by the graded
Nakayama argument in coordinates: the error of the lift on a generator of degree `d` reduces to
zero, so its nonzero coordinates lie in generators of strictly smaller degree. Doing the same for
`1 - p` gives spanning vectors of its image, and together the two families have `card ι` members.
A spanning family of that size in `ι →₀ Λ` is linearly independent, so both are bases.

No field hypothesis is used. The base ring enters only through the freeness of submodules of
finite free modules. For `R = ℤ` and the weights `2 (i + 1)` on `Fin N`, this is the freeness of
graded retracts of finite sums of shifts of the equivariant coefficient ring `ℤ[e₁, …, e_N]`,
with `e_(i+1)` in degree `2 (i + 1)`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of graded rings*, Section 2.3, for the graded
  Nakayama lemma used here in coordinates.
-/

public section

noncomputable section

open Finsupp

namespace MvPolynomial

variable {σ R M : Type*} [CommSemiring R] [AddCommMonoid M] {w : σ → M} {φ : MvPolynomial σ R}
  {n : M}

/-- The constant coefficient of a weighted homogeneous polynomial, as a constant polynomial, is
weighted homogeneous of the same weight: it vanishes unless that weight is zero. -/
theorem IsWeightedHomogeneous.C_constantCoeff (hφ : φ.IsWeightedHomogeneous w n) :
    (C (constantCoeff φ)).IsWeightedHomogeneous w n := by
  by_cases hn : n = 0
  · subst hn
    exact isWeightedHomogeneous_C w _
  · rw [constantCoeff_eq, hφ.coeff_eq_zero 0 (by rw [map_zero]; exact Ne.symm hn), C_0]
    exact isWeightedHomogeneous_zero R w n

/-- For positive weights, a weighted homogeneous polynomial of nonpositive weight is determined
by its constant coefficient: it vanishes when that coefficient does. -/
theorem IsWeightedHomogeneous.eq_zero_of_constantCoeff_eq_zero [PartialOrder M]
    [IsOrderedAddMonoid M] (hφ : φ.IsWeightedHomogeneous w n) (hw : ∀ i, 0 < w i) (hn : n ≤ 0)
    (h0 : constantCoeff φ = 0) : φ = 0 := by
  rcases hn.lt_or_eq with hn | rfl
  · exact hφ.eq_zero_of_neg (fun i ↦ (hw i).le) hn
  · rw [hφ.eq_C_coeff_zero hw, ← constantCoeff_eq, h0, C_0]

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {σ R ι : Type*} [CommRing R] {w : σ → ℤ} {s : ι → ℤ}

section Finsupp

variable {q : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀ MvPolynomial σ R)}

/-- A map whose matrix coefficient in row `j` and column `k` has weight `s k - s j` maps vectors
of degree `d` to vectors of degree `d`. -/
private theorem isWeightedHomogeneous_apply
    (hq : ∀ k j, (q (single k 1) j).IsWeightedHomogeneous w (s k - s j))
    {d : ℤ} {y : ι →₀ MvPolynomial σ R} (hy : ∀ k, (y k).IsWeightedHomogeneous w (d - s k))
    (j : ι) : (q y j).IsWeightedHomogeneous w (d - s j) := by
  rw [LinearMap.apply_apply_eq_finsuppSum_mul, Finsupp.sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ ↦ ?_
  simpa [sub_add_sub_cancel] using (hy k).mul (hq k j)

/-- Lifting a vector over `R` supported on the generators of degree `d` gives a vector of
degree `d`. -/
private theorem isWeightedHomogeneous_mapRange_C {d : ℤ} {u : ι →₀ R}
    (hu : u ∈ supported R R {j | s j = d}) (j : ι) :
    ((u.mapRange C (map_zero _)) j).IsWeightedHomogeneous w (d - s j) := by
  rw [mapRange_apply]
  by_cases hj : s j = d
  · rw [hj, sub_self]
    exact isWeightedHomogeneous_C w _
  · rw [notMem_support_iff.mp fun h ↦ hj ((mem_supported R u).mp hu h), C_0]
    exact isWeightedHomogeneous_zero R w _

/-- The reduction of a degree-zero map preserves each block of generators of one degree. -/
private theorem constantCoeffReduction_mem_supported
    (hq : ∀ k j, (q (single k 1) j).IsWeightedHomogeneous w (s k - s j)) {d : ℤ}
    {u : ι →₀ R} (hu : u ∈ supported R R {j | s j = d}) :
    q.constantCoeffReduction u ∈ supported R R {j | s j = d} := by
  classical
  have h := LinearMap.filter_constantCoeffReduction_apply (r := 0) q
    (fun k j ↦ by simpa using hq k j) (· = d) u
  have hu' : u.filter (fun i ↦ s i + 0 = d) = u := (filter_eq_self_iff _ _).2 fun j hj ↦ by
    simpa using (mem_supported R u).mp hu (mem_support_iff.mpr hj)
  rw [hu'] at h
  rw [← h, mem_supported]
  intro j hj
  rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hj
  exact hj.2

/-- The reduction of an idempotent is idempotent. -/
private theorem constantCoeffReduction_constantCoeffReduction (hq : IsIdempotentElem q)
    (z : ι →₀ R) :
    q.constantCoeffReduction (q.constantCoeffReduction z) = q.constantCoeffReduction z := by
  rw [← LinearMap.comp_apply, ← LinearMap.constantCoeffReduction_comp, ← Module.End.mul_eq_comp,
    hq.eq]

omit [CommRing R] in
/-- The generator `single k 1` of `ι →₀ Λ` has degree `s k`. -/
private theorem isWeightedHomogeneous_single_one_apply [CommSemiring R] (k j : ι) :
    ((single k (1 : MvPolynomial σ R)) j).IsWeightedHomogeneous w (s k - s j) := by
  classical
  rw [single_apply]
  split_ifs with h
  · subst h
    rw [sub_self]
    exact isWeightedHomogeneous_one R w
  · exact isWeightedHomogeneous_zero R w _

/-- `q` maps the lifts to `Λ` of vectors in the span of `u` into the span of the images of the
lifts of the `u t`. -/
private theorem apply_mapRange_C_mem_span {κ : Type*} (u : κ → ι →₀ R) {v : ι →₀ R}
    (hv : v ∈ Submodule.span R (Set.range u)) :
    q (v.mapRange C (map_zero _)) ∈ Submodule.span (MvPolynomial σ R)
      (Set.range fun t ↦ q ((u t).mapRange C (map_zero _))) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t, rfl⟩ := hv
    exact Submodule.subset_span ⟨t, rfl⟩
  | zero => simp
  | add v v' _ _ h h' => simpa [mapRange_add] using Submodule.add_mem _ h h'
  | smul c v _ h =>
    have hc : (c • v).mapRange (C (σ := σ)) (map_zero _) =
        (C c : MvPolynomial σ R) • v.mapRange (C (σ := σ)) (map_zero _) := by
      ext j
      simp
    rw [hc, map_smul]
    exact Submodule.smul_mem _ _ h

/-- For a degree-zero idempotent `q`, subtracting from the generator `single k 1` the lift of the
reduction of its image leaves a vector whose image under `q` vanishes at all generators of
degree at least `s k`. -/
private theorem apply_sub_mapRange_C_apply_eq_zero (hw : ∀ i, 0 < w i) (hq : IsIdempotentElem q)
    (hhom : ∀ k j, (q (single k 1) j).IsWeightedHomogeneous w (s k - s j)) {k j : ι}
    (hj : s k ≤ s j) :
    q (single k 1 - (q.constantCoeffReduction (single k 1)).mapRange C (map_zero _)) j = 0 := by
  classical
  set v := q.constantCoeffReduction (single k 1)
  obtain ⟨y, hy_def⟩ : ∃ y, y = single k (1 : MvPolynomial σ R) - v.mapRange C (map_zero _) :=
    ⟨_, rfl⟩
  rw [← hy_def]
  -- `y` is a vector of degree `s k`, and the reduction of `q y` vanishes.
  have hy : ∀ j, (y j).IsWeightedHomogeneous w (s k - s j) := by
    intro j
    rw [hy_def, Finsupp.sub_apply, mapRange_apply, LinearMap.constantCoeffReduction_single_apply,
      one_mul]
    exact (isWeightedHomogeneous_single_one_apply k j).sub (hhom k j).C_constantCoeff
  have hred : (q y).mapRange constantCoeff (map_zero _) = 0 := by
    have : y.mapRange constantCoeff (map_zero _) = single k 1 - v := by
      ext j
      simp only [hy_def, mapRange_apply, Finsupp.sub_apply, map_sub, constantCoeff_C]
      rw [single_apply, single_apply]
      split_ifs <;> simp
    rw [← LinearMap.constantCoeffReduction_mapRange_constantCoeff, this, map_sub,
      constantCoeffReduction_constantCoeffReduction hq, sub_self]
  exact (isWeightedHomogeneous_apply hhom hy j).eq_zero_of_constantCoeff_eq_zero hw (by omega)
    (by simpa using congrArg (· j) hred)

/-- **Graded Nakayama in coordinates.** Let `q` be an idempotent of degree zero, and let `u` be
vectors over `R` whose span contains the reduction of every column of `q`. Applying `q` to the
lifts of the `u t` to `Λ` gives a spanning family of the image of `q`. -/
private theorem apply_mem_span [Finite ι] (hw : ∀ i, 0 < w i) (hq : IsIdempotentElem q)
    (hhom : ∀ k j, (q (single k 1) j).IsWeightedHomogeneous w (s k - s j))
    {κ : Type*} (u : κ → ι →₀ R)
    (hu : ∀ k, q.constantCoeffReduction (single k 1) ∈ Submodule.span R (Set.range u))
    (x : ι →₀ MvPolynomial σ R) :
    q x ∈ Submodule.span (MvPolynomial σ R)
      (Set.range fun t ↦ q ((u t).mapRange C (map_zero _))) := by
  classical
  set S := Submodule.span (MvPolynomial σ R)
    (Set.range fun t ↦ q ((u t).mapRange C (map_zero _)))
  suffices h : ∀ k, q (single k 1) ∈ S by
    rw [← x.sum_single, map_finsuppSum]
    refine Submodule.finsuppSum_mem _ _ _ _ fun k _ ↦ ?_
    rw [← smul_single_one, map_smul]
    exact S.smul_mem _ (h k)
  obtain ⟨b, hb⟩ : ∃ b, ∀ k, b ≤ s k := by
    obtain ⟨b, hb⟩ := (Set.finite_range s).bddBelow
    exact ⟨b, fun k ↦ hb ⟨k, rfl⟩⟩
  -- Induction on the degree `s k` of the generator.
  intro k
  induction hn : (s k - b).toNat using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  set v := q.constantCoeffReduction (single k 1)
  set y := single k (1 : MvPolynomial σ R) - v.mapRange C (map_zero _) with hy_def
  -- `q y = q (q y)` is a combination of columns of `q` of degree below `s k`.
  have hqy : q y ∈ S := by
    rw [← show q (q y) = q y from congrArg (· y) hq.eq, ← (q y).sum_single, map_finsuppSum]
    refine Submodule.finsuppSum_mem _ _ _ _ fun j hj ↦ ?_
    rw [← smul_single_one, map_smul]
    have hjk : s j < s k := by
      by_contra! h
      exact hj (apply_sub_mapRange_C_apply_eq_zero hw hq hhom h)
    exact S.smul_mem _ (ih _ (by have := hb j; omega) j rfl)
  have : q (single k 1) = q y + q (v.mapRange C (map_zero _)) := by
    rw [hy_def, map_sub, sub_add_cancel]
  rw [this]
  exact S.add_mem hqy (apply_mapRange_C_mem_span u (hu k))

/-- The image under a linear map of an element of a submodule `P` lies in the span of the images
of a basis of `P`. -/
private theorem apply_mem_span_range_basis {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : Submodule R N} {κ : Type*} (b : Module.Basis κ R P)
    (f : N →ₗ[R] M) {x : N} (hx : x ∈ P) :
    f x ∈ Submodule.span R (Set.range fun t ↦ f (b t)) := by
  have h := Submodule.apply_mem_span_image_of_mem_span (f ∘ₗ P.subtype) (b.mem_span ⟨x, hx⟩)
  rwa [← Set.range_comp] at h

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- For a degree-zero idempotent `p`, there are finite families of vectors over `R` whose
spans contain the reductions of the columns of `p` and of `1 - p`, the first one homogeneous,
with `card ι` members in total. -/
private theorem exists_families [Fintype ι] (hp : IsIdempotentElem q)
    (hhom : ∀ k j, (q (single k 1) j).IsWeightedHomogeneous w (s k - s j)) :
    ∃ (κ₁ κ₂ : Type) (_ : Fintype κ₁) (_ : Fintype κ₂) (u₁ : κ₁ → ι →₀ R) (u₂ : κ₂ → ι →₀ R)
      (δ : κ₁ → ℤ), (∀ t, u₁ t ∈ supported R R {j | s j = δ t}) ∧
      (∀ k, q.constantCoeffReduction (single k 1) ∈ Submodule.span R (Set.range u₁)) ∧
      (∀ k, (1 - q).constantCoeffReduction (single k 1) ∈ Submodule.span R (Set.range u₂)) ∧
      Fintype.card κ₁ + Fintype.card κ₂ = Fintype.card ι := by
  classical
  -- The reduction restricted to the generators of degree `d`, on `{j | s j = d} →₀ R`.
  let e (d : ℤ) := supportedEquivFinsupp (M := R) (R := R) {j | s j = d}
  let ι' (d : ℤ) : ({j | s j = d} →₀ R) →ₗ[R] (ι →₀ R) :=
    (supported R R {j | s j = d}).subtype ∘ₗ (e d).symm.toLinearMap
  let π (d : ℤ) : Module.End R ({j | s j = d} →₀ R) :=
    (e d).toLinearMap ∘ₗ q.constantCoeffReduction.restrict
      (fun _ hu ↦ constantCoeffReduction_mem_supported hhom hu) ∘ₗ (e d).symm.toLinearMap
  have hι' (d : ℤ) (x) : ι' d (π d x) = q.constantCoeffReduction (ι' d x) := by
    simp [ι', π]
  have hπ (d : ℤ) : IsIdempotentElem (π d) := by
    refine LinearMap.ext fun x ↦ (Subtype.val_injective.comp (e d).symm.injective) ?_
    change ι' d (π d (π d x)) = ι' d (π d x)
    rw [hι', hι', constantCoeffReduction_constantCoeffReduction hp]
  let b₁ (d : ℤ) := Submodule.basisOfPid Finsupp.basisSingleOne (LinearMap.range (π d))
  let b₂ (d : ℤ) := Submodule.basisOfPid Finsupp.basisSingleOne (LinearMap.ker (π d))
  -- In each block the two bases together have as many members as the block.
  have hcard (d : ℤ) : Fin (b₁ d).1 ⊕ Fin (b₂ d).1 ≃ {j | s j = d} :=
    (((b₁ d).2.prod (b₂ d).2).map (Submodule.prodEquivOfIsCompl _ _
      (LinearMap.IsIdempotentElem.isCompl (hπ d)))).indexEquiv Finsupp.basisSingleOne
  have hk (k : ι) : single k (1 : R) ∈ supported R R {j | s j = s k} :=
    single_mem_supported R 1 rfl
  have hy (k : ι) : ι' (s k) (e (s k) ⟨_, hk k⟩) = single k 1 := by
    simp [ι']
  refine ⟨Σ d : Set.range s, Fin (b₁ d).1, Σ d : Set.range s, Fin (b₂ d).1, inferInstance,
    inferInstance, fun t ↦ ι' t.1 ((b₁ t.1).2 t.2), fun t ↦ ι' t.1 ((b₂ t.1).2 t.2),
    fun t ↦ t.1, fun t ↦ ((e t.1).symm _).property, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · have h := apply_mem_span_range_basis (b₁ (s k)).2 (ι' (s k))
      (LinearMap.mem_range_self (π (s k)) (e (s k) ⟨_, hk k⟩))
    rw [hι', hy] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨⟨s k, k, rfl⟩, t⟩, rfl⟩
  · set y := e (s k) ⟨_, hk k⟩
    have hker : y - π (s k) y ∈ LinearMap.ker (π (s k)) := by
      rw [LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp, (hπ _).eq, sub_self]
    have h := apply_mem_span_range_basis (b₂ (s k)).2 (ι' (s k)) hker
    rw [map_sub, hι', hy] at h
    rw [Module.End.one_eq_id, LinearMap.constantCoeffReduction_sub,
      LinearMap.constantCoeffReduction_id, LinearMap.sub_apply, LinearMap.id_apply]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨⟨s k, k, rfl⟩, t⟩, rfl⟩
  · rw [← Fintype.card_sum, Fintype.card_congr ((Equiv.sigmaSumDistrib
      (fun d : Set.range s ↦ Fin (b₁ d).1) (fun d ↦ Fin (b₂ d).1)).symm.trans
      ((Equiv.sigmaCongrRight fun d : Set.range s ↦ hcard d).trans
        (Equiv.sigmaSubtypeFiberEquiv s (· ∈ Set.range s) fun j ↦ ⟨j, rfl⟩)))]

/-- **Homogeneous bases of degree-zero retracts**, on `ι →₀ Λ`. Let `p` be an idempotent
endomorphism of the finite sum of shifted copies `⊕_{j ∈ ι} Λ{s j}` whose matrix coefficient in
row `j` and column `k` has weight `s k - s j`. Then the image of `p` has a finite basis whose
`i`-th vector has some degree `d i`. -/
theorem exists_homogeneous_basis_range_idempotent_finsupp [Finite ι] (hw : ∀ i, 0 < w i)
    {p : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι →₀ MvPolynomial σ R)}
    (hp : IsIdempotentElem p)
    (hhom : ∀ k j, (p (single k 1) j).IsWeightedHomogeneous w (s k - s j)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ R) (LinearMap.range p)) (d : Fin n → ℤ),
      ∀ i j, ((b i : ι →₀ MvPolynomial σ R) j).IsWeightedHomogeneous w (d i - s j) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨κ₁, κ₂, _, _, u₁, u₂, δ, hu₁, hspan₁, hspan₂, hcard⟩ := exists_families hp hhom
  have hhom' : ∀ k j, ((1 - p) (single k 1) j).IsWeightedHomogeneous w (s k - s j) := by
    intro k j
    simp only [LinearMap.sub_apply, one_apply_eq_self, Finsupp.sub_apply]
    exact (isWeightedHomogeneous_single_one_apply k j).sub (hhom k j)
  have hp' : IsIdempotentElem (1 - p) :=
    IsIdempotentElem.one_sub (R := Module.End (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)) hp
  let V₁ (t : κ₁) := p ((u₁ t).mapRange C (map_zero _))
  let V₂ (t : κ₂) := (1 - p) ((u₂ t).mapRange C (map_zero _))
  -- Together the two families span, and they have `card ι` members, so they are independent.
  have hli : LinearIndependent (MvPolynomial σ R) (Sum.elim V₁ V₂) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ ↦ ?_) ?_
    · rw [Set.Sum.elim_range, Submodule.span_union]
      rw [show x = p x + (1 - p) x by simp]
      exact Submodule.add_mem_sup (apply_mem_span hw hp hhom u₁ hspan₁ x)
        (apply_mem_span hw hp' hhom' u₂ hspan₂ x)
    · rw [Fintype.card_sum, hcard, Module.finrank_finsupp_self]
  have hspan : Submodule.span (MvPolynomial σ R) (Set.range V₁) = LinearMap.range p := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_range_self _ _
    · obtain ⟨y, rfl⟩ := hx
      exact apply_mem_span hw hp hhom u₁ hspan₁ y
  let b := ((Module.Basis.span (hli.comp Sum.inl Sum.inl_injective)).map
    (LinearEquiv.ofEq _ _ hspan)).reindex (Fintype.equivFin κ₁)
  refine ⟨Fintype.card κ₁, b, fun i ↦ δ ((Fintype.equivFin κ₁).symm i), fun i j ↦ ?_⟩
  simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.span_apply,
    Function.comp_apply, Sum.elim_inl]
  exact isWeightedHomogeneous_apply hhom (isWeightedHomogeneous_mapRange_C (hu₁ _)) j

end Finsupp

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **Homogeneous bases of degree-zero retracts.** Let `Λ = R[X_i : i ∈ σ]` be graded by positive
weights `w` over a principal ideal domain `R`, and let `p` be an idempotent endomorphism of
`ι → Λ`, for a finite type `ι`, that is of degree zero for the grading of `⊕_{j ∈ ι} Λ{s j}`: it
maps vectors whose coordinate `j` has weight `d - s j` to vectors of the same kind. Then the image
of `p` has a finite basis whose `i`-th vector is of this kind for some degree `d i`. -/
theorem exists_homogeneous_basis_range_idempotent [Finite ι] (hw : ∀ i, 0 < w i) (s : ι → ℤ)
    (p : (ι → MvPolynomial σ R) →ₗ[MvPolynomial σ R] (ι → MvPolynomial σ R))
    (hp : IsIdempotentElem p)
    (hhom : ∀ (d : ℤ) (v : ι → MvPolynomial σ R),
      (∀ j, v j ∈ weightedHomogeneousSubmodule R w (d - s j)) →
      ∀ j, p v j ∈ weightedHomogeneousSubmodule R w (d - s j)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ R) (LinearMap.range p)) (d : Fin n → ℤ),
      ∀ i j, (b i : ι → MvPolynomial σ R) j ∈ weightedHomogeneousSubmodule R w (d i - s j) := by
  classical
  let e := Finsupp.linearEquivFunOnFinite (MvPolynomial σ R) (MvPolynomial σ R) ι
  let q := e.symm.toLinearMap ∘ₗ p ∘ₗ e.toLinearMap
  have hq : IsIdempotentElem q := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [q, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact congrArg e.symm (congrArg (· (e x)) hp.eq)
  have hqhom : ∀ k j, (q (single k 1) j).IsWeightedHomogeneous w (s k - s j) := by
    intro k j
    have h := hhom (s k) (Pi.single k 1) (fun j ↦ by
      rw [← Finsupp.single_eq_pi_single]
      exact isWeightedHomogeneous_single_one_apply k j) j
    simpa [q, e] using h
  obtain ⟨n, b, d, hb⟩ := exists_homogeneous_basis_range_idempotent_finsupp hw hq hqhom
  have hrange : (LinearMap.range q).map e.toLinearMap = LinearMap.range p := by
    rw [← LinearMap.range_comp]
    simp only [q, ← LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.id_comp]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)
  refine ⟨n, (b.map ((e.submoduleMap _).trans (LinearEquiv.ofEq _ _ hrange))), d,
    fun i j ↦ ?_⟩
  simpa [e] using hb i j

end TauCeti
