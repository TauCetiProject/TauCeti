/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.RingTheory.Extension.Presentation.Submersive
public import TauCeti.Topology.Algebra.PointTopology.AnalyticChart
public import TauCeti.Topology.Algebra.PointTopology.Presentation
import TauCeti.Analysis.MvPolynomial.Implicit
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.RingTheory.MvPolynomial.TrivSqZeroExt
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.RingTheory.Kaehler.Section
import TauCeti.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Topology.Algebra.PointTopology.Smooth.Localization

/-!
# Local charts on the points of smooth algebras

Let `K` be a complete nontrivially normed field and `P` a submersive presentation of a
`K`-algebra `S`, with finitely many variables `ι`, relations `σ`, and the injective map
`P.map : σ → ι` singling out the variables in which the Jacobian minor is taken. The values of a
point `x : S →ₐ[K] K` at the remaining variables, those outside `Set.range P.map`, are local
coordinates on the space of points with its evaluation topology: the map
`x ↦ (x (P.val i))_{i ∉ range P.map}` is a local homeomorphism into `K` to the power
`ι ∖ range P.map`. These are the smooth local parameters of `S`: by Mathlib's
`Algebra.SubmersivePresentation.basisKaehler`, the differentials of the same generators form a
basis of the Kähler differentials of `S` over `K`.

The charts are analytic in the sense of `TauCeti.PointTopology.IsAnalyticChart`. They come from the
polynomial zero-set chart `TauCeti.exists_openPartialHomeomorph_zeroSet_eval`, which applies because
the Jacobian minor is invertible at every point of a submersive presentation
(`Algebra.SubmersivePresentation.isUnit_det_jacobiMatrix_solution`). No hypothesis on the
characteristic of `K` is needed, and the theorem applies over `ℝ`, `ℂ` and every nonarchimedean
local field.

An element `t` has *nonzero differential* at a point `x` if some point `y` with values in the dual
numbers `K[ε]` over `x`, a tangent vector at `x`, has nonzero `ε`-part at `t`. A variable outside
`Set.range P.map` has nonzero differential at every point, so smoothness gives a nonvanishing
partial derivative. As many elements as the relative dimension, with linearly independent
differentials at `x`, complete the Jacobian matrix of the relations to an invertible one, so
evaluation at them is an analytic chart.

## Main results

* `Algebra.SubmersivePresentation.exists_isAnalyticChart`: the coordinates outside
  `Set.range P.map` are an analytic chart at every point of a submersive presentation.
* `Algebra.SubmersivePresentation.isLocalHomeomorph_pointCoords`: the coordinates outside
  `Set.range P.map` are a local homeomorphism on the points of a submersive presentation.
* `Algebra.IsStandardSmooth.exists_openPartialHomeomorph_points` and
  `Algebra.Smooth.exists_openPartialHomeomorph_points`: every point of a standard smooth, or
  more generally smooth, `K`-algebra lies in the source of an analytic chart with values in `Kⁿ`,
  for `n` the dimension of the cotangent space at the point. The chart of a standard smooth algebra
  is evaluation at finitely many elements; for a smooth algebra the chart is defined on points `y`
  with `y g` a unit for some `g` with `x g ≠ 0`, and is evaluation at finitely many elements of
  the localization `A[1/g]`.
* `Algebra.IsStandardSmoothOfRelativeDimension.exists_snd_ne_zero`: at every point of a standard
  smooth algebra of positive relative dimension, over any nontrivial commutative ring, some
  element has nonzero differential.
* `Algebra.IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_apply_pi`: elements
  with linearly independent differentials at a point, as many as the relative dimension, are an
  analytic chart there.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open MvPolynomial Topology

namespace Algebra.SubmersivePresentation

open TauCeti TauCeti.PointTopology

section Algebra

variable {K S ι σ : Type*} [CommRing K] [CommRing S] [Algebra K S] [Finite σ]
  (P : SubmersivePresentation K S ι σ)

/-- The coordinates of a point of a submersive presentation at the variables outside the range
of `P.map`. These are the smooth local parameters, and they are local coordinates on the points
(`Algebra.SubmersivePresentation.isLocalHomeomorph_pointCoords`). -/
def pointCoords (x : S →ₐ[K] K) : ↥(Set.range P.map)ᶜ → K :=
  fun i ↦ x (P.val i)

@[simp]
theorem pointCoords_apply (x : S →ₐ[K] K) (i : ↥(Set.range P.map)ᶜ) :
    P.pointCoords x i = x (P.val i) := (rfl)

variable [TopologicalSpace K]

@[continuity, fun_prop]
theorem continuous_pointCoords : Continuous P.pointCoords :=
  continuous_pi fun i ↦ by
    simpa only [pointCoords_apply] using PointTopology.continuous_eval (P.val i)

end Algebra

open TrivSqZeroExt
open scoped DualNumber Matrix

section CommRing

variable {K S ι σ : Type*} [CommRing K] [CommRing S] [Algebra K S] [Finite σ]
  (P : SubmersivePresentation K S ι σ)

/-- A point `x` takes the value `Q(x)` at the element of `S` given by a polynomial `Q` in the
generators. -/
private theorem apply_aeval_val (x : S →ₐ[K] K) (Q : MvPolynomial ι K) :
    x (aeval P.val Q) = eval (fun i ↦ x (P.val i)) Q := by
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]

/-- A point `y` with values in the dual numbers `K[ε]` over `x` has the first-order expansion
`y (Q) = Q(x) + (∑ i, uᵢ ∂ᵢQ(x)) ε` at the element given by a polynomial `Q` in the generators,
where `uᵢ` is the `ε`-part of `y` at the `i`-th generator. -/
private theorem snd_apply_aeval_val [Fintype ι] {x : S →ₐ[K] K} {y : S →ₐ[K] K[ε]}
    (hy : (fstHom K K K).comp y = x) (Q : MvPolynomial ι K) :
    (y (aeval P.val Q)).snd =
      ∑ i, (y (P.val i)).snd * eval (fun i ↦ x (P.val i)) (pderiv i Q) := by
  have hval (i : ι) : y (P.val i) = inl (x (P.val i)) + inr (y (P.val i)).snd := by
    rw [← hy, AlgHom.comp_apply, fstHom_apply, inl_fst_add_inr_snd_eq]
  rw [MvPolynomial.comp_aeval_apply, funext hval, MvPolynomial.aeval_inl_add_inr, snd_add,
    snd_inl, snd_inr, zero_add]
  simp only [MvPolynomial.aeval_eq_eval, smul_eq_mul, mul_comm]

/-- For a point `y` with values in the dual numbers `K[ε]` over `x`, the Jacobian matrix at `x` of
polynomials `q` maps the vector of `ε`-parts of `y` at the generators to the `ε`-parts of `y` at the
elements given by the `q k`. -/
private theorem mulVec_snd_apply_val [Fintype ι] {x : S →ₐ[K] K} {y : S →ₐ[K] K[ε]}
    (hy : (fstHom K K K).comp y = x) {ρ : Type*} (q : ρ → MvPolynomial ι K) :
    TauCeti.jacobiMatrixAt q (fun i ↦ x (P.val i)) *ᵥ (fun i ↦ (y (P.val i)).snd) =
      fun k ↦ (y (aeval P.val (q k))).snd := funext fun k ↦ by
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans (P.snd_apply_aeval_val hy _).symm

/-- At a point `x` of a submersive presentation, the kernel of the Jacobian matrix of the
relations is complementary to the vectors vanishing outside `Set.range P.map`. -/
private theorem isCompl_ker [Fintype ι] (x : S →ₐ[K] K) :
    IsCompl (LinearMap.ker (TauCeti.jacobiMatrixAt P.relation fun i ↦ x (P.val i)).mulVecLin)
      (LinearMap.ker (LinearMap.funLeft K K (Subtype.val : ↥(Set.range P.map)ᶜ → ι))) := by
  classical
  let := Fintype.ofFinite σ
  exact Matrix.isCompl_ker_mulVecLin_ker_funLeft _ P.map_inj
    (P.isUnit_det_jacobiMatrixAt_submatrix x)

/-- **Smoothness gives a nonvanishing partial derivative.** At every point `x` of a submersive
presentation of positive dimension, a variable `i` outside `Set.range P.map` has nonzero
differential: a dual-number point over `x` has nonzero `ε`-part at `P.val i`. -/
private theorem exists_snd_ne_zero [Nontrivial K] (hP : P.dimension ≠ 0)
    (x : S →ₐ[K] K) :
    ∃ (i : ι) (y : S →ₐ[K] K[ε]), (fstHom K K K).comp y = x ∧ (y (P.val i)).snd ≠ 0 := by
  classical
  have : Finite ι := Nat.finite_of_card_ne_zero fun h ↦
    hP (by rw [Presentation.dimension, h, Nat.zero_sub])
  let := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range P.map := by
    by_contra! h
    have := Nat.card_le_card_of_surjective P.map fun i ↦ h i
    rw [Presentation.dimension] at hP
    omega
  -- a vector `a` in the kernel of the Jacobian with `a i = 1`
  have hmem := Submodule.mem_top (R := K) (x := (Pi.single i 1 : ι → K))
  rw [← (P.isCompl_ker x).sup_eq_top, Submodule.mem_sup] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have hbi : b i = 0 := congr_fun (LinearMap.mem_ker.mp hb) ⟨i, hi⟩
  have hai : a i = 1 := by simpa [hbi] using congr_fun hab i
  -- the point `Xⱼ ↦ xⱼ + aⱼ ε`, a solution since `a` is in the kernel of the Jacobian
  have hz (r : σ) :
      aeval (fun j ↦ inl (x (P.val j)) + inr (a j) : ι → K[ε]) (P.relation r) = 0 := by
    apply TrivSqZeroExt.ext
    · rw [MvPolynomial.aeval_inl_add_inr, fst_add, fst_inl, fst_inr, add_zero, fst_zero,
        MvPolynomial.aeval_eq_eval, ← P.apply_aeval_val, P.aeval_val_relation, map_zero]
    · rw [snd_zero, ← TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]
      exact congr_fun (LinearMap.mem_ker.mp ha) r
  refine ⟨i, P.toPresentation.lift _ hz, AlgHom.ext fun s ↦ ?_, by simp [hai]⟩
  rw [← P.aeval_val_σ s, AlgHom.comp_apply, MvPolynomial.comp_aeval_apply,
    MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  simp

end CommRing

section Field

variable {K S ι σ : Type*} [Field K] [CommRing S] [Algebra K S] [Finite σ]
  (P : SubmersivePresentation K S ι σ)

/-- The kernel of the Jacobian matrix of a submersive presentation at a point has at most the
dimension of the presentation: it meets the vectors vanishing at the variables outside
`Set.range P.map` only in `0`. -/
private theorem finrank_ker_le [Fintype ι] (x : S →ₐ[K] K) :
    Module.finrank K
      (LinearMap.ker (TauCeti.jacobiMatrixAt P.relation fun i ↦ x (P.val i)).mulVecLin) ≤
        P.dimension := by
  classical
  let g := (LinearMap.funLeft K K (Subtype.val : ↥(Set.range P.map)ᶜ → ι)).domRestrict
    (LinearMap.ker (TauCeti.jacobiMatrixAt P.relation fun i ↦ x (P.val i)).mulVecLin)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv ↦
      Subtype.ext (Submodule.disjoint_def.mp (P.isCompl_ker x).disjoint v v.property hv)
  refine (LinearMap.finrank_le_finrank_of_injective hg).trans_eq ?_
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_compl _ (Set.toFinite _), Set.ncard_range_of_injective P.map_inj,
    Presentation.dimension]

/-- If at a point `x` every nontrivial linear combination of the elements `t k` has nonzero
differential, then the gradients of the polynomials `P.σ (t k)` lifting the `t k` map the kernel of
the Jacobian matrix of the relations onto the full space `K` to the power `τ`. -/
private theorem surjective_domRestrict_ker [Fintype ι] {τ : Type*} [Fintype τ] {x : S →ₐ[K] K}
    {t : τ → S} (ht : ∀ c : τ → K, c ≠ 0 → ∃ y : S →ₐ[K] K[ε], (fstHom K K K).comp y = x ∧
      ∑ k, c k * (y (t k)).snd ≠ 0) :
    Function.Surjective
      ((TauCeti.jacobiMatrixAt (fun k ↦ P.σ (t k)) fun i ↦ x (P.val i)).mulVecLin.domRestrict
        (LinearMap.ker (TauCeti.jacobiMatrixAt P.relation fun i ↦ x (P.val i)).mulVecLin)) := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hne
  -- a nonzero functional `φ` vanishing on the image is a combination of the `t k`
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  obtain ⟨y, hy, hyt⟩ := ht (fun k ↦ φ (Pi.single k 1)) fun h0 ↦ hφ <|
    LinearMap.pi_ext' fun k ↦ LinearMap.ext_ring (congr_fun h0 k)
  have hker : (fun i ↦ (y (P.val i)).snd) ∈
      LinearMap.ker (TauCeti.jacobiMatrixAt P.relation fun i ↦ x (P.val i)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, P.mulVec_snd_apply_val hy]
    ext j
    rw [P.aeval_val_relation, map_zero, snd_zero, Pi.zero_apply]
  have h0 : φ (fun k ↦ (y (t k)).snd) = 0 := by
    refine LinearMap.mem_ker.mp (hle (LinearMap.mem_range.mpr ⟨⟨_, hker⟩, ?_⟩))
    rw [LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, P.mulVec_snd_apply_val hy]
    simp only [P.aeval_val_σ]
  rw [LinearMap.pi_apply_eq_sum_univ] at h0
  refine hyt ((Finset.sum_congr rfl fun k _ ↦ ?_).trans h0)
  rw [mul_comm, smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

/-- **Elements with independent differentials complete the Jacobian.** Let `t k` be as many
elements as the dimension of a submersive presentation, and suppose that at the point `x` every
nontrivial linear combination of the `t k` has nonzero differential: some point `y` with values in
the dual numbers over `x` has nonzero `ε`-part at it. Then the Jacobian matrix of the relations at
`x`, together with the gradients of the polynomials `P.σ (t k)` lifting the `t k`, is invertible. -/
private theorem bijective_mulVec [Fintype ι] {τ : Type*} [Fintype τ]
    (hP : P.dimension = Fintype.card τ) {x : S →ₐ[K] K} {t : τ → S}
    (ht : ∀ c : τ → K, c ≠ 0 → ∃ y : S →ₐ[K] K[ε], (fstHom K K K).comp y = x ∧
      ∑ k, c k * (y (t k)).snd ≠ 0) :
    Function.Bijective fun v ↦
      (TauCeti.jacobiMatrixAt P.relation (fun i ↦ x (P.val i)) *ᵥ v,
        TauCeti.jacobiMatrixAt (fun k ↦ P.σ (t k)) (fun i ↦ x (P.val i)) *ᵥ v) := by
  let := Fintype.ofFinite σ
  set A := TauCeti.jacobiMatrixAt P.relation fun i ↦ x (P.val i)
  set B := TauCeti.jacobiMatrixAt (fun k ↦ P.σ (t k)) fun i ↦ x (P.val i)
  -- `B` maps `ker A` onto a space of at least its dimension, so it is injective there
  have hg : Function.Surjective (B.mulVecLin.domRestrict (LinearMap.ker A.mulVecLin)) :=
    P.surjective_domRestrict_ker ht
  have hgi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <| le_antisymm
    ((P.finrank_ker_le x).trans_eq (by rw [Module.finrank_fintype_fun_eq_card, hP]))
      (LinearMap.finrank_le_finrank_of_surjective hg)).mpr hg
  let M := A.mulVecLin.prod B.mulVecLin
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero] at hv
    have h0 : (⟨v, LinearMap.mem_ker.mpr hv.1⟩ : LinearMap.ker A.mulVecLin) = 0 :=
      hgi (by rw [LinearMap.domRestrict_apply, map_zero, hv.2])
    exact congrArg Subtype.val h0
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  have hle := P.card_relations_le_card_vars_of_isFinite
  rw [Presentation.dimension] at hP
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card] at hle hP ⊢
  omega

end Field

section Chart

open TauCeti.PointTopology

variable {K S ι σ : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CommRing S]
  [Algebra K S] [Finite σ] (P : SubmersivePresentation K S ι σ)

/-- If the gradients at `x` of polynomials `T k` in the generators complete the Jacobian matrix of
the relations to an invertible one, then evaluation at the elements given by the `T k` is an
analytic chart at `x`. -/
private theorem exists_isAnalyticChart_of_bijective [Fintype ι] {τ : Type*} [Fintype τ]
    (x : S →ₐ[K] K) (T : τ → MvPolynomial ι K)
    (hT : Function.Bijective fun v ↦
      (TauCeti.jacobiMatrixAt P.relation (fun i ↦ x (P.val i)) *ᵥ v,
        TauCeti.jacobiMatrixAt T (fun i ↦ x (P.val i)) *ᵥ v)) :
    ∃ e : OpenPartialHomeomorph (S →ₐ[K] K) (τ → K),
      x ∈ e.source ∧ (∀ y k, e y k = y (aeval P.val (T k))) ∧ IsAnalyticChart e := by
  let h := P.toPresentation.pointsHomeomorphZeroSet (K := K)
  obtain ⟨e, hx, he, han⟩ := TauCeti.exists_openPartialHomeomorph_zeroSet_eval P.relation T (h x)
    (by simpa only [h, Presentation.coe_pointsHomeomorphZeroSet_apply] using hT)
  -- a point takes at `a` the value of the polynomial `P.σ a` at its zero of the relations
  have hval (y : S →ₐ[K] K) (a : S) : y a = aeval (h y).val (P.σ a) := by
    rw [Presentation.coe_pointsHomeomorphZeroSet_apply, MvPolynomial.aeval_eq_eval,
      ← P.apply_aeval_val, P.aeval_val_σ]
  have heval (y : S →ₐ[K] K) (k : τ) : e (h y) k = y (aeval P.val (T k)) := by
    rw [he, P.apply_aeval_val, Presentation.coe_pointsHomeomorphZeroSet_apply]
  refine ⟨h.toOpenPartialHomeomorph.trans e, by simpa using hx, heval,
    .of_apply_eq (fun k ↦ aeval P.val (T k)) (fun y _ ↦ heval y) fun w hw a ↦ ?_⟩
  have hw' : AnalyticAt K (fun w ↦ (e.symm w).val) w := han w (by simpa using hw)
  refine (AnalyticAt.aeval_mvPolynomial (fun i ↦ analyticAt_pi_iff.1 hw' i) (P.σ a)).congr
    (.of_forall fun w ↦ ?_)
  simp [hval _ a]

/-- **Smooth local parameters are an analytic chart.** At every point of a submersive presentation,
the variables outside `Set.range P.map` are the coordinates of an analytic chart. -/
theorem exists_isAnalyticChart [Finite ι] [Fintype ↥(Set.range P.map)ᶜ] (x : S →ₐ[K] K) :
    ∃ e : OpenPartialHomeomorph (S →ₐ[K] K) (↥(Set.range P.map)ᶜ → K),
      x ∈ e.source ∧ (∀ y, e y = P.pointCoords y) ∧ IsAnalyticChart e := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  let T : ↥(Set.range P.map)ᶜ → MvPolynomial ι K := fun i ↦ X i.val
  -- the gradients of the free variables pick out the free coordinates
  have hT (v : ι → K) :
      TauCeti.jacobiMatrixAt T (fun i ↦ x (P.val i)) *ᵥ v =
        LinearMap.funLeft K K Subtype.val v := by
    ext i
    simp [T, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, pderiv_X, Pi.single_apply]
  let L := LinearMap.equivProdOfSurjectiveOfIsCompl _ _
    (LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_of_isUnit_det_submatrix _ P.map_inj
      (P.isUnit_det_jacobiMatrixAt_submatrix x)))
    (LinearMap.range_eq_top.2
      (LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective))
    (P.isCompl_ker x)
  obtain ⟨e, hx, he, hea⟩ := P.exists_isAnalyticChart_of_bijective x T (by
    convert L.bijective using 2 with v
    rw [LinearMap.equivProdOfSurjectiveOfIsCompl_apply, Matrix.mulVecLin_apply, hT])
  exact ⟨e, hx, fun y ↦ funext fun i ↦ by simp [he, T], hea⟩

/-- **Local charts on the points of a submersive presentation.** The values of a point at the
variables outside the range of `P.map` form a local homeomorphism from the points, with their
evaluation topology, to `K` to the power `ι ∖ range P.map`. -/
theorem isLocalHomeomorph_pointCoords [Finite ι] : IsLocalHomeomorph P.pointCoords := by
  let := Fintype.ofFinite ↥(Set.range P.map)ᶜ
  refine IsLocalHomeomorph.mk _ fun x ↦ ?_
  obtain ⟨e, hx, he, -⟩ := P.exists_isAnalyticChart x
  exact ⟨e, hx, fun y _ ↦ (he y).symm⟩

end Chart

end Algebra.SubmersivePresentation

namespace Algebra.IsStandardSmoothOfRelativeDimension

open TrivSqZeroExt
open scoped DualNumber

variable {K A : Type*} [CommRing K] [Nontrivial K] [CommRing A] [Algebra K A]

/-- **Smoothness gives a nonvanishing differential.** At every point `x` of a standard smooth
`K`-algebra of positive relative dimension, over a nontrivial commutative ring `K`, some element
`t` has nonzero differential: some point with values in the dual numbers `K[ε]` over `x` has
nonzero `ε`-part at `t`. -/
theorem exists_snd_ne_zero {n : ℕ} [IsStandardSmoothOfRelativeDimension n K A] (hn : n ≠ 0)
    (x : A →ₐ[K] K) :
    ∃ (t : A) (y : A →ₐ[K] K[ε]), (fstHom K K K).comp y = x ∧ (y t).snd ≠ 0 := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := ‹IsStandardSmoothOfRelativeDimension n K A›.out
  obtain ⟨i, y, hy, hyi⟩ := P.exists_snd_ne_zero (hP ▸ hn) x
  exact ⟨P.val i, y, hy, hyi⟩

end Algebra.IsStandardSmoothOfRelativeDimension

namespace Algebra

open TauCeti.PointTopology

variable {K A : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CommRing A] [Algebra K A]

/-- Every point `x` of a standard smooth `K`-algebra has an analytic chart: an open partial
homeomorphism from the points, with their evaluation topology, to `Kⁿ`, whose source contains `x`,
which is evaluation at finitely many elements `a i` of `A`, and whose inverse is analytic. Here `n`
is the dimension of the cotangent space `𝔪 ⧸ 𝔪 ^ 2` at `x`, for `𝔪` the kernel of `x`. -/
theorem IsStandardSmooth.exists_openPartialHomeomorph_points [IsStandardSmooth K A]
    (x : A →ₐ[K] K) :
    ∃ (e : OpenPartialHomeomorph (A →ₐ[K] K)
        (Fin (Module.finrank K (RingHom.ker (x : A →+* K)).Cotangent) → K))
      (a : Fin (Module.finrank K (RingHom.ker (x : A →+* K)).Cotangent) → A),
      x ∈ e.source ∧ (∀ y i, e y i = y (a i)) ∧ IsAnalyticChart e := by
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := ‹IsStandardSmooth K A›.out
  let := Fintype.ofFinite ↥(Set.range P.map)ᶜ
  obtain ⟨e, hx, he, hea⟩ := P.exists_isAnalyticChart x
  let c := Finite.equivFinOfCardEq (x.finrank_kerCotangent_of_submersivePresentation P).symm
  refine ⟨_, fun i ↦ P.val (c.symm i), hx, fun y i ↦ ?_,
    hea.transHomeomorph_continuousLinearEquiv (.piCongrLeft K (fun _ ↦ K) c)⟩
  obtain ⟨i, rfl⟩ := c.surjective i
  simp [he, ContinuousLinearEquiv.piCongrLeft_apply_apply]

/-- **Local charts on the points of a smooth algebra.** Every point `x` of a smooth `K`-algebra
has an analytic chart: an open partial homeomorphism from the points, with their evaluation
topology, to `Kⁿ`, whose source contains `x`, where `n` is the dimension of the cotangent space
`𝔪 ⧸ 𝔪 ^ 2` at `x`, for `𝔪` the kernel of `x`. There is `g : A` with `x g ≠ 0` such that every
point of the source sends `g` to a unit, and the chart is evaluation at finitely many elements `b i`
of the localization `A[1/g]`, through the unique extension of a point to `A[1/g]`. -/
theorem Smooth.exists_openPartialHomeomorph_points [Smooth K A] (x : A →ₐ[K] K) :
    ∃ (e : OpenPartialHomeomorph (A →ₐ[K] K)
        (Fin (Module.finrank K (RingHom.ker (x : A →+* K)).Cotangent) → K)) (g : A)
      (b : Fin (Module.finrank K (RingHom.ker (x : A →+* K)).Cotangent) → Localization.Away g),
      x ∈ e.source ∧ x g ≠ 0 ∧ e.source ⊆ {y | IsUnit (y g)} ∧
      (∀ (y : Localization.Away g →ₐ[K] K) i,
        e (y.comp (IsScalarTower.toAlgHom K A (Localization.Away g))) i = y (b i)) ∧
      IsAnalyticChart e := by
  obtain ⟨g, _, hj, y, rfl⟩ := exists_isStandardSmooth_isOpenEmbedding_localization (A := K) x
  have : FormallyEtale A (Localization.Away g) := .of_isLocalization (Submonoid.powers g)
  have hg (z : Localization.Away g →ₐ[K] K) :
      IsUnit (z.comp (IsScalarTower.toAlgHom K A (Localization.Away g)) g) :=
    (IsLocalization.Away.algebraMap_isUnit g).map z
  rw [y.kerCotangentEquivOfFormallyEtale.finrank_eq]
  obtain ⟨e, b, he, heb, hea⟩ := IsStandardSmooth.exists_openPartialHomeomorph_points y
  refine ⟨e.liftOpenEmbedding hj, g, b, Set.mem_image_of_mem _ he, (hg y).ne_zero, ?_,
    fun z i ↦ ?_, hea.liftOpenEmbedding_localization g hj⟩
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    rintro _ ⟨z, -, rfl⟩
    exact hg z
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, heb]

section IndependentDifferentials

open TrivSqZeroExt
open scoped DualNumber

/-- **Elements with independent differentials are an analytic chart.** Let `A` be a standard
smooth `K`-algebra, `x` a point of `A`, and `t k` as many elements of `A` as its relative dimension,
such that every nontrivial linear combination of the `t k` has nonzero differential at `x`: some
point `y` with values in the dual numbers `K[ε]` over `x` has nonzero `ε`-part at it. Then
`z ↦ (z (t k))ₖ` is an analytic chart of the points at `x`. -/
theorem IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_apply_pi {τ : Type*}
    [Fintype τ] [IsStandardSmoothOfRelativeDimension (Nat.card τ) K A] {x : A →ₐ[K] K} {t : τ → A}
    (ht : ∀ c : τ → K, c ≠ 0 → ∃ y : A →ₐ[K] K[ε], (fstHom K K K).comp y = x ∧
      ∑ k, c k * (y (t k)).snd ≠ 0) :
    ∃ e : OpenPartialHomeomorph (A →ₐ[K] K) (τ → K), x ∈ e.source ∧ (∀ z k, e z k = z (t k)) ∧
      IsAnalyticChart e := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := ‹IsStandardSmoothOfRelativeDimension (Nat.card τ) K A›.out
  let := Fintype.ofFinite ι
  obtain ⟨e, hx, he, hea⟩ := P.exists_isAnalyticChart_of_bijective x (fun k ↦ P.σ (t k))
    (P.bijective_mulVec (hP.trans Nat.card_eq_fintype_card) ht)
  exact ⟨e, hx, fun z k ↦ by simpa [P.aeval_val_σ] using he z k, hea⟩

end IndependentDifferentials

end Algebra
