/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Data.Finsupp.UpperSet
public import TauCeti.RingTheory.MvPolynomial.Evaluation.CofactorForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.ReducedNormalForm
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Quotient.Flat
import TauCeti.RingTheory.MvPolynomial.Quotient.Monomial

/-!
# Flat families of ideals cut out by points

Let `k` be a field and `σ` a set of variables. An ideal `I` of `k[X_s : s ∈ σ]` is *cut out in the
chart `c` by points `p a ∈ k ^ σ`, with ranks `n` up to `i`* (`TauCeti.IsCutOut r i n c p I`) if
`X c - 1 ∈ I`, for every `j` the forms of degree `r ^ j` modulo `I` have `Module.finrank` equal to
`n j` (which is `0` for an infinite-dimensional space, so the ranks are meaningful for finite `σ`),
and for `j ≤ i` a form of degree `r ^ j` lies in `I` if and only if it vanishes at all the `p a`.

The main result, `TauCeti.IsCutOut.eq_map_and_flat`, says that such ideals form flat families.
Let `σ` be finite, `φ : A →+* k` a local homomorphism, `ψ b : A →+* K` ring maps to a field with no
common nonzero kernel element, `1 < r`, `i` a degree bound for `n`
(`TauCeti.IsDegreeBound σ r n i`) and `P a ∈ A ^ σ` points. If `I₀` is cut out in the chart `c` by
the `φ ∘ P a` and each `I b` by the `ψ b ∘ P a`, all with ranks `n` up to `i`, and `T` is the ideal
of polynomials over `A` whose image under each `ψ b` lies in `I b`, then `I₀` is the image of `T`
under `φ` and `A[X] ⧸ T` is flat over `A`.

The proof fixes a monomial order and calls an exponent leading if it leads the nonzero reduction
along `φ` of a form in `T` whose reduction lies in `I₀`. Division by forms with given leading
exponents (`TauCeti.map_homogeneousSubmodule_eq_map_restrictSupport`) shows that the remaining
standard monomials of degree `d` span the forms of degree `d` modulo any ideal containing the image
of `T`. The determinants `TauCeti.cofactorForm` of monomials against their values at the points lie
in `T`, and show that there are at most `n j` standard monomials of degree `r ^ j` for `j ≤ i`
(`TauCeti.IsCutOut.ncard_sdiff_reducedLeadingExponents_le`), hence for all `j` by the degree bound.
Comparing with the ranks, the standard monomials are independent modulo `I₀` and modulo `T`
(`TauCeti.eq_zero_of_mem_restrictSupport_sdiff_reducedLeadingExponents`), which gives both claims;
flatness follows from `TauCeti.flat_of_exists_restrictSupport_of_eq_zero`. Homogenization by the
coordinate `X c` (`TauCeti.exists_isHomogeneous_sub_one_dvd_sub`, applied in
`TauCeti.exists_mem_restrictSupport_sdiff_reducedLeadingExponents_mkₐ_eq`) passes from forms of
degree `r ^ j` to all polynomials of total degree at most `j`. The cofactor forms are in
`TauCeti.RingTheory.MvPolynomial.Evaluation.CofactorForm`, and the division step and the reduced
leading exponents in `TauCeti.RingTheory.MvPolynomial.Groebner.ReducedNormalForm`.

## Main declarations

* `TauCeti.IsCutOut`: an ideal cut out in a chart by points, with prescribed ranks.
* `TauCeti.chartIdeal`: the ideal of a set of vectors in a chart, the vanishing ideal of the
  vectors `v / v c` with `v c ≠ 0`.
* `MvPolynomial.IsHomogeneous.mem_chartIdeal_iff`: a form lies in the chart ideal iff it vanishes
  at the vectors `v` with `v c ≠ 0`.
* `TauCeti.IsCutOut.det_eq_zero_iff`: monomials of degree `r ^ j`, `j ≤ i`, are dependent modulo
  such an ideal iff all their minors at the points vanish.
* `TauCeti.IsCutOut.map_cofactorForm_mem`: the cofactor forms at the points lie in the ideal.
* `TauCeti.IsCutOut.ncard_sdiff_reducedLeadingExponents_le`: the count of standard monomials.
* `TauCeti.IsCutOut.eq_map_and_flat`: ideals cut out by images of the same points form a flat
  family.

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (`New.Variety.ThetaNull.IsCutOut`,
  `New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut` and the lemmas before it). The degree
  bound is `TauCeti.IsDegreeBound` in place of the source's `IsCutDegree`.
-/

public section

noncomputable section

open Finsupp Set MvPolynomial Module Submodule Ideal.Quotient Matrix

namespace TauCeti

variable {ι κ σ A k K : Type*} [CommRing A] [Field k]

/-! ### Ideals cut out by points -/

/-- An ideal `I` of polynomials over the field `k` in the variables `σ` is *cut out in the chart
`c` by the points `p a ∈ k ^ σ`, with ranks `n` up to `i`*: `X c - 1 ∈ I`, for every `j` the forms
of degree `r ^ j` modulo `I` have `Module.finrank` equal to `n j` (which is `0` for an
infinite-dimensional space, so the ranks are meaningful for finite `σ`), and for `j ≤ i` a form of
degree `r ^ j` lies in `I` iff it vanishes at all the points `p a`. -/
structure IsCutOut (r i : ℕ) (n : ℕ → ℕ) (c : σ) (p : ι → σ → k)
    (I : Ideal (MvPolynomial σ k)) : Prop where
  /-- The coordinate `X c` is `1` modulo `I`: the ideal lives in the affine chart `c`. -/
  X_sub_one_mem : X c - 1 ∈ I
  /-- The forms of degree `r ^ j` modulo `I` have `Module.finrank` equal to `n j` (which is `0` for
  an infinite-dimensional space). -/
  finrank_map_homogeneousSubmodule (j : ℕ) :
    finrank k ((homogeneousSubmodule σ k (r ^ j)).map (mkₐ k I).toLinearMap) = n j
  /-- For `j ≤ i`, a form of degree `r ^ j` lies in `I` iff it vanishes at all the points. -/
  mem_iff_forall_eval_eq_zero (j : ℕ) (hj : j ≤ i) (f : MvPolynomial σ k)
    (hf : f ∈ homogeneousSubmodule σ k (r ^ j)) : f ∈ I ↔ ∀ a : ι, eval (p a) f = 0

/-- Scaling each point `p a` by a nonzero scalar `u a` preserves the condition that `I` is cut out
by `p`, because the vanishing condition is only tested on homogeneous polynomials. -/
theorem isCutOut_smul_iff {r i : ℕ} {n : ℕ → ℕ} {c : σ} {p : ι → σ → k}
    {I : Ideal (MvPolynomial σ k)} {u : ι → k} (hu : ∀ a, u a ≠ 0) :
    IsCutOut r i n c (fun a ↦ u a • p a) I ↔ IsCutOut r i n c p I := by
  have h (j : ℕ) (f : MvPolynomial σ k) (hf : f ∈ homogeneousSubmodule σ k (r ^ j)) :
      (∀ a : ι, eval (u a • p a) f = 0) ↔ ∀ a : ι, eval (p a) f = 0 :=
    forall_congr' fun a ↦
      not_iff_not.mp (((mem_homogeneousSubmodule _ _).mp hf).eval_smul_ne_zero_iff (hu a) (p a))
  exact ⟨fun hI ↦ ⟨hI.X_sub_one_mem, hI.finrank_map_homogeneousSubmodule,
      fun j hj f hf ↦ (hI.mem_iff_forall_eval_eq_zero j hj f hf).trans (h j f hf)⟩,
    fun hI ↦ ⟨hI.X_sub_one_mem, hI.finrank_map_homogeneousSubmodule,
      fun j hj f hf ↦ (hI.mem_iff_forall_eval_eq_zero j hj f hf).trans (h j f hf).symm⟩⟩

/-- The ideal of a set `Z ⊆ k ^ σ` in the chart `c`: the vanishing ideal of the vectors `v / v c`,
`v ∈ Z` with `v c ≠ 0`. -/
def chartIdeal (Z : Set (σ → k)) (c : σ) : Ideal (MvPolynomial σ k) :=
  vanishingIdeal k ((fun v j ↦ v j / v c) '' {v ∈ Z | v c ≠ 0})

/-- A polynomial lies in the ideal of `Z` in the chart `c` iff it vanishes at `v / v c` for every
`v ∈ Z` with `v c ≠ 0`. -/
@[simp]
theorem mem_chartIdeal {Z : Set (σ → k)} {c : σ} {f : MvPolynomial σ k} :
    f ∈ chartIdeal Z c ↔ ∀ v ∈ Z, v c ≠ 0 → eval (fun j ↦ v j / v c) f = 0 := by
  simp only [chartIdeal, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_sep_iff, and_imp,
    aeval_eq_eval]

/-- The ideal of a set in the chart `c` contains `X c - 1`. -/
theorem X_sub_one_mem_chartIdeal {Z : Set (σ → k)} {c : σ} : X c - 1 ∈ chartIdeal Z c :=
  mem_chartIdeal.2 fun v _ hv ↦ by simp [div_self hv]

/-- A homogeneous polynomial lies in the ideal of `Z` in the chart `c` iff it vanishes at every
`v ∈ Z` with `v c ≠ 0`. -/
theorem _root_.MvPolynomial.IsHomogeneous.mem_chartIdeal_iff {Z : Set (σ → k)} {c : σ} {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) :
    f ∈ chartIdeal Z c ↔ ∀ v ∈ Z, v c ≠ 0 → MvPolynomial.eval v f = 0 := by
  rw [mem_chartIdeal]
  refine forall₂_congr fun v _ ↦ imp_congr_right fun hc ↦ ?_
  -- the point `v / v c` is `(v c)⁻¹ • v`
  have h : (fun j ↦ v j / v c) = (v c)⁻¹ • v := by
    ext j
    simp [div_eq_inv_mul]
  rw [h, hf.eval_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]

/-- The ideal of a set in a chart is antitone in the set. -/
theorem chartIdeal_anti_mono {Z Z' : Set (σ → k)} {c : σ} (h : Z ⊆ Z') :
    chartIdeal Z' c ≤ chartIdeal Z c :=
  vanishingIdeal_anti_mono (Set.image_mono fun _ hv ↦ ⟨h hv.1, hv.2⟩)

/-- Let `I` be cut out in the chart `c` by the points `p a`, with ranks `n` up to `i`. Monomials
`μ b`, `b < q`, of a degree `r ^ j` with `j ≤ i` are dependent modulo `I` iff the `q × q`
determinant of their values at `q` of the points vanishes for every choice of the points
(repetitions allowed). -/
theorem IsCutOut.det_eq_zero_iff {r i j q : ℕ} {n : ℕ → ℕ} {c : σ} {p : ι → σ → k}
    {I : Ideal (MvPolynomial σ k)} (hI : IsCutOut r i n c p I) (hj : j ≤ i)
    {μ : Fin q → σ →₀ ℕ} (hμ : ∀ b, (μ b).degree = r ^ j) :
    (∀ a : Fin q → ι, (of fun s b : Fin q ↦ eval (p (a s)) (monomial (μ b) 1)).det = 0) ↔
      ¬LinearIndependent k fun b ↦ mkₐ k I (monomial (μ b) 1) := by
  -- A combination of the monomials lies in `I` iff it vanishes at all the points.
  have h_rel (t : Fin q → k) : ∑ b, t b • mkₐ k I (monomial (μ b) 1) = 0 ↔
      ∑ b, t b • (fun x : ι ↦ eval (p x) (monomial (μ b) 1)) = 0 := by
    have h_form : ∑ b, t b • monomial (μ b) (1 : k) ∈ homogeneousSubmodule σ k (r ^ j) :=
      sum_smul_mem _ t fun b _ ↦ isHomogeneous_monomial 1 (hμ b)
    simp_rw [← map_smul (mkₐ k I)]
    rw [← map_sum, mkₐ_eq_mk, eq_zero_iff_mem, hI.mem_iff_forall_eval_eq_zero j hj _ h_form]
    simp [funext_iff]
  refine (det_eval_eq_zero_iff_not_linearIndependent
    (v := fun b x ↦ eval (p x) (monomial (μ b) 1))).trans ?_
  simp only [Fintype.linearIndependent_iff, h_rel]

/-- Let `I` be cut out in the chart `c` by the points `ρ ∘ P a`, with ranks `n` up to `i`, and let
`j ≤ i`. The image under `ρ` of the cofactor form of `n j + 1` monomials of degree `r ^ j` at
`n j` of the points `P a` lies in `I`. -/
theorem IsCutOut.map_cofactorForm_mem [Finite σ] {ρ : A →+* k} {r i j : ℕ} {n : ℕ → ℕ} {c : σ}
    {P : ι → σ → A} {I : Ideal (MvPolynomial σ k)} (hI : IsCutOut r i n c (fun a ↦ ρ ∘ P a) I)
    (hj : j ≤ i) (a : Fin (n j) → ι) {μ : Fin (n j + 1) → σ →₀ ℕ}
    (hμ : ∀ b, (μ b).degree = r ^ j) :
    (cofactorForm (fun s ↦ P (a s)) μ).map ρ ∈ I := by
  -- Modulo `I` the forms have rank `n j` only, so the monomials are dependent.
  have h_dep : ¬LinearIndependent k fun b ↦ mkₐ k I (monomial (μ b) 1) := by
    intro h_indep
    let v (b : Fin (n j + 1)) : (homogeneousSubmodule σ k (r ^ j)).map (mkₐ k I).toLinearMap :=
      ⟨mkₐ k I (monomial (μ b) 1), mem_map_of_mem (isHomogeneous_monomial 1 (hμ b))⟩
    have hv : LinearIndependent k v := .of_comp (Submodule.subtype _) h_indep
    simpa [hI.finrank_map_homogeneousSubmodule] using hv.fintype_card_le_finrank
  refine (hI.mem_iff_forall_eval_eq_zero j hj _
    ((isHomogeneous_cofactorForm _ hμ).map ρ)).mpr fun x ↦ ?_
  -- The value of the form at a point `x` is the minor at the points `x, a 0, a 1, …`.
  have h_pts : vecCons (ρ ∘ P x) (fun s ↦ ρ ∘ P (a s)) = fun s ↦ ρ ∘ P (vecCons x a s) :=
    funext fun s ↦ Fin.cases (by simp) (fun _ ↦ by simp) s
  rw [map_cofactorForm, eval_cofactorForm, h_pts]
  exact (hI.det_eq_zero_iff hj hμ).mpr h_dep (vecCons x a)

/-- Let `φ : A →+* k` be a ring map to a field and `I₀` cut out in the chart `c` by the points
`φ ∘ P a`, with ranks `n` up to `i`, and let `j ≤ i`. If `T` contains the cofactor form of any
`n j + 1` monomials of degree `r ^ j` at any `n j` of the `P a`, then at most `n j` monomials of
degree `r ^ j` are not reduced leading exponents of `T ⊓ φ⁻¹ I₀`, the polynomials in `T` whose
reduction lies in `I₀` (hence also at most `n j` are not reduced leading exponents of `T`, by
`TauCeti.reducedLeadingExponents_mono`). -/
theorem IsCutOut.ncard_sdiff_reducedLeadingExponents_le [Finite σ] (φ : A →+* k)
    (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) {r i j : ℕ} {n : ℕ → ℕ} {c : σ}
    {P : ι → σ → A} {I₀ : Ideal (MvPolynomial σ k)} (hI₀ : IsCutOut r i n c (fun a ↦ φ ∘ P a) I₀)
    (hj : j ≤ i)
    (h_cofactor : ∀ (a : Fin (n j) → ι) (μ : Fin (n j + 1) → σ →₀ ℕ),
      (∀ b, (μ b).degree = r ^ j) → cofactorForm (fun s ↦ P (a s)) μ ∈ T) :
    ({m : σ →₀ ℕ | m.degree = r ^ j} \
      reducedLeadingExponents φ (T ⊓ I₀.comap (MvPolynomial.map φ)) o).ncard ≤ n j := by
  classical
  -- The cofactor forms reduce into `I₀`, so they lie in `T' = T ⊓ φ⁻¹ I₀`, which reduces into
  -- `I₀`.
  set T' : Ideal (MvPolynomial σ A) := T ⊓ I₀.comap (MvPolynomial.map φ)
  have h_reduce (f) (hf : f ∈ T') : f.map φ ∈ I₀ := Ideal.mem_comap.mp (Ideal.mem_inf.mp hf).2
  set std : Set (σ →₀ ℕ) := {m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T' o
  have : Finite std := (finite_of_degree_eq (r ^ j)).sdiff
  -- Choose `n j` standard (not leading) monomials `e b` independent modulo `I₀`, and points `a`
  -- at which their minor is nonzero. Suppose that a standard monomial `m` is not among them.
  obtain ⟨e, he⟩ : ∃ e : Fin (n j) → std,
      LinearIndependent k fun b ↦ mkₐ k I₀ (monomial (e b : σ →₀ ℕ) 1) := by
    rw [← hI₀.finrank_map_homogeneousSubmodule j,
      map_homogeneousSubmodule_eq_map_restrictSupport φ T' o
        (fun _ ↦ mem_reducedLeadingExponents.mp) φ (fun _ ↦ id) h_reduce]
    exact exists_linearIndependent_mk_monomial I₀ std
  obtain ⟨a, ha⟩ : ∃ a : Fin (n j) → ι,
      (of fun s b ↦ eval (φ ∘ P (a s)) (monomial (e b : σ →₀ ℕ) 1)).det ≠ 0 := by
    by_contra! h_zero
    exact (hI₀.det_eq_zero_iff hj fun b ↦ (e b).prop.1).mp h_zero he
  -- It suffices that every standard monomial is among the `e b`.
  suffices h_surj : Function.Surjective e by
    simpa using Nat.card_le_card_of_surjective e h_surj
  intro m
  by_contra! hm
  -- `g` is the cofactor form of `m` and the `e b`, which are distinct monomials.
  let μ : Fin (n j + 1) → σ →₀ ℕ := vecCons m fun b ↦ e b
  have hμ (l : Fin (n j + 1)) : μ l ∈ std := l.cases m.prop fun b ↦ (e b).prop
  have hμ_inj : Function.Injective μ :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨b, hb⟩ ↦ hm b (Subtype.ext hb), Subtype.val_injective.comp
      (Function.Injective.of_comp (f := fun x : std ↦ mkₐ k I₀ (monomial (x : σ →₀ ℕ) 1))
        he.injective)⟩
  let g : MvPolynomial σ A := cofactorForm (fun s ↦ P (a s)) μ
  have hg_std : g ∈ restrictSupport A std := cofactorForm_mem_restrictSupport _ hμ
  have hg_mem : g ∈ T' := Ideal.mem_inf.mpr ⟨h_cofactor a μ fun l ↦ (hμ l).1,
    Ideal.mem_comap.mpr (hI₀.map_cofactorForm_mem hj a fun l ↦ (hμ l).1)⟩
  -- As `m` is not among the `e b`, the coefficient of `m` in the reduction of `g` is the minor of
  -- the `e b` at the points `a`, which is nonzero.
  have h_coeff : (g.map φ).coeff m =
      (of fun s b ↦ eval (φ ∘ P (a s)) (monomial (e b : σ →₀ ℕ) 1)).det := by
    have hm0 : (m : σ →₀ ℕ) = μ 0 := (cons_val_zero _ _).symm
    rw [hm0, map_cofactorForm, coeff_cofactorForm _ hμ_inj 0]
    simp only [Fin.val_zero, pow_zero, mul_one]
    refine congrArg det (ext fun s b ↦ ?_)
    simp [μ]
  -- So the reduction has a leading exponent; it is leading, yet occurs in `g`, so is standard.
  have h_top : o.degree (g.map φ) ∈ (g.map φ).support :=
    o.degree_mem_support (ne_zero_iff.mpr ⟨m, h_coeff.trans_ne ha⟩)
  obtain ⟨h_deg, h_not_lead⟩ : o.degree (g.map φ) ∈ std :=
    (mem_restrictSupport_iff A).mp hg_std (support_map_subset _ g h_top)
  have hg_form : g.IsHomogeneous (o.degree (g.map φ)).degree := by
    rw [Set.mem_ofPred.mp h_deg]
    exact isHomogeneous_cofactorForm _ fun l ↦ (hμ l).1
  exact h_not_lead <| mem_reducedLeadingExponents.mpr ⟨g, hg_mem, rfl, hg_form, h_top⟩

/-- Let `φ : A →+* k` be a local homomorphism to a field, `ψ b : A →+* K` ring maps to a field
with no common nonzero kernel element, `1 < r`, and `i` a degree bound for the counts `n`. If `I₀`
is cut out in the chart `c` by the points `φ ∘ P a` and each `I b` by the points `ψ b ∘ P a`, all
with ranks `n` up to `i`, and `T` is the ideal of polynomials `f` over `A` with `f.map (ψ b) ∈ I b`
for every `b`, then `I₀` is the image of `T` under `φ` and `A[X] ⧸ T` is flat over `A`. -/
theorem IsCutOut.eq_map_and_flat [Finite σ] [Field K] {φ : A →+* k} [IsLocalHom φ]
    {ψ : κ → A →+* K} {r i : ℕ} {n : ℕ → ℕ} {c : σ} {P : ι → σ → A}
    {I₀ : Ideal (MvPolynomial σ k)} {I : κ → Ideal (MvPolynomial σ K)}
    {T : Ideal (MvPolynomial σ A)} (hI₀ : IsCutOut r i n c (fun a ↦ φ ∘ P a) I₀)
    (hI : ∀ b, IsCutOut r i n c (fun a ↦ ψ b ∘ P a) (I b))
    (hψ : ∀ a : A, (∀ b, ψ b a = 0) → a = 0) (hr : 1 < r) (h_degree : IsDegreeBound σ r n i)
    (hT : ∀ f, f ∈ T ↔ ∀ b, f.map (ψ b) ∈ I b) :
    I₀ = T.map (MvPolynomial.map φ) ∧ Flat A (MvPolynomial σ A ⧸ T) := by
  -- Fix a monomial order. Call an exponent leading if it leads the nonzero reduction of a form in
  -- `T₀ = T ⊓ φ⁻¹ I₀`, else standard. In degrees `r ^ j` the standard monomials span modulo `T₀`
  -- (division) and number at most `n j` (determinants), so are independent modulo `I₀` and `T`;
  -- both claims follow.
  obtain ⟨o⟩ : Nonempty (MonomialOrder.{_, 0} σ) := MonomialOrder.nonempty_of_small
  let T₀ : Ideal (MvPolynomial σ A) := T ⊓ I₀.comap (MvPolynomial.map φ)
  have hT₀_le : T₀ ≤ T := inf_le_left
  have h_chart : X c - 1 ∈ T₀ := by
    simp [T₀, hT, (hI _).X_sub_one_mem, hI₀.X_sub_one_mem]
  -- `φ` is local, so elements with unit image under `φ` are units, with unit images everywhere.
  have h_unit_id (a : A) (ha : IsUnit (φ a)) : IsUnit (RingHom.id A a) := by
    simpa using IsUnit.of_map φ a ha
  have h_unit (b : κ) (a : A) (ha : IsUnit (φ a)) : IsUnit (ψ b a) := (IsUnit.of_map φ a ha).map _
  have h_id (f) (hf : f ∈ T₀) : f.map (RingHom.id A) ∈ T₀ := by rwa [MvPolynomial.map_id]
  -- Key step: at most `n j` monomials of degree `r ^ j` are standard. By the degree bound,
  -- `j ≤ i` suffices, and then the cofactor forms lie in `T`.
  have h_card (j : ℕ) :
      ({m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T₀ o).ncard ≤ n j :=
    isDegreeBound_iff_ncard.mp h_degree _ (isUpperSet_reducedLeadingExponents φ T₀ o)
      (fun j hj ↦ hI₀.ncard_sdiff_reducedLeadingExponents_le φ T o hj
        fun a μ hμ ↦ (hT _).mpr fun b ↦ (hI b).map_cofactorForm_mem hj a hμ) j
  -- Freeness: by the ranks of the `I b`, no nonzero polynomial supported on the standard
  -- monomials lies in `T`.
  have h_free (j : ℕ) (s : MvPolynomial σ A)
      (hs : s ∈ restrictSupport A ({m : σ →₀ ℕ | m.degree = r ^ j} \
        reducedLeadingExponents φ T₀ o)) (hsT : s ∈ T) : s = 0 := by
    refine s.ext 0 fun m ↦ hψ (s.coeff m) fun b ↦ ?_
    have h_map : s.map (ψ b) = 0 :=
      eq_zero_of_mem_restrictSupport_sdiff_reducedLeadingExponents φ T₀ o (ψ b) (h_unit b)
        (fun f hf ↦ (hT f).mp (hT₀_le hf) b)
        ((h_card j).trans_eq ((hI b).finrank_map_homogeneousSubmodule j).symm)
        ((mem_restrictSupport_iff K).mpr fun _ h ↦
          (mem_restrictSupport_iff A).mp hs (support_map_subset _ _ h))
        ((hT s).mp hsT b)
    simp [← coeff_map, h_map]
  -- An `f ∈ T` lies in `T₀`, as its standard remainder modulo `T₀` lies in `T`, so is `0`.
  have h_le : T.map (MvPolynomial.map φ) ≤ I₀ :=
    T.map_le_of_le_comap fun f hf ↦ (Ideal.mem_inf.mp
      (mem_of_mem_of_forall_mem_restrictSupport_eq_zero φ T₀ o hr h_chart (RingHom.id A)
        h_unit_id h_id hT₀_le (h_free _) hf)).2
  -- An `f ∈ I₀` lies in the image of `T`, as its standard remainder modulo the image of `T` lies
  -- in `I₀`, so is `0` by the ranks of `I₀`.
  refine ⟨h_le.antisymm' fun f hf ↦ mem_of_mem_of_forall_mem_restrictSupport_eq_zero φ T₀ o hr
      h_chart φ (fun _ ↦ id) (fun g hg ↦ T.mem_map_of_mem _ (hT₀_le hg)) h_le
      (fun s hs ↦ eq_zero_of_mem_restrictSupport_sdiff_reducedLeadingExponents φ T₀ o φ
        (fun _ ↦ id) (fun g hg ↦ Ideal.mem_comap.mp (Ideal.mem_inf.mp hg).2)
        ((h_card _).trans_eq (hI₀.finrank_map_homogeneousSubmodule _).symm) hs) hf,
    flat_of_exists_restrictSupport_of_eq_zero T
      (fun _ _ ↦ exists_mem_restrictSupport_sdiff_reducedLeadingExponents_mkₐ_eq φ T₀ o hr
        h_chart (RingHom.id A) h_unit_id fun f hf ↦ by simpa [MvPolynomial.map_id] using hT₀_le hf)
      h_free⟩

end TauCeti
