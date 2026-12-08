/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.Data.Finsupp.UpperSet
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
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
degree `r ^ j` to all polynomials of total degree at most `j`.

## Main declarations

* `TauCeti.IsCutOut`: an ideal cut out in a chart by points, with prescribed ranks.
* `TauCeti.IsCutOut.det_eq_zero_iff`: monomials of degree `r ^ j`, `j ≤ i`, are dependent modulo
  such an ideal iff all their minors at the points vanish.
* `TauCeti.cofactorForm`, with `TauCeti.map_cofactorForm`, `TauCeti.eval_cofactorForm`,
  `TauCeti.coeff_cofactorForm` and `TauCeti.IsCutOut.map_cofactorForm_mem`.
* `TauCeti.reducedLeadingExponents` and `TauCeti.isUpperSet_reducedLeadingExponents`.
* `TauCeti.IsCutOut.ncard_sdiff_reducedLeadingExponents_le`: the count of standard monomials.
* `TauCeti.eq_zero_of_mem_restrictSupport_sdiff_reducedLeadingExponents`: if the standard
  monomials of degree `d` are no more than the rank of the forms of degree `d` modulo an ideal,
  they are independent modulo it.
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

/-- Division with remainder. Let `φ : A →+* k` be a ring map to a field, and suppose every exponent
in `W` leads, for the monomial order `o`, the nonzero reduction along `φ` of a form in `T` of the
same degree. Let `ρ : A →+* B` send every element whose image under `φ` is a unit to a unit (for
instance `ρ = φ`, or any `ρ` when `φ` is local). Then modulo any ideal `I` of `B[X]` containing the
image of `T` along `ρ`, the forms of degree `d` and the polynomials supported on the monomials of
degree `d` outside `W` have the same image. -/
theorem map_homogeneousSubmodule_eq_map_restrictSupport [Finite σ] (φ : A →+* k)
    (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) {W : Set (σ →₀ ℕ)}
    (h_lead : ∀ m ∈ W, ∃ g ∈ T,
      m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧ m ∈ (g.map φ).support)
    {B : Type*} [CommRing B] (ρ : A →+* B) (hρ : ∀ a, IsUnit (φ a) → IsUnit (ρ a))
    {I : Ideal (MvPolynomial σ B)} (hI : ∀ f ∈ T, f.map ρ ∈ I) (d : ℕ) :
    (homogeneousSubmodule σ B d).map (mkₐ B I).toLinearMap =
      (restrictSupport B ({m : σ →₀ ℕ | m.degree = d} \ W)).map (mkₐ B I).toLinearMap := by
  classical
  -- The coefficients of the chosen forms `g m` at the exponents in `W` form an invertible matrix,
  -- so subtracting a combination of the `g m` from a form `f` removes all its monomials in `W`.
  let V : Set (σ →₀ ℕ) := {m : σ →₀ ℕ | m.degree = d} ∩ W
  have : Fintype V := ((Finsupp.finite_of_degree_eq d).inter_of_left W).fintype
  have h_choice (m : V) : ∃ g ∈ T, (m : σ →₀ ℕ) = o.degree (g.map φ) ∧ g.IsHomogeneous d ∧
      (g.map φ).coeff (m : σ →₀ ℕ) ≠ 0 := by
    obtain ⟨hm_deg, hmW⟩ := m.prop
    obtain ⟨g, hgT, hg_lead, hg_form, hg_supp⟩ := h_lead m hmW
    rw [show (m : σ →₀ ℕ).degree = d from hm_deg] at hg_form
    exact ⟨g, hgT, hg_lead, hg_form, MvPolynomial.mem_support_iff.mp hg_supp⟩
  choose g hgT hg_lead hg_form hg_coeff using h_choice
  -- `restrictSupport B s` is `AddMonoidAlgebra.supported B B s` by definition.
  refine (map_mono ((restrictSupport_mono B sdiff_subset).trans
    (homogeneousSubmodule_eq_finsupp_supported σ B d).ge)).antisymm' ?_
  rintro x ⟨f, hf, hfx⟩
  let G : Matrix V V A := of fun m m' : V ↦ (g m).coeff m'.val
  -- Modulo `φ` the matrix is lower triangular for the monomial order, with nonzero diagonal.
  have h_tri (m m' : V) (h_lt : o.toSyn m.val < o.toSyn m'.val) : φ (G m m') = 0 := by
    rw [hg_lead m] at h_lt
    simpa [G, coeff_map] using o.coeff_eq_zero_of_lt h_lt
  have h_diag (m : V) : φ (G m m) ≠ 0 := by simpa [G, coeff_map] using hg_coeff m
  have h_det : IsUnit (φ G.det) := by
    let synOrder : LinearOrder (σ →₀ ℕ) := o.toSyn.linearOrder
    rw [φ.map_det, det_of_isLowerTriangular (φ.mapMatrix G) h_tri]
    exact (Finset.prod_ne_zero_iff.mpr fun m _ ↦ h_diag m).isUnit
  -- So the image of `G` along `ρ` is invertible too.
  have hG : IsUnit (ρ.mapMatrix G) := by
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hρ _ h_det
  obtain ⟨c, hc⟩ : ∃ c : V → B, c ᵥ* ρ.mapMatrix G = fun m : V ↦ f.coeff m.val :=
    vecMul_surjective_iff_isUnit.mpr hG fun m : V ↦ f.coeff m.val
  have h_form : f - ∑ m : V, c m • (g m).map ρ ∈ homogeneousSubmodule σ B d :=
    sub_mem hf (sum_smul_mem _ c fun m _ ↦ (hg_form m).map ρ)
  refine ⟨f - ∑ m : V, c m • (g m).map ρ, (mem_restrictSupport_iff B).mpr fun a ha ↦ ?_, ?_⟩
  · have ha_deg : a.degree = d := (h_form.degree_eq_sum_deg_support ha).symm
    -- If `a ∈ W`, the choice of `c` makes the coefficient at `a` vanish.
    refine ⟨ha_deg, fun haW ↦ ?_⟩
    have h_coeff : ∑ m : V, c m * ρ ((g m).coeff a) = f.coeff a := by
      simpa [vecMul_eq_sum, G] using congrFun hc ⟨a, ha_deg, haW⟩
    simp [← h_coeff, coeff_map] at ha
  · -- The forms `g m` lie in `T`, so their images lie in `I` and vanish modulo `I`.
    have h_sum : ∑ m : V, c m • (g m).map ρ ∈ I :=
      sum_mem fun m _ ↦ Submodule.smul_of_tower_mem I _ (hI (g m) (hgT m))
    rwa [AlgHom.toLinearMap_apply, map_sub, mkₐ_eq_mk, eq_zero_iff_mem.mpr h_sum, sub_zero]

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

/-- The determinant whose first row is the `q + 1` monomials `μ l` and whose other rows are their
values at the `q` points `p s`, expanded along the first row. -/
def cofactorForm {q : ℕ} (p : Fin q → σ → A) (μ : Fin (q + 1) → σ →₀ ℕ) : MvPolynomial σ A :=
  ∑ l : Fin (q + 1),
    ((of fun s b : Fin q ↦ eval (p s) (monomial (μ (l.succAbove b)) 1)).det * (-1) ^ l.val) •
      monomial (μ l) 1

/-- The cofactor form of monomials of degree `d` is a form of degree `d`. -/
theorem isHomogeneous_cofactorForm {q d : ℕ} (p : Fin q → σ → A) {μ : Fin (q + 1) → σ →₀ ℕ}
    (hμ : ∀ l, (μ l).degree = d) : (cofactorForm p μ).IsHomogeneous d :=
  sum_smul_mem (homogeneousSubmodule σ A d) _ fun l _ ↦ isHomogeneous_monomial 1 (hμ l)

/-- The image of a cofactor form along a ring map `ρ` is the cofactor form at the images of the
points. -/
@[simp]
theorem map_cofactorForm {B : Type*} [CommRing B] (ρ : A →+* B) {q : ℕ} (p : Fin q → σ → A)
    (μ : Fin (q + 1) → σ →₀ ℕ) : (cofactorForm p μ).map ρ = cofactorForm (fun s ↦ ρ ∘ p s) μ := by
  simp [cofactorForm, smul_eq_C_mul, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map,
    map_eval, Function.comp_def]

/-- The value of a cofactor form at a point `x` is the determinant of the values of the monomials
`μ l` at the `q + 1` points `x, p 0, …, p (q - 1)`. -/
theorem eval_cofactorForm {q : ℕ} (p : Fin q → σ → A) (μ : Fin (q + 1) → σ →₀ ℕ) (x : σ → A) :
    eval x (cofactorForm p μ) =
      (of fun s l : Fin (q + 1) ↦ eval (vecCons x p s) (monomial (μ l) 1)).det := by
  -- Expand the determinant along its first row, the row of the point `x`.
  rw [det_succ_row_zero]
  simp only [cofactorForm, map_sum, smul_eval]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  -- Row `0` is at `vecCons x p 0 = x` and the minor is at the points `vecCons x p s.succ = p s`.
  have h_row : of (fun s l ↦ eval (vecCons x p s) (monomial (μ l) 1)) 0 l =
      eval x (monomial (μ l) 1) := by
    simp
  have h_minor : (of fun s l ↦ eval (vecCons x p s) (monomial (μ l) 1)).submatrix Fin.succ
      l.succAbove = of fun s b ↦ eval (p s) (monomial (μ (l.succAbove b)) 1) := by
    ext s b
    simp
  rw [h_row, h_minor, mul_rotate]

/-- For distinct monomials `μ l`, the coefficient of `μ l` in the cofactor form is the signed minor
of the other monomials at the points. -/
theorem coeff_cofactorForm {q : ℕ} (p : Fin q → σ → A) {μ : Fin (q + 1) → σ →₀ ℕ}
    (hμ : Function.Injective μ) (l : Fin (q + 1)) :
    (cofactorForm p μ).coeff (μ l) =
      (of fun s b : Fin q ↦ eval (p s) (monomial (μ (l.succAbove b)) 1)).det * (-1) ^ l.val := by
  classical
  simp [cofactorForm, coeff_monomial, hμ.eq_iff]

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

/-- The exponents that lead, for the monomial order `o`, the nonzero reduction along `φ` of a form
in `T` (of the degree of the exponent). -/
def reducedLeadingExponents (φ : A →+* k) (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) :
    Set (σ →₀ ℕ) :=
  {m | ∃ g ∈ T, m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧ m ∈ (g.map φ).support}

/-- Membership in `TauCeti.reducedLeadingExponents`. -/
@[simp]
theorem mem_reducedLeadingExponents {φ : A →+* k} {T : Ideal (MvPolynomial σ A)}
    {o : MonomialOrder σ} {m : σ →₀ ℕ} :
    m ∈ reducedLeadingExponents φ T o ↔
      ∃ g ∈ T, m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧ m ∈ (g.map φ).support :=
  Iff.rfl

/-- The reduced leading exponents form an upper set, the exponents of a monomial ideal. -/
theorem isUpperSet_reducedLeadingExponents (φ : A →+* k) (T : Ideal (MvPolynomial σ A))
    (o : MonomialOrder σ) : IsUpperSet (reducedLeadingExponents φ T o) := by
  classical
  -- If `g` shows that `m` is leading, then `X ^ e * g` shows that `m + e` is leading.
  rintro m _ hm' hm
  obtain ⟨g, hgT, hm_lead, hg_form, hm_supp⟩ := mem_reducedLeadingExponents.mp hm
  obtain ⟨e, rfl⟩ := le_iff_exists_add'.mp hm'
  have h_map : (monomial e 1 * g).map φ = monomial e 1 * g.map φ := by simp
  have he_ne : (monomial e 1 : MvPolynomial σ k) ≠ 0 := by simp
  have hg_ne : g.map φ ≠ 0 := ne_zero_iff.mpr ⟨m, MvPolynomial.mem_support_iff.mp hm_supp⟩
  have h_lead : e + m = o.degree ((monomial e 1 * g).map φ) := by
    rw [h_map, o.degree_mul he_ne hg_ne, o.degree_monomial, ite_eq_right one_ne_zero, ← hm_lead]
  refine mem_reducedLeadingExponents.mpr ⟨monomial e 1 * g, T.mul_mem_left _ hgT, h_lead, ?_, ?_⟩
  · simpa using (isHomogeneous_monomial 1 rfl).mul hg_form
  · simpa [h_lead, h_map] using o.degree_mem_support (mul_ne_zero he_ne hg_ne)

/-- A larger ideal has more reduced leading exponents. -/
theorem reducedLeadingExponents_mono (φ : A →+* k) {T T' : Ideal (MvPolynomial σ A)}
    (o : MonomialOrder σ) (h : T ≤ T') :
    reducedLeadingExponents φ T o ⊆ reducedLeadingExponents φ T' o := fun _ hm ↦ by
  obtain ⟨g, hgT, hg⟩ := mem_reducedLeadingExponents.mp hm
  exact mem_reducedLeadingExponents.mpr ⟨g, h hgT, hg⟩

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
  have hg_std : g ∈ restrictSupport A std :=
    sum_smul_mem _ _ fun l _ ↦ (monomial_mem_restrictSupport A).mpr (.inl (hμ l))
  have hg_mem : g ∈ T' := Ideal.mem_inf.mpr ⟨h_cofactor a μ fun l ↦ (hμ l).1,
    Ideal.mem_comap.mpr (hI₀.map_cofactorForm_mem hj a fun l ↦ (hμ l).1)⟩
  -- As `m` is not among the `e b`, the coefficient of `m` in the reduction of `g` is the minor of
  -- the `e b` at the points `a`, which is nonzero.
  have h_coeff : (g.map φ).coeff m =
      (of fun s b ↦ eval (φ ∘ P (a s)) (monomial (e b : σ →₀ ℕ) 1)).det := by
    have hm0 : (m : σ →₀ ℕ) = μ 0 := (cons_val_zero _ _).symm
    rw [hm0, map_cofactorForm, coeff_cofactorForm _ hμ_inj 0, Fin.val_zero, pow_zero, mul_one]
    refine congrArg det (ext fun s b ↦ ?_)
    simp [μ]
  -- So the reduction has a leading exponent; it is leading, yet occurs in `g`, so is standard.
  have h_top : o.degree (g.map φ) ∈ (g.map φ).support :=
    o.degree_mem_support (ne_zero_iff.mpr ⟨m, h_coeff.trans_ne ha⟩)
  obtain ⟨h_deg, h_not_lead⟩ : o.degree (g.map φ) ∈ std := hg_std (support_map_subset _ g h_top)
  have hg_form : g.IsHomogeneous (o.degree (g.map φ)).degree := by
    rw [show (o.degree (g.map φ)).degree = r ^ j from h_deg]
    exact isHomogeneous_cofactorForm _ fun l ↦ (hμ l).1
  exact h_not_lead <| mem_reducedLeadingExponents.mpr ⟨g, hg_mem, rfl, hg_form, h_top⟩

/-- Homogenization by the chart coordinate. Let `X c - 1 ∈ T`, `1 < r`, and let `ρ : A →+* R` send
every element whose image under `φ` is a unit to a unit. Modulo any ideal `N` of `R[X]` containing
the image of `T` along `ρ`, every polynomial of total degree at most `j` is congruent to one
supported on the monomials of degree `r ^ j` that are not reduced leading exponents of `T`. -/
theorem exists_mem_restrictSupport_sdiff_reducedLeadingExponents_mkₐ_eq [Finite σ] (φ : A →+* k)
    (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) {r : ℕ} (hr : 1 < r) {c : σ}
    (h_chart : X c - 1 ∈ T) {R : Type*} [CommRing R] (ρ : A →+* R)
    (hρ : ∀ a, IsUnit (φ a) → IsUnit (ρ a)) {N : Ideal (MvPolynomial σ R)}
    (hN : ∀ f ∈ T, f.map ρ ∈ N) {j : ℕ} {x : MvPolynomial σ R} (hx : x.totalDegree ≤ j) :
    ∃ s ∈ restrictSupport R ({m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T o),
      mkₐ R N s = mkₐ R N x := by
  obtain ⟨G, hG, hGx⟩ := exists_isHomogeneous_sub_one_dvd_sub (isHomogeneous_X R c) x
    (hx.trans (Nat.lt_pow_self hr).le)
  have hGx' : mkₐ R N G = mkₐ R N x := by
    rw [mkₐ_eq_mk, Ideal.Quotient.eq]
    exact N.mem_of_dvd hGx (by simpa using hN _ h_chart)
  obtain ⟨s, hs, hsG⟩ := (map_homogeneousSubmodule_eq_map_restrictSupport φ T o
    (fun _ ↦ mem_reducedLeadingExponents.mp) ρ hρ hN (r ^ j)).le
      ⟨G, (mem_homogeneousSubmodule _ _).mpr hG, rfl⟩
  exact ⟨s, hs, hsG.trans hGx'⟩

/-- Let `ρ : A →+* K` be a ring map to a field sending every element whose image under `φ` is a unit
to a unit, and let `J` be an ideal of `K[X]` containing the image of `T` along `ρ`. If the
monomials of degree `d` that are not reduced leading exponents of `T` are no more than the
dimension (`Module.finrank`) of the forms of degree `d` modulo `J`, then no nonzero polynomial
supported on them lies in `J`. -/
theorem eq_zero_of_mem_restrictSupport_sdiff_reducedLeadingExponents [Finite σ] [Field K]
    (φ : A →+* k) (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) (ρ : A →+* K)
    (hρ : ∀ a, IsUnit (φ a) → IsUnit (ρ a)) {J : Ideal (MvPolynomial σ K)}
    (hJ : ∀ f ∈ T, f.map ρ ∈ J) {d : ℕ}
    (h_card : ({m : σ →₀ ℕ | m.degree = d} \ reducedLeadingExponents φ T o).ncard ≤
      finrank K ((homogeneousSubmodule σ K d).map (mkₐ K J).toLinearMap))
    {s : MvPolynomial σ K}
    (hs : s ∈ restrictSupport K ({m : σ →₀ ℕ | m.degree = d} \ reducedLeadingExponents φ T o))
    (hsJ : s ∈ J) : s = 0 := by
  have : Finite ↥({m : σ →₀ ℕ | m.degree = d} \ reducedLeadingExponents φ T o) :=
    (finite_of_degree_eq d).sdiff
  -- Modulo `J`, the forms of degree `d` and the standard polynomials have the same image.
  rw [map_homogeneousSubmodule_eq_map_restrictSupport φ T o
    (fun _ ↦ mem_reducedLeadingExponents.mp) ρ hρ hJ] at h_card
  exact eq_zero_of_ncard_le_finrank h_card hs hsJ

/-- Let `X c - 1 ∈ T`, `1 < r`, and let `N ≤ M` be ideals of `R[X]` with `N` containing the image
of `T` along `ρ`. If no nonzero polynomial supported on the monomials of degree `r ^ f.totalDegree`
that are not reduced leading exponents of `T` lies in `M`, then `f ∈ M` implies `f ∈ N`: the
remainder of `f` modulo `N` supported on these monomials lies in `M`, so is `0`. -/
private theorem mem_of_mem_of_forall_mem_restrictSupport_eq_zero [Finite σ] (φ : A →+* k)
    (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) {r : ℕ} (hr : 1 < r) {c : σ}
    (h_chart : X c - 1 ∈ T) {R : Type*} [CommRing R] (ρ : A →+* R)
    (hρ : ∀ a, IsUnit (φ a) → IsUnit (ρ a)) {N M : Ideal (MvPolynomial σ R)}
    (hN : ∀ f ∈ T, f.map ρ ∈ N) (hNM : N ≤ M) {f : MvPolynomial σ R}
    (h_free : ∀ s ∈ restrictSupport R ({m : σ →₀ ℕ | m.degree = r ^ f.totalDegree} \
      reducedLeadingExponents φ T o), s ∈ M → s = 0)
    (hf : f ∈ M) : f ∈ N := by
  obtain ⟨s, hs, hsf⟩ := exists_mem_restrictSupport_sdiff_reducedLeadingExponents_mkₐ_eq φ T o hr
    h_chart ρ hρ hN (le_refl f.totalDegree)
  have hsf' : s - f ∈ N := Ideal.Quotient.eq.mp hsf
  have hs0 : s = 0 := h_free s hs ((M.sub_mem_iff_left hf).mp (hNM hsf'))
  simpa [hs0] using hsf'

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
  obtain ⟨o⟩ : Nonempty (MonomialOrder σ) := by
    obtain ⟨_, -⟩ := exists_wellFoundedLT (α := σ)
    exact ⟨MonomialOrder.lex⟩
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
        (fun _ h ↦ hs (support_map_subset _ _ h)) ((hT s).mp hsT b)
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
