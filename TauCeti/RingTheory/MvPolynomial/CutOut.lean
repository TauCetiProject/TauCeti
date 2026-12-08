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
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Flat families of ideals cut out by points

Let `k` be a field and `σ` a finite set of variables. An ideal `I` of `k[X_s : s ∈ σ]` is *cut out
in the chart `c` by points `p a ∈ k ^ σ`, with ranks `n` up to `i`* (`TauCeti.IsCutOut r i n c p I`)
if `X c - 1 ∈ I`, the forms of degree `r ^ j` span a space of dimension `n j` modulo `I` for every
`j`, and for `j ≤ i` a form of degree `r ^ j` lies in `I` if and only if it vanishes at all the
`p a`.

The main result, `TauCeti.IsCutOut.eq_map_and_flat`, says that such ideals form flat families.
Let `φ : A →+* k` be a local homomorphism, `ψ b : A →+* K` ring maps to a field with no common
nonzero kernel element, `1 < r`, `i` a degree bound for `n` (`TauCeti.IsDegreeBound σ r n i`) and
`P a ∈ A ^ σ` points. If `I₀` is cut out in the chart `c` by the `φ ∘ P a` and each `I b` by the
`ψ b ∘ P a`, all with ranks `n` up to `i`, and `T` is the ideal of polynomials over `A` whose image
under each `ψ b` lies in `I b`, then `I₀` is the image of `T` under `φ` and `A[X] ⧸ T` is flat
over `A`.

The proof fixes a monomial order and calls an exponent leading if it leads the nonzero reduction
along `φ` of a form in `T` whose reduction lies in `I₀`. Division by forms with given leading
exponents (`TauCeti.map_homogeneousSubmodule_eq_map_restrictSupport`) shows that the remaining
standard monomials of degree `d` span the forms of degree `d` modulo any ideal containing the image
of `T`. The determinants `TauCeti.cofactorForm` of monomials against their values at the points lie
in `T`, and show that there are at most `n j` standard monomials of degree `r ^ j` for `j ≤ i`
(`TauCeti.IsCutOut.ncard_sdiff_reducedLeadingExponents_le`), hence for all `j` by the degree bound.
Comparing with the ranks, the standard monomials are independent modulo `I₀` and modulo `T`, which
gives both claims. Homogenization by the coordinate `X c`
(`TauCeti.exists_isHomogeneous_sub_one_dvd_sub`) passes from forms of degree `r ^ j` to all
polynomials of total degree at most `j`.

## Main declarations

* `TauCeti.exists_isHomogeneous_sub_one_dvd_sub`: a polynomial of total degree at most `N` is
  congruent modulo `F - 1`, for a linear form `F`, to a form of degree `N`.
* `TauCeti.IsCutOut`: an ideal cut out in a chart by points, with prescribed ranks.
* `TauCeti.IsCutOut.det_eq_zero_iff`: monomials of degree `r ^ j`, `j ≤ i`, are dependent modulo
  such an ideal iff all their minors at the points vanish.
* `TauCeti.cofactorForm` and `TauCeti.IsCutOut.map_cofactorForm_mem`.
* `TauCeti.reducedLeadingExponents` and `TauCeti.isUpperSet_reducedLeadingExponents`.
* `TauCeti.IsCutOut.ncard_sdiff_reducedLeadingExponents_le`: the count of standard monomials.
* `TauCeti.flat_of_exists_restrictSupport_of_eq_zero`: a quotient of a polynomial ring in which
  sets of monomials span in bounded degree and are free is flat.
* `TauCeti.IsCutOut.eq_map_and_flat`: ideals cut out by images of the same points form a flat
  family.

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (`New.Variety.ThetaNull.IsCutOut`,
  `New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut` and the lemmas before it), with the
  homogenization lemma from `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_isHomogeneous_sub_one_dvd_sub`). The degree bound is main's
  `TauCeti.IsDegreeBound` in place of the source's `IsCutDegree`.
-/

public section

noncomputable section

open Finsupp Set MvPolynomial Module Submodule Ideal.Quotient Matrix

namespace TauCeti

variable {ι κ σ A k K : Type*} [CommRing A] [Field k]

/-! ### Homogenization by a linear form -/

/-- Homogenization by a linear form `F`: a polynomial `p` of total degree at most `N` is congruent
modulo `F - 1` to a form of degree `N`. -/
theorem exists_isHomogeneous_sub_one_dvd_sub {R : Type*} [CommRing R] {N : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous 1) (p : MvPolynomial σ R)
    (hp : p.totalDegree ≤ N) :
    ∃ G : MvPolynomial σ R, G.IsHomogeneous N ∧ F - 1 ∣ G - p := by
  -- Multiply the homogeneous component of degree `d` of `p` by `F ^ (N - d)` and add up.
  let G : MvPolynomial σ R :=
    ∑ d ∈ .range (p.totalDegree + 1), F ^ (N - d) * homogeneousComponent d p
  refine ⟨G, IsHomogeneous.sum _ _ N fun d hd ↦ ?_, ?_⟩
  · have h_le : d ≤ N := (Finset.mem_range_succ_iff.1 hd).trans hp
    simpa [h_le] using (hF.pow (N - d)).mul (p.homogeneousComponent_isHomogeneous d)
  · have h_sub : G - p =
        ∑ d ∈ .range (p.totalDegree + 1), (F ^ (N - d) - 1) * homogeneousComponent d p := by
      simp only [G, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
    rw [h_sub]
    exact Finset.dvd_sum fun d _ ↦ (sub_one_dvd_pow_sub_one F (N - d)).mul_right _

/-! ### Ideals cut out by points -/

/-- An ideal `I` of polynomials over the field `k` in the variables `σ` is *cut out in the chart
`c` by the points `p a ∈ k ^ σ`, with ranks `n` up to `i`*: `X c - 1 ∈ I`, for every `j` the forms
of degree `r ^ j` span a space of dimension `n j` modulo `I`, and for `j ≤ i` a form of degree
`r ^ j` lies in `I` iff it vanishes at all the points `p a`. -/
structure IsCutOut (r i : ℕ) (n : ℕ → ℕ) (c : σ) (p : ι → σ → k)
    (I : Ideal (MvPolynomial σ k)) : Prop where
  /-- The coordinate `X c` is `1` modulo `I`: the ideal lives in the affine chart `c`. -/
  X_sub_one_mem : X c - 1 ∈ I
  /-- The forms of degree `r ^ j` span a space of dimension `n j` modulo `I`. -/
  finrank_map_homogeneousSubmodule (j : ℕ) :
    finrank k ((homogeneousSubmodule σ k (r ^ j)).map (mkₐ k I).toLinearMap) = n j
  /-- For `j ≤ i`, a form of degree `r ^ j` lies in `I` iff it vanishes at all the points. -/
  mem_iff_forall_eval_eq_zero (j : ℕ) (hj : j ≤ i) (f : MvPolynomial σ k)
    (hf : f ∈ homogeneousSubmodule σ k (r ^ j)) : f ∈ I ↔ ∀ a : ι, eval (p a) f = 0

/-- A polynomial supported on exponents of total degree `d` outside a set `W` is a form of degree
`d`. -/
theorem restrictSupport_sdiff_le_homogeneousSubmodule (R : Type*) [CommSemiring R] (d : ℕ)
    (W : Set (σ →₀ ℕ)) :
    restrictSupport R ({m : σ →₀ ℕ | m.degree = d} \ W) ≤ homogeneousSubmodule σ R d :=
  -- `restrictSupport R s` is `AddMonoidAlgebra.supported R R s` by definition.
  (restrictSupport_mono R sdiff_subset).trans (homogeneousSubmodule_eq_finsupp_supported σ R d).ge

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
  refine (map_mono (restrictSupport_sdiff_le_homogeneousSubmodule B d W)).antisymm' ?_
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

/-- If the monomials in a finite set `S` span modulo `I` a space of dimension at least their
number, then no nonzero polynomial supported on `S` lies in `I`. -/
theorem eq_zero_of_ncard_le_finrank {I : Ideal (MvPolynomial σ k)} {S : Set (σ →₀ ℕ)} [Finite S]
    (h_rank : S.ncard ≤ finrank k ((restrictSupport k S).map (mkₐ k I).toLinearMap))
    {s : MvPolynomial σ k} (hs : s ∈ restrictSupport k S) (hsI : s ∈ I) : s = 0 := by
  let b : Basis S k (restrictSupport k S) := basisRestrictSupport k S
  have : Module.Finite k (restrictSupport k S) := .of_basis b
  have h_disj : Disjoint (restrictSupport k S) (LinearMap.ker (mkₐ k I).toLinearMap) :=
    Submodule.disjoint_ker_of_finrank_le _ ((finrank_eq_nat_card_basis b).trans_le h_rank)
  exact disjoint_def.mp h_disj s hs (eq_zero_iff_mem.mpr hsI)

/-- Among the monomials in a set `S` there are as many independent ones modulo `I` as the
dimension (`Module.finrank`) of the space they span modulo `I`. -/
theorem exists_linearIndependent_mk_monomial (I : Ideal (MvPolynomial σ k)) (S : Set (σ →₀ ℕ)) :
    ∃ e : Fin (finrank k ((restrictSupport k S).map (mkₐ k I).toLinearMap)) → S,
      LinearIndependent k fun b ↦ mkₐ k I (monomial (e b : σ →₀ ℕ) 1) := by
  by_cases hS : Module.Finite k ((restrictSupport k S).map (mkₐ k I).toLinearMap)
  swap
  · -- An infinite-dimensional space has `finrank` zero.
    rw [Module.finrank_of_not_finite hS]
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  rw [restrictSupport_eq_span, ← span_image, image_image] at hS ⊢
  -- The classes of the monomials in `S` contain a basis `v` of their span.
  obtain ⟨v, hv, -, h_indep⟩ := exists_fun_fin_finrank_span_eq k
    ((fun m : σ →₀ ℕ ↦ (mkₐ k I).toLinearMap (monomial m 1)) '' S)
  choose e he hev using hv
  exact ⟨fun b ↦ ⟨e b, he b⟩, by rwa [← funext hev] at h_indep⟩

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
  -- The value of the form at a point `x` is the minor at the points `x, a 0, a 1, …`, expanded
  -- along its first row.
  calc eval (ρ ∘ P x) ((cofactorForm (fun s ↦ P (a s)) μ).map ρ)
    _ = ∑ l : Fin (n j + 1), (-1) ^ (l : ℕ) * eval (ρ ∘ P x) (monomial (μ l) 1) *
          (of fun s b : Fin (n j) ↦ eval (ρ ∘ P (a s)) (monomial (μ (l.succAbove b)) 1)).det := by
      simp [cofactorForm, smul_eq_C_mul, mul_rotate (det _), Function.comp_def, RingHom.map_det,
        Matrix.map, map_eval]
    _ = (of fun s b : Fin (n j + 1) ↦ eval (ρ ∘ P (vecCons x a s)) (monomial (μ b) 1)).det := by
      rw [det_succ_row_zero]
      -- Definitionally, row `0` of the matrix is at `vecCons x a 0 = x` and the minors are at
      -- `vecCons x a s.succ = a s`.
      rfl
    _ = 0 := (hI.det_eq_zero_iff hj hμ).mpr h_dep (vecCons x a)

/-- The exponents that lead, for the monomial order `o`, the nonzero reduction along `φ` of a form
in `T` (of the degree of the exponent). -/
def reducedLeadingExponents (φ : A →+* k) (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) :
    Set (σ →₀ ℕ) :=
  {m | ∃ g ∈ T, m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧ m ∈ (g.map φ).support}

/-- Membership in `TauCeti.reducedLeadingExponents`. -/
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
degree `r ^ j` are not reduced leading exponents of `T`. -/
theorem IsCutOut.ncard_sdiff_reducedLeadingExponents_le [Finite σ] (φ : A →+* k)
    (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) {r i j : ℕ} {n : ℕ → ℕ} {c : σ}
    {P : ι → σ → A} {I₀ : Ideal (MvPolynomial σ k)} (hI₀ : IsCutOut r i n c (fun a ↦ φ ∘ P a) I₀)
    (hj : j ≤ i)
    (h_cofactor : ∀ (a : Fin (n j) → ι) (μ : Fin (n j + 1) → σ →₀ ℕ),
      (∀ b, (μ b).degree = r ^ j) → cofactorForm (fun s ↦ P (a s)) μ ∈ T) :
    ({m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T o).ncard ≤ n j := by
  classical
  -- The cofactor forms reduce into `I₀`, so they lie in `T' = T ⊓ φ⁻¹ I₀`, which reduces into
  -- `I₀` and has fewer leading exponents than `T`.
  let T' : Ideal (MvPolynomial σ A) := T ⊓ I₀.comap (MvPolynomial.map φ)
  have h_reduce (f) (hf : f ∈ T') : f.map φ ∈ I₀ := Ideal.mem_comap.mp (Ideal.mem_inf.mp hf).2
  set std : Set (σ →₀ ℕ) := {m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T' o
  have : Finite std := (finite_of_degree_eq (r ^ j)).sdiff
  have h_sub : {m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T o ⊆ std :=
    sdiff_subset_sdiff_right (reducedLeadingExponents_mono φ o inf_le_left)
  refine (ncard_le_ncard h_sub (toFinite std)).trans ?_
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
  -- `g` is the cofactor form of `m` and the `e b`.
  let μ : Fin (n j + 1) → σ →₀ ℕ := vecCons m fun b ↦ e b
  have hμ (l : Fin (n j + 1)) : μ l ∈ std := l.cases m.prop fun b ↦ (e b).prop
  let g : MvPolynomial σ A := cofactorForm (fun s ↦ P (a s)) μ
  have hg_std : g ∈ restrictSupport A std :=
    sum_smul_mem _ _ fun l _ ↦ (monomial_mem_restrictSupport A).mpr (.inl (hμ l))
  have hg_mem : g ∈ T' := Ideal.mem_inf.mpr ⟨h_cofactor a μ fun l ↦ (hμ l).1,
    Ideal.mem_comap.mpr (hI₀.map_cofactorForm_mem hj a fun l ↦ (hμ l).1)⟩
  -- As `m` is not among the `e b`, the coefficient of `m` in the reduction of `g` is the minor of
  -- the `e b` at the points `a`, which is nonzero.
  have h_coeff : (g.map φ).coeff m =
      (of fun s b ↦ eval (φ ∘ P (a s)) (monomial (e b : σ →₀ ℕ) 1)).det := by
    simp [g, cofactorForm, μ, Fin.sum_univ_succ, SetCoe.ext_iff, hm, coeff_map, RingHom.map_det,
      Matrix.map, map_eval]
  -- So the reduction has a leading exponent; it is leading, yet occurs in `g`, so is standard.
  have h_top : o.degree (g.map φ) ∈ (g.map φ).support :=
    o.degree_mem_support (ne_zero_iff.mpr ⟨m, h_coeff.trans_ne ha⟩)
  obtain ⟨h_deg, h_not_lead⟩ : o.degree (g.map φ) ∈ std := hg_std (support_map_subset _ g h_top)
  have hg_form : g.IsHomogeneous (o.degree (g.map φ)).degree := by
    rw [show (o.degree (g.map φ)).degree = r ^ j from h_deg]
    exact isHomogeneous_cofactorForm _ fun l ↦ (hμ l).1
  exact h_not_lead <| mem_reducedLeadingExponents.mpr ⟨g, hg_mem, rfl, hg_form, h_top⟩

/-! ### Flatness -/

/-- Let `S j` be sets of exponents such that modulo `T` every polynomial of total degree at most
`j` is congruent to one supported on `S j`, and no nonzero polynomial supported on `S j` lies in
`T`. Then `A[X] ⧸ T` is flat over `A`. -/
theorem flat_of_exists_restrictSupport_of_eq_zero (T : Ideal (MvPolynomial σ A))
    {S : ℕ → Set (σ →₀ ℕ)}
    (h_span : ∀ (j : ℕ) (x : MvPolynomial σ A), x.totalDegree ≤ j →
      ∃ s ∈ restrictSupport A (S j), mkₐ A T s = mkₐ A T x)
    (h_free : ∀ (j : ℕ) (s : MvPolynomial σ A), s ∈ restrictSupport A (S j) → s ∈ T → s = 0) :
    Flat A (MvPolynomial σ A ⧸ T) := by
  -- Lift the `x l` to polynomials supported on one `S j`. The relation then holds in the
  -- polynomial ring, which is flat over `A`, so it is trivial there and in the quotient.
  refine .of_forall_isTrivialRelation fun {len b x} hx ↦ ?_
  have h_lift (l : Fin len) : ∃ s ∈ restrictSupport A (S (⨆ l, (x l).out.totalDegree)),
      mkₐ A T s = x l := by
    simpa using h_span _ (x l).out
      (le_ciSup (f := fun l ↦ (x l).out.totalDegree) (Set.finite_range _).bddAbove l)
  choose s hs hsx using h_lift
  have h_sum_mem : ∑ l, b l • s l ∈ T := by
    rw [← eq_zero_iff_mem, ← mkₐ_eq_mk A]
    simpa only [map_sum, map_smul, hsx] using hx
  have h_rel : ∑ l, b l • s l = 0 := h_free _ _ (sum_smul_mem _ b fun l _ ↦ hs l) h_sum_mem
  obtain ⟨q, a, y, hy_s, hy_b⟩ := Flat.isTrivialRelation_of_sum_smul_eq_zero h_rel
  have hx_sum (l : Fin len) : x l = ∑ i, a l i • mk T (y i) := by simp [← hsx, hy_s]
  exact ⟨q, a, mk T ∘ y, hx_sum, hy_b⟩

/-- Homogenization by the chart coordinate. Let `X c - 1 ∈ T`, `1 < r`, and let `ρ : A →+* R` send
every element whose image under `φ` is a unit to a unit. Modulo any ideal `N` of `R[X]` containing
the image of `T` along `ρ`, every polynomial of total degree at most `j` is congruent to one
supported on the monomials of degree `r ^ j` that are not reduced leading exponents of `T`. -/
theorem exists_mem_restrictSupport_mkₐ_eq [Finite σ] (φ : A →+* k)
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
  have h_reduce₀ (f) (hf : f ∈ T₀) : f.map φ ∈ I₀ := Ideal.mem_comap.mp (Ideal.mem_inf.mp hf).2
  have h_reduce (b : κ) (f) (hf : f ∈ T₀) : f.map (ψ b) ∈ I b := (hT f).mp (hT₀_le hf) b
  have h_id (f) (hf : f ∈ T₀) : f.map (RingHom.id A) ∈ T₀ := by rwa [MvPolynomial.map_id]
  -- `φ` is local, so elements with unit image under `φ` are units, with unit images everywhere.
  have h_unit_id (a : A) (ha : IsUnit (φ a)) : IsUnit (RingHom.id A a) := by
    simpa using IsUnit.of_map φ a ha
  have h_unit (b : κ) (a : A) (ha : IsUnit (φ a)) : IsUnit (ψ b a) := (IsUnit.of_map φ a ha).map _
  have h_lead := fun m ↦ (mem_reducedLeadingExponents (φ := φ) (T := T₀) (o := o) (m := m)).mp
  have h_fin (j : ℕ) :
      ({m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T₀ o).Finite :=
    (finite_of_degree_eq _).sdiff
  have h_chart : X c - 1 ∈ T₀ := by
    simp [T₀, hT, (hI _).X_sub_one_mem, hI₀.X_sub_one_mem]
  -- Key step: at most `n j` monomials of degree `r ^ j` are standard. By the degree bound,
  -- `j ≤ i` suffices, and then the cofactor forms lie in `T₀`.
  have h_card (j : ℕ) :
      ({m : σ →₀ ℕ | m.degree = r ^ j} \ reducedLeadingExponents φ T₀ o).ncard ≤ n j :=
    isDegreeBound_iff_ncard.mp h_degree _ (isUpperSet_reducedLeadingExponents φ T₀ o)
      (fun j hj ↦ hI₀.ncard_sdiff_reducedLeadingExponents_le φ T₀ o hj
        fun a μ hμ ↦ ⟨(hT _).mpr fun b ↦ (hI b).map_cofactorForm_mem hj a hμ,
          hI₀.map_cofactorForm_mem hj a hμ⟩) j
  -- Freeness: by the ranks of the `I b`, no nonzero polynomial supported on the standard
  -- monomials lies in `T`.
  have h_free (j : ℕ) (s : MvPolynomial σ A)
      (hs : s ∈ restrictSupport A ({m : σ →₀ ℕ | m.degree = r ^ j} \
        reducedLeadingExponents φ T₀ o)) (hsT : s ∈ T) : s = 0 := by
    have := (h_fin j).to_subtype
    refine s.ext 0 fun m ↦ hψ (s.coeff m) fun b ↦ ?_
    have h_map : s.map (ψ b) = 0 :=
      eq_zero_of_ncard_le_finrank ((h_card j).trans_eq (by
          rw [← map_homogeneousSubmodule_eq_map_restrictSupport φ T₀ o h_lead (ψ b)
            (h_unit b) (h_reduce b), (hI b).finrank_map_homogeneousSubmodule]))
        (fun _ h ↦ hs (support_map_subset _ _ h)) ((hT s).mp hsT b)
    simp [← coeff_map, h_map]
  -- An `f ∈ T` has a standard remainder modulo `T₀`, which lies in `T` and so is `0`; hence
  -- `f ∈ T₀` and its reduction lies in `I₀`.
  have h_le : T.map (MvPolynomial.map φ) ≤ I₀ := by
    refine T.map_le_of_le_comap fun f hf ↦ ?_
    obtain ⟨s, hs, hsf⟩ := exists_mem_restrictSupport_mkₐ_eq φ T₀ o hr h_chart (RingHom.id A)
      h_unit_id h_id (le_refl f.totalDegree)
    have hs0 : s = 0 :=
      h_free _ s hs ((T.sub_mem_iff_left hf).mp (hT₀_le (Ideal.Quotient.eq.mp hsf)))
    rw [hs0, map_zero, eq_comm, mkₐ_eq_mk, eq_zero_iff_mem] at hsf
    exact Ideal.mem_comap.mpr (h_reduce₀ f hsf)
  refine ⟨h_le.antisymm' fun f hf ↦ ?_, flat_of_exists_restrictSupport_of_eq_zero T
    (fun _ _ ↦ exists_mem_restrictSupport_mkₐ_eq φ T₀ o hr h_chart (RingHom.id A) h_unit_id
      fun f hf ↦ by simpa [MvPolynomial.map_id] using hT₀_le hf) h_free⟩
  -- The standard remainder of `f ∈ I₀` modulo the image of `T` lies in `I₀`, so is `0` by the
  -- ranks of `I₀`.
  obtain ⟨s, hs, hsf⟩ := exists_mem_restrictSupport_mkₐ_eq φ T₀ o hr h_chart φ (fun _ ↦ id)
    (fun g hg ↦ T.mem_map_of_mem (MvPolynomial.map φ) (hT₀_le hg)) (le_refl f.totalDegree)
  have := (h_fin f.totalDegree).to_subtype
  have hs0 : s = 0 :=
    eq_zero_of_ncard_le_finrank ((h_card _).trans_eq (by
        rw [← map_homogeneousSubmodule_eq_map_restrictSupport φ T₀ o h_lead φ (fun _ ↦ id)
          h_reduce₀, hI₀.finrank_map_homogeneousSubmodule])) hs
      ((sub_mem_iff_left _ hf).mp (h_le (Ideal.Quotient.eq.mp hsf)))
  rwa [hs0, map_zero, eq_comm, mkₐ_eq_mk, eq_zero_iff_mem] at hsf

end TauCeti
