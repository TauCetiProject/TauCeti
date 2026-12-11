/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Quotient.Monomial

/-!
# Standard monomials for the leading exponents of reductions

Let `φ : A →+* k` be a ring map to a field, `T` an ideal of `A[X_s : s ∈ σ]` and `o` a monomial
order. An exponent is a *reduced leading exponent* of `T` (`TauCeti.reducedLeadingExponents φ T o`)
if it leads, for `o`, the nonzero reduction along `φ` of a form in `T` of its degree; the other
exponents are *standard*. Let `ρ` be a ring map sending every element whose image under `φ` is a
unit to a unit. Division with remainder by these forms shows that, modulo any ideal containing the
image of `T` along `ρ`, every form of degree `d` is congruent to a polynomial supported on the
standard monomials of degree `d`.

## Main declarations

* `TauCeti.map_homogeneousSubmodule_eq_map_restrictSupport`: division with remainder by forms with
  given leading exponents, in a fixed degree.
* `TauCeti.reducedLeadingExponents`, with `TauCeti.mem_reducedLeadingExponents`,
  `TauCeti.isUpperSet_reducedLeadingExponents` and `TauCeti.reducedLeadingExponents_mono`.
* `TauCeti.exists_mem_restrictSupport_sdiff_reducedLeadingExponents_mkₐ_eq`: if `X c - 1 ∈ T`,
  homogenization by `X c` makes every polynomial of total degree at most `j` congruent to one
  supported on the standard monomials of degree `r ^ j`.
* `TauCeti.mem_of_mem_of_forall_mem_restrictSupport_eq_zero`: if `X c - 1 ∈ T` and no nonzero
  polynomial supported on the standard monomials of degree `r ^ f.totalDegree` lies in `M ≥ N`,
  then `f ∈ M` implies `f ∈ N`.
* `TauCeti.eq_zero_of_mem_restrictSupport_sdiff_reducedLeadingExponents`: over a field, if the
  standard monomials of degree `d` are no more than the rank of the forms of degree `d` modulo an
  ideal containing the image of `T`, they are independent modulo it.

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (`imageMod_homogeneousSubmodule_eq`,
  `leadingExponents` and steps of `eq_map_and_flat_of_isCutOut`). The leading exponents are a
  `Set` with `IsUpperSet` instead of an `AddSemigroupIdeal`, and the division step needs only that
  `ρ` preserves the units detected by `φ` instead of `[IsLocalHom φ]`.
-/

public section

noncomputable section

open Finsupp Set MvPolynomial Module Submodule Ideal.Quotient Matrix

namespace TauCeti

variable {σ A k K : Type*} [CommRing A] [Field k]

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
    rw [Set.mem_ofPred.mp hm_deg] at hg_form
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
    -- Order `V` by `o`: pull the order of `o.syn` back along `o.toSyn` and restrict it to `V`.
    let synOrder : LinearOrder (σ →₀ ℕ) := o.toSyn.linearOrder
    -- For this order, `m < m'` on `V` is by definition `o.toSyn m.val < o.toSyn m'.val`: `<` on a
    -- subtype compares the values (`Subtype.coe_lt_coe`) and the pulled-back `<` compares the
    -- images under `o.toSyn` (`Equiv.lt_def`), both `Iff.rfl`. So `h_tri` is lower triangularity.
    -- (Rewriting with these lemmas instead would re-synthesize `<` on `σ →₀ ℕ`, and instance
    -- search picks the pointwise order `Finsupp.preorder` over `synOrder`.)
    rw [φ.map_det, det_of_isLowerTriangular (φ.mapMatrix G) fun m m' h_lt ↦ h_tri m m' h_lt]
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
    rw [h_map, o.degree_mul he_ne hg_ne, o.degree_monomial]
    simp [← hm_lead]
  refine mem_reducedLeadingExponents.mpr ⟨monomial e 1 * g, T.mul_mem_left _ hgT, h_lead, ?_, ?_⟩
  · rw [map_add]
    exact (isHomogeneous_monomial (n := e.degree) 1 rfl).mul hg_form
  · simpa [h_lead, h_map] using o.degree_mem_support (mul_ne_zero he_ne hg_ne)

/-- A larger ideal has more reduced leading exponents. -/
theorem reducedLeadingExponents_mono (φ : A →+* k) {T T' : Ideal (MvPolynomial σ A)}
    (o : MonomialOrder σ) (h : T ≤ T') :
    reducedLeadingExponents φ T o ⊆ reducedLeadingExponents φ T' o := fun _ hm ↦ by
  obtain ⟨g, hgT, hg⟩ := mem_reducedLeadingExponents.mp hm
  exact mem_reducedLeadingExponents.mpr ⟨g, h hgT, hg⟩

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

/-- Let `X c - 1 ∈ T`, `1 < r`, and let `N ≤ M` be ideals of `R[X]` with `N` containing the image
of `T` along `ρ`. If no nonzero polynomial supported on the monomials of degree `r ^ f.totalDegree`
that are not reduced leading exponents of `T` lies in `M`, then `f ∈ M` implies `f ∈ N`: the
remainder of `f` modulo `N` supported on these monomials lies in `M`, so is `0`. -/
theorem mem_of_mem_of_forall_mem_restrictSupport_eq_zero [Finite σ] (φ : A →+* k)
    (T : Ideal (MvPolynomial σ A)) (o : MonomialOrder σ) {r : ℕ} (hr : 1 < r) {c : σ}
    (h_chart : X c - 1 ∈ T) {R : Type*} [CommRing R] (ρ : A →+* R)
    (hρ : ∀ a, IsUnit (φ a) → IsUnit (ρ a)) {N M : Ideal (MvPolynomial σ R)}
    (hN : ∀ f ∈ T, f.map ρ ∈ N) (hNM : N ≤ M) {f : MvPolynomial σ R}
    (h_free : ∀ s ∈ restrictSupport R ({m : σ →₀ ℕ | m.degree = r ^ f.totalDegree} \
      reducedLeadingExponents φ T o), s ∈ M → s = 0)
    (hf : f ∈ M) : f ∈ N := by
  obtain ⟨s, hs, hsf⟩ := exists_mem_restrictSupport_sdiff_reducedLeadingExponents_mkₐ_eq φ T o hr
    h_chart ρ hρ hN (le_refl f.totalDegree)
  rw [mkₐ_eq_mk] at hsf
  have hsf' : s - f ∈ N := Ideal.Quotient.eq.mp hsf
  have hs0 : s = 0 := h_free s hs ((M.sub_mem_iff_left hf).mp (hNM hsf'))
  simpa [hs0] using hsf'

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

end TauCeti
