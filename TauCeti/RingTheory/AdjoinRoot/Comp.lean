/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder

/-!
# Substitution of a polynomial in polynomial quotients

Let `R` be a commutative ring and `q ∈ R[X]`. The map `p ↦ p(q)` is the ring map of the morphism
`q : 𝔸¹ → 𝔸¹`. If `g` divides `f(q)`, it induces a map `R[X] ⧸ (f) → R[X] ⧸ (g)`
(`AdjoinRoot.compAlgHom`), that is, `q` maps the closed subscheme `g = 0` into `f = 0`.

For `g = f(q)` the closed subscheme `g = 0` is the preimage of `f = 0`. If `q` is monic of degree
`n > 0`, then `R[X] ⧸ (f(q))` is free over `R[X] ⧸ (f)` with basis `1, X, …, X ^ (n - 1)`
(`AdjoinRoot.compBasis`).

If `q` is étale at finitely many points `c i` and the values `q(c i)` are pairwise distinct in every
residue field, then `q` identifies the infinitesimal neighbourhoods of the points `c i` with those
of the points `q(c i)` (`AdjoinRoot.compAlgHom_bijective`).

## Main declarations

* `AdjoinRoot.compAlgHom`: the map `R[X] ⧸ (f) → R[X] ⧸ (g)` given by `X ↦ q`.
* `AdjoinRoot.algebraOfCompEq`: the algebra structure for `g = f(q)`.
* `AdjoinRoot.compBasis`: the basis for `q` monic of positive degree.
* `AdjoinRoot.compAlgHom_bijective`: infinitesimal neighbourhoods of points at which `q` is étale.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {f g q : R[X]}

section Hom

/-- If `g` divides `f(q)`, the map `R[X] ⧸ (f) → R[X] ⧸ (g)` that sends the class of `p` to the
class of `p(q)`. -/
noncomputable def compAlgHom (h : g ∣ f.comp q) : AdjoinRoot f →ₐ[R] AdjoinRoot g :=
  liftAlgHom f (Algebra.ofId R _) (mk g q) (by
    rw [Algebra.toRingHom_ofId, ← aeval_def, aeval_mk, mk_eq_zero.2 h])

/-- The map `AdjoinRoot.compAlgHom` sends the class of `p` to the class of `p(q)`. -/
@[simp]
theorem compAlgHom_mk (h : g ∣ f.comp q) (p : R[X]) :
    compAlgHom h (mk f p) = mk g (p.comp q) := by
  rw [compAlgHom, liftAlgHom_mk, Algebra.toRingHom_ofId, ← aeval_def, aeval_mk]

/-- The map `AdjoinRoot.compAlgHom` sends the root to the class of `q`. -/
@[simp]
theorem compAlgHom_root (h : g ∣ f.comp q) : compAlgHom h (root f) = mk g q := by
  rw [← mk_X, compAlgHom_mk, X_comp]

end Hom

section Algebra

variable (h : f.comp q = g)

/-- If `g = f(q)`, then `R[X] ⧸ (g)` is an algebra over `R[X] ⧸ (f)`, through the map
`AdjoinRoot.compAlgHom` that sends the class of `p` to the class of `p(q)`. -/
@[instance_reducible]
noncomputable def algebraOfCompEq : Algebra (AdjoinRoot f) (AdjoinRoot g) :=
  (compAlgHom h.symm.dvd).toAlgebra

/-- The structure map of `AdjoinRoot.algebraOfCompEq` is `AdjoinRoot.compAlgHom`. -/
theorem algebraMap_of_comp_eq (x : AdjoinRoot f) :
    letI := algebraOfCompEq h
    algebraMap (AdjoinRoot f) (AdjoinRoot g) x = compAlgHom h.symm.dvd x :=
  (rfl)

/-- The structure map of `AdjoinRoot.algebraOfCompEq` sends the class of `p` to the class of
`p(q)`. -/
@[simp]
theorem algebraMap_mk_of_comp_eq (p : R[X]) :
    letI := algebraOfCompEq h
    algebraMap (AdjoinRoot f) (AdjoinRoot g) (mk f p) = mk g (p.comp q) := by
  rw [algebraMap_of_comp_eq, compAlgHom_mk]

/-- The structure map of `AdjoinRoot.algebraOfCompEq` is `R`-linear. -/
theorem isScalarTower_of_comp_eq :
    letI := algebraOfCompEq h
    IsScalarTower R (AdjoinRoot f) (AdjoinRoot g) :=
  letI := algebraOfCompEq h
  .of_algHom (compAlgHom h.symm.dvd)

/-- The basis `AdjoinRoot.compBasis` when `R[X] ⧸ (f)` is not the zero ring. -/
private theorem exists_basis_of_comp_eq [Nontrivial (AdjoinRoot f)] (hq : q.Monic) {n : ℕ}
    [NeZero n] (hn : q.natDegree = n) :
    letI := algebraOfCompEq h
    ∃ b : Module.Basis (Fin n) (AdjoinRoot f) (AdjoinRoot g), ∀ i, b i = root g ^ (i : ℕ) := by
  subst h
  let := algebraOfCompEq (rfl : f.comp q = f.comp q)
  have hd : (C (root f)).degree < (q.map (of f)).degree :=
    degree_C_le.trans_lt <| natDegree_pos_iff_degree_pos.1 <| by
      rw [hq.natDegree_map, hn]
      exact NeZero.pos n
  have hm : (q.map (of f) - C (root f)).Monic := (hq.map _).sub_of_left hd
  have hn' : (q.map (of f) - C (root f)).natDegree = n := by
    rw [natDegree_sub_C, hq.natDegree_map, hn]
  -- Mathlib's isomorphism with the ring obtained by adjoining first a root of `f` is linear over
  -- `R[X] ⧸ (f)`
  let e : AdjoinRoot (q.map (of f) - C (root f)) ≃ₐ[AdjoinRoot f] AdjoinRoot (f.comp q) :=
    AlgEquiv.ofCommutes (e := (compAlgEquiv f q).symm.toRingEquiv) fun x ↦ by
      have H : (compAlgEquiv f q).symm.toAlgHom.comp
          (IsScalarTower.toAlgHom R (AdjoinRoot f) (AdjoinRoot (q.map (of f) - C (root f)))) =
            compAlgHom dvd_rfl :=
        algHom_ext <| by
          rw [compAlgHom_root, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', algebraMap_eq]
          exact (compAlgEquiv_symm_of_root f q).trans (by rw [← mk_X, aeval_mk, comp_X])
      simpa [algebraMap_of_comp_eq] using DFunLike.congr_fun H x
  exact ⟨(rootPowBasis hm hn').map e.toLinearEquiv, fun i ↦ by simp [e]⟩

/-- If `q` is monic of degree `n > 0` and `g = f(q)`, then the powers `1, root, …, root ^ (n - 1)`
form a basis of `R[X] ⧸ (g)` over `R[X] ⧸ (f)`. -/
noncomputable def compBasis (hq : q.Monic) {n : ℕ} [NeZero n] (hn : q.natDegree = n) :
    letI := algebraOfCompEq h
    Module.Basis (Fin n) (AdjoinRoot f) (AdjoinRoot g) :=
  letI := algebraOfCompEq h
  .mk (v := fun i : Fin n ↦ root g ^ (i : ℕ))
    (by
      cases subsingleton_or_nontrivial (AdjoinRoot f)
      · exact linearIndependent_of_subsingleton
      · obtain ⟨b, hb⟩ := exists_basis_of_comp_eq h hq hn
        exact funext hb ▸ b.linearIndependent)
    (by
      cases subsingleton_or_nontrivial (AdjoinRoot f)
      · have := Module.subsingleton (AdjoinRoot f) (AdjoinRoot g)
        exact (Subsingleton.elim _ _).le
      · obtain ⟨b, hb⟩ := exists_basis_of_comp_eq h hq hn
        exact funext hb ▸ b.span_eq.ge)

/-- The `i`-th vector of `AdjoinRoot.compBasis` is the `i`-th power of the root. -/
@[simp]
theorem compBasis_apply (hq : q.Monic) {n : ℕ} [NeZero n] (hn : q.natDegree = n) (i : Fin n) :
    letI := algebraOfCompEq h
    compBasis h hq hn i = root g ^ (i : ℕ) := by
  let := algebraOfCompEq h
  rw [compBasis, Module.Basis.mk_apply]

end Algebra

section Neighbourhood

variable {ι : Type*} [Fintype ι] {c : ι → R} {M : ι → ℕ}

/-- Modulo `∏ i, (X - c i) ^ M i`, the polynomial `q - q(c i)` is a unit multiple of `X - c i` if
`q` is étale at the point `c i` and separates it from the other points. -/
theorem associated_mk_sub_C_eval {i : ι} (hq : IsUnit (q.derivative.eval (c i)))
    (hqc : ∀ j ≠ i, IsUnit (q.eval (c j) - q.eval (c i))) :
    Associated (mk (∏ i, (X - C (c i)) ^ M i) (X - C (c i)))
      (mk (∏ i, (X - C (c i)) ^ M i) (q - C (q.eval (c i)))) := by
  obtain ⟨w, hw⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c i)
  have hwi : w.eval (c i) = q.derivative.eval (c i) := by
    simpa using (congrArg (fun p ↦ p.derivative.eval (c i)) hw).symm
  have hwj (j) : IsUnit (w.eval (c j)) := by
    obtain rfl | hij := eq_or_ne j i
    · exact hwi ▸ hq
    · have h := congrArg (eval (c j)) hw
      rw [eval_sub, eval_C, eval_mul] at h
      exact isUnit_of_mul_isUnit_right (by rw [← h]; exact hqc j hij)
  have hu : IsUnit (mk (∏ i, (X - C (c i)) ^ M i) w) := isUnit_mk_iff_isCoprime.2 <|
    .prod_left fun j _ ↦ .pow_left ((isCoprime_X_sub_C_iff_isUnit_eval w).2 (hwj j))
  rw [hw, map_mul]
  exact associated_mul_unit_right _ _ hu

/-- The surjectivity in `AdjoinRoot.compAlgHom_bijective`. -/
private theorem compAlgHom_surjective (hq : ∀ i, IsUnit (q.derivative.eval (c i)))
    (hqc : Pairwise fun i j ↦ IsUnit (q.eval (c i) - q.eval (c j)))
    (hf : f = ∏ i, (X - C (q.eval (c i))) ^ M i) (hg : g = ∏ i, (X - C (c i)) ^ M i)
    (h : g ∣ f.comp q) : Function.Surjective (compAlgHom h) := by
  set φ : AdjoinRoot f →ₐ[R] AdjoinRoot g := compAlgHom h with hφ
  -- the ideal of the points `q(c i)` generates in `R[X] ⧸ (g)` the ideal of the points `c i`
  let t : AdjoinRoot f := mk f (∏ i, (X - C (q.eval (c i))))
  have ht : Associated (mk g (∏ i, (X - C (c i)))) (φ t) := by
    simp only [t, hφ, compAlgHom_mk, sub_comp, X_comp, C_comp, map_prod]
    exact Associated.prod _ _ _ fun i _ ↦ hg ▸ associated_mk_sub_C_eval (hq i) fun _ hj ↦ hqc hj
  have hc : Pairwise fun i j ↦ IsUnit (c i - c j) := fun i j hij ↦
    isUnit_of_dvd_unit (sub_dvd_eval_sub _ _ q) (hqc hij)
  -- so `φ` is surjective modulo `t`, by interpolation at the points `q(c i)`
  have h₁ (x : AdjoinRoot g) : ∃ a y, x - φ a = φ t • y := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨a, ha⟩ := (equivPiOfPairwiseIsUnitSub hqc (Associated.refl _)).surjective
      fun i ↦ p.eval (c i)
    obtain ⟨a, rfl⟩ := mk_surjective a
    have hp : ∏ i, (X - C (c i)) ∣ p - a.comp q :=
      Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hc hij))
        fun i _ ↦ by
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_comp, sub_eq_zero, ← congrFun ha i,
            equivPiOfPairwiseIsUnitSub_mk]
    obtain ⟨y, hy⟩ := ht.symm.dvd.trans (map_dvd (mk g) hp)
    exact ⟨mk f a, y, by rw [smul_eq_mul, ← hy, hφ, compAlgHom_mk, map_sub]⟩
  -- and hence surjective by successive approximation, since `t` is nilpotent
  have ht₀ : t ^ ∑ i, M i = 0 := by
    rw [← map_pow, mk_eq_zero, hf, ← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦
      pow_dvd_pow _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
  have : IsAdicComplete (Ideal.span {t}) (AdjoinRoot f) :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := ∑ i, M i)
      (by simp [Ideal.span_singleton_pow, ht₀])
  have : IsAdicComplete (Ideal.span {φ t}) (AdjoinRoot g) :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := ∑ i, M i)
      (by simp [Ideal.span_singleton_pow, ← map_pow, ht₀])
  exact (φ : AdjoinRoot f →+ AdjoinRoot g).surjective_of_forall_exists_sub_eq_smul (a := t)
    (b := φ t) (fun x ↦ by simp) h₁

/-- **An étale map identifies infinitesimal neighbourhoods.** Suppose that the derivative of `q` is
invertible at the points `c i`, and that the differences of the values `q(c i)` are invertible. Then
`q` induces an isomorphism from the closed subscheme `∏ i, (X - c i) ^ M i = 0` of the affine line
to the closed subscheme `∏ i, (X - q(c i)) ^ M i = 0`. -/
theorem compAlgHom_bijective (hq : ∀ i, IsUnit (q.derivative.eval (c i)))
    (hqc : Pairwise fun i j ↦ IsUnit (q.eval (c i) - q.eval (c j)))
    (hf : f = ∏ i, (X - C (q.eval (c i))) ^ M i) (hg : g = ∏ i, (X - C (c i)) ^ M i)
    (h : g ∣ f.comp q) : Function.Bijective (compAlgHom h) := by
  have hsurj := compAlgHom_surjective hq hqc hf hg h
  -- both sides are free over `R` of the same rank
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (AdjoinRoot f)
    exact ⟨Function.injective_of_subsingleton _, hsurj⟩
  have hfm : f.Monic := hf ▸ monic_prod_X_sub_C_pow _ _ _
  have hgm : g.Monic := hg ▸ monic_prod_X_sub_C_pow _ _ _
  have := hfm.finite_adjoinRoot
  have := hgm.finite_adjoinRoot
  have := hfm.free_adjoinRoot
  have := hgm.free_adjoinRoot
  refine OrzechProperty.bijective_of_surjective_of_finrank_le (compAlgHom h).toLinearMap hsurj ?_
  rw [(powerBasis' hfm).finrank, (powerBasis' hgm).finrank, powerBasis'_dim, powerBasis'_dim,
    hf, hg, natDegree_prod_X_sub_C_pow, natDegree_prod_X_sub_C_pow]

end Neighbourhood

end AdjoinRoot
