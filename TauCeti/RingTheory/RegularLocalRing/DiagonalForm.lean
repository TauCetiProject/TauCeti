/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.MvPolynomial.DiagonalForm
import TauCeti.Data.Fin.VecNotation
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Anisotropic forms over regular local rings

Let `R` be a regular local ring with maximal ideal `𝔪`, residue field `k` and fraction field `K`. A
form over `R` whose reduction to `k` has no nontrivial zero has none over `K`. For diagonal forms
more is true: if `t j ∈ 𝔪` are part of a regular system of parameters, that is, if their classes in
the cotangent space `𝔪 ⧸ 𝔪 ^ 2` are linearly independent over `k`, then multiplying the form
`⟨a⟩_n` by the Pfister form `⟨⟨t⟩⟩_n` preserves anisotropy over `K`.

So if `K` is the fraction field of a regular local ring of dimension `d` whose residue field has an
element that is not an `n`-th power, then some form `⟨1, -b⟩_n ⊗ ⟨⟨t₁, …, t_d⟩⟩_n` is anisotropic
over `K`.

The proof is by induction on the number of parameters. The quotient `R ⧸ (t₀)` is again a regular
local ring, in which the other `t j` are still part of a regular system of parameters, and one slot
is added by `TauCeti.anisotropic_diagonalForm_mul_pfisterCoeff_cons`. No coefficient field is used,
and no separability of `k` over a ground field.

## Main declarations

* `MvPolynomial.Anisotropic.map_residue_quotient`: anisotropy over the residue field of a local ring
  `R` passes to the residue field of a local quotient `R ⧸ I`.
* `MvPolynomial.IsHomogeneous.anisotropic_of_map_residue`: a form over a regular local ring that is
  anisotropic over the residue field is anisotropic.
* `TauCeti.anisotropic_diagonalForm_mul_pfisterCoeff_of_residue`: the Pfister multiple of a diagonal
  form by part of a regular system of parameters is anisotropic over the fraction field.
* `TauCeti.anisotropic_diagonalForm_one_neg_mul_pfisterCoeff_of_residue`: the case of `⟨1, -b⟩_n`,
  where the residue of `b` is not an `n`-th power.

## References

* B. Poonen, *Uniform first-order definitions in finitely generated fields*, Duke Math. J. 138
  (2007), 1–21, Appendix A, Lemma A.5 (numbering of the first arXiv version).
-/

public section

open IsLocalRing MvPolynomial

universe u

/-- The reduction of a polynomial to the residue field of `R ⧸ I` is anisotropic if its reduction to
the residue field of `R` is: the two residue fields are isomorphic. -/
theorem MvPolynomial.Anisotropic.map_residue_quotient {σ R : Type*} [CommRing R]
    [IsLocalRing R] {I : Ideal R} [IsLocalRing (R ⧸ I)] {f : MvPolynomial σ R}
    (h : (map (residue R) f).Anisotropic) :
    (map (residue (R ⧸ I)) (map (Ideal.Quotient.mk I) f)).Anisotropic := by
  let ψ := (IsScalarTower.toAlgHom R (R ⧸ I) (ResidueField (R ⧸ I))).comp (Ideal.Quotient.mkₐ R I)
  have hψr (r : R) : ψ r = residue (R ⧸ I) (Ideal.Quotient.mk I r) := by
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq,
      Ideal.Quotient.mkₐ_eq_mk]
  have hψ : Function.Surjective ψ := fun y ↦ by
    obtain ⟨r, rfl⟩ := (residue_surjective.comp Ideal.Quotient.mk_surjective) y
    exact ⟨r, hψr r⟩
  let e := TauCeti.residueFieldAlgEquivOfSurjective hψ
  have he : (e.symm.toRingEquiv.toRingHom.comp (residue (R ⧸ I))).comp (Ideal.Quotient.mk I) =
      residue R := RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← hψr]
    exact TauCeti.residueFieldAlgEquivOfSurjective_symm_apply hψ r
  exact .of_map (φ := e.symm.toRingEquiv.toRingHom) e.symm.injective (by rwa [map_map, map_map, he])

/-- A form over a regular local ring whose reduction to the residue field has no nontrivial zero has
no nontrivial zero. -/
theorem MvPolynomial.IsHomogeneous.anisotropic_of_map_residue {σ : Type*} {n : ℕ} {R : Type u}
    [CommRing R] [IsRegularLocalRing R] {f : MvPolynomial σ R} (hf : f.IsHomogeneous n)
    (h : (map (residue R) f).Anisotropic) : f.Anisotropic := by
  induction hd : (maximalIdeal R).spanFinrank generalizing R with
  | zero =>
    have hm : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp hd
    exact h.of_map ((RingHom.injective_iff_ker_eq_bot _).mpr (by rw [ker_residue, hm]))
  | succ d ih =>
    obtain ⟨x, hxm, hx, -⟩ :=
      TauCeti.IsLocalRing.exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := R) (by
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
        exact_mod_cast d.succ_pos)
    have := TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ zero_mem _)
    have := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hx0
    exact hf.anisotropic_of_quotient_span_singleton ((mem_maximalIdeal x).mp hxm)
      (ih (hf.map _) h.map_residue_quotient (by omega))

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] {n : ℕ} {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- The case of a family of parameters indexed by `Fin d`, over the local ring itself. -/
private theorem anisotropic_diagonalForm_mul_pfisterCoeff_fin {d : ℕ} {a : ι → R}
    (h : (diagonalForm n fun i ↦ residue R (a i)).Anisotropic) {t : Fin d → maximalIdeal R}
    (ht : LinearIndependent (ResidueField R) fun j ↦ (maximalIdeal R).toCotangent (t j)) :
    (diagonalForm n fun p : ι × (Fin d → Fin n) ↦
      a p.1 * pfisterCoeff n (fun j ↦ (t j : R)) p.2).Anisotropic := by
  induction d generalizing R with
  | zero =>
    rw [← (Equiv.prodUnique ι (Fin 0 → Fin n)).symm.anisotropic_diagonalForm_comp_iff]
    simpa [Function.comp_def] using
      (isHomogeneous_diagonalForm n a).anisotropic_of_map_residue (by simpa using h)
  | succ d ih =>
    have hsq : (t 0 : R) ∉ maximalIdeal R ^ 2 := fun h0 ↦
      ht.ne_zero 0 ((Ideal.toCotangent_eq_zero _ _).mpr h0)
    have := IsRegularLocalRing.quotient_span_singleton (t 0).property hsq
    have hs (j : Fin d) : Ideal.Quotient.mk (Ideal.span {(t 0 : R)}) (t j.succ : R) ∈
        maximalIdeal (R ⧸ Ideal.span {(t 0 : R)}) := by
      rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ (t j.succ).property
    have hres : (map (residue R) (diagonalForm n a)).Anisotropic := by simpa using h
    have hq := ih (a := fun i ↦ Ideal.Quotient.mk (Ideal.span {(t 0 : R)}) (a i))
      (by simpa using hres.map_residue_quotient (I := Ideal.span {(t 0 : R)}))
      ((maximalIdeal R).linearIndependent_toCotangent_quotient_span_singleton ht
        (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective)
        (y := fun j ↦ ⟨_, hs j⟩) fun _ ↦ rfl)
    have := anisotropic_diagonalForm_mul_pfisterCoeff_cons (π := (t 0 : R))
      (fun h0 ↦ hsq (h0 ▸ zero_mem _)) ((mem_maximalIdeal _).mp (t 0).property) (a := a)
      (t := fun j ↦ (t j.succ : R)) (by simpa using hq)
    have hcons : (Fin.cons (t 0 : R) fun j ↦ (t j.succ : R)) = fun j ↦ (t j : R) :=
      Fin.cons_self_tail fun j ↦ (t j : R)
    rwa [hcons] at this

/-- **Anisotropy at a regular point.** Let `R` be a regular local ring with fraction field `K`, and
let `t j` be part of a regular system of parameters: elements of the maximal ideal `𝔪` whose classes
in `𝔪 ⧸ 𝔪 ^ 2` are linearly independent over the residue field. If the reduction of the diagonal
form `⟨a⟩_n` to the residue field has no nontrivial zero, then `⟨a⟩_n ⊗ ⟨⟨t⟩⟩_n` has no nontrivial
zero over `K`. -/
theorem anisotropic_diagonalForm_mul_pfisterCoeff_of_residue [Fintype κ] [DecidableEq κ]
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] {a : ι → R}
    (h : (diagonalForm n fun i ↦ residue R (a i)).Anisotropic) {t : κ → maximalIdeal R}
    (ht : LinearIndependent (ResidueField R) fun j ↦ (maximalIdeal R).toCotangent (t j)) :
    (diagonalForm n fun p : ι × (κ → Fin n) ↦
      algebraMap R K (a p.1) * pfisterCoeff n (fun j ↦ algebraMap R K (t j)) p.2).Anisotropic := by
  let e := Fintype.equivFin κ
  have := anisotropic_diagonalForm_mul_pfisterCoeff_fin h (t := t ∘ e.symm)
    (ht.comp _ e.symm.injective)
  rw [← (Equiv.prodCongr (.refl ι)
    (e.arrowCongr (.refl (Fin n)))).anisotropic_diagonalForm_comp_iff] at this
  convert ((isHomogeneous_diagonalForm n _).anisotropic_map_algebraMap_iff K).mpr this using 1
  rw [RingHom.map_diagonalForm]
  congr! 2 with p
  simp [pfisterCoeff_def, ← e.prod_comp]

/-- Let `R` be a regular local ring with fraction field `K`, let `t j` be part of a regular system
of parameters, and let `b` be an element of `R` whose residue is not an `n`-th power. Then
`⟨1, -b⟩_n ⊗ ⟨⟨t⟩⟩_n` has no nontrivial zero over `K`. -/
theorem anisotropic_diagonalForm_one_neg_mul_pfisterCoeff_of_residue [Fintype κ] [DecidableEq κ]
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] {b : R}
    (hb : ∀ c : ResidueField R, c ^ n ≠ residue R b) {t : κ → maximalIdeal R}
    (ht : LinearIndependent (ResidueField R) fun j ↦ (maximalIdeal R).toCotangent (t j)) :
    (diagonalForm n fun p : Fin 2 × (κ → Fin n) ↦ ![1, -algebraMap R K b] p.1 *
      pfisterCoeff n (fun j ↦ algebraMap R K (t j)) p.2).Anisotropic := by
  have hk : (fun i ↦ residue R (![1, -b] i)) = ![1, -residue R b] :=
    (Matrix.comp_vec2 _ _ _).trans (by rw [map_one, map_neg])
  have hK : ![1, -algebraMap R K b] = algebraMap R K ∘ ![1, -b] := by
    rw [Matrix.comp_vec2, map_one, map_neg]
  simp only [hK, Function.comp_apply]
  exact anisotropic_diagonalForm_mul_pfisterCoeff_of_residue K
    (hk ▸ (anisotropic_diagonalForm_one_neg_iff _).mpr hb) ht

end TauCeti
