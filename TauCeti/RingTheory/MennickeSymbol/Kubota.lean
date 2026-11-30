/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.OrientedRel
public import TauCeti.RingTheory.MennickeSymbol.Matrix
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Kubota's homomorphism

Let `A` be a Dedekind domain, `I` an ideal of `A`, and `s : W(A, I) → C` a Mennicke symbol with
values in a group `C`. Sending each matrix `[[a, b], [c, d]]` of the principal congruence
subgroup `GL₂(A, I)` (or `SL₂(A, I)`) to the symbol `[b/a] = s (ofGL g)` defines a group
homomorphism

`Ideal.IsMennickeSymbol.kubotaGL : GL₂(A, I) →* C`

and its restriction `Ideal.IsMennickeSymbol.kubotaSL : SL₂(A, I) →* C` (**Kubota's
homomorphism**, Bass–Milnor–Serre Theorem 6.1).

The proof proceeds in three steps:
1. Over a Dedekind domain, `s (ofGL g)` can also be read from the second row (`[b/a] = [c/d]`)
   and is inverted by transposition (`[c/a] = [b/a]⁻¹`). Hence `s ∘ ofGL` is invariant under left
   and right multiplication by level-`I` elementary matrices and level-`I` diagonal matrices, and
   under conjugation by `E₂(A)` and diagonal matrices of `GL₂(A)`; consequently it is invariant
   under left and right multiplication by the relative elementary subgroup `E₂(A, I)`.
2. Every matrix `g ∈ GL₂(A, I)` factors up to `diag(det g, 1)` or `diag(1, det g)` into `SL₂(A, I)`,
   reducing multiplicativity on `GL₂(A, I)` to `SL₂(A, I)`.
3. For nonzero nonunit `q ∈ I`, the quotient `A ⧸ qA` is Artinian, hence of Bass stable range at
   most `1`. Lifting elementary reductions from `GL₂(A ⧸ qA)` moves two matrices `M, N ∈ SL₂(A, I)`
   into `SL₂(A, qA)` and arranges `IsCoprime (N 1 0) (M 0 0)`, where multiplicativity reduces to
   Kervaire reciprocity and Lam's identity.

From this we also record that `kubotaGL` kills `E₂(A, I)`, is invariant under `E₂(A)`- and
diagonal-conjugation, sends `Ideal.OrientedRel`-related matrices to the same value, and (for
`0 ≠ J ≤ I`) has the same image on `SL₂(A, J)` as on `SL₂(A, I)`.

## Main definitions

* `Ideal.IsMennickeSymbol.kubotaGL`: Kubota's homomorphism `GL₂(A, I) →* C` induced by a Mennicke
  symbol `s : W(A, I) → C`.
* `Ideal.IsMennickeSymbol.kubotaSL`: Kubota's homomorphism `SL₂(A, I) →* C`.
* `Ideal.MennickeGroup.kubotaGL`, `Ideal.MennickeGroup.kubotaSL`: the universal Kubota
  homomorphisms `GL₂(A, I) →* C_I` and `SL₂(A, I) →* C_I`.

## Main results

* `Ideal.IsMennickeSymbol.kubotaGL_apply`, `Ideal.IsMennickeSymbol.kubotaSL_apply`: evaluation via
  the first-row maps `ofGL` and `ofSL`.
* `Ideal.IsMennickeSymbol.kubotaGL_of_row_one`, `Ideal.IsMennickeSymbol.kubotaSL_of_row_one`:
  evaluation via the second row `[c/d]`.
* `Ideal.IsMennickeSymbol.kubotaGL_transpose`, `Ideal.IsMennickeSymbol.kubotaSL_transpose`:
  transposition inverts Kubota's homomorphism.
* `Ideal.IsMennickeSymbol.kubotaGL_eq_one_of_mem_relativeElementaryGroup`: `E₂(A, I)` lies in the
  kernel of `kubotaGL`.
* `Ideal.IsMennickeSymbol.kubotaGL_conj_elementarySubgroup`,
  `Ideal.IsMennickeSymbol.kubotaGL_conj_diagGL`: invariance under conjugation by `E₂(A)` and
  invertible diagonal matrices.
* `Ideal.IsMennickeSymbol.kubotaGL_of_orientedRel`: matrices in oriented relation have the same
  Kubota value.
* `Ideal.IsMennickeSymbol.range_kubotaSL_comp_inclusion`: for `0 ≠ J ≤ I`, `kubotaSL` has the same
  image on `SL₂(A, J)` as on `SL₂(A, I)`.

## References

* T. Kubota, *Ein arithmetischer Satz über eine Matrizengruppe*, J. Reine Angew. Math. 222
  (1966), 55–57.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §6, Theorem 6.1 and
  Corollary 6.2.
-/

public section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open TauCeti

namespace Ideal

/-! ### Transpose invariance on `E₂(A)` and `E₂(A, I)` -/

section Transpose

variable {A : Type*} [CommRing A]

/-- Matrix transposition on `GL n A` as an antihomomorphism. -/
private def transposeGL {n : Type*} [DecidableEq n] [Fintype n] (g : GL n A) : GL n A :=
  (GeneralLinearGroup.transposeMulEquiv n g).unop

private theorem coe_transposeGL {n : Type*} [DecidableEq n] [Fintype n] (g : GL n A) :
    (transposeGL g : Matrix n n A) = (g : Matrix n n A).transpose :=
  rfl

private theorem transposeGL_mul {n : Type*} [DecidableEq n] [Fintype n] (g h : GL n A) :
    transposeGL (g * h) = transposeGL h * transposeGL g := by
  simp [transposeGL, map_mul]

private theorem transposeGL_inv {n : Type*} [DecidableEq n] [Fintype n] (g : GL n A) :
    transposeGL g⁻¹ = (transposeGL g)⁻¹ := by
  simp [transposeGL, map_inv]

private theorem transposeGL_transvectionUnit {n : Type*} [DecidableEq n] [Fintype n] {i j : n}
    (hij : i ≠ j) (a : A) :
    transposeGL (transvectionUnit hij a) = transvectionUnit hij.symm a := by
  ext p q
  rw [coe_transposeGL, Matrix.transpose_apply, coe_transvectionUnit, coe_transvectionUnit,
    Matrix.transvection, Matrix.transvection, Matrix.add_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.one_apply, Matrix.single_apply, Matrix.single_apply]
  simp [and_comm, eq_comm]

private theorem transposeGL_mem_elementarySubgroup {n : Type*} [DecidableEq n] [Fintype n]
    {e : GL n A} (he : e ∈ elementarySubgroup n A) :
    transposeGL e ∈ elementarySubgroup n A := by
  rw [elementarySubgroup_def] at he
  induction he using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨i, j, hij, a, rfl⟩
    rw [transposeGL_transvectionUnit]
    exact transvectionUnit_mem_elementarySubgroup _ _
  | one => simp [transposeGL]
  | mul _ _ _ _ hx hy =>
    rw [transposeGL_mul]
    exact mul_mem hy hx
  | inv _ _ hx =>
    rw [transposeGL_inv]
    exact inv_mem hx

private theorem transposeGL_mem_relativeElementaryGroup {n : Type*} [DecidableEq n] [Fintype n]
    {I : Ideal A} {e : GL n A} (he : e ∈ relativeElementaryGroup n A I) :
    transposeGL e ∈ relativeElementaryGroup n A I := by
  rw [relativeElementaryGroup_def] at he
  induction he using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨u, hu, i, j, hij, a, ha, rfl⟩
    have hmem := elementarySubgroup_conj_mem_relativeElementaryGroup
      (inv_mem (transposeGL_mem_elementarySubgroup hu))
      (transvectionUnit_mem_relativeElementaryGroup hij.symm ha)
    simpa [transposeGL_mul, transposeGL_inv, transposeGL_transvectionUnit, mul_assoc] using hmem
  | one => simp [transposeGL]
  | mul _ _ _ _ hx hy =>
    rw [transposeGL_mul]
    exact mul_mem hy hx
  | inv _ _ hx =>
    rw [transposeGL_inv]
    exact inv_mem hx

/-- Matrix transposition inside the principal congruence subgroup `GL₂(A, I)`. -/
private def transposeKer {I : Ideal A}
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
  ⟨transposeGL (g : GL (Fin 2) A),
    (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).2 fun i j ↦ by
      simpa [coe_transposeGL, Matrix.one_apply, eq_comm] using
        (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property j i⟩

private theorem transposeKer_mul {I : Ideal A}
    (g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    transposeKer (g * h) = transposeKer h * transposeKer g :=
  Subtype.ext (transposeGL_mul _ _)

end Transpose

namespace IsMennickeSymbol

open MennickePair

section Matrices

variable {A : Type*} [CommRing A]

private theorem coe_transvectionUnit_zero_one (r : A) :
    (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) r : Matrix (Fin 2) (Fin 2) A) =
      !![1, r; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_transvectionUnit, Matrix.transvection]

private theorem coe_transvectionUnit_one_zero (r : A) :
    (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) r : Matrix (Fin 2) (Fin 2) A) =
      !![1, 0; r, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_transvectionUnit, Matrix.transvection]

end Matrices

variable {A : Type*} [CommRing A] {I : Ideal A} {C : Type*} [Group C] {s : MennickePair I → C}

/-! ### Invariance under elementary and diagonal operations -/

section Invariance

private theorem map_ofGL_transposeKer (hs : IsMennickeSymbol s)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (transposeKer g)) = (s (ofGL g))⁻¹ :=
  hs.map_ofGL_eq_inv_of_transpose (coe_transposeGL _)

private theorem map_ofGL_conj_diagGL (hs : IsMennickeSymbol s) (t : Fin 2 → Aˣ)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = diagGL t * (g : GL (Fin 2) A) * (diagGL t)⁻¹) :
    s (ofGL h) = s (ofGL g) := by
  let w : Aˣ := t 0 * (t 1)⁻¹
  have hfst : (ofGL h).fst = (ofGL g).fst := by
    simp only [ofGL_fst, hgh, diagGL_mul_mul_inv_apply]
    rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hsnd : (ofGL h).snd = (ofGL g).snd * (w : A) := by
    simp only [ofGL_snd, hgh, diagGL_mul_mul_inv_apply, w, Units.val_mul]
    ring
  rw [← hs.map_eq_of_snd_eq_mul_one_sub (p := ofGL h)
      (q := .mulOneSub (ofGL h).fst_sub_one_mem (ofGL h).isCoprime) (by simp) (by simp)]
  let r : MennickePair I :=
    .mulOneSub (ofGL g).fst_sub_one_mem (⟨0, ↑w⁻¹, by simp⟩ : IsCoprime (ofGL g).fst (w : A))
  have hrf : r.fst = (ofGL g).fst := mulOneSub_fst _ _
  have hrs : r.snd = (w : A) * (1 - (ofGL g).fst) := mulOneSub_snd _ _
  have hmul : s (mulOneSub (ofGL h).fst_sub_one_mem (ofGL h).isCoprime) = s (ofGL g) * s r :=
    hs.map_eq_mul_of_snd_eq_mul (by rw [mulOneSub_fst, hfst])
      (by rw [hrf, mulOneSub_fst, hfst])
      (by rw [mulOneSub_snd, hrs, hfst, hsnd]; ring)
  have hr : s r = 1 := hs.map_eq_one_of_dvd_snd_sub w.isUnit ⟨-(w : A), by rw [hrs, hrf]; ring⟩
  rw [hmul, hr, mul_one]

variable [IsDedekindDomain A]

private theorem map_ofGL_transvectionUnit_mul (hs : IsMennickeSymbol s) {i j : Fin 2}
    (hij : i ≠ j) {t : A} (ht : t ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (⟨transvectionUnit hij t,
      (transvectionUnit_mem_ker_map_quotientMk hij t).2 ht⟩ * g)) = s (ofGL g) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · let p : MennickePair I := ⟨(g : GL (Fin 2) A) 1 1, (g : GL (Fin 2) A) 1 0,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 1,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 0,
      (GeneralLinearGroup.isCoprime_row (g : GL (Fin 2) A) 1).symm⟩
    have h₁ : s (ofGL (⟨transvectionUnit hij t,
        (transvectionUnit_mem_ker_map_quotientMk hij t).2 ht⟩ * g)) = s p :=
      hs.map_ofGL_eq_of_row_one _
        (by simp [Matrix.mul_apply, Matrix.transvection, Matrix.one_apply, p])
        (by simp [Matrix.mul_apply, Matrix.transvection, Matrix.one_apply, p])
    exact h₁.trans (hs.map_ofGL_eq_of_row_one g rfl rfl).symm
  · refine congrArg s ?_
    ext <;> simp [Matrix.mul_apply, Matrix.transvection, Matrix.one_apply]
  · exact (hij rfl).elim

private theorem map_ofGL_diagGL_mul (hs : IsMennickeSymbol s) (u v : Aˣ)
    (hu : (u : A) - 1 ∈ I) (hv : (v : A) - 1 ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ * g)) =
      s (ofGL g) := by
  let d₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![u, 1],
      (diagGL_mem_ker_map_quotientMk_iff ![u, 1]).2 (Fin.forall_fin_two.2 ⟨hu, by simp⟩)⟩
  let d₂ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![1, v],
      (diagGL_mem_ker_map_quotientMk_iff ![1, v]).2 (Fin.forall_fin_two.2 ⟨by simp, hv⟩)⟩
  have hsplit : (⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ :
      (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) = d₂ * d₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d₁, d₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hd₁ : s (ofGL (d₁ * g)) = s (ofGL g) := by
    let p : MennickePair I := ⟨(g : GL (Fin 2) A) 1 1, (g : GL (Fin 2) A) 1 0,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 1,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 0,
      (GeneralLinearGroup.isCoprime_row (g : GL (Fin 2) A) 1).symm⟩
    have h₁ : s (ofGL (d₁ * g)) = s p := hs.map_ofGL_eq_of_row_one _
      (by simp [d₁, Matrix.mul_apply, Fin.sum_univ_two, p])
      (by simp [d₁, Matrix.mul_apply, Fin.sum_univ_two, p])
    exact h₁.trans (hs.map_ofGL_eq_of_row_one g rfl rfl).symm
  have hd₂ : ofGL (d₂ * (d₁ * g)) = ofGL (d₁ * g) := by
    ext <;> simp [d₂, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hsplit, mul_assoc, hd₂, hd₁]

private theorem map_ofGL_mul_diagGL (hs : IsMennickeSymbol s) (u v : Aˣ)
    (hu : (u : A) - 1 ∈ I) (hv : (v : A) - 1 ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (g * ⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩)) =
      s (ofGL g) := by
  rw [← inv_inv (s (ofGL (g * _))), ← map_ofGL_transposeKer hs, transposeKer_mul]
  have htr : transposeKer ⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ =
      ⟨diagGL ![u, v],
        (diagGL_mem_ker_map_quotientMk_iff ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ := by
    ext i j
    change ((transposeGL (diagGL ![u, v]) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) i j = _
    rw [coe_transposeGL, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [htr, map_ofGL_diagGL_mul hs u v hu hv (transposeKer g), map_ofGL_transposeKer hs, inv_inv]

private theorem map_ofGL_conj_transvectionUnit (hs : IsMennickeSymbol s) {i j : Fin 2}
    (hij : i ≠ j) (r : A)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = transvectionUnit hij r * (g : GL (Fin 2) A) *
      (transvectionUnit hij r)⁻¹) :
    s (ofGL h) = s (ofGL g) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · let p : MennickePair I := ⟨(g : GL (Fin 2) A) 1 1, (g : GL (Fin 2) A) 1 0,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 1,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 0,
      (GeneralLinearGroup.isCoprime_row (g : GL (Fin 2) A) 1).symm⟩
    have h₁ : (h : GL (Fin 2) A) 1 1 = p.fst + (-r) * p.snd := by
      rw [hgh]
      simp only [Units.val_mul, transvectionUnit_inv, coe_transvectionUnit_zero_one,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, p]
      ring
    have h₀ : (h : GL (Fin 2) A) 1 0 = p.snd := by
      rw [hgh]
      simp only [Units.val_mul, transvectionUnit_inv, coe_transvectionUnit_zero_one,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, p]
      ring
    rw [hs.map_ofGL_eq_of_row_one h (p := p.shiftFst (-r)) (by simp [h₁]) (by simp [h₀]),
      hs.map_shiftFst, ← hs.map_ofGL_eq_of_row_one g rfl rfl]
  · have h₀ : (ofGL h).fst = (ofGL g).fst + (-r) * (ofGL g).snd := by
      simp only [ofGL_fst, hgh, Units.val_mul, transvectionUnit_inv,
        coe_transvectionUnit_one_zero, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ofGL_snd]
      ring
    have h₁ : (ofGL h).snd = (ofGL g).snd := by
      simp only [ofGL_snd, hgh, Units.val_mul, transvectionUnit_inv,
        coe_transvectionUnit_one_zero, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have heq : ofGL h = (ofGL g).shiftFst (-r) := by
      ext
      · simp only [shiftFst_fst, h₀]
      · simp only [shiftFst_snd, h₁]
    rw [heq, hs.map_shiftFst]
  · exact (hij rfl).elim

private theorem map_ofGL_conj_elementarySubgroup (hs : IsMennickeSymbol s) {e : GL (Fin 2) A}
    (he : e ∈ elementarySubgroup (Fin 2) A) :
    ∀ g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (h : GL (Fin 2) A) = e * (g : GL (Fin 2) A) * e⁻¹ → s (ofGL h) = s (ofGL g) := by
  rw [elementarySubgroup_def] at he
  induction he using Subgroup.closure_induction with
  | mem _ hmem =>
    rcases hmem with ⟨i, j, hij, r, rfl⟩
    exact fun _ _ hgh ↦ map_ofGL_conj_transvectionUnit hs hij r hgh
  | one =>
    intro g h hgh
    have : h = g := Subtype.ext (by simpa using hgh)
    rw [this]
  | mul e₁ e₂ _ _ ih₁ ih₂ =>
    intro g h hgh
    have h₁mem : e₂ * (g : GL (Fin 2) A) * e₂⁻¹ ∈
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 g.property]
      simp
    let g₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := ⟨_, h₁mem⟩
    have hh : (h : GL (Fin 2) A) = e₁ * (g₁ : GL (Fin 2) A) * e₁⁻¹ := by
      rw [hgh]
      simp only [g₁]
      group
    exact (ih₁ g₁ h hh).trans (ih₂ g g₁ rfl)
  | inv e _ ih =>
    intro g h hgh
    have hinv : (g : GL (Fin 2) A) = e * (h : GL (Fin 2) A) * e⁻¹ := by
      rw [hgh]
      group
    exact (ih h g hinv).symm

private theorem map_ofGL_of_mem_relativeElementaryGroup_mul (hs : IsMennickeSymbol s)
    {e : GL (Fin 2) A} (he : e ∈ relativeElementaryGroup (Fin 2) A I) :
    ∀ g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (h : GL (Fin 2) A) = e * (g : GL (Fin 2) A) → s (ofGL h) = s (ofGL g) := by
  rw [relativeElementaryGroup_def] at he
  induction he using Subgroup.closure_induction with
  | mem _ hmem =>
    rcases hmem with ⟨u, hu, i, j, hij, a, ha, rfl⟩
    intro g h hgh
    have hconj : u⁻¹ * (g : GL (Fin 2) A) * u ∈
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 g.property]
      simp
    let g₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker := ⟨_, hconj⟩
    let t := (⟨transvectionUnit hij a,
      (transvectionUnit_mem_ker_map_quotientMk hij a).2 ha⟩ :
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    have hStep : (h : GL (Fin 2) A) = u * ((t * g₁ : _) : GL (Fin 2) A) * u⁻¹ := by
      rw [hgh]
      simp only [t, g₁, Subgroup.coe_mul]
      group
    have hg₁ : (g₁ : GL (Fin 2) A) = u⁻¹ * (g : GL (Fin 2) A) * (u⁻¹)⁻¹ := by
      simp [g₁]
    rw [map_ofGL_conj_elementarySubgroup hs hu (t * g₁) h hStep,
      map_ofGL_transvectionUnit_mul hs hij ha g₁,
      map_ofGL_conj_elementarySubgroup hs (inv_mem hu) g g₁ hg₁]
  | one =>
    intro g h hgh
    have : h = g := Subtype.ext (by simpa using hgh)
    rw [this]
  | mul _ e₂ _ he₂ ih₁ ih₂ =>
    intro g h hgh
    have he₂' : e₂ ∈ relativeElementaryGroup (Fin 2) A I := by
      rwa [relativeElementaryGroup_def]
    let g₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
      ⟨e₂ * (g : GL (Fin 2) A),
        mul_mem (relativeElementaryGroup_le_ker_map_quotientMk he₂') g.property⟩
    exact (ih₁ g₁ h (by simpa [g₁, mul_assoc] using hgh)).trans (ih₂ g g₁ rfl)
  | inv e _ ih =>
    intro g h hgh
    have hg : (g : GL (Fin 2) A) = e * (h : GL (Fin 2) A) := by
      rw [hgh]
      group
    exact (ih h g hg).symm

private theorem map_ofGL_mul_of_mem_relativeElementaryGroup (hs : IsMennickeSymbol s)
    {e : GL (Fin 2) A} (he : e ∈ relativeElementaryGroup (Fin 2) A I)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = (g : GL (Fin 2) A) * e) :
    s (ofGL h) = s (ofGL g) := by
  have htr : (transposeKer h : GL (Fin 2) A) = transposeGL e * (transposeKer g : GL (Fin 2) A) := by
    change transposeGL (h : GL (Fin 2) A) = transposeGL e * transposeGL (g : GL (Fin 2) A)
    rw [hgh, transposeGL_mul]
  rw [← inv_inv (s (ofGL h)), ← inv_inv (s (ofGL g)), ← map_ofGL_transposeKer hs h,
    ← map_ofGL_transposeKer hs g,
    map_ofGL_of_mem_relativeElementaryGroup_mul hs (transposeGL_mem_relativeElementaryGroup he)
      (transposeKer g) (transposeKer h) htr]

end Invariance

/-! ### Multiplicativity on `SL₂(A, I)` and `GL₂(A, I)` -/

section Multiplicativity

/-- Lift of a matrix congruent to `1` modulo `(q)` to `GL₂(A, I)` when `q ∈ I`. -/
private def ofKerSpan {q : A} (hq : q ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker) :
    (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
  ⟨g, GeneralLinearGroup.ker_map_quotientMk_mono ((span_singleton_le_iff_mem I).2 hq) g.property⟩

@[simp]
private theorem coe_ofKerSpan {q : A} (hq : q ∈ I)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker) :
    (ofKerSpan hq g : GL (Fin 2) A) = g :=
  rfl

/-- Shared reciprocity-preparation step: if `q ∣ p.fst - 1`, `p.fst = q₁.fst = r.fst`, and
`r.snd = p.snd * q₁.snd * q + k * q * p.fst`, then `s p * s q₁ = s r`. -/
private theorem map_mul_pair_of_snd_eq_mul_add (hs : IsMennickeSymbol s) {q k : A} (hq : q ∈ I)
    {p q₁ r : MennickePair I} (hqa : q ∣ p.fst - 1) (hpq : p.fst = q₁.fst) (hr₁ : r.fst = p.fst)
    (hr₂ : r.snd = p.snd * q₁.snd * q + k * q * p.fst) :
    s p * s q₁ = s r := by
  let pq := p.mulSnd q₁ hpq
  have hpq₁ : pq.fst = p.fst := p.mulSnd_fst q₁ hpq
  have hpq₂ : pq.snd = p.snd * q₁.snd := p.mulSnd_snd q₁ hpq
  have hq_cop : IsCoprime p.fst q := let ⟨m, hm⟩ := hqa; ⟨1, -m, by linear_combination hm⟩
  let rpq : MennickePair I := ⟨p.fst, p.snd * q₁.snd * q, p.fst_sub_one_mem, I.mul_mem_left _ hq,
    (by simpa [pq, hpq₁, hpq₂] using pq.isCoprime : IsCoprime p.fst (p.snd * q₁.snd)).mul_right
      hq_cop⟩
  calc s p * s q₁
    _ = s pq := (hs.map_mulSnd p q₁ hpq).symm
    _ = s rpq := (hs.map_eq_of_snd_eq_mul_of_dvd (p := pq) (q := rpq) hq
        (by simpa [hpq₁] using hqa) hpq₁.symm (by simp [rpq, hpq₂])).symm
    _ = s r := hs.map_eq_of_snd_eq hr₁.symm (I.mul_mem_left (-k) hq)
        (by simp only [rpq]; rw [hr₁]; linear_combination -hr₂)

/-- Conditional multiplicativity on `SL₂(A, qA)` when `(N 1 0)` and `(M 0 0)` are coprime:
the reciprocity step relating `[B₀ / A₀] [c / A₀]` to `[b' / a'] [c / a']`. -/
private theorem map_ofGL_mul_coprime_step (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I)
    (M N : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker)
    (hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1)
    (hcop : IsCoprime ((N : GL (Fin 2) A) 1 0) ((M : GL (Fin 2) A) 0 0))
    (pc : MennickePair I)
    (hpc₁ : pc.fst = ((ofKerSpan hq M * ofKerSpan hq N : _) : GL (Fin 2) A) 0 0)
    (hpc₂ : pc.snd = (N : GL (Fin 2) A) 1 0)
    (q₁ : MennickePair I) (hq₁₁ : q₁.fst = (M : GL (Fin 2) A) 0 0)
    (hq₁₂ : q₁.snd = (N : GL (Fin 2) A) 1 0) :
    s (ofGL (ofKerSpan hq M * ofKerSpan hq N)) * s pc = s (ofGL (ofKerSpan hq M)) * s q₁ := by
  set p := ofGL (ofKerSpan hq M * ofKerSpan hq N)
  set p' := ofGL (ofKerSpan hq M)
  set a' := (M : GL (Fin 2) A) 0 0
  set A₀ := ((ofKerSpan hq M * ofKerSpan hq N : _) : GL (Fin 2) A) 0 0
  have hp₁ : p.fst = A₀ := by simp [p, A₀]
  have hp'₁ : p'.fst = a' := by simp [p', a']
  have hqa' : q ∣ a' - 1 := mem_span_singleton.1 <| by
    simpa [a'] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 M.property 0 0
  have hqA₀ : q ∣ A₀ - 1 := mem_span_singleton.1 <| by
    simpa [A₀] using
      (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 (M * N).property 0 0
  have hA₀def : A₀ = a' * (N : GL (Fin 2) A) 0 0 + p'.snd * (N : GL (Fin 2) A) 1 0 := by
    simp [A₀, a', p', Matrix.mul_apply, Fin.sum_univ_two]
  have hdetN' : (N : GL (Fin 2) A) 0 0 * (N : GL (Fin 2) A) 1 1 -
      (N : GL (Fin 2) A) 0 1 * (N : GL (Fin 2) A) 1 0 = 1 := by
    simpa [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using congrArg Units.val hdetN
  have hAB : p.snd * (N : GL (Fin 2) A) 1 0 = A₀ * (N : GL (Fin 2) A) 1 1 - a' := by
    have hp2 : p.snd = a' * (N : GL (Fin 2) A) 0 1 + p'.snd * (N : GL (Fin 2) A) 1 1 := by
      simp [p, a', p', Matrix.mul_apply, Fin.sum_univ_two]
    rw [hp2, hA₀def]; linear_combination -a' * hdetN'
  have hcop_A₀q : IsCoprime A₀ q := let ⟨k, hk⟩ := hqA₀; ⟨1, -k, by linear_combination hk⟩
  have hcop_a'q : IsCoprime a' q := let ⟨k, hk⟩ := hqa'; ⟨1, -k, by linear_combination hk⟩
  have ha'b' : IsCoprime a' p'.snd := by simpa [hp'₁] using p'.isCoprime
  have hcop_A₀a' : IsCoprime A₀ a' := by
    rw [hA₀def, add_comm]; exact (ha'b'.symm.mul_left hcop).add_mul_left_left _
  let rAq : MennickePair I := ⟨A₀, a' * q, hp₁ ▸ p.fst_sub_one_mem, I.mul_mem_left _ hq,
    hcop_A₀a'.mul_right hcop_A₀q⟩
  let rnegAq : MennickePair I := ⟨A₀, -(a' * q), hp₁ ▸ p.fst_sub_one_mem,
    I.neg_mem (I.mul_mem_left _ hq), rAq.isCoprime.neg_right⟩
  let ra'q : MennickePair I := ⟨a', A₀ * q, hp'₁ ▸ p'.fst_sub_one_mem, I.mul_mem_left _ hq,
    hcop_A₀a'.symm.mul_right hcop_a'q⟩
  have hL := map_mul_pair_of_snd_eq_mul_add hs hq (p := p) (q₁ := pc) (r := rnegAq)
    (k := -(N : GL (Fin 2) A) 1 1) (by simpa [hp₁] using hqA₀) (hp₁.trans hpc₁.symm) hp₁.symm
    (by simp only [rnegAq, hpc₂, hp₁]; linear_combination -q * hAB)
  have hR := map_mul_pair_of_snd_eq_mul_add hs hq (p := p') (q₁ := q₁) (r := ra'q)
    (k := (N : GL (Fin 2) A) 0 0) (by simpa [hp'₁] using hqa') (hp'₁.trans hq₁₁.symm) hp'₁.symm
    (by simp only [ra'q, hq₁₂, hA₀def, hp'₁]; ring)
  calc s p * s pc
    _ = s rnegAq := hL
    _ = s rAq := hs.map_eq_of_snd_eq_neg (p := rAq) (q := rnegAq) rfl rfl
    _ = s ra'q := hs.reciprocity (p := rAq) (p' := ra'q) hqA₀ hqa' rfl rfl
    _ = s p' * s q₁ := hR.symm

variable [IsDedekindDomain A]

/-- Conditional multiplicativity on `SL₂(A, qA)` when `(N 1 0)` and `(M 0 0)` are coprime. -/
private theorem map_ofGL_mul_of_sl_mod (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I)
    (M N : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker)
    (hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1)
    (hcop : IsCoprime ((N : GL (Fin 2) A) 1 0) ((M : GL (Fin 2) A) 0 0)) :
    s (ofGL (ofKerSpan hq M * ofKerSpan hq N)) =
      s (ofGL (ofKerSpan hq M)) * s (ofGL (ofKerSpan hq N)) := by
  set a' := (M : GL (Fin 2) A) 0 0
  set b' := (M : GL (Fin 2) A) 0 1
  set a := (N : GL (Fin 2) A) 0 0
  set c := (N : GL (Fin 2) A) 1 0
  set A₀ := ((ofKerSpan hq M * ofKerSpan hq N : _) : GL (Fin 2) A) 0 0
  have hqa' : q ∣ a' - 1 := mem_span_singleton.1 <| by
    simpa [a'] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 M.property 0 0
  have hqa : q ∣ a - 1 := mem_span_singleton.1 <| by
    simpa [a] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 N.property 0 0
  have hA₀def : A₀ = a' * a + b' * c := by
    simp [A₀, a', a, b', c, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetN' : a * (N : GL (Fin 2) A) 1 1 - (N : GL (Fin 2) A) 0 1 * c = 1 := by
    simpa [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, a, c] using
      congrArg Units.val hdetN
  have hcop_ac : IsCoprime a c := ⟨(N : GL (Fin 2) A) 1 1, -(N : GL (Fin 2) A) 0 1, by
    linear_combination hdetN'⟩
  have hcop_A₀c : IsCoprime A₀ c := by
    rw [hA₀def]; exact (hcop.symm.mul_left hcop_ac).add_mul_right_left b'
  have hcI : c ∈ I := (span_singleton_le_iff_mem I).2 hq <| by
    simpa [c] using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 N.property 1 0
  let p := ofGL (ofKerSpan hq M * ofKerSpan hq N)
  let p' := ofGL (ofKerSpan hq M)
  have hp₁ : p.fst = A₀ := by simp [p, A₀]
  have hp'₁ : p'.fst = a' := by simp [p', a']
  have hN₁ : (ofGL (ofKerSpan hq N)).fst = a := by simp [a]
  let pc : MennickePair I := ⟨A₀, c, hp₁ ▸ p.fst_sub_one_mem, hcI, hcop_A₀c⟩
  let q₁ : MennickePair I := ⟨a', c, hp'₁ ▸ p'.fst_sub_one_mem, hcI, hcop.symm⟩
  let q₂ := ofGL (transposeKer (ofKerSpan hq N))
  let ra'ac : MennickePair I := ⟨a' * a, c, by
    rw [show a' * a - 1 = (a' - 1) * a + (a - 1) by ring]
    exact I.add_mem (I.mul_mem_right _ (hp'₁ ▸ p'.fst_sub_one_mem))
      (hN₁ ▸ (ofGL (ofKerSpan hq N)).fst_sub_one_mem),
    hcI, hcop.symm.mul_left hcop_ac⟩
  have hstep := map_ofGL_mul_coprime_step hs hq M N hdetN hcop pc rfl rfl q₁ rfl rfl
  have hpc : s pc = s q₁ * s q₂ := by
    rw [← hs.map_eq_of_fst_eq (p := pc) (q := ra'ac) (-b') (by simp [ra'ac, pc, hA₀def]) rfl]
    exact hs.map_eq_mul_of_fst_eq_mul_of_dvd hq hqa'
      (by simpa [q₂, transposeKer, coe_transposeGL] using hqa) rfl
      (by simp [q₂, transposeKer, coe_transposeGL, ra'ac, c])
      (by simp [ra'ac, q₁, q₂, transposeKer, coe_transposeGL, a])
  have hq₂ : s q₂ = (s (ofGL (ofKerSpan hq N)))⁻¹ := map_ofGL_transposeKer hs _
  rw [hpc, (hs.commute q₁ q₂).eq, ← mul_assoc] at hstep
  rw [eq_mul_inv_of_mul_eq (mul_right_cancel hstep), hq₂, inv_inv]

/-- Modifying a level-`I` special linear matrix by `E₂(A, I)` reduces it to `1` modulo `(q)`. -/
private theorem exists_mem_relativeElementaryGroup_map_quotientMk_span_eq {q : A} (hq0 : q ≠ 0)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hdet : GeneralLinearGroup.det (g : GL (Fin 2) A) = 1) :
    ∃ e ∈ relativeElementaryGroup (Fin 2) A I,
      GeneralLinearGroup.map (Ideal.Quotient.mk (span {q})) e =
        GeneralLinearGroup.map (Ideal.Quotient.mk (span {q})) (g : GL (Fin 2) A) := by
  let π := Ideal.Quotient.mk (span {q})
  have hg_bar :
      GeneralLinearGroup.map π (g : GL (Fin 2) A) ∈
        (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (I.map π))).ker := by
    rw [GeneralLinearGroup.mem_ker_map_quotientMk_iff]
    intro i j
    have hmem := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property i j
    have heq :
        (GeneralLinearGroup.map π (g : GL (Fin 2) A) :
            Matrix (Fin 2) (Fin 2) (A ⧸ span {q})) i j -
          (1 : Matrix (Fin 2) (Fin 2) (A ⧸ span {q})) i j =
          π ((g : GL (Fin 2) A) i j - (1 : Matrix (Fin 2) (Fin 2) A) i j) := by
      simp [GeneralLinearGroup.map_apply, Matrix.one_apply, apply_ite π]
    rw [heq]
    exact mem_map_of_mem π hmem
  have : IsArtinianRing (A ⧸ span {q}) := isArtinianRing_quotient_span_singleton A hq0
  have hSR : HasStableRangeLE (A ⧸ span {q}) 1 :=
    hasStableRangeLE_one_of_finite_maximalSpectrum _
  obtain ⟨e_bar, he_bar, hfac⟩ :=
    exists_mem_relativeElementaryGroup_mul_diagGL hSR (I.map π) ⟨_, hg_bar⟩
  have hdiag :
      diagGL ![1, GeneralLinearGroup.det (GeneralLinearGroup.map π (g : GL (Fin 2) A))] = 1 := by
    rw [GeneralLinearGroup.map_det, hdet, _root_.map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, mul_one] at hfac
  obtain ⟨e, he, he_map⟩ := RingHom.exists_mem_relativeElementaryGroup_unitsMap_mapMatrix_eq π
    Ideal.Quotient.mk_surjective he_bar
  exact ⟨e, he, he_map.trans hfac.symm⟩

/-- Over a Dedekind domain, if `a' ≠ 0`, `IsCoprime c d`, and `q ∣ a' - 1`, then some
`c + x * (q * d)` is coprime to `a'`. -/
private theorem exists_isCoprime_add_mul_of_ne_zero {a' c q d : A} (ha'0 : a' ≠ 0)
    (hcd : IsCoprime c d) (hqa' : q ∣ a' - 1) :
    ∃ x : A, IsCoprime (c + x * (q * d)) a' := by
  let π := Ideal.Quotient.mk (span {a'})
  have : IsArtinianRing (A ⧸ span {a'}) := isArtinianRing_quotient_span_singleton A ha'0
  obtain ⟨k, hk⟩ := hqa'
  have hq : IsUnit (π q) := .of_mul_eq_one (-π k) (by
    have h1 : π a' = 0 := Quotient.mk_singleton_self a'
    simpa [π, h1] using congrArg π (show q * (-k) = 1 - a' by linear_combination hk))
  have hcq : IsCoprime (π c) (π q) := ⟨0, ↑hq.unit⁻¹, by simp⟩
  have hcop : IsCoprime (π c) (π (q * d)) := by
    rw [map_mul]
    exact hcq.mul_right (hcd.map π)
  obtain ⟨x_bar, hx_bar⟩ := hcop.exists_isUnit_add_mul
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective x_bar
  have hunit : IsUnit (π (c + x * (q * d))) := by
    simpa [π, mul_comm x] using hx_bar
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨u₀, hu₀⟩ := Quotient.mk_surjective ((u⁻¹ : (A ⧸ span {a'})ˣ) : A ⧸ span {a'})
  have hmem : u₀ * (c + x * (q * d)) - 1 ∈ span {a'} := by
    rw [← Quotient.eq_zero_iff_mem, _root_.map_sub, _root_.map_mul, _root_.map_one, hu₀, ← hu,
      Units.inv_mul, sub_self]
  obtain ⟨m, hm⟩ := mem_span_singleton'.mp hmem
  exact ⟨x, u₀, -m, by linear_combination -hm⟩

/-- Multiplicativity on `SL₂(A, I)` in the presence of a nonzero nonunit `q ∈ I`. -/
private theorem map_ofGL_mul_of_sl (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I) (hq0 : q ≠ 0)
    (hqu : ¬ IsUnit q) (M N : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (hdetM : GeneralLinearGroup.det (M : GL (Fin 2) A) = 1)
    (hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1) :
    s (ofGL (M * N)) = s (ofGL M) * s (ofGL N) := by
  obtain ⟨e₁, he₁, he₁map⟩ := exists_mem_relativeElementaryGroup_map_quotientMk_span_eq hq0 M hdetM
  obtain ⟨e₂, he₂, he₂map⟩ := exists_mem_relativeElementaryGroup_map_quotientMk_span_eq hq0 N hdetN
  let M' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker :=
    ⟨e₁⁻¹ * (M : GL (Fin 2) A), by rw [MonoidHom.mem_ker, map_mul, map_inv, he₁map, inv_mul_cancel]⟩
  let N' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker :=
    ⟨(N : GL (Fin 2) A) * e₂⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he₂map, mul_inv_cancel]⟩
  let MN₁ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨e₁⁻¹ * ((M * N : _) : GL (Fin 2) A),
      mul_mem (relativeElementaryGroup_le_ker_map_quotientMk (inv_mem he₁)) (M * N).property⟩
  have hMN : s (ofGL (ofKerSpan hq M' * ofKerSpan hq N')) = s (ofGL (M * N)) :=
    (map_ofGL_mul_of_mem_relativeElementaryGroup hs (inv_mem he₂)
      (by simp [M', N', MN₁, mul_assoc])).trans
      (map_ofGL_of_mem_relativeElementaryGroup_mul hs (inv_mem he₁) (M * N) MN₁ rfl)
  have hM' := map_ofGL_of_mem_relativeElementaryGroup_mul hs (inv_mem he₁) M (ofKerSpan hq M') rfl
  have hN' : s (ofGL (ofKerSpan hq N')) = s (ofGL N) :=
    map_ofGL_mul_of_mem_relativeElementaryGroup hs (inv_mem he₂) rfl
  have hqa' : q ∣ (M' : GL (Fin 2) A) 0 0 - 1 := mem_span_singleton.1 <| by
    simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff (span {q})).1 M'.property 0 0
  have ha'0 : (M' : GL (Fin 2) A) 0 0 ≠ 0 := fun h ↦
    hqu (isUnit_iff_dvd_one.2 <| dvd_neg.1 <| by simpa [h] using hqa')
  obtain ⟨x, hx⟩ :=
    exists_isCoprime_add_mul_of_ne_zero ha'0 (GeneralLinearGroup.isCoprime_row _ 1) hqa'
  let t : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (span {q}))).ker :=
    ⟨transvectionUnit one_ne_zero (x * q), (transvectionUnit_mem_ker_map_quotientMk _ _).2
      (Ideal.mul_mem_left _ x (mem_span_singleton_self q))⟩
  have htI : (t : GL (Fin 2) A) ∈ relativeElementaryGroup (Fin 2) A I :=
    transvectionUnit_mem_relativeElementaryGroup _ (I.mul_mem_left x hq)
  have hdetN₁ : GeneralLinearGroup.det ((N' * t : _) : GL (Fin 2) A) = 1 := by
    simp [N', hdetN, MonoidHom.mem_ker.1 (relativeElementaryGroup_le_ker_det he₂),
      MonoidHom.mem_ker.1 (relativeElementaryGroup_le_ker_det htI)]
  have hcop : IsCoprime (((N' * t : _) : GL (Fin 2) A) 1 0) ((M' : GL (Fin 2) A) 0 0) := by
    convert hx using 1
    simp only [Subgroup.coe_mul, Units.val_mul, t, coe_transvectionUnit_one_zero,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hstep := map_ofGL_mul_of_sl_mod hs hq M' (N' * t) hdetN₁ hcop
  have hL : s (ofGL (ofKerSpan hq M' * ofKerSpan hq (N' * t))) =
      s (ofGL (ofKerSpan hq M' * ofKerSpan hq N')) :=
    map_ofGL_mul_of_mem_relativeElementaryGroup hs htI (by simp [mul_assoc])
  have hR : s (ofGL (ofKerSpan hq (N' * t))) = s (ofGL (ofKerSpan hq N')) :=
    map_ofGL_mul_of_mem_relativeElementaryGroup hs htI rfl
  rw [← hMN, ← hM', ← hN', ← hL, ← hR, hstep]

/-- Multiplicativity on `GL₂(A, I)` in the presence of a nonzero nonunit `q ∈ I`. -/
private theorem map_ofGL_mul_of_exists_nonunit (hs : IsMennickeSymbol s) {q : A} (hq : q ∈ I)
    (hq0 : q ≠ 0) (hqu : ¬ IsUnit q)
    (g' g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (g' * g)) = s (ofGL g') * s (ofGL g) := by
  have hdet_mem (k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
      ((GeneralLinearGroup.det (k : GL (Fin 2) A) : Aˣ) : A) - 1 ∈ I := by
    rw [← Quotient.eq_zero_iff_mem, _root_.map_sub, _root_.map_one, sub_eq_zero]
    have h := congrArg (fun u : (A ⧸ I)ˣ ↦ (u : A ⧸ I))
      (GeneralLinearGroup.map_det (Ideal.Quotient.mk I) (k : GL (Fin 2) A))
    simpa [MonoidHom.mem_ker.1 k.property] using h.symm
  let u' := GeneralLinearGroup.det (g' : GL (Fin 2) A)
  let u := GeneralLinearGroup.det (g : GL (Fin 2) A)
  let d' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![u', 1],
      (diagGL_mem_ker_map_quotientMk_iff ![u', 1]).2 (Fin.forall_fin_two.2 ⟨hdet_mem g', by simp⟩)⟩
  let d : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
    ⟨diagGL ![1, u],
      (diagGL_mem_ker_map_quotientMk_iff ![1, u]).2 (Fin.forall_fin_two.2 ⟨by simp, hdet_mem g⟩)⟩
  let M := d'⁻¹ * g'
  let N := g * d⁻¹
  have hdetM : GeneralLinearGroup.det (M : GL (Fin 2) A) = 1 := by
    simp [M, d', u', Fin.prod_univ_two]
  have hdetN : GeneralLinearGroup.det (N : GL (Fin 2) A) = 1 := by
    simp [N, d, u, Fin.prod_univ_two]
  have hg' : s (ofGL g') = s (ofGL M) := by
    have : g' = d' * M := by simp [M]
    conv_lhs => rw [this]
    exact map_ofGL_diagGL_mul hs u' 1 (hdet_mem g') (by simp) M
  have hg : s (ofGL g) = s (ofGL N) := by
    have : g = N * d := by simp [N]
    conv_lhs => rw [this]
    exact map_ofGL_mul_diagGL hs 1 u (by simp) (hdet_mem g) N
  have hgg' : s (ofGL (g' * g)) = s (ofGL (M * N)) := by
    have h1 : g' * g = d' * (M * N * d) := by simp [M, N, mul_assoc]
    rw [h1, map_ofGL_diagGL_mul hs u' 1 (hdet_mem g') (by simp) (M * N * d)]
    exact map_ofGL_mul_diagGL hs 1 u (by simp) (hdet_mem g) (M * N)
  rw [hgg', hg', hg]
  exact map_ofGL_mul_of_sl hs hq hq0 hqu M N hdetM hdetN

/-- **Multiplicativity of `s ∘ ofGL` on `GL₂(A, I)`** over any Dedekind domain `A`. -/
private theorem map_ofGL_mul (hs : IsMennickeSymbol s)
    (g' g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    s (ofGL (g' * g)) = s (ofGL g') * s (ofGL g) := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · have hbot (k : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (⊥ : Ideal A))).ker) :
        ofGL k = .one := by
      ext
      · simpa [sub_eq_zero] using (ofGL k).fst_sub_one_mem
      · simpa using (ofGL k).snd_mem
    simp [hbot, hs.map_one]
  · by_cases hf : IsField A
    · have hfield (p : MennickePair I) : s p = 1 := by
        by_cases hp : p.fst = 0
        · have hcop := p.isCoprime
          rw [hp, isCoprime_zero_left] at hcop
          exact hs.map_eq_one_of_dvd_snd_sub hcop ⟨0, by simp [hp]⟩
        · let := hf.toField
          exact hs.map_eq_one_of_isUnit_fst (isUnit_iff_ne_zero.2 hp)
      simp [hfield]
    · obtain ⟨m, hm0, hmu⟩ := Ring.exists_not_isUnit_of_not_isField hf
      obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      exact map_ofGL_mul_of_exists_nonunit hs (I.mul_mem_left m hyI) (mul_ne_zero hm0 hy0)
        (fun h ↦ hmu (isUnit_of_mul_isUnit_left h)) g' g

end Multiplicativity

variable [IsDedekindDomain A]

/-! ### Kubota's homomorphisms and Bass–Milnor–Serre Theorem 6.1 -/

/-- **Kubota's homomorphism on `GL₂(A, I)`** (Bass–Milnor–Serre Theorem 6.1): over a Dedekind
domain `A`, sending `[[a, b], [c, d]] ∈ GL₂(A, I)` to `[b/a]` for a Mennicke symbol `s` is a
group homomorphism `GL₂(A, I) →* C`. -/
def kubotaGL (hs : IsMennickeSymbol s) :
    (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C where
  toFun g := s (ofGL g)
  map_one' := by simp [hs.map_one]
  map_mul' := map_ofGL_mul hs

@[simp]
theorem kubotaGL_apply (hs : IsMennickeSymbol s)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL g = s (ofGL g) :=
  (rfl)

/-- **Kubota's homomorphism on `SL₂(A, I)`**: the restriction of `Ideal.IsMennickeSymbol.kubotaGL`
to `SL₂(A, I)`. -/
def kubotaSL (hs : IsMennickeSymbol s) :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C :=
  hs.kubotaGL.comp (SpecialLinearGroup.kerMapToGL _)

@[simp]
theorem kubotaSL_apply (hs : IsMennickeSymbol s)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaSL g = s (ofSL g) := by
  rw [kubotaSL, MonoidHom.comp_apply, kubotaGL_apply, ofGL_kerMapToGL]

theorem kubotaGL_kerMapToGL (hs : IsMennickeSymbol s)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGL (SpecialLinearGroup.kerMapToGL _ g) = hs.kubotaSL g :=
  (rfl)

/-- Evaluating `kubotaSL` on the Bézout completion `p.toSL` recovers `s p`. -/
theorem kubotaSL_toSL (hs : IsMennickeSymbol s) (p : MennickePair I) :
    hs.kubotaSL p.toSL = s p := by
  rw [kubotaSL_apply, ofSL_toSL]

/-- Evaluation of `kubotaGL` from the second row of a matrix:
`kubotaGL [[a, b], [c, d]] = [c/d]`. -/
theorem kubotaGL_of_row_one (hs : IsMennickeSymbol s)
    (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {p : MennickePair I}
    (hfst : p.fst = (g : GL (Fin 2) A) 1 1) (hsnd : p.snd = (g : GL (Fin 2) A) 1 0) :
    hs.kubotaGL g = s p :=
  hs.map_ofGL_eq_of_row_one g hfst hsnd

/-- Evaluation of `kubotaSL` from the second row of a matrix:
`kubotaSL [[a, b], [c, d]] = [c/d]`. -/
theorem kubotaSL_of_row_one (hs : IsMennickeSymbol s)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {p : MennickePair I}
    (hfst : p.fst = (g : SpecialLinearGroup (Fin 2) A) 1 1)
    (hsnd : p.snd = (g : SpecialLinearGroup (Fin 2) A) 1 0) :
    hs.kubotaSL g = s p := by
  rw [← kubotaGL_kerMapToGL]
  exact hs.kubotaGL_of_row_one _ (by simpa using hfst) (by simpa using hsnd)

/-- Transposition inverts `kubotaGL`: `kubotaGL gᵀ = (kubotaGL g)⁻¹`. -/
theorem kubotaGL_transpose (hs : IsMennickeSymbol s)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : ((h : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      ((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).transpose) :
    hs.kubotaGL h = (hs.kubotaGL g)⁻¹ :=
  hs.map_ofGL_eq_inv_of_transpose hgh

/-- Transposition inverts `kubotaSL`: `kubotaSL gᵀ = (kubotaSL g)⁻¹`. -/
theorem kubotaSL_transpose (hs : IsMennickeSymbol s)
    {g h : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : ((h : SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      ((g : SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).transpose) :
    hs.kubotaSL h = (hs.kubotaSL g)⁻¹ := by
  rw [← kubotaGL_kerMapToGL, ← kubotaGL_kerMapToGL]
  exact hs.kubotaGL_transpose (by simpa using hgh)

/-- **The relative elementary subgroup lies in the kernel of `kubotaGL`**: every element of
`E₂(A, I)` maps to `1`. -/
theorem kubotaGL_eq_one_of_mem_relativeElementaryGroup (hs : IsMennickeSymbol s)
    {e : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (he : (e : GL (Fin 2) A) ∈ relativeElementaryGroup (Fin 2) A I) :
    hs.kubotaGL e = 1 := by
  have h1 : s (ofGL e) = s (ofGL 1) :=
    map_ofGL_of_mem_relativeElementaryGroup_mul hs he 1 e (by simp)
  simpa [kubotaGL_apply, ofGL_one, hs.map_one] using h1

/-- Every level-`I` elementary matrix maps to `1` under `kubotaGL`. -/
theorem kubotaGL_transvectionUnit_eq_one (hs : IsMennickeSymbol s) {i j : Fin 2} (hij : i ≠ j)
    {t : A} (ht : t ∈ I) :
    hs.kubotaGL ⟨transvectionUnit hij t, (transvectionUnit_mem_ker_map_quotientMk hij t).2 ht⟩ =
      1 :=
  hs.kubotaGL_eq_one_of_mem_relativeElementaryGroup
    (transvectionUnit_mem_relativeElementaryGroup hij ht)

/-- Every level-`I` diagonal matrix maps to `1` under `kubotaGL`. -/
theorem kubotaGL_diagGL_eq_one (hs : IsMennickeSymbol s) (u v : Aˣ)
    (hu : (u : A) - 1 ∈ I) (hv : (v : A) - 1 ∈ I) :
    hs.kubotaGL ⟨diagGL ![u, v],
      (diagGL_mem_ker_map_quotientMk_iff ![u, v]).2 (Fin.forall_fin_two.2 ⟨hu, hv⟩)⟩ = 1 := by
  simpa [ofGL_one, hs.map_one] using map_ofGL_diagGL_mul hs u v hu hv 1

/-- Every level-`I` elementary matrix in `SL₂(A, I)` maps to `1` under `kubotaSL`. -/
theorem kubotaSL_transvection_eq_one (hs : IsMennickeSymbol s) {i j : Fin 2} (hij : i ≠ j)
    {t : A} (ht : t ∈ I) :
    hs.kubotaSL ⟨SpecialLinearGroup.transvection hij t,
      SpecialLinearGroup.mem_ker_map_quotientMk_iff.2 fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          simp only [SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
            Matrix.single_apply] <;> split_ifs <;> simp [ht]⟩ = 1 := by
  rw [kubotaSL_apply]
  refine hs.map_eq_one_of_isUnit_fst ?_
  rw [ofSL_fst]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [SpecialLinearGroup.transvection_coe]
  · simp [SpecialLinearGroup.transvection_coe]
  · exact (hij rfl).elim

/-- **`E₂(A)`-conjugation invariance of `kubotaGL`**: conjugating a matrix in `GL₂(A, I)` by an
elementary matrix in `E₂(A)` preserves its Kubota value. -/
theorem kubotaGL_conj_elementarySubgroup (hs : IsMennickeSymbol s) {e : GL (Fin 2) A}
    (he : e ∈ elementarySubgroup (Fin 2) A)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = e * (g : GL (Fin 2) A) * e⁻¹) :
    hs.kubotaGL h = hs.kubotaGL g :=
  map_ofGL_conj_elementarySubgroup hs he g h hgh

/-- **Diagonal-conjugation invariance of `kubotaGL`**: conjugating a matrix in `GL₂(A, I)` by a
diagonal matrix in `GL₂(A)` preserves its Kubota value. -/
theorem kubotaGL_conj_diagGL (hs : IsMennickeSymbol s) (t : Fin 2 → Aˣ)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : (h : GL (Fin 2) A) = diagGL t * (g : GL (Fin 2) A) * (diagGL t)⁻¹) :
    hs.kubotaGL h = hs.kubotaGL g :=
  map_ofGL_conj_diagGL hs t hgh

/-- **Oriented-relation invariance of `kubotaGL`**: if two matrices of `GL₂(A, I)` are in oriented
relation `I.OrientedRel i₀ t g h` with `t ∈ I`, then they have the same Kubota value. -/
theorem kubotaGL_of_orientedRel (hs : IsMennickeSymbol s) {i₀ : Fin 2} {t : A} (ht : t ∈ I)
    {g h : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
    (hgh : I.OrientedRel i₀ t ((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
      ((h : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)) :
    hs.kubotaGL g = hs.kubotaGL h := by
  rcases (by omega : i₀ = 0 ∨ i₀ = 1) with rfl | rfl
  · obtain ⟨⟨r, -, hg₀, hh₀⟩, -, hrow, -⟩ := orientedRel_iff.1 hgh
    have hfa : (ofGL h).fst = (ofGL g).fst := by simp [hg₀, hh₀]
    have hsb : (ofGL h).snd = (ofGL g).snd * t := by
      simpa [mul_comm] using hrow 1 one_ne_zero
    exact (hs.map_eq_of_snd_eq_mul_of_dvd ht ⟨r, by rw [ofGL_fst, hg₀]; ring⟩ hfa hsb).symm
  · obtain ⟨⟨r, -, hg₀, hh₀⟩, -, hrow, -⟩ := orientedRel_iff.1 hgh
    let p : MennickePair I := ⟨(g : GL (Fin 2) A) 1 1, (g : GL (Fin 2) A) 1 0,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 1,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 g.property 1 0,
      (GeneralLinearGroup.isCoprime_row (g : GL (Fin 2) A) 1).symm⟩
    let q : MennickePair I := ⟨(h : GL (Fin 2) A) 1 1, (h : GL (Fin 2) A) 1 0,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 h.property 1 1,
      by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 h.property 1 0,
      (GeneralLinearGroup.isCoprime_row (h : GL (Fin 2) A) 1).symm⟩
    have hqd : q.fst = p.fst := by simp [p, q, hg₀, hh₀]
    have hqc : q.snd = p.snd * t := by
      simpa [p, q, mul_comm] using hrow 0 zero_ne_one
    rw [hs.kubotaGL_of_row_one g (p := p) rfl rfl, hs.kubotaGL_of_row_one h (p := q) rfl rfl]
    exact (hs.map_eq_of_snd_eq_mul_of_dvd ht ⟨r, by simp only [p, hg₀]; ring⟩ hqd hqc).symm

/-- Naturality of `kubotaGL` under postcomposition with a group homomorphism. -/
theorem kubotaGL_monoidHom_comp {E : Type*} [Group E] (hs : IsMennickeSymbol s) (φ : C →* E) :
    (hs.monoidHom_comp φ).kubotaGL = φ.comp hs.kubotaGL := by
  ext x
  simp [kubotaGL_apply]

/-- Naturality of `kubotaSL` under postcomposition with a group homomorphism. -/
theorem kubotaSL_monoidHom_comp {E : Type*} [Group E] (hs : IsMennickeSymbol s) (φ : C →* E) :
    (hs.monoidHom_comp φ).kubotaSL = φ.comp hs.kubotaSL := by
  ext x
  simp [kubotaSL_apply]

/-- The image of `kubotaSL` is the subgroup generated by the values of `s`. -/
theorem range_kubotaSL_eq_closure (hs : IsMennickeSymbol s) :
    hs.kubotaSL.range = Subgroup.closure (Set.range s) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact Subgroup.subset_closure ⟨ofSL g, (hs.kubotaSL_apply g).symm⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨p.toSL, hs.kubotaSL_toSL p⟩

/-- `kubotaGL` and `kubotaSL` have the same image. -/
theorem range_kubotaGL_eq_range_kubotaSL (hs : IsMennickeSymbol s) :
    hs.kubotaGL.range = hs.kubotaSL.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨(ofGL g).toSL, by simp⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨SpecialLinearGroup.kerMapToGL _ g, by simp⟩

end IsMennickeSymbol

namespace MennickeGroup

open MennickePair

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A}

/-- The universal Kubota homomorphism `GL₂(A, I) →* C_I`. -/
def kubotaGL :
    (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* MennickeGroup I :=
  isMennickeSymbol_of.kubotaGL

/-- The universal Kubota homomorphism `SL₂(A, I) →* C_I`. -/
def kubotaSL :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* MennickeGroup I :=
  isMennickeSymbol_of.kubotaSL

@[simp]
theorem kubotaGL_apply (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    kubotaGL g = of (ofGL g) :=
  isMennickeSymbol_of.kubotaGL_apply g

@[simp]
theorem kubotaSL_apply (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    kubotaSL g = of (ofSL g) :=
  isMennickeSymbol_of.kubotaSL_apply g

/-- Factoring `kubotaGL` through the universal Mennicke group. -/
theorem lift_comp_kubotaGL {C : Type*} [Group C] {s : MennickePair I → C}
    (hs : IsMennickeSymbol s) :
    (lift ⟨s, hs⟩).comp (kubotaGL (I := I)) = hs.kubotaGL := by
  ext g
  simp

/-- Factoring `kubotaSL` through the universal Mennicke group. -/
theorem lift_comp_kubotaSL {C : Type*} [Group C] {s : MennickePair I → C}
    (hs : IsMennickeSymbol s) :
    (lift ⟨s, hs⟩).comp (kubotaSL (I := I)) = hs.kubotaSL := by
  ext g
  simp

/-- **Surjectivity of the universal Kubota homomorphism on `SL₂(A, I)`.** -/
theorem kubotaSL_surjective : Function.Surjective (kubotaSL (I := I)) := by
  rw [← MonoidHom.range_eq_top, kubotaSL, IsMennickeSymbol.range_kubotaSL_eq_closure,
    closure_range_of]

/-- **Surjectivity of the universal Kubota homomorphism on `GL₂(A, I)`.** -/
theorem kubotaGL_surjective : Function.Surjective (kubotaGL (I := I)) := by
  rw [← MonoidHom.range_eq_top, kubotaGL, IsMennickeSymbol.range_kubotaGL_eq_range_kubotaSL]
  exact MonoidHom.range_eq_top.2 kubotaSL_surjective

/-- Restriction of `kubotaSL` from `SL₂(A, I)` to `SL₂(A, J)` for `J ≤ I` factors through the
transition map `C_J →* C_I`. -/
theorem kubotaSL_comp_inclusion {J : Ideal A} (hJI : J ≤ I) :
    (kubotaSL (I := I)).comp
        (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI)) =
      (ofLE hJI).comp (kubotaSL (I := J)) := by
  ext g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, kubotaSL_apply, kubotaSL_apply, ofLE_of]
  congr 1
  ext <;> simp

/-- **Bass–Milnor–Serre Corollary 6.2**: for every nonzero ideal `J ≤ I`, the restriction of
`MennickeGroup.kubotaSL` to `SL₂(A, J)` is still surjective onto `C_I`. -/
theorem kubotaSL_comp_inclusion_surjective {J : Ideal A} (hJI : J ≤ I) (hJ : J ≠ ⊥) :
    Function.Surjective ((kubotaSL (I := I)).comp
      (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI))) := by
  rw [kubotaSL_comp_inclusion, MonoidHom.coe_comp]
  exact (ofLE_surjective hJI hJ).comp kubotaSL_surjective

end MennickeGroup

namespace IsMennickeSymbol

variable {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A} {C : Type*} [Group C]
  {s : MennickePair I → C}

/-- **Bass–Milnor–Serre Corollary 6.2 (arbitrary symbol)**: for `0 ≠ J ≤ I`, `kubotaSL` has the
same image on `SL₂(A, J)` as on `SL₂(A, I)`. -/
theorem range_kubotaSL_comp_inclusion (hs : IsMennickeSymbol s) {J : Ideal A} (hJI : J ≤ I)
    (hJ : J ≠ ⊥) :
    (hs.kubotaSL.comp
      (Subgroup.inclusion (SpecialLinearGroup.ker_map_quotientMk_mono hJI))).range =
      hs.kubotaSL.range := by
  refine le_antisymm (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', hg'⟩ :=
    MennickeGroup.kubotaSL_comp_inclusion_surjective hJI hJ (MennickeGroup.kubotaSL g)
  refine ⟨g', ?_⟩
  have h := congrArg (MennickeGroup.lift ⟨s, hs⟩) hg'
  simp only [MonoidHom.comp_apply] at h ⊢
  rw [← MonoidHom.comp_apply (MennickeGroup.lift ⟨s, hs⟩) MennickeGroup.kubotaSL,
    MennickeGroup.lift_comp_kubotaSL] at h
  rw [← MonoidHom.comp_apply (MennickeGroup.lift ⟨s, hs⟩) MennickeGroup.kubotaSL,
    MennickeGroup.lift_comp_kubotaSL] at h
  exact h

end IsMennickeSymbol

end Ideal

