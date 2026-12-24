/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Elementary
public import TauCeti.RingTheory.MennickeSymbol.Kubota
public import TauCeti.RingTheory.MennickeSymbol.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Extension
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.StableRange.Commutative
import TauCeti.RingTheory.StableRange.Relative

/-!
# The extension of Kubota's homomorphism to rank three

Let `A` be a Dedekind domain, `I` an ideal of `A` and `s` a Mennicke symbol on `W(A, I)` with values
in a group `C`. Kubota's homomorphism `κ : GL₂(A, I) → C` sends a matrix with first row `(a, b)` to
`[b/a]`. This file extends it to a homomorphism on `GL₃(A, I)` that is invariant under conjugation
by elementary matrices, and shows that the extension is unique. The extension sends a matrix with a
standard form `L(a, y) e₂₀(t) R(b, p)` to `κ a * κ b`; write `f` for this value function.

The point is that conjugation by the signed transposition `w = e₁₂(1) e₂₁(-1) e₁₂(1)` of the last
two coordinates preserves `f`. The general theorem
`TauCeti.HasStableRangeLE.transvectionWeylElement_mem_conjStabilizer` proves this for matrices of
size `n + 2` over a ring of stable range at most `n` for which every vector of `Um(A, I)` of length
`n` is the first column of a matrix of `GL_n(A, I)`. In size three, where `n = 1`, it asks for
stable range one, which a Dedekind domain need not have, and Bass, Milnor and Serre give a separate
argument for Dedekind domains. The proof here is by an explicit standard form. Since `f` multiplies by `κ b`
when a matrix is multiplied on the right by `R(b, p)`, whether `f (w g w⁻¹) = f g` depends only on
the first column of `g`.

* If `g₀₀` and `g₁₀` are coprime, `g` has the first column of `L(a, 0) e₂₀(t)` for some
  `a = [[x, b], [c, d]]` in `SL₂(A, I)`, and
  `w L(a, 0) e₂₀(t) w⁻¹ = L(a', y') e₂₀(-c) R(b', p')`, where the first rows of `a'` and `b'` are
  `(x, x - 1)` and `(x, b)`. The symbol of the first is `1` and that of the second is `κ a`.
* If `g₁₀ ≠ 0`, left multiplication by some `e₀₂(r)` with `r ∈ I` makes `g₀₀` and `g₁₀` coprime, and
  neither this multiplication nor its conjugate by `w` changes the values.
* If `g₁₀ = 0`, then `g` has the first column of `w L(a, 0) w⁻¹` for some `a` in `SL₂(A, I)`, and
  `w²` is diagonal.

Restricting the extension to `SL₃(A, I)` recovers `s` as its first-row symbol. So over a Dedekind
domain the Mennicke symbols are exactly the first-row symbols of the homomorphisms on `SL₃(A, I)`
that are invariant under conjugation by elementary matrices.

## Main definitions

* `Ideal.IsMennickeSymbol.kubotaGLFinThree`: the extension of Kubota's homomorphism to `GL₃(A, I)`.

## Main results

* `Ideal.IsMennickeSymbol.transvectionWeylElement_mem_conjStabilizer_kubotaGL`: conjugation by the
  signed transposition of the last two coordinates preserves the value function.
* `Ideal.IsMennickeSymbol.elementarySubgroup_le_conjStabilizer_kubotaGL`: so does conjugation by
  every elementary matrix.
* `Ideal.IsMennickeSymbol.kubotaGLFinThree_eq_of_coe_eq_leftCornerGL`,
  `Ideal.IsMennickeSymbol.kubotaGLFinThree_conj_of_mem_elementarySubgroup`,
  `Ideal.IsMennickeSymbol.eq_kubotaGLFinThree`: the extension restricts to Kubota's homomorphism,
  is invariant under conjugation by elementary matrices, and is the only such homomorphism.
* `Ideal.IsMennickeSymbol.kubotaGLFinThree_unop_transposeMulEquivKerMap`: transposition inverts the
  extension.
* `Ideal.IsMennickeSymbol.comp_kubotaGLFinThree`,
  `Ideal.IsMennickeSymbol.kubotaGLFinThree_eq_of_coe_eq_map`,
  `Ideal.IsMennickeSymbol.kubotaGLFinThree_comp_inclusion`: naturality in the group of values, in
  the ring and the ideal, and in the level.
* `Ideal.isMennickeSymbol_iff_exists_mennickeSymbolOfSL_eq`: the Mennicke symbols are the first-row
  symbols of the homomorphisms on `SL₃(A, I)` invariant under conjugation by elementary matrices.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §10, pp. 118–119.
-/

public section

open Matrix Function TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A}

namespace IsMennickeSymbol

/-- The matrix identity behind the interchange: for `a = [[x, b], [c, d]]` of determinant `1`, the
conjugate of `L(a, 0) e₂₀(t)` by the signed transposition of the last two coordinates is
`L(a', y') e₂₀(-c) R(b', p')`, where `a'` and `b'` have first rows `(x, x - 1)` and `(x, b)`. -/
private theorem conj_leftCornerGL_mul {x b c d t : A} (h : x * d - b * c = 1)
    {a a' b' : GL (Fin 2) A} (ha : (a : Matrix (Fin 2) (Fin 2) A) = !![x, b; c, d])
    (ha' : (a' : Matrix (Fin 2) (Fin 2) A) =
      !![x, x - 1; 1 + (t - 1) * x * d, 1 + (t - 1) * d * (x - 1)])
    (hb' : (b' : Matrix (Fin 2) (Fin 2) A) = !![x, b; -c * (x - 1), d - c * b]) :
    transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) *
        (leftCornerGL a 0 * transvectionUnit (by decide : (2 : Fin 3) ≠ 0) t) *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹ =
      leftCornerGL a' ![0, b * (t - 1)] * transvectionUnit (by decide : (2 : Fin 3) ≠ 0) (-c) *
        rightCornerGL b' ![1 - x, -b] := by
  ext i j
  rw [coe_transvectionWeylElement_mul_mul_inv_apply, coe_mul_transvectionUnit_apply,
    Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [coe_mul_transvectionUnit_apply, coe_leftCornerGL_fin_two, coe_rightCornerGL_fin_two,
    ha, ha', hb']
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  all_goals grind

section Kubota

variable [IsDedekindDomain A] {C : Type*} [Group C] {s : MennickePair I → C}
  (hs : IsMennickeSymbol s)

/-- Kubota's homomorphism respects the oriented relations, in the form taken by the lemmas on
`Ideal.standardFormValue`. -/
private theorem kubotaGL_eq_of_mem : ∀ t ∈ I,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      I.OrientedRel 0 t ((x : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
        ((x' : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) → hs.kubotaGL x = hs.kubotaGL x' :=
  fun _ _ x x' ↦ hs.kubotaGL_eq_of_orientedRel x x'

/-- Kubota's homomorphism is invariant under conjugation by elementary matrices, in the form taken
by the lemmas on `Ideal.standardFormValue`. -/
private theorem kubotaGL_conj_elementary : ∀ e ∈ elementarySubgroup (Fin 2) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin 2) A) = e * x * e⁻¹ → hs.kubotaGL x' = hs.kubotaGL x :=
  fun _ ↦ hs.kubotaGL_conj_of_mem_elementarySubgroup

/-- Every matrix of `GL₃(A, I)` has a standard form, since `A` has stable range at most two. -/
private theorem nonempty_standardForm {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) :
    Nonempty (I.StandardForm g) :=
  (hasStableRangeLE_of_ringKrullDim_le A 1
    (Ring.krullDimLE_iff.mp inferInstance)).nonempty_standardForm_fin_three hg

/-- The value at `L(a, 0) e₂₀(t)` is `κ a`. -/
private theorem standardFormValue_leftCornerGL_mul_transvectionUnit
    (a : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {t : A} (ht : t ∈ I) :
    I.standardFormValue hs.kubotaGL
      (leftCornerGL (a : GL (Fin 2) A) 0 * transvectionUnit (by decide : (2 : Fin 3) ≠ 0) t) =
      hs.kubotaGL a := by
  rw [standardFormValue_eq_value _ hs.kubotaGL_eq_of_mem hs.kubotaGL_conj_elementary
    ⟨a, 0, t, 1, 0, fun _ ↦ I.zero_mem, ht, fun _ ↦ I.zero_mem, by simp⟩,
    StandardForm.value_def, _root_.map_one, mul_one]

/-- The interchange at the matrices `L(a, 0) e₂₀(t)` with `a ∈ SL₂(A, I)`: the conjugate also has
value `κ a`. In the standard form of `conj_leftCornerGL_mul`, the corner `b'` is `e₁₀(-c) a`, and
the corner `a'` is `e₁₀(t d) (e₁₀(-d) e₀₁(x - 1) e₁₀(d)) e₁₀(1 - d)`, which `κ` kills. -/
private theorem standardFormValue_conj_leftCornerGL_mul
    (a : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {t : A} (ht : t ∈ I) :
    I.standardFormValue hs.kubotaGL
      (transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) *
        (leftCornerGL (SpecialLinearGroup.kerMapToGL _ a : GL (Fin 2) A) 0 *
          transvectionUnit (by decide : (2 : Fin 3) ≠ 0) t) *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      hs.kubotaGL (SpecialLinearGroup.kerMapToGL _ a) := by
  have h00 := SpecialLinearGroup.apply_self_sub_one_mem_of_mem_ker_map_quotientMk a.property 0
  have h11 := SpecialLinearGroup.apply_self_sub_one_mem_of_mem_ker_map_quotientMk a.property 1
  have h01 := SpecialLinearGroup.apply_mem_of_mem_ker_map_quotientMk a.property zero_ne_one
  have h10 := SpecialLinearGroup.apply_mem_of_mem_ker_map_quotientMk a.property one_ne_zero
  have hdet := (a : SpecialLinearGroup (Fin 2) A).det_coe
  rw [det_fin_two] at hdet
  have ha : ((SpecialLinearGroup.kerMapToGL _ a : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      !![(a : SpecialLinearGroup (Fin 2) A) 0 0, (a : SpecialLinearGroup (Fin 2) A) 0 1;
        (a : SpecialLinearGroup (Fin 2) A) 1 0, (a : SpecialLinearGroup (Fin 2) A) 1 1] := by
    rw [SpecialLinearGroup.coe_kerMapToGL, SpecialLinearGroup.coe_GL_coe_matrix]
    exact eta_fin_two _
  set x := (a : SpecialLinearGroup (Fin 2) A) 0 0
  set b := (a : SpecialLinearGroup (Fin 2) A) 0 1
  set c := (a : SpecialLinearGroup (Fin 2) A) 1 0
  set d := (a : SpecialLinearGroup (Fin 2) A) 1 1
  have hc := transvectionUnit_mem_ker_map_quotientMk (one_ne_zero : (1 : Fin 2) ≠ 0) (I.neg_mem h10)
  have htd := transvectionUnit_mem_ker_map_quotientMk (one_ne_zero : (1 : Fin 2) ≠ 0)
    (I.mul_mem_right d ht)
  have hd := transvectionUnit_mem_ker_map_quotientMk (one_ne_zero : (1 : Fin 2) ≠ 0)
    (neg_sub d 1 ▸ I.neg_mem h11)
  have hx := transvectionUnit_mem_ker_map_quotientMk (zero_ne_one : (0 : Fin 2) ≠ 1) h00
  have hx' := (MonoidHom.normal_ker _).conj_mem _ hx (transvectionUnit one_ne_zero (-d))
  have ha' : (((⟨_, htd⟩ * ⟨_, hx'⟩ * ⟨_, hd⟩ : (GeneralLinearGroup.map (n := Fin 2)
      (Ideal.Quotient.mk I)).ker) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      !![x, x - 1; 1 + (t - 1) * x * d, 1 + (t - 1) * d * (x - 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, coe_transvectionUnit_eq_one_add_single, Matrix.single_apply] <;> ring
  have hb' : (((⟨_, hc⟩ * SpecialLinearGroup.kerMapToGL _ a : (GeneralLinearGroup.map (n := Fin 2)
      (Ideal.Quotient.mk I)).ker) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      !![x, b; -c * (x - 1), d - c * b] := by
    rw [Subgroup.coe_mul, Units.val_mul, ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, coe_transvectionUnit_eq_one_add_single, Matrix.single_apply] <;> ring
  rw [conj_leftCornerGL_mul hdet ha ha' hb',
    standardFormValue_eq_value _ hs.kubotaGL_eq_of_mem hs.kubotaGL_conj_elementary
      ⟨_, ![0, b * (t - 1)], -c, _, ![1 - x, -b], fun i ↦ ?_, I.neg_mem h10, fun j ↦ ?_, rfl⟩,
    StandardForm.value_def, map_mul, map_mul, map_mul,
    hs.kubotaGL_eq_one_of_coe_eq_transvectionUnit _ ⟨_, htd⟩ rfl,
    hs.kubotaGL_eq_one_of_coe_eq_transvectionUnit _ ⟨_, hd⟩ rfl,
    hs.kubotaGL_eq_one_of_coe_eq_transvectionUnit _ ⟨_, hc⟩ rfl,
    hs.kubotaGL_conj_elementary _ (transvectionUnit_mem_elementarySubgroup _ _) ⟨_, hx⟩ ⟨_, hx'⟩ rfl,
    hs.kubotaGL_eq_one_of_coe_eq_transvectionUnit _ ⟨_, hx⟩ rfl, one_mul, one_mul, one_mul, one_mul]
  · fin_cases i <;> simp [I.mul_mem_right _ h01]
  · fin_cases j
    · simpa using I.neg_mem h00
    · simpa using h01

/-- Whether conjugation by the signed transposition preserves the value at `g` depends only on the
first column of `g`: matrices with the same first column differ by a right corner matrix. -/
private theorem standardFormValue_conj_of_apply_zero_eq {g h : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hh : h ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hgh : ∀ i, h i 0 = g i 0)
    (hw : I.standardFormValue hs.kubotaGL
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * h *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue hs.kubotaGL h) :
    I.standardFormValue hs.kubotaGL
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue hs.kubotaGL g := by
  obtain ⟨b, hb, p, hp, rfl⟩ := exists_eq_mul_rightCornerGL_of_apply_zero_eq I hh hg hgh
  set w' : GL (Fin 2) A := transvectionWeylElement (by decide : (0 : Fin 2) ≠ 1)
  have hwR : transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) =
      rightCornerGL w' 0 :=
    transvectionWeylElement_succ_eq_rightCornerGL (by decide : (0 : Fin 2) ≠ 1)
  have hb' := (MonoidHom.normal_ker _).conj_mem _ hb w'
  have hR : rightCornerGL w' 0 * rightCornerGL b p * (rightCornerGL w' 0)⁻¹ =
      rightCornerGL (w' * b * w'⁻¹) (p ᵥ* ((w'⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)) := by
    simp
  rw [hwR] at hw ⊢
  rw [← conj_mul, hR,
    standardFormValue_mul_rightCornerGL _ hs.kubotaGL_eq_of_mem hs.kubotaGL_conj_elementary
      ⟨_, hb'⟩ (Matrix.vecMul_apply_mem_right _ hp)
      (nonempty_standardForm ((MonoidHom.normal_ker _).conj_mem _ hh _)),
    standardFormValue_mul_rightCornerGL _ hs.kubotaGL_eq_of_mem hs.kubotaGL_conj_elementary
      ⟨b, hb⟩ hp (nonempty_standardForm hh), hw,
    hs.kubotaGL_conj_elementary w' (transvectionWeylElement_mem_elementarySubgroup _)
      ⟨b, hb⟩ ⟨_, hb'⟩ rfl]

/-- The interchange at a matrix whose first two entries in the first column are coprime. -/
private theorem standardFormValue_conj_of_isCoprime {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (h : IsCoprime (g 0 0) (g 1 0)) :
    I.standardFormValue hs.kubotaGL
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue hs.kubotaGL g := by
  have hmem := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hg
  have h00 : g 0 0 - 1 ∈ I := by simpa using hmem 0 0
  have h10 : g 1 0 ∈ I := by simpa using hmem 1 0
  have h20 : g 2 0 ∈ I := by simpa using hmem 2 0
  obtain ⟨a, ha, ha₀, ha₁⟩ := h.exists_mem_ker_specialLinearGroup_col h00 h10
  refine standardFormValue_conj_of_apply_zero_eq hs hg
    (h := leftCornerGL (SpecialLinearGroup.kerMapToGL _ ⟨a, ha⟩ : GL (Fin 2) A) 0 *
      transvectionUnit (by decide : (2 : Fin 3) ≠ 0) (g 2 0))
    ((leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ _ _ _).2
      ⟨Subtype.property _, fun _ ↦ I.zero_mem, h20⟩) (fun i ↦ ?_) ?_
  · rw [coe_mul_transvectionUnit_apply]
    fin_cases i <;> simp [coe_leftCornerGL_fin_two, ha₀, ha₁]
  · rw [standardFormValue_conj_leftCornerGL_mul hs _ h20,
      standardFormValue_leftCornerGL_mul_transvectionUnit hs _ h20]

/-- The interchange at a matrix whose middle entry in the first column vanishes. -/
private theorem standardFormValue_conj_of_apply_one_zero {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (h : IsCoprime (g 0 0) (g 2 0)) (h1 : g 1 0 = 0) :
    I.standardFormValue hs.kubotaGL
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue hs.kubotaGL g := by
  have hmem := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hg
  have h00 : g 0 0 - 1 ∈ I := by simpa using hmem 0 0
  have h20 : g 2 0 ∈ I := by simpa using hmem 2 0
  obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := h.neg_right.exists_mem_ker_specialLinearGroup_col h00 (I.neg_mem h20)
  set a := SpecialLinearGroup.kerMapToGL (Ideal.Quotient.mk I) ⟨γ, hγ⟩ with ha
  have hL : leftCornerGL (a : GL (Fin 2) A) 0 ∈
      (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker :=
    (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨a.property, fun _ ↦ I.zero_mem⟩
  set w : GL (Fin 3) A := transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) with hw
  have hfL : I.standardFormValue hs.kubotaGL (w * leftCornerGL (a : GL (Fin 2) A) 0 * w⁻¹) =
      hs.kubotaGL a := by
    have h := standardFormValue_conj_leftCornerGL_mul hs ⟨γ, hγ⟩ I.zero_mem
    rwa [transvectionUnit_zero, mul_one] at h
  refine standardFormValue_conj_of_apply_zero_eq hs hg
    (h := w * leftCornerGL (a : GL (Fin 2) A) 0 * w⁻¹)
    ((MonoidHom.normal_ker _).conj_mem _ hL _) (fun i ↦ ?_) ?_
  · rw [hw, coe_transvectionWeylElement_mul_mul_inv_apply]
    fin_cases i <;> simp [coe_leftCornerGL_fin_two, ha, hγ₀, hγ₁, h1, Equiv.swap_apply_def]
  · rw [← hw, show w * (w * leftCornerGL (a : GL (Fin 2) A) 0 * w⁻¹) * w⁻¹ =
      (w * w) * leftCornerGL (a : GL (Fin 2) A) 0 * (w * w)⁻¹ by group, hw,
      transvectionWeylElement_mul_self, ← hw, hfL,
      map_conj_of_mem_conjStabilizer (diagGL_mem_conjStabilizer hs.kubotaGL_eq_of_mem
        hs.kubotaGL_conj_elementary hs.kubotaGL_conj_diagonal _),
      standardFormValue_leftCornerGL _ hs.kubotaGL_eq_of_mem hs.kubotaGL_conj_elementary a
        (y := 0) fun _ ↦ I.zero_mem]

/-- For `r ∈ I`, left multiplication by `e₀₂(r)` changes neither the value at `g` nor the value at
the conjugate of `g` by the signed transposition, which carries `e₀₂(r)` to `e₀₁(r)`. -/
private theorem standardFormValue_transvectionUnit_mul {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) {r : A}
    (hr : r ∈ I) :
    I.standardFormValue hs.kubotaGL
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) *
          (transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r * g) *
          (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue hs.kubotaGL
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
          (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) ∧
    I.standardFormValue hs.kubotaGL (transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r * g) =
      I.standardFormValue hs.kubotaGL g := by
  have hE : transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r =
      leftCornerGL ((1 : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
        GL (Fin 2) A) (Pi.single 0 r) :=
    transvectionUnit_castSucc_last_eq_leftCornerGL 0 r
  have hwE : transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) *
      transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹ =
      leftCornerGL (transvectionUnit (by decide : (0 : Fin 2) ≠ 1) r) 0 := by
    rw [transvectionWeylElement_inv, transvectionWeylElement_mul_transvectionUnit_mul_inv_right
      _ _ (by decide : (0 : Fin 3) ≠ 1), leftCornerGL_zero, stabilizeGL_transvectionUnit]
  constructor
  · rw [← conj_mul, hwE, standardFormValue_leftCornerGL_mul _ hs.kubotaGL_eq_of_mem
        hs.kubotaGL_conj_elementary ⟨_, transvectionUnit_mem_ker_map_quotientMk _ hr⟩ (y' := 0)
        (fun _ ↦ I.zero_mem) (nonempty_standardForm ((MonoidHom.normal_ker _).conj_mem _ hg _)),
      hs.kubotaGL_eq_one_of_coe_eq_transvectionUnit _ _ rfl, one_mul]
  · rw [hE, standardFormValue_leftCornerGL_mul _ hs.kubotaGL_eq_of_mem hs.kubotaGL_conj_elementary 1
      (fun i ↦ by fin_cases i <;> simp [hr]) (nonempty_standardForm hg), _root_.map_one, one_mul]

/-- **The last interchange in rank two** (Bass–Milnor–Serre, §10): for Kubota's homomorphism of a
Mennicke symbol over a Dedekind domain, conjugation by the signed transposition
`e₁₂(1) e₂₁(-1) e₁₂(1)` of the last two coordinates preserves the values of the value function on
`GL (Fin 3) A`. -/
theorem transvectionWeylElement_mem_conjStabilizer_kubotaGL :
    transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) ∈
      conjStabilizer (I.standardFormValue hs.kubotaGL) := by
  refine mem_conjStabilizer_standardFormValue_iff.2 fun g hg ↦ ?_
  have h00 : g 0 0 - 1 ∈ I := by
    simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hg 0 0
  have hsum : (g⁻¹ : GL (Fin 3) A) 0 0 * g 0 0 + (g⁻¹ : GL (Fin 3) A) 0 1 * g 1 0 +
      (g⁻¹ : GL (Fin 3) A) 0 2 * g 2 0 = 1 := by
    rw [← Fin.sum_univ_three (fun i ↦ (g⁻¹ : GL (Fin 3) A) 0 i * g i 0), ← Matrix.mul_apply,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
  set u := (g⁻¹ : GL (Fin 3) A) 0 0
  set v := (g⁻¹ : GL (Fin 3) A) 0 1
  set z := (g⁻¹ : GL (Fin 3) A) 0 2
  rcases eq_or_ne (g 1 0) 0 with h1 | h1
  · exact standardFormValue_conj_of_apply_one_zero hs hg ⟨u, z, by simpa [h1] using hsum⟩ h1
  -- Left multiplication by `e₀₂(r)`, for some `r ∈ I`, reduces to the coprime case.
  obtain ⟨r, hr, hcop⟩ := exists_mem_isCoprime_add_mul h00 hsum h1
  obtain ⟨h₁, h₂⟩ := standardFormValue_transvectionUnit_mul hs hg hr
  rw [← h₁, ← h₂]
  refine standardFormValue_conj_of_isCoprime hs
    (mul_mem (transvectionUnit_mem_ker_map_quotientMk _ hr) hg) ?_
  rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simpa [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply] using hcop

/-- **The elementary subgroup preserves the values**: conjugation by every elementary matrix of
`GL (Fin 3) A` preserves the values of the value function of Kubota's homomorphism. -/
theorem elementarySubgroup_le_conjStabilizer_kubotaGL :
    elementarySubgroup (Fin 3) A ≤ conjStabilizer (I.standardFormValue hs.kubotaGL) := by
  refine (transvectionWeylElement_mem_conjStabilizer_iff hs.kubotaGL_eq_of_mem
    hs.kubotaGL_conj_elementary (fun x x' hx' ↦ ?_) (fun x hx ↦ ?_) (by decide)
    (by decide : (1 : Fin 3) ≠ Fin.last 2)).1 hs.transvectionWeylElement_mem_conjStabilizer_kubotaGL
  · -- The rotation permutation matrix is the product of a diagonal matrix and a signed Weyl word.
    set w : GL (Fin 2) A := transvectionWeylElement (by decide : (0 : Fin 2) ≠ 1) with hw
    have hP : permutationGL (finRotate 2) =
        (GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)))⁻¹ * w := by
      rw [hw, transvectionWeylElement_eq_diagGL_mul_permutationGL, inv_mul_cancel_left]
      exact congrArg _ (by decide)
    rw [hP, ← map_inv] at hx'
    rw [hs.kubotaGL_conj_diagonal (Pi.mulSingle 1 (-1))⁻¹
        ⟨w * x * w⁻¹, (MonoidHom.normal_ker _).conj_mem _ x.property w⟩ x' (by rw [hx']; group),
      hs.kubotaGL_conj_elementary w (transvectionWeylElement_mem_elementarySubgroup _) x _ rfl]
  · rw [kubotaGL_unop_transposeMulEquivKerMap, hx, inv_one]

/-! ### The extension to rank three -/

/-- **Kubota's homomorphism in rank three** (Bass–Milnor–Serre, §10): the homomorphism
`GL₃(A, I) →* C` that sends a matrix with a standard form `L(a, y) e₂₀(t) R(b, p)` to `κ a * κ b`,
for `κ` Kubota's homomorphism `Ideal.IsMennickeSymbol.kubotaGL` of a Mennicke symbol over a Dedekind
domain. -/
noncomputable def kubotaGLFinThree :
    (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker →* C :=
  I.standardFormValueHom hs.kubotaGL hs.kubotaGL_eq_of_mem hs.kubotaGL_conj_elementary
    (fun _ ↦ nonempty_standardForm)
    (hs.elementarySubgroup_le_conjStabilizer_kubotaGL (signedCycleGL_mem_elementarySubgroup 2))

/-- The extension is the value function of Kubota's homomorphism. -/
theorem kubotaGLFinThree_apply
    (g : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGLFinThree g = I.standardFormValue hs.kubotaGL (g : GL (Fin 3) A) :=
  standardFormValueHom_apply ..

/-- The extension is computed by any standard form. -/
theorem kubotaGLFinThree_eq_mul
    (g : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (f : I.StandardForm (g : GL (Fin 3) A)) :
    hs.kubotaGLFinThree g = hs.kubotaGL f.a * hs.kubotaGL f.b := by
  rw [kubotaGLFinThree_apply, standardFormValue_eq_value _ hs.kubotaGL_eq_of_mem
    hs.kubotaGL_conj_elementary f, StandardForm.value_def]

/-- **The extension restricts to Kubota's homomorphism** on the upper left corner. -/
theorem kubotaGLFinThree_eq_of_coe_eq_leftCornerGL
    (a : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {y : Fin 2 → A}
    (g : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hg : (g : GL (Fin 3) A) = leftCornerGL (a : GL (Fin 2) A) y) :
    hs.kubotaGLFinThree g = hs.kubotaGL a :=
  standardFormValueHom_eq_of_coe_eq_leftCornerGL _ _ _ _ a g hg

/-- **The extension is invariant under conjugation by elementary matrices.** -/
theorem kubotaGLFinThree_conj_of_mem_elementarySubgroup {e : GL (Fin 3) A}
    (he : e ∈ elementarySubgroup (Fin 3) A)
    (x x' : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin 3) A) = e * x * e⁻¹) :
    hs.kubotaGLFinThree x' = hs.kubotaGLFinThree x :=
  standardFormValueHom_conj _ _ _ _ (hs.elementarySubgroup_le_conjStabilizer_kubotaGL he) x x' hx'

/-- The extension is invariant under conjugation by diagonal matrices. -/
theorem kubotaGLFinThree_conj_diagonal (d : Fin 3 → Aˣ)
    (x x' : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin 3) A) =
      GeneralLinearGroup.diagonal d * x * (GeneralLinearGroup.diagonal d)⁻¹) :
    hs.kubotaGLFinThree x' = hs.kubotaGLFinThree x :=
  standardFormValueHom_conj _ _ _ _ (diagGL_mem_conjStabilizer hs.kubotaGL_eq_of_mem
    hs.kubotaGL_conj_elementary hs.kubotaGL_conj_diagonal d) x x' hx'

/-- The extension kills the elementary matrices `eᵢⱼ(c)` of `GL₃(A, I)`. -/
theorem kubotaGLFinThree_eq_one_of_coe_eq_transvectionUnit {i j : Fin 3} (hij : i ≠ j) {c : A}
    (g : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hg : (g : GL (Fin 3) A) = transvectionUnit hij c) : hs.kubotaGLFinThree g = 1 :=
  map_eq_one_of_coe_eq_transvectionUnit_of_three_le_card (by simp)
    (fun _ he ↦ hs.kubotaGLFinThree_conj_of_mem_elementarySubgroup he) hij g hg

/-- **Uniqueness of the extension**: a homomorphism on `GL₃(A, I)` that is invariant under
conjugation by elementary matrices and restricts to Kubota's homomorphism on the matrices
`a ⊕ 1` is the extension. -/
theorem eq_kubotaGLFinThree
    {ψ : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker →* C}
    (hψ : ∀ e ∈ elementarySubgroup (Fin 3) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin 3) A) = e * x * e⁻¹ → ψ x' = ψ x)
    (h : ∀ a : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      ψ ⟨leftCornerGL (a : GL (Fin 2) A) 0, (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2
        ⟨a.property, fun _ ↦ I.zero_mem⟩⟩ = hs.kubotaGL a) :
    ψ = hs.kubotaGLFinThree :=
  eq_standardFormValueHom _ _ _ _ le_rfl hψ h

/-- **Transposition inverts the extension**: `κ₃ gᵀ = (κ₃ g)⁻¹`. In particular the kernel of the
extension is stable under transposition. -/
@[simp]
theorem kubotaGLFinThree_unop_transposeMulEquivKerMap
    (g : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) :
    hs.kubotaGLFinThree
        (GeneralLinearGroup.transposeMulEquivKerMap (Fin 3) (Ideal.Quotient.mk I) g).unop =
      (hs.kubotaGLFinThree g)⁻¹ :=
  map_unop_transposeMulEquivKerMap_eq_inv le_rfl (fun _ ↦ nonempty_standardForm)
    (fun _ ↦ hs.kubotaGLFinThree_conj_of_mem_elementarySubgroup) (fun a x x' hx hx' ↦ by
      rw [hs.kubotaGLFinThree_eq_of_coe_eq_leftCornerGL a x hx,
        hs.kubotaGLFinThree_eq_of_coe_eq_leftCornerGL _ x' hx',
        kubotaGL_unop_transposeMulEquivKerMap]) g

/-! ### Naturality of the extension -/

/-- The extension is natural in the group of values of the symbol. -/
theorem comp_kubotaGLFinThree {E : Type*} [Group E] (φ : C →* E) :
    φ.comp hs.kubotaGLFinThree = (hs.monoidHom_comp φ).kubotaGLFinThree :=
  MonoidHom.ext fun g ↦ by
    rw [MonoidHom.comp_apply, kubotaGLFinThree_apply, kubotaGLFinThree_apply, ← comp_kubotaGL,
      standardFormValue_comp]

/-- **Naturality of the extension** in the ring and the ideal: for a ring homomorphism `f : B → A`
carrying `J` into `I`, its value at the image under `f` of a matrix of `GL₃(B, J)` is the value at
that matrix of the extension for the symbol restricted along `f`. -/
theorem kubotaGLFinThree_eq_of_coe_eq_map {B : Type*} [CommRing B] [IsDedekindDomain B]
    {J : Ideal B} (f : B →+* A) (h : J ≤ I.comap f)
    {x : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk J)).ker}
    {y : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker}
    (hxy : (y : GL (Fin 3) A) = GeneralLinearGroup.map f x) :
    hs.kubotaGLFinThree y = (hs.comp_map f h).kubotaGLFinThree x := by
  obtain ⟨z⟩ := nonempty_standardForm x.property
  -- applying `f` to a standard form of `x` gives a standard form of `y`
  have hmem (g : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)).ker) :
      GeneralLinearGroup.map f g ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker :=
    (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).2 fun i j ↦ by
      simpa [Matrix.one_apply, apply_ite f] using
        h ((GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 g.property i j)
  rw [(hs.comp_map f h).kubotaGLFinThree_eq_mul x z, hs.kubotaGLFinThree_eq_mul y
      ⟨⟨_, hmem z.a⟩, f ∘ z.y, f z.t, ⟨_, hmem z.b⟩, f ∘ z.p, fun i ↦ h (z.y_mem i), h z.t_mem,
        fun j ↦ h (z.p_mem j), ?_⟩,
    hs.kubotaGL_eq_of_coe_eq_map f h rfl, hs.kubotaGL_eq_of_coe_eq_map f h rfl]
  refine Eq.trans ?_ ((congrArg (GeneralLinearGroup.map f) z.mul_eq).trans hxy.symm)
  rw [map_mul, map_mul, map_transvectionUnit]
  simp only [GeneralLinearGroup.map_eq_unitsMap, ← RingHom.toMonoidHom_eq_coe, leftCornerGL_map,
    rightCornerGL_map]

/-- The restriction of the extension to a deeper level `J ≤ I` is the extension for the restricted
symbol. -/
theorem kubotaGLFinThree_comp_inclusion {J : Ideal A} (hJI : J ≤ I) :
    hs.kubotaGLFinThree.comp (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hJI)) =
      (hs.comp_map (RingHom.id A) (hJI.trans (comap_id I).ge)).kubotaGLFinThree :=
  MonoidHom.ext fun x ↦ hs.kubotaGLFinThree_eq_of_coe_eq_map _ _ (Units.ext (by ext; simp))

/-! ### Mennicke symbols as first-row symbols -/

/-- **A Mennicke symbol is the first-row symbol of its extension to rank three.** -/
@[simp]
theorem mennickeSymbolOfSL_kubotaGLFinThree :
    I.mennickeSymbolOfSL (Fin.castLEEmb (Nat.le_succ 2))
      (hs.kubotaGLFinThree.comp (SpecialLinearGroup.kerMapToGL _)) = s := by
  refine (eq_mennickeSymbolOfSL fun g ↦ ?_).symm
  rw [MonoidHom.comp_apply, hs.kubotaGLFinThree_eq_of_coe_eq_leftCornerGL
    (SpecialLinearGroup.kerMapToGL _ g) (y := 0) _ ?_, kubotaGL_apply,
    MennickePair.ofGL_kerMapToGL]
  rw [SpecialLinearGroup.coe_kerMapToGL, Embedding.coe_extendSLKer, Embedding.toGL_extendSL,
    Embedding.extendGL_castLEEmb, leftCornerGL_zero, SpecialLinearGroup.coe_kerMapToGL]

end Kubota

/-- **Mennicke symbols come from `SL₃(A, I)`**: over a Dedekind domain, a function on `W(A, I)` with
values in a group is a Mennicke symbol if and only if it is the first-row symbol
`(a, b) ↦ κ (g ⊕ 1)`, for `g ∈ SL₂(A, I)` with first row `(a, b)`, of a homomorphism `κ` on
`SL₃(A, I)` invariant under conjugation by elementary matrices. -/
theorem _root_.Ideal.isMennickeSymbol_iff_exists_mennickeSymbolOfSL_eq [IsDedekindDomain A]
    {C : Type*} [Group C] {s : MennickePair I → C} :
    IsMennickeSymbol s ↔
      ∃ κ : (SpecialLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker →* C,
        (∀ x : SpecialLinearGroup (Fin 3) A, SpecialLinearGroup.toGL x ∈ elementarySubgroup _ A →
          ∀ g, κ (MulAut.conjNormal x g) = κ g) ∧
        I.mennickeSymbolOfSL (Fin.castLEEmb (Nat.le_succ 2)) κ = s := by
  refine ⟨fun hs ↦ ⟨_, fun x hx g ↦ ?_, hs.mennickeSymbolOfSL_kubotaGLFinThree⟩, ?_⟩
  · exact hs.kubotaGLFinThree_conj_of_mem_elementarySubgroup hx _ _ (by simp)
  · rintro ⟨κ, hκ, rfl⟩
    exact isMennickeSymbol_mennickeSymbolOfSL (by simp) hκ

end IsMennickeSymbol

end Ideal
