/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Extension.Conditions
public import TauCeti.RingTheory.MennickeSymbol.Kubota
public import TauCeti.RingTheory.MennickeSymbol.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.RankThree

/-!
# The extension of Kubota's homomorphism to rank three

Let `A` be a Dedekind domain, `I` an ideal of `A` and `s` a Mennicke symbol on `W(A, I)` with values
in a group `C`. Kubota's homomorphism `κ : GL₂(A, I) → C` sends a matrix with first row `(a, b)` to
`[b/a]`. This file extends it to a homomorphism on `GL₃(A, I)` that is invariant under conjugation
by elementary matrices, and shows that the extension is unique. The extension sends a matrix with a
standard form `L(a, y) e₂₀(t) R(b, p)` to `κ a * κ b`; write `f` for this value function.

The point is that conjugation by the signed transposition `w = e₁₂(1) e₂₁(-1) e₁₂(1)` of the last
two coordinates preserves `f`. This is the last interchange in rank two,
`Ideal.transvectionWeylElement_mem_conjStabilizer_fin_three`. It holds over any ring whose nonzero
primes are maximal, for the homomorphisms on `GL₂(A, I)` that respect the oriented relations and
are invariant under conjugation by elementary matrices and by `diag(1, -1)`. Kubota's homomorphism
is one of them: it satisfies all the conditions `Ideal.ExtensionConditions` of Bass, Milnor and
Serre, and so does its extension.

Restricting the extension to `SL₃(A, I)` recovers `s` as its first-row symbol. So over a Dedekind
domain the Mennicke symbols are exactly the first-row symbols of the homomorphisms on `SL₃(A, I)`
that are invariant under conjugation by elementary matrices.

## Main definitions

* `Ideal.IsMennickeSymbol.kubotaGLFinThree`: the extension of Kubota's homomorphism to `GL₃(A, I)`.

## Main results

* `Ideal.IsMennickeSymbol.extensionConditions_kubotaGL`,
  `Ideal.IsMennickeSymbol.extensionConditions_kubotaGLFinThree`: Kubota's homomorphism and its
  extension to `GL₃(A, I)` satisfy the conditions of Bass, Milnor and Serre.
* `Ideal.IsMennickeSymbol.transvectionWeylElement_mem_conjStabilizer_kubotaGL`: conjugation by the
  signed transposition of the last two coordinates preserves the value function.
* `Ideal.IsMennickeSymbol.elementarySubgroup_le_conjStabilizer_kubotaGL`: so does conjugation by
  every elementary matrix.
* `Ideal.IsMennickeSymbol.kubotaGLFinThree_eq_of_coe_eq_leftCornerGL`,
  `Ideal.IsMennickeSymbol.kubotaGLFinThree_eq_of_coe_eq_rightCornerGL`,
  `Ideal.IsMennickeSymbol.kubotaGLFinThree_conj_of_mem_elementarySubgroup`,
  `Ideal.IsMennickeSymbol.eq_kubotaGLFinThree`: the extension restricts to Kubota's homomorphism on
  both corners, is invariant under conjugation by elementary matrices, and is the only such
  homomorphism with the given restriction to the upper left corner.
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

section Kubota

variable [IsDedekindDomain A] {C : Type*} [Group C] {s : MennickePair I → C}
  (hs : IsMennickeSymbol s)

/-- **Kubota's homomorphism satisfies the conditions of Bass, Milnor and Serre**, over a Dedekind
domain: it takes the same value at matrices in oriented relation, is invariant under conjugation by
elementary and diagonal matrices, and is inverted by transposition. -/
theorem extensionConditions_kubotaGL : I.ExtensionConditions hs.kubotaGL where
  eq_of_orientedRel _ _ := hs.kubotaGL_eq_of_orientedRel
  conj_elementary _ := hs.kubotaGL_conj_of_mem_elementarySubgroup
  conj_diagonal := hs.kubotaGL_conj_diagonal
  transpose_eq_one x hx := by rw [hs.kubotaGL_unop_transposeMulEquivKerMap, hx, inv_one]

/-- **The elementary subgroup preserves the values**: conjugation by every elementary matrix of
`GL (Fin 3) A` preserves the values of the value function of Kubota's homomorphism. -/
theorem elementarySubgroup_le_conjStabilizer_kubotaGL :
    elementarySubgroup (Fin 3) A ≤ conjStabilizer (I.standardFormValue hs.kubotaGL) :=
  hs.extensionConditions_kubotaGL.elementarySubgroup_le_conjStabilizer le_rfl

/-- **The last interchange in rank two** (Bass–Milnor–Serre, §10): for Kubota's homomorphism of a
Mennicke symbol over a Dedekind domain, conjugation by the signed transposition
`e₁₂(1) e₂₁(-1) e₁₂(1)` of the last two coordinates preserves the values of the value function on
`GL (Fin 3) A`. -/
theorem transvectionWeylElement_mem_conjStabilizer_kubotaGL :
    transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) ∈
      conjStabilizer (I.standardFormValue hs.kubotaGL) :=
  hs.elementarySubgroup_le_conjStabilizer_kubotaGL
    (transvectionWeylElement_mem_elementarySubgroup _)

/-! ### The extension to rank three -/

/-- **Kubota's homomorphism in rank three** (Bass–Milnor–Serre, §10): the homomorphism
`GL₃(A, I) →* C` that sends a matrix with a standard form `L(a, y) e₂₀(t) R(b, p)` to `κ a * κ b`,
for `κ` Kubota's homomorphism `Ideal.IsMennickeSymbol.kubotaGL` of a Mennicke symbol over a Dedekind
domain. -/
noncomputable def kubotaGLFinThree :
    (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker →* C :=
  I.standardFormValueHom hs.kubotaGL hs.extensionConditions_kubotaGL.eq_of_orientedRel
    hs.extensionConditions_kubotaGL.conj_elementary (fun _ ↦ nonempty_standardForm_fin_three)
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
  rw [kubotaGLFinThree_apply, standardFormValue_eq_value _
    hs.extensionConditions_kubotaGL.eq_of_orientedRel
    hs.extensionConditions_kubotaGL.conj_elementary f, StandardForm.value_def]

/-- **The extension restricts to Kubota's homomorphism** on the upper left corner. -/
theorem kubotaGLFinThree_eq_of_coe_eq_leftCornerGL
    (a : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {y : Fin 2 → A}
    (g : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hg : (g : GL (Fin 3) A) = leftCornerGL (a : GL (Fin 2) A) y) :
    hs.kubotaGLFinThree g = hs.kubotaGL a :=
  standardFormValueHom_eq_of_coe_eq_leftCornerGL _ _ _ _ a g hg

/-- **The extension restricts to Kubota's homomorphism** on the lower right corner. -/
theorem kubotaGLFinThree_eq_of_coe_eq_rightCornerGL
    (b : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {p : Fin 2 → A}
    (g : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hg : (g : GL (Fin 3) A) = rightCornerGL (b : GL (Fin 2) A) p) :
    hs.kubotaGLFinThree g = hs.kubotaGL b :=
  standardFormValueHom_eq_of_coe_eq_rightCornerGL _ _ _ _ b g hg

/-- **The extension satisfies the conditions of Bass, Milnor and Serre again.** -/
theorem extensionConditions_kubotaGLFinThree : I.ExtensionConditions hs.kubotaGLFinThree :=
  hs.extensionConditions_kubotaGL.standardFormValueHom (fun _ ↦ nonempty_standardForm_fin_three)
    hs.elementarySubgroup_le_conjStabilizer_kubotaGL

/-- **The extension is invariant under conjugation by elementary matrices.** -/
theorem kubotaGLFinThree_conj_of_mem_elementarySubgroup {e : GL (Fin 3) A}
    (he : e ∈ elementarySubgroup (Fin 3) A)
    (x x' : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin 3) A) = e * x * e⁻¹) :
    hs.kubotaGLFinThree x' = hs.kubotaGLFinThree x :=
  hs.extensionConditions_kubotaGLFinThree.conj_elementary _ he x x' hx'

/-- The extension is invariant under conjugation by diagonal matrices. -/
theorem kubotaGLFinThree_conj_diagonal (d : Fin 3 → Aˣ)
    (x x' : (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin 3) A) =
      GeneralLinearGroup.diagonal d * x * (GeneralLinearGroup.diagonal d)⁻¹) :
    hs.kubotaGLFinThree x' = hs.kubotaGLFinThree x :=
  hs.extensionConditions_kubotaGLFinThree.conj_diagonal d x x' hx'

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
  map_unop_transposeMulEquivKerMap_eq_inv le_rfl (fun _ ↦ nonempty_standardForm_fin_three)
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
  rw [kubotaGLFinThree_apply, kubotaGLFinThree_apply, hxy]
  exact standardFormValue_map f h hs.extensionConditions_kubotaGL.eq_of_orientedRel
    hs.extensionConditions_kubotaGL.conj_elementary
    (fun _ _ ↦ hs.kubotaGL_eq_of_coe_eq_map f h) (nonempty_standardForm_fin_three x.property)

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
