/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.CategoryTheory.Idempotents.Corner
public import TauCeti.CategoryTheory.Idempotents.MatSingleObj
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Cover
public import TauCeti.CategoryTheory.Preadditive.ModCat.Morita
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Opposite
public import TauCeti.RingTheory.Morita.Corner.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Full
public import TauCeti.RingTheory.TwoSidedIdeal.Operations

/-!
# Morita equivalence of rings from modules over preadditive categories

A ring `A` is a preadditive category with one object, `SingleObj Aᵐᵒᵖ`, whose modules are the
left `A`-modules (`TauCeti.moduleCatEquivModCat`). So a Morita equivalence of rings `A` and `B`
can be obtained from modules over a preadditive category `X` receiving both rings: if
restriction along `J : SingleObj Aᵐᵒᵖ ⥤ X` is an equivalence of modules, and
`Φ : SingleObj Bᵐᵒᵖ ⥤ X` is fully faithful with every object of `X` a retract of a finite sum of
objects in its image, then restriction along `Φ` is an equivalence of modules as well
(`CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum`),
and `A` and `B` are Morita equivalent (`TauCeti.isMoritaEquivalent_of_retract_sum`). When `J` and
`Φ` are `R`-linear, the Morita equivalence is `R`-linear.

For instance, `X` can be the matrix category or the Karoubi envelope of `SingleObj Aᵐᵒᵖ`, which
recovers the Morita equivalences of `A` with its matrix rings and with the corner rings of its
full idempotents (see `TauCeti/Examples/CategoryTheory/Preadditive/ModCat/Morita.lean`).

Conversely, every algebra `B` Morita equivalent to `A` is a full corner `e Mₙ(A) e` of a matrix
algebra over `A`, with `n > 0` (`IsMoritaEquivalent.exists_matrix_corner`), which gives the
characterization `TauCeti.isMoritaEquivalent_iff_exists_matrix_corner`. This is again a statement
about the preadditive category `X = Karoubi (Mat_ (SingleObj Aᵐᵒᵖ))` of finitely generated
projective `A`-modules (`TauCeti.exists_matrix_corner_of_retract_sum`): if
`Ψ : SingleObj Bᵐᵒᵖ ⥤ X` is fully faithful with every object of `X` a retract of a finite sum of
copies of `P = Ψ.obj ∗`, then `B` is the opposite of the endomorphism algebra of `P`, which is the
corner of the matrix algebra `End P.X ≃ Mₙ(A)ᵐᵒᵖ` at the idempotent of `P`
(`CategoryTheory.Idempotents.Karoubi.endAlgEquivCorner`), and this idempotent is full
(`CategoryTheory.Idempotents.Karoubi.span_p_eq_top_iff`). For a Morita equivalence, such a `Ψ`
comes from the `R`-linear Morita theorem for preadditive categories
(`TauCeti.ModCat.linear_morita_tfae`), which makes `X` equivalent to the corresponding category
of `B`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer (1999),
  Proposition (18.33), p. 491.
-/

public section

open CategoryTheory

open scoped TauCeti.ModCat ModuleCat.Algebra

namespace TauCeti

universe u₁ u₂

variable {R : Type*} [CommRing R]

/-- Let `J : SingleObj Aᵐᵒᵖ ⥤ X` be `R`-linear with restriction along `J` an equivalence of
modules, and let `Φ : SingleObj Bᵐᵒᵖ ⥤ X` be fully faithful and `R`-linear, with every object of
`X` a retract of a finite sum of objects `Φ.obj (Z i)`. Then `A` and `B` are Morita equivalent
over `R`. -/
theorem isMoritaEquivalent_of_retract_sum {A : Type u₁} {B : Type u₂} [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {X : Type*} [Category* X] [Preadditive X] [Linear R X]
    (J : SingleObj Aᵐᵒᵖ ⥤ X) [J.Additive] [J.Linear R]
    [(J.op.additiveWhiskeringLeft AddCommGrpCat.{max u₁ u₂}).IsEquivalence]
    (Φ : SingleObj Bᵐᵒᵖ ⥤ X) [Φ.Additive] [Φ.Linear R] (hΦ : Φ.FullyFaithful)
    (h : ∀ Y : X, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → SingleObj Bᵐᵒᵖ)
      (p : ∀ i, Y ⟶ Φ.obj (Z i)) (q : ∀ i, Φ.obj (Z i) ⟶ Y), ∑ i, p i ≫ q i = 𝟙 Y) :
    IsMoritaEquivalent R A B := by
  have := hΦ.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum h AddCommGrpCat.{max u₁ u₂}
  let e₂ := (J.op.additiveWhiskeringLeft AddCommGrpCat.{max u₁ u₂}).asEquivalence
  let e₃ := (Φ.op.additiveWhiskeringLeft AddCommGrpCat.{max u₁ u₂}).asEquivalence
  have : e₂.functor.Linear R := inferInstanceAs ((J.op.additiveWhiskeringLeft _).Linear R)
  have : e₃.functor.Linear R := inferInstanceAs ((Φ.op.additiveWhiskeringLeft _).Linear R)
  exact ⟨⟨{ eqv := (moduleCatEquivModCat.{max u₁ u₂} A).trans
                (e₂.symm.trans (e₃.trans (moduleCatEquivModCat.{max u₁ u₂} B).symm))
            linear := inferInstanceAs ((_ ⋙ _ ⋙ _ ⋙ _).Linear R) }⟩⟩

section Corner

open Idempotents

section RetractSum

variable {A : Type u₁} {B : Type u₂} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Trivial algebras are corners of the full idempotent `1` of `M₁(A)`. -/
private lemma exists_matrix_corner_of_subsingleton [Subsingleton A] [Subsingleton B] :
    ∃ n, 0 < n ∧ ∃ (e : Matrix (Fin n) (Fin n) A) (he : IsIdempotentElem e),
      TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (B ≃ₐ[R] he.Corner) := by
  have he : IsIdempotentElem (1 : Matrix (Fin 1) (Fin 1) A) := .one
  have : Subsingleton he.Corner :=
    ⟨fun x y ↦ Subtype.ext (Subsingleton.elim (α := Matrix (Fin 1) (Fin 1) A) _ _)⟩
  exact ⟨1, one_pos, 1, he, (TwoSidedIdeal.one_mem_iff _).1 (TwoSidedIdeal.subset_span rfl),
    ⟨{ toFun := 0
       invFun := 0
       left_inv _ := Subsingleton.elim _ _
       right_inv _ := Subsingleton.elim _ _
       map_mul' _ _ := Subsingleton.elim _ _
       map_add' _ _ := Subsingleton.elim _ _
       map_smul' _ _ := Subsingleton.elim _ _ }⟩⟩

/-- Let `Ψ : SingleObj Bᵐᵒᵖ ⥤ Karoubi (Mat_ (SingleObj Aᵐᵒᵖ))` be fully faithful and `R`-linear,
with every object of `Karoubi (Mat_ (SingleObj Aᵐᵒᵖ))` a retract of a finite sum of copies of
`Ψ.obj ∗`. Then `B ≃ₐ[R] e Mₙ(A) e` for a full idempotent `e` of a matrix algebra `Mₙ(A)` with
`n > 0`. -/
theorem exists_matrix_corner_of_retract_sum (Ψ : SingleObj Bᵐᵒᵖ ⥤ Karoubi (Mat_ (SingleObj Aᵐᵒᵖ)))
    [Ψ.Additive] [Ψ.Linear R] (hΨ : Ψ.FullyFaithful)
    (h : ∀ Z, ∃ (ι : Type) (_ : Fintype ι) (p : ι → (Z ⟶ Ψ.obj (SingleObj.star _)))
      (q : ι → (Ψ.obj (SingleObj.star _) ⟶ Z)), ∑ i, p i ≫ q i = 𝟙 Z) :
    ∃ n, 0 < n ∧ ∃ (e : Matrix (Fin n) (Fin n) A) (he : IsIdempotentElem e),
      TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (B ≃ₐ[R] he.Corner) := by
  classical
  -- `B` is the opposite of the endomorphism algebra of `P = Ψ.obj ∗`.
  let P := Ψ.obj (SingleObj.star _)
  let φ : Bᵐᵒᵖ ≃ₐ[R] End P := (SingleObj.toEndAlgEquiv R Bᵐᵒᵖ).trans (hΨ.algEquivEnd R _)
  rcases isEmpty_or_nonempty P.X.ι with hι | hι
  · -- If `P.X` is the empty sum, then `P` is zero, hence so is every object, as a retract of a
    -- sum of copies of `P`; so `A` and `B` are trivial.
    have hP {Z : Karoubi (Mat_ (SingleObj Aᵐᵒᵖ))} (f g : Z ⟶ P) : f = g :=
      Karoubi.hom_ext _ _ (by ext i j; exact isEmptyElim j)
    have : Subsingleton (End P) := ⟨fun f g ↦ End.ext (hP _ _)⟩
    have : Subsingleton B := (φ.injective.comp MulOpposite.op_injective).subsingleton
    -- The object `A∗ = (toKaroubi _).obj ((Mat_.embedding _).obj ∗)` has endomorphism algebra
    -- `Aᵐᵒᵖ`, and its identity is zero.
    let J := Mat_.embedding (SingleObj Aᵐᵒᵖ) ⋙ toKaroubi _
    have hJ : J.FullyFaithful :=
      (Functor.FullyFaithful.ofFullyFaithful _).comp (fullyFaithfulToKaroubi _)
    obtain ⟨ι, _, p, q, hpq⟩ := h (J.obj (SingleObj.star _))
    have h0 : 𝟙 (J.obj (SingleObj.star Aᵐᵒᵖ)) = 0 := by
      rw [← hpq]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hP (p i) 0, Limits.zero_comp]
    have : Subsingleton (End (J.obj (SingleObj.star Aᵐᵒᵖ))) := ⟨fun f g ↦ End.ext <| by
      rw [← Category.comp_id f.asHom, ← Category.comp_id g.asHom, h0, Limits.comp_zero,
        Limits.comp_zero]⟩
    have : Subsingleton A := (((SingleObj.toEndAlgEquiv R Aᵐᵒᵖ).trans
      (hJ.algEquivEnd R _)).injective.comp MulOpposite.op_injective).subsingleton
    exact exists_matrix_corner_of_subsingleton
  · -- Otherwise `End P.X` is the matrix algebra `Mₙ(Aᵐᵒᵖ) ≃ Mₙ(A)ᵐᵒᵖ`, with `n > 0` the number of
    -- summands of `P.X`. The idempotent `P.p` is full, and `End P` is its corner.
    let n := Fintype.card P.X.ι
    let Φ : End P.X ≃ₐ[R] (Matrix (Fin n) (Fin n) A)ᵐᵒᵖ :=
      (Mat_.singleObjEndAlgEquiv R P.X).trans
        (AlgEquiv.mopMatrix.trans (AlgEquiv.op (Matrix.reindexAlgEquiv R A (Fintype.equivFin _))))
    have he' : IsIdempotentElem (Φ (End.of P.p)) := (Karoubi.isIdempotentElem_p P).map Φ
    have he : IsIdempotentElem (Φ (End.of P.p)).unop := congrArg MulOpposite.unop he'
    refine ⟨n, Fintype.card_pos, _, he, ?_, ⟨AlgEquiv.op.symm <| φ.trans <|
      (Karoubi.endAlgEquivCorner R P).trans <|
        ((Karoubi.isIdempotentElem_p P).cornerAlgEquiv he' Φ rfl).trans
          (IsIdempotentElem.cornerOpAlgEquiv R he he')⟩⟩
    have := congrArg TwoSidedIdeal.unop (TwoSidedIdeal.span_image_eq_top Φ
      ((Karoubi.span_p_eq_top_iff P).2 (h _)))
    simpa [TwoSidedIdeal.unop_span] using this

end RetractSum

universe u

variable {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Morita equivalent algebras are full corners of matrix algebras** (Lam, Proposition (18.33)):
if `A` and `B` are Morita equivalent over `R`, then `B ≃ₐ[R] e Mₙ(A) e` for a full idempotent `e`
of a matrix algebra `Mₙ(A)` with `n > 0`. -/
theorem _root_.IsMoritaEquivalent.exists_matrix_corner (h : IsMoritaEquivalent R A B) :
    ∃ n, 0 < n ∧ ∃ (e : Matrix (Fin n) (Fin n) A) (he : IsIdempotentElem e),
      TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (B ≃ₐ[R] he.Corner) := by
  -- The idempotent completions of the matrix categories of `A` and `B` are `R`-linearly
  -- equivalent, by the `R`-linear Morita theorem for preadditive categories.
  obtain ⟨E, _⟩ : ∃ E : Karoubi (Mat_ (SingleObj Aᵐᵒᵖ)) ≌ Karoubi (Mat_ (SingleObj Bᵐᵒᵖ)),
      E.functor.Linear R := by
    obtain ⟨⟨m⟩⟩ := h
    let e := (moduleCatEquivModCat.{u} A).symm.trans (m.eqv.trans (moduleCatEquivModCat.{u} B))
    have : e.functor.Linear R := inferInstanceAs ((_ ⋙ _ ⋙ _).Linear R)
    have h₁₃ := (ModCat.linear_morita_tfae R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)).out 1 3
    exact h₁₃.1 ⟨e, this⟩
  -- Every object on the side of `A` is a retract of a finite sum of copies of the object
  -- corresponding to `B∗ = (toKaroubi _).obj ((Mat_.embedding _).obj ∗)`, since this holds for
  -- every object on the side of `B`.
  let Ψ := Mat_.embedding (SingleObj Bᵐᵒᵖ) ⋙ toKaroubi _ ⋙ E.inverse
  refine exists_matrix_corner_of_retract_sum Ψ ((Functor.FullyFaithful.ofFullyFaithful _).comp
    ((fullyFaithfulToKaroubi _).comp E.fullyFaithfulInverse)) fun Z ↦ ?_
  obtain ⟨ι, _, W, p, q, hpq⟩ := Karoubi.exists_sum_comp_eq_id_toKaroubi_embedding (E.functor.obj Z)
  refine ⟨ι, inferInstance, fun i ↦ E.unitIso.hom.app Z ≫ E.inverse.map (p i),
    fun i ↦ E.inverse.map (q i) ≫ E.unitIso.inv.app Z, ?_⟩
  calc _ = E.unitIso.hom.app Z ≫ E.inverse.map (∑ i, p i ≫ q i) ≫ E.unitIso.inv.app Z := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 Z := by simp [hpq]

/-- **Morita equivalence through full corners of matrix algebras** (Lam, Proposition (18.33)):
`A` and `B` are Morita equivalent over `R` exactly when `B ≃ₐ[R] e Mₙ(A) e` for a full idempotent
`e` of a matrix algebra `Mₙ(A)` with `n > 0`. -/
theorem isMoritaEquivalent_iff_exists_matrix_corner :
    IsMoritaEquivalent R A B ↔
      ∃ n, 0 < n ∧ ∃ (e : Matrix (Fin n) (Fin n) A) (he : IsIdempotentElem e),
        TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (B ≃ₐ[R] he.Corner) := by
  refine ⟨IsMoritaEquivalent.exists_matrix_corner, ?_⟩
  rintro ⟨n, hn, e, he, hfull, ⟨f⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (IsMoritaEquivalent.matrix A R (ι := Fin n)).trans R
    ((he.isMoritaEquivalent_corner R hfull).trans R (.of_algEquiv R f.symm))

end Corner

end TauCeti
