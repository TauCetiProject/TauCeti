/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.BaseChange
public import TauCeti.RingTheory.Filtration.DeterminantLine

/-!
# Base change of the determinant line of a filtration

Let `F` be an `I`-filtration of an `A`-module `M` with finite projective graded pieces, and let `J`
be an ideal of an `A`-algebra `A'` such that `A' ⧸ J` is an algebra over `A ⧸ I`, for instance
`J = I A'`. Let `G` be a `J`-filtration of `M' ≃ A' ⊗[A] M` whose steps are the `A'`-spans of those
of `F`. If `A' ⊗[A] N i → A' ⊗[A] M` is injective for the steps `N i` of `F`, this file identifies
the determinant line of `G` with the base change of that of `F` along `A ⧸ I → A' ⧸ J`
(`Ideal.Filtration.detLineBaseChangeEquiv`), compatibly with composites of algebra maps and with the
isomorphisms between determinant lines of `TauCeti.RingTheory.Filtration.DeterminantLine`. So those
isomorphisms, defined one ring at a time, are natural in the ring.

## Main definitions

* `Ideal.Filtration.detSubquotientBaseChangeEquiv`: base change of the determinant of `N a / N b`.
* `Ideal.Filtration.detLineBaseChangeEquiv`: base change of the determinant line.

## Main results

* `Ideal.Filtration.detLineBaseChangeEquiv_self`, `Ideal.Filtration.detLineBaseChangeEquiv_trans`:
  base change of the determinant line along the identity and along a tower of algebras.
* `Ideal.Filtration.detSubquotientEquiv_baseChange`, `Ideal.Filtration.detLineSuccEquiv_baseChange`,
  `Ideal.Filtration.detLineExtend_baseChange`: base change commutes with multiplicativity of
  determinants and with extending the line.
* `Ideal.Filtration.projectiveDeterminantCongr_detSubquotientBaseChangeEquiv`: base change of the
  determinants of subquotients is natural for isomorphisms of modules.
* `Ideal.Filtration.detLineEquivDetSubquotient_baseChange`,
  `Ideal.Filtration.detLineEquivOfLe_baseChange`: base change commutes with the identification of
  the line with the determinant of `N 0 / N h`, and with adding constant steps.
* `Ideal.Filtration.detLineCongr_baseChange`: base change commutes with transport along isomorphisms
  of modules.
* `Ideal.Filtration.detLineRefine_baseChange`, `Ideal.Filtration.detLineRefineOfEqZero_baseChange`,
  `Ideal.Filtration.detLineEquivOfSmulLe_baseChange`: base change commutes with refinement and with
  the comparison of filtrations with the same ends.
-/

public section

open Module TauCeti TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {F : I.Filtration M} {a b c h k : ℕ} [F.HasFiniteProjectiveGradedPieces]
  {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']
  {G : J.Filtration M'} [G.HasFiniteProjectiveGradedPieces] (e : A' ⊗[A] M ≃ₗ[A'] M')

/-- **Determinants of subquotients commute with base change.** If the steps `a` and `b` of `G` are
the `A'`-spans of those of `F`, and `A' ⊗[A] N a → A' ⊗[A] M` is injective, the determinant of
`N a / N b` for `G` is the base change along `A ⧸ I → A' ⧸ J` of that for `F`. -/
noncomputable def detSubquotientBaseChangeEquiv
    (hinj : Function.Injective ((F.N a).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b)
    (hF : I • F.N a ≤ F.N b) (hG : J • G.N a ≤ G.N b) :
    (A' ⧸ J) ⊗[A ⧸ I] F.detSubquotient hF ≃ₗ[A' ⧸ J] G.detSubquotient hG :=
  haveI := projective_reducedSubquotient hF
  haveI := projective_reducedSubquotient hG
  projectiveDeterminantBaseChangeEquiv (A ⧸ I) (F.ReducedSubquotient a b) (A' ⧸ J) ≪≫ₗ
    (reducedSubquotientBaseChangeEquiv e hinj ha hb).projectiveDeterminantCongr

/-- `Ideal.Filtration.detSubquotientBaseChangeEquiv` is the base change of determinants, followed by
the determinant of the comparison of reduced subquotients. -/
theorem detSubquotientBaseChangeEquiv_apply
    (hinj : Function.Injective ((F.N a).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b)
    (hF : I • F.N a ≤ F.N b) (hG : J • G.N a ≤ G.N b)
    (x : (A' ⧸ J) ⊗[A ⧸ I] F.detSubquotient hF) :
    haveI := projective_reducedSubquotient hF
    haveI := projective_reducedSubquotient hG
    detSubquotientBaseChangeEquiv e hinj ha hb hF hG x =
      (reducedSubquotientBaseChangeEquiv e hinj ha hb).projectiveDeterminantCongr
        (projectiveDeterminantBaseChangeEquiv (A ⧸ I) (F.ReducedSubquotient a b) (A' ⧸ J) x) :=
  (rfl)

/-- **Multiplicativity of determinants of subquotients commutes with base change.** -/
theorem detSubquotientEquiv_baseChange (hab : a ≤ b) (hbc : b ≤ c) (hF : I • F.N a ≤ F.N c)
    (hG : J • G.N a ≤ G.N c)
    (hinja : Function.Injective ((F.N a).subtype.lTensor A'))
    (hinjb : Function.Injective ((F.N b).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b)
    (hc : ((F.N c).baseChange A').map e.toLinearMap = G.N c)
    (u : F.detSubquotient ((smul_mono_right I (F.antitone hab)).trans hF))
    (v : F.detSubquotient (hF.trans (F.antitone hbc))) :
    detSubquotientEquiv hab hbc hG
        (detSubquotientBaseChangeEquiv e hinjb hb hc _
            ((smul_mono_right J (G.antitone hab)).trans hG) (1 ⊗ₜ u) ⊗ₜ
          detSubquotientBaseChangeEquiv e hinja ha hb _ (hG.trans (G.antitone hbc)) (1 ⊗ₜ v)) =
      detSubquotientBaseChangeEquiv e hinja ha hc hF hG
        (1 ⊗ₜ detSubquotientEquiv hab hbc hF (u ⊗ₜ v)) := by
  have := projective_reducedSubquotient ((smul_mono_right I (F.antitone hab)).trans hF)
  have := projective_reducedSubquotient (hF.trans (F.antitone hbc))
  have := projective_reducedSubquotient hF
  have := projective_reducedSubquotient ((smul_mono_right J (G.antitone hab)).trans hG)
  have := projective_reducedSubquotient (hG.trans (G.antitone hbc))
  have := projective_reducedSubquotient hG
  simp only [detSubquotientBaseChangeEquiv_apply, detSubquotientEquiv_apply]
  rw [← projectiveDeterminantShortExactEquiv_baseChange,
    projectiveDeterminantCongr_projectiveDeterminantShortExactEquiv _ _ _
      (reducedSubquotientInclusion_injective hab hG)
      (exact_reducedSubquotientInclusion_projection hab hbc)
      (reducedSubquotientProjection_surjective a hbc)
      (reducedSubquotientBaseChangeEquiv e hinjb hb hc) _
      (reducedSubquotientBaseChangeEquiv e hinja ha hb), TensorProduct.congr_tmul]
  · exact TensorProduct.AlgebraTensorModule.ext fun r x ↦
      (reducedSubquotientInclusion_baseChange e hab hinja hinjb ha hb hc r x).symm
  · exact TensorProduct.AlgebraTensorModule.ext fun r x ↦
      reducedSubquotientProjection_baseChange e hbc hinja ha hb hc r x

/-- **The determinant line commutes with base change.** Let `J` be an ideal of an `A`-algebra `A'`
such that `A' ⧸ J` is an algebra over `A ⧸ I`, for instance `J = I A'`. Let `G` be a filtration of
`M' ≃ A' ⊗[A] M` whose steps up to step `h` are the `A'`-spans of the steps of `F`, and let
`A' ⊗[A] N i → A' ⊗[A] M` be injective for `i < h`. Then the determinant line of `h` steps of `G` is
the base change along `A ⧸ I → A' ⧸ J` of that of `F`. -/
noncomputable def detLineBaseChangeEquiv
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A')) :
    (A' ⧸ J) ⊗[A ⧸ I] F.detLine h ≃ₗ[A' ⧸ J] G.detLine h :=
  PiTensorProduct.baseChangeEquiv (A ⧸ I) (A' ⧸ J) _ ≪≫ₗ
    PiTensorProduct.congr fun i : Fin h ↦
      detSubquotientBaseChangeEquiv e (hinj i i.isLt) (hG i i.isLt.le) (hG (i + 1) i.isLt)
        (F.smul_le i) (G.smul_le i)

/-- The base change isomorphism of determinant lines acts factorwise on pure tensors, by the base
change of the determinants of the graded pieces. -/
@[simp]
theorem detLineBaseChangeEquiv_tmul_tprod
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A')) (a : A' ⧸ J)
    (x : ∀ i : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) :
    detLineBaseChangeEquiv e hG hinj (a ⊗ₜ PiTensorProduct.tprod (A ⧸ I) x) =
      a • PiTensorProduct.tprod (A' ⧸ J) fun i : Fin h ↦
        detSubquotientBaseChangeEquiv e (hinj i i.isLt) (hG i i.isLt.le) (hG (i + 1) i.isLt)
          (F.smul_le i) (G.smul_le i) (1 ⊗ₜ x i) := by
  simp [detLineBaseChangeEquiv]

/-- **Base change of the determinant line along a tower** `A → A' → B`: if the isomorphisms
`e : A' ⊗[A] M ≃ M'`, `e' : B ⊗[A'] M' ≃ M''` and `e'' : B ⊗[A] M ≃ M''` satisfy
`e' (1 ⊗ e (1 ⊗ x)) = e'' (1 ⊗ x)`, the iterated base change is the base change to `B`. -/
theorem detLineBaseChangeEquiv_trans {B : Type*} [CommRing B] [Algebra A B] [Algebra A' B]
    [IsScalarTower A A' B] {K : Ideal B} [Algebra (A ⧸ I) (B ⧸ K)]
    [IsScalarTower A (A ⧸ I) (B ⧸ K)] [Algebra (A' ⧸ J) (B ⧸ K)]
    [IsScalarTower A' (A' ⧸ J) (B ⧸ K)] {M'' : Type*} [AddCommGroup M''] [Module B M'']
    {H : K.Filtration M''} [H.HasFiniteProjectiveGradedPieces] (e' : B ⊗[A'] M' ≃ₗ[B] M'')
    (e'' : B ⊗[A] M ≃ₗ[B] M'') (he : ∀ x, e' (1 ⊗ₜ e (1 ⊗ₜ x)) = e'' (1 ⊗ₜ x))
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A'))
    (hH : ∀ i ≤ h, ((G.N i).baseChange B).map e'.toLinearMap = H.N i)
    (hinj' : ∀ i < h, Function.Injective ((G.N i).subtype.lTensor B)) (r : B ⧸ K)
    (x : F.detLine h) :
    detLineBaseChangeEquiv e' hH hinj' (r ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
      detLineBaseChangeEquiv e''
        (fun i hi ↦ by
          rw [← hH i hi, ← hG i hi]
          exact (Submodule.map_baseChange_baseChange _ _ _ he _).symm)
        (fun i hi ↦ Submodule.lTensor_subtype_injective_of_baseChange e (hinj i hi)
          (by rw [hG i hi.le]; exact hinj' i hi))
        (r ⊗ₜ x) := by
  have : IsScalarTower A (A' ⧸ J) (B ⧸ K) := .to₁₃₄ A A' _ _
  have : IsScalarTower (A ⧸ I) (A' ⧸ J) (B ⧸ K) := .to₂₃₄ A _ _ _ fun a ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨a, (Algebra.algebraMap_eq_smul_one a).symm⟩
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | smul_tprod c x =>
    simp only [← smul_tmul, detLineBaseChangeEquiv_tmul_tprod, smul_assoc, one_smul]
    refine congrArg (c • r • PiTensorProduct.tprod (B ⧸ K) ·) (funext fun i ↦ ?_)
    rw [detSubquotientBaseChangeEquiv_apply, detSubquotientBaseChangeEquiv_apply,
      detSubquotientBaseChangeEquiv_apply]
    exact projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_trans _ _ _ (fun m ↦
      reducedSubquotientBaseChangeEquiv_trans e e' e'' he _ _ _ _ _ _ 1 m) (x i)

/-- **Base change of the determinant line along the identity** of `A` is transport along
`f : M ≃ M'`, if `e : A ⊗[A] M ≃ M'` sends `1 ⊗ x` to `f x`. -/
theorem detLineBaseChangeEquiv_self {M' : Type*} [AddCommGroup M'] [Module A M']
    {G : I.Filtration M'} [G.HasFiniteProjectiveGradedPieces] (e : A ⊗[A] M ≃ₗ[A] M')
    (f : M ≃ₗ[A] M') (he : ∀ x, e (1 ⊗ₜ x) = f x)
    (hG : ∀ i ≤ h, (F.N i).map f.toLinearMap = G.N i) (r : A ⧸ I) (x : F.detLine h) :
    detLineBaseChangeEquiv e (fun i hi ↦ (Submodule.map_baseChange_self _ _ he _).trans (hG i hi))
        (fun i _ ↦ Module.Flat.lTensor_preserves_injective_linearMap _ (F.N i).injective_subtype)
        (r ⊗ₜ x) = r • detLineCongr f hG x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [tmul_add, map_add, smul_add, hx, hy]
  | smul_tprod c x =>
    rw [← smul_tmul, detLineBaseChangeEquiv_tmul_tprod, map_smul, detLineCongr_tprod, smul_comm r,
      smul_assoc]
    refine congrArg (c • r • PiTensorProduct.tprod (A ⧸ I) ·) (funext fun i ↦ ?_)
    rw [detSubquotientBaseChangeEquiv_apply]
    exact projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_self _ _
      (reducedSubquotientBaseChangeEquiv_self e f he _ _) (x i)

/-- Appending the last factor of the determinant line commutes with base change. -/
theorem detLineSuccEquiv_baseChange
    (hinj : ∀ i < h + 1, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ h + 1, ((F.N i).baseChange A').map e.toLinearMap = G.N i) (x : F.detLine h)
    (u : F.detSubquotient (F.smul_le h)) :
    G.detLineSuccEquiv h
        (detLineBaseChangeEquiv e (fun i hi ↦ hN i (hi.trans h.le_succ))
            (fun i hi ↦ hinj i (hi.trans h.lt_succ_self)) (1 ⊗ₜ x) ⊗ₜ
          detSubquotientBaseChangeEquiv e (hinj h h.lt_succ_self) (hN h h.le_succ)
            (hN (h + 1) le_rfl) (F.smul_le h) (G.smul_le h) (1 ⊗ₜ u)) =
      detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ F.detLineSuccEquiv h (x ⊗ₜ u)) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [tmul_add, add_tmul, map_add, hx, hy]
  | smul_tprod r x =>
    simp only [← smul_tmul', map_smul, tmul_smul, ← algebraMap_smul (A' ⧸ J) r,
      detLineSuccEquiv_tprod_tmul, detLineBaseChangeEquiv_tmul_tprod, one_smul]
    congr 2
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp
    · simp

/-- `Ideal.Filtration.detLineExtend` commutes with base change. -/
theorem detLineExtend_baseChange (hab : a ≤ b) (hF : I • F.N a ≤ F.N b) (hG : J • G.N a ≤ G.N b)
    (hinja : Function.Injective ((F.N a).subtype.lTensor A'))
    (hinj : ∀ i < b, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ b, ((F.N i).baseChange A').map e.toLinearMap = G.N i) (x : F.detLine a)
    (v : F.detSubquotient hF) :
    detLineExtend hab hG
        (detLineBaseChangeEquiv e (fun i hi ↦ hN i (hi.trans hab))
            (fun i hi ↦ hinj i (hi.trans_le hab)) (1 ⊗ₜ x) ⊗ₜ
          detSubquotientBaseChangeEquiv e hinja (hN a hab) (hN b le_rfl) hF hG (1 ⊗ₜ v)) =
      detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ detLineExtend hab hF (x ⊗ₜ v)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨r, rfl⟩ := (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
      (F.ReducedSubquotient a a)).symm.surjective v
    rw [detSubquotientBaseChangeEquiv_apply,
      projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_of_subsingleton]
    simp only [detLineExtend_self_tmul, LinearEquiv.apply_symm_apply, tmul_smul,
      ← algebraMap_smul (A' ⧸ J) r, map_smul]
  | succ b hab ih =>
    obtain ⟨t, rfl⟩ := (detSubquotientEquiv hab b.le_succ hF).surjective v
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, tmul_add, ht, ht']
    | tmul u w =>
      rw [← detSubquotientEquiv_baseChange e hab b.le_succ hF hG hinja (hinj b b.lt_succ_self)
          (hN a (hab.trans b.le_succ)) (hN b b.le_succ) (hN (b + 1) le_rfl),
        detLineExtend_succ_tmul, detLineExtend_succ_tmul,
        ih _ _ (fun i hi ↦ hinj i (hi.trans b.lt_succ_self)) fun i hi ↦ hN i (hi.trans b.le_succ)]
      exact detLineSuccEquiv_baseChange e hinj hN _ u

/-- `Ideal.Filtration.detLineEquivDetSubquotient` commutes with base change. -/
theorem detLineEquivDetSubquotient_baseChange (hF : I • F.N 0 ≤ F.N h) (hG : J • G.N 0 ≤ G.N h)
    (hinj₀ : Function.Injective ((F.N 0).subtype.lTensor A'))
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i) (x : F.detLine h) :
    detLineEquivDetSubquotient hG (detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ x)) =
      detSubquotientBaseChangeEquiv e hinj₀ (hN 0 h.zero_le) (hN h le_rfl) hF hG
        (1 ⊗ₜ detLineEquivDetSubquotient hF x) := by
  obtain ⟨y, rfl⟩ := (detLineEquivDetSubquotient hF).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, detLineEquivDetSubquotient_symm_apply,
    ← detLineExtend_baseChange e h.zero_le hF hG hinj₀ hinj hN, ← LinearEquiv.eq_symm_apply,
    detLineEquivDetSubquotient_symm_apply, detLineBaseChangeEquiv_tmul_tprod, one_smul]
  exact congrArg (fun z ↦ detLineExtend h.zero_le hG (PiTensorProduct.tprod (A' ⧸ J) z ⊗ₜ _))
    (Subsingleton.elim _ _)

/-- `Ideal.Filtration.detLineEquivOfLe` commutes with base change. -/
theorem detLineEquivOfLe_baseChange (hab : a ≤ b) (hF : F.N a ≤ F.N b) (hG : G.N a ≤ G.N b)
    (hinj : ∀ i < b, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ b, ((F.N i).baseChange A').map e.toLinearMap = G.N i) (x : F.detLine a) :
    detLineEquivOfLe hab hG (detLineBaseChangeEquiv e (fun i hi ↦ hN i (hi.trans hab))
        (fun i hi ↦ hinj i (hi.trans_le hab)) (1 ⊗ₜ x)) =
      detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ detLineEquivOfLe hab hF x) := by
  obtain rfl | hlt := hab.eq_or_lt
  · simp
  have := subsingleton_reducedSubquotient hF
  have := subsingleton_reducedSubquotient hG
  rw [detLineEquivOfLe_apply, detLineEquivOfLe_apply,
    ← detLineExtend_baseChange e hab (Submodule.smul_le_right.trans hF)
      (Submodule.smul_le_right.trans hG) (hinj a hlt) hinj hN, detSubquotientBaseChangeEquiv_apply,
    projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_of_subsingleton,
    map_one (algebraMap (A ⧸ I) (A' ⧸ J))]

section Congr

variable {M₁ M₁' : Type*} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₁'] [Module A' M₁']
  {F₁ : I.Filtration M₁} [F₁.HasFiniteProjectiveGradedPieces] {G₁ : J.Filtration M₁'}
  [G₁.HasFiniteProjectiveGradedPieces]

/-- **Transport of the determinant of a subquotient along isomorphisms commutes with base change.**
-/
theorem projectiveDeterminantCongr_detSubquotientBaseChangeEquiv {i j k l : ℕ}
    (e₁ : A' ⊗[A] M₁ ≃ₗ[A'] M₁') (f : M ≃ₗ[A] M₁) (f' : M' ≃ₗ[A'] M₁')
    (hf : ∀ x, f' (e (1 ⊗ₜ x)) = e₁ (1 ⊗ₜ f x))
    (hinj : Function.Injective ((F.N i).subtype.lTensor A'))
    (hi : ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hj : ((F.N j).baseChange A').map e.toLinearMap = G.N j)
    (hinj₁ : Function.Injective ((F₁.N k).subtype.lTensor A'))
    (hk : ((F₁.N k).baseChange A').map e₁.toLinearMap = G₁.N k)
    (hl : ((F₁.N l).baseChange A').map e₁.toLinearMap = G₁.N l)
    (hF : I • F.N i ≤ F.N j) (hG : J • G.N i ≤ G.N j) (hF₁ : I • F₁.N k ≤ F₁.N l)
    (hG₁ : J • G₁.N k ≤ G₁.N l)
    (hik : (F.N i).map f.toLinearMap = F₁.N k) (hjl : (F.N j).map f.toLinearMap = F₁.N l)
    (hik' : (G.N i).map f'.toLinearMap = G₁.N k) (hjl' : (G.N j).map f'.toLinearMap = G₁.N l)
    (u : F.detSubquotient hF) :
    haveI := projective_reducedSubquotient hF
    haveI := projective_reducedSubquotient hG
    haveI := projective_reducedSubquotient hF₁
    haveI := projective_reducedSubquotient hG₁
    (reducedSubquotientCongr G G₁ f' hik' hjl').projectiveDeterminantCongr
        (detSubquotientBaseChangeEquiv e hinj hi hj hF hG (1 ⊗ₜ u)) =
      detSubquotientBaseChangeEquiv e₁ hinj₁ hk hl hF₁ hG₁
        (1 ⊗ₜ (reducedSubquotientCongr F F₁ f hik hjl).projectiveDeterminantCongr u) := by
  have := projective_reducedSubquotient hF
  have := projective_reducedSubquotient hG
  have := projective_reducedSubquotient hF₁
  have := projective_reducedSubquotient hG₁
  rw [detSubquotientBaseChangeEquiv_apply, detSubquotientBaseChangeEquiv_apply]
  exact projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_congr _ _ _ _
    (reducedSubquotientCongr_baseChange e e₁ f f' hf hinj hi hj hinj₁ hk hl hik hjl hik' hjl' 1) u

/-- **Transport along isomorphisms commutes with base change**: if `f : M ≃ M₁` carries the steps of
`F` to those of `F₁`, and `e`, `e₁` carry `f` to `f' : M' ≃ M₁'`, the transport of the determinant
line along `f'` is the base change of that along `f`. -/
theorem detLineCongr_baseChange (e₁ : A' ⊗[A] M₁ ≃ₗ[A'] M₁') (f : M ≃ₗ[A] M₁)
    (f' : M' ≃ₗ[A'] M₁') (hf : ∀ x, f' (e (1 ⊗ₜ x)) = e₁ (1 ⊗ₜ f x))
    (hF : ∀ i ≤ h, (F.N i).map f.toLinearMap = F₁.N i)
    (hG : ∀ i ≤ h, (G.N i).map f'.toLinearMap = G₁.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj₁ : ∀ i < h, Function.Injective ((F₁.N i).subtype.lTensor A'))
    (hN₁ : ∀ i ≤ h, ((F₁.N i).baseChange A').map e₁.toLinearMap = G₁.N i) (x : F.detLine h) :
    detLineCongr f' hG (detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ x)) =
      detLineBaseChangeEquiv e₁ hN₁ hinj₁ (1 ⊗ₜ detLineCongr f hF x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | smul_tprod r x =>
    simp only [tmul_smul, ← algebraMap_smul (A' ⧸ J) r, map_smul, detLineCongr_tprod,
      detLineBaseChangeEquiv_tmul_tprod, one_smul]
    exact congrArg (algebraMap (A ⧸ I) (A' ⧸ J) r • PiTensorProduct.tprod (A' ⧸ J) ·) <|
      funext fun i ↦ projectiveDeterminantCongr_detSubquotientBaseChangeEquiv e e₁ f f' hf
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x i)

end Congr

section Comparison

variable {F₁ : I.Filtration M} [F₁.HasFiniteProjectiveGradedPieces] {G₁ : J.Filtration M'}
  [G₁.HasFiniteProjectiveGradedPieces]

/-- **Refinement commutes with base change**: if `F` is refined by `F₁` along `s`, and `G`, `G₁` are
filtrations by the `A'`-spans of the steps of `F`, `F₁`, then `Ideal.Filtration.detLineRefine` for
`G` and `G₁` is the base change of that for `F` and `F₁`. -/
theorem detLineRefine_baseChange {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hF : ∀ i ≤ h, F.N i = F₁.N (s i)) (hG : ∀ i ≤ h, G.N i = G₁.N (s i))
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj₁ : ∀ i < s h, Function.Injective ((F₁.N i).subtype.lTensor A'))
    (hN₁ : ∀ i ≤ s h, ((F₁.N i).baseChange A').map e.toLinearMap = G₁.N i)
    (x : F₁.detLine (s 0)) (y : F.detLine h) :
    have h₀ : s 0 ≤ s h := monotoneOn_of_le_succ Set.ordConnected_Iic (fun i _ _ hi ↦ hs i hi)
      (Set.mem_Iic.2 h.zero_le) Set.self_mem_Iic h.zero_le
    detLineRefine hs hG
        (detLineBaseChangeEquiv e (fun i hi ↦ hN₁ i (hi.trans h₀))
            (fun i hi ↦ hinj₁ i (hi.trans_le h₀)) (1 ⊗ₜ x) ⊗ₜ
          detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ y)) =
      detLineBaseChangeEquiv e hN₁ hinj₁ (1 ⊗ₜ detLineRefine hs hF (x ⊗ₜ y)) := by
  intro h₀
  induction h with
  | zero =>
    obtain ⟨r, rfl⟩ := (PiTensorProduct.isEmptyEquiv (R := A ⧸ I) (Fin 0)).symm.surjective y
    rw [detLineRefine_zero_tmul, detLineRefine_zero_tmul, LinearEquiv.apply_symm_apply]
    simp only [PiTensorProduct.isEmptyEquiv_symm_apply, tmul_smul, ← algebraMap_smul (A' ⧸ J) r,
      map_smul, detLineBaseChangeEquiv_tmul_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod,
      one_smul, smul_eq_mul, mul_one]
  | succ h ih =>
    have hh : s h ≤ s (h + 1) := hs h h.lt_succ_self
    have hG' := smul_N_le_of_refinement (hG h h.le_succ) (hG (h + 1) le_rfl)
    have hinjh : Function.Injective ((F₁.N (s h)).subtype.lTensor A') :=
      hF h h.le_succ ▸ hinj h h.lt_succ_self
    obtain ⟨t, rfl⟩ := (F.detLineSuccEquiv h).surjective y
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, tmul_add, ht, ht']
    | tmul y u =>
      rw [← detLineSuccEquiv_baseChange e hinj hN, detLineRefine_succ_tmul, detLineRefine_succ_tmul]
      -- Combine the first `h` steps, `hy`, and the last factor, `hu`, by extending the line.
      have hy := ih (fun i hi ↦ hs i (hi.trans h.lt_succ_self))
        (fun i hi ↦ hF i (hi.trans h.le_succ)) (fun i hi ↦ hG i (hi.trans h.le_succ))
        (fun i hi ↦ hinj i (hi.trans h.lt_succ_self)) (fun i hi ↦ hN i (hi.trans h.le_succ))
        (fun i hi ↦ hinj₁ i (hi.trans_le hh)) (fun i hi ↦ hN₁ i (hi.trans hh)) y
      have hu := projectiveDeterminantCongr_detSubquotientBaseChangeEquiv e e (.refl A M)
        (.refl A' M') (fun _ ↦ rfl) (hinj h h.lt_succ_self) (hN h h.le_succ) (hN (h + 1) le_rfl)
        hinjh (hN₁ _ hh) (hN₁ _ le_rfl) (F.smul_le h) (G.smul_le h)
        (smul_N_le_of_refinement (hF h h.le_succ) (hF (h + 1) le_rfl)) hG'
        (by simpa using hF h h.le_succ) (by simpa using hF (h + 1) le_rfl)
        (by simpa using hG h h.le_succ) (by simpa using hG (h + 1) le_rfl) u
      exact (congrArg₂ (fun p q ↦ detLineExtend (F := G₁) hh hG' (p ⊗ₜ q)) hy hu).trans
        (detLineExtend_baseChange e hh _ _ hinjh hinj₁ hN₁ _ _)

/-- `Ideal.Filtration.detLineRefineOfEqZero` commutes with base change. -/
theorem detLineRefineOfEqZero_baseChange {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hF : ∀ i ≤ h, F.N i = F₁.N (s i)) (hG : ∀ i ≤ h, G.N i = G₁.N (s i)) (h₀ : s 0 = 0)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj₁ : ∀ i < s h, Function.Injective ((F₁.N i).subtype.lTensor A'))
    (hN₁ : ∀ i ≤ s h, ((F₁.N i).baseChange A').map e.toLinearMap = G₁.N i) (x : F.detLine h) :
    detLineRefineOfEqZero hs hG h₀ (detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ x)) =
      detLineBaseChangeEquiv e hN₁ hinj₁ (1 ⊗ₜ detLineRefineOfEqZero hs hF h₀ x) := by
  have : IsEmpty (Fin (s 0)) := by rw [h₀]; infer_instance
  rw [detLineRefineOfEqZero_apply, detLineRefineOfEqZero_apply,
    ← detLineRefine_baseChange e hs hF hG hinj hN hinj₁ hN₁, detLineBaseChangeEquiv_tmul_tprod,
    one_smul]
  exact congrArg (fun z ↦ detLineRefine hs hG (PiTensorProduct.tprod (A' ⧸ J) z ⊗ₜ _))
    (Subsingleton.elim _ _)

/-- **Independence of the filtration commutes with base change**: the comparison
`Ideal.Filtration.detLineEquivOfSmulLe` of the determinant lines of `G` and `G₁` is the base change
of that of `F` and `F₁`. -/
theorem detLineEquivOfSmulLe_baseChange (hF₀ : F.N 0 = F₁.N 0) (hF : F.N h = F₁.N k)
    (hFI : I • F.N 0 ≤ F.N h) (hG₀ : G.N 0 = G₁.N 0) (hG : G.N h = G₁.N k)
    (hGJ : J • G.N 0 ≤ G.N h)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj₁ : ∀ i < k, Function.Injective ((F₁.N i).subtype.lTensor A'))
    (hN₁ : ∀ i ≤ k, ((F₁.N i).baseChange A').map e.toLinearMap = G₁.N i) (x : F.detLine h) :
    detLineEquivOfSmulLe hG₀ hG hGJ (detLineBaseChangeEquiv e hN hinj (1 ⊗ₜ x)) =
      detLineBaseChangeEquiv e hN₁ hinj₁ (1 ⊗ₜ detLineEquivOfSmulLe hF₀ hF hFI x) := by
  obtain ⟨rfl, rfl⟩ | hinj₀ :
      (h = 0 ∧ k = 0) ∨ Function.Injective ((F.N 0).subtype.lTensor A') := by
    obtain rfl | hh := h.eq_zero_or_pos
    · obtain rfl | hk := k.eq_zero_or_pos
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (hF₀ ▸ hinj₁ 0 hk)
    · exact .inr (hinj 0 hh)
  · -- For no steps, `F₁` refines `F`, and the comparison is invariance under refinement.
    have := detLineRefineOfEqZero_baseChange e (s := fun i ↦ i) (h := 0) (F₁ := F₁) (G₁ := G₁)
      (by simp) (by simpa using hF₀) (by simpa using hG₀) rfl hinj hN hinj₁ hN₁ x
    rwa [detLineRefineOfEqZero_eq_detLineEquivOfSmulLe _ _ _ hFI,
      detLineRefineOfEqZero_eq_detLineEquivOfSmulLe _ _ _ hGJ] at this
  have hFI₁ : I • F₁.N 0 ≤ F₁.N k := by rwa [← hF₀, ← hF]
  have hGJ₁ : J • G₁.N 0 ≤ G₁.N k := by rwa [← hG₀, ← hG]
  -- Compare the two sides in the determinant of `N 0 / N k` of `G₁`.
  apply (detLineEquivDetSubquotient hGJ₁).injective
  rw [detLineEquivDetSubquotient_baseChange e hFI₁ hGJ₁ (hF₀ ▸ hinj₀) hinj₁ hN₁,
    detLineEquivOfSmulLe_apply, detLineEquivOfSmulLe_apply,
    detLineEquivDetSubquotient_detLineExtend_zero_tmul,
    detLineEquivDetSubquotient_detLineExtend_zero_tmul, PiTensorProduct.isEmptyEquiv_apply_tprod,
    PiTensorProduct.isEmptyEquiv_apply_tprod, one_smul, one_smul,
    detLineEquivDetSubquotient_baseChange e hFI hGJ hinj₀ hinj hN]
  exact projectiveDeterminantCongr_detSubquotientBaseChangeEquiv e e (.refl A M) (.refl A' M')
    (fun _ ↦ rfl) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Comparison

end Ideal.Filtration
