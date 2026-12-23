/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.ShortExact
public import TauCeti.LinearAlgebra.PiTensorProduct.BaseChange
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin
public import TauCeti.RingTheory.Filtration.ReducedSubquotient
public import TauCeti.RingTheory.PicardGroup.TensorPower

/-!
# The determinant line of a filtration

Let `A` be a commutative ring with an ideal `I`, and let `N 0 ⊇ N 1 ⊇ ⋯` be an `I`-filtration of an
`A`-module `M` (`Ideal.Filtration`), where `N 0` need not be `M`, so that `I • N i ≤ N (i + 1)` and
each graded piece `N i ⧸ N (i + 1)` is an `A ⧸ I`-module. When the graded pieces are finite
projective over `A ⧸ I` (`Ideal.Filtration.HasFiniteProjectiveGradedPieces`), this file defines the
determinant line of the first `h` steps,

`⨂ i < h, det (N i ⧸ N (i + 1))`,

an invertible `A ⧸ I`-module (`Ideal.Filtration.detLine`), and shows how it depends on the
filtration.

The basic fact is that the graded pieces between two steps `a ≤ b` can be merged when `I` kills
`N a / N b`. In that case `N a / N b` is an iterated extension of finite projective modules, so it
is finite projective, and by multiplicativity of determinants in short exact sequences the line of
`b` steps is the line of `a` steps tensored with `det (N a / N b)`
(`Ideal.Filtration.detLineExtend`). It follows that

* the line does not change when the filtration is refined (`Ideal.Filtration.detLineRefine`): it can
  be computed from any refinement with finite projective graded pieces, for instance from one whose
  graded pieces have rank at most one, when such a refinement exists;
* if `I • N 0 ≤ N h`, the line of `h` steps is `det (N 0 / N h)`, so it depends only on the two ends
  of the filtration (`Ideal.Filtration.detLineEquivDetSubquotient`,
  `Ideal.Filtration.detLineEquivOfSmulLe`).

If `I` does not kill `N 0 / N h`, this quotient has no determinant over `A ⧸ I`, and the line has to
be computed from the filtration.

## Implementation notes

The subquotients `N a / N b` are taken over `A ⧸ I` through `Ideal.Filtration.ReducedSubquotient`.

Two orders of the factors occur. In `Ideal.Filtration.detSubquotientEquiv` the determinant of the
submodule `N b / N c` comes before that of the quotient `N a / N b`, following
`TauCeti.projectiveDeterminantShortExactEquiv`. The determinant line lists the graded pieces in the
order of the filtration, starting with the quotient `N 0 / N 1`, so in
`Ideal.Filtration.detLineSuccEquiv`, `Ideal.Filtration.detLineExtend` and
`Ideal.Filtration.detLineRefine` the factor of the quotient comes first. The construction of
`Ideal.Filtration.detLineExtend` passes from one order to the other by `TensorProduct.comm`, without
a sign.

## Main definitions

* `Ideal.Filtration.detSubquotient`, `Ideal.Filtration.detSubquotientEquiv`: the determinant of
  `N a / N b` when `I • N a ≤ N b`, and its multiplicativity.
* `Ideal.Filtration.detLine`: the determinant line of the first `h` steps.
* `Ideal.Filtration.detLineExtend`: the line of `b` steps from that of `a` steps.
* `Ideal.Filtration.detLineEquivDetSubquotient`: the line of `h` steps is the determinant of
  `N 0 / N h` when `I • N 0 ≤ N h`.
* `Ideal.Filtration.detLineEquivOfLe`: steps in which the filtration is constant do not change the
  line.
* `Ideal.Filtration.detLineCongr`: transport along an isomorphism of modules.
* `Ideal.Filtration.detLineRefine`, `Ideal.Filtration.detLineRefineOfEqZero`: invariance under
  refinement.
* `Ideal.Filtration.detLineEquivOfSmulLe`: independence of the filtration when `I • N 0 ≤ N h`.
* `Ideal.Filtration.detLineBaseChangeEquiv`: base change of the determinant line.

## Main results

* `Ideal.Filtration.coe_detSubquotientEquiv_tmul`: the formula `u ⊗ v ↦ u ∧ y`, for any lift `y`
  of `v`, for the multiplicativity of determinants of subquotients.
* `Ideal.Filtration.detLineExtend_self_tmul`, `Ideal.Filtration.detLineExtend_succ_tmul`: the
  recursion that computes `Ideal.Filtration.detLineExtend`.
* `Ideal.Filtration.detLineEquivDetSubquotient_detLineSuccEquiv_tmul`,
  `Ideal.Filtration.detLineEquivDetSubquotient_one_tprod`: the recursion that computes
  `Ideal.Filtration.detLineEquivDetSubquotient`, and its value for one step.
* `Ideal.Filtration.detLineRefine_zero_tmul`, `Ideal.Filtration.detLineRefine_succ_tmul`: the
  recursion that computes `Ideal.Filtration.detLineRefine`.
* `Ideal.Filtration.detLineEquivOfSmulLe_refl`, `Ideal.Filtration.detLineEquivOfSmulLe_symm`,
  `Ideal.Filtration.detLineEquivOfSmulLe_trans`: the comparisons of the lines of filtrations with
  the same ends satisfy the cocycle condition.
* `Ideal.Filtration.detLineBaseChangeEquiv_self`, `Ideal.Filtration.detLineBaseChangeEquiv_trans`:
  base change of the determinant line along the identity and along a tower of algebras.

## References

* F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves I:
  Preliminaries on "det" and "Div"*, Math. Scand. 39 (1976), Chapter I.
* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 6.11 and 8.8.
-/

public section

open Module TauCeti TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {F : I.Filtration M} {a b c : ℕ} [F.HasFiniteProjectiveGradedPieces]

/-! ### Determinants of subquotients -/

variable (F) in
/-- The determinant line over `A ⧸ I` of the subquotient `N a / N b`, when `I • N a ≤ N b`. -/
noncomputable abbrev detSubquotient (h : I • F.N a ≤ F.N b) :
    Submodule (A ⧸ I) (ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a b)) :=
  haveI := projective_reducedSubquotient h
  projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a b)

/-- For `a ≤ b ≤ c` with `I • N a ≤ N c`, the determinant of `N a / N c` is the tensor product of
the determinants of its submodule `N b / N c` and of its quotient `N a / N b`. -/
noncomputable def detSubquotientEquiv (hab : a ≤ b) (hbc : b ≤ c) (h : I • F.N a ≤ F.N c) :
    F.detSubquotient ((smul_mono_right I (F.antitone hab)).trans h) ⊗[A ⧸ I]
        F.detSubquotient (h.trans (F.antitone hbc)) ≃ₗ[A ⧸ I]
      F.detSubquotient h :=
  haveI := projective_reducedSubquotient ((smul_mono_right I (F.antitone hab)).trans h)
  haveI := projective_reducedSubquotient (h.trans (F.antitone hbc))
  haveI := projective_reducedSubquotient h
  projectiveDeterminantShortExactEquiv (reducedSubquotientInclusion_injective hab h)
    (exact_reducedSubquotientInclusion_projection hab hbc)
    (reducedSubquotientProjection_surjective a hbc)

/-- The determinant isomorphism of `0 → N b / N c → N a / N c → N a / N b → 0` sends `u ⊗ v` to
`u ∧ y`, for every lift `y` of `v` to the exterior algebra of `N a / N c`. -/
theorem coe_detSubquotientEquiv_tmul (hab : a ≤ b) (hbc : b ≤ c) (h : I • F.N a ≤ F.N c)
    (u : F.detSubquotient ((smul_mono_right I (F.antitone hab)).trans h))
    (v : F.detSubquotient (h.trans (F.antitone hbc)))
    {y : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a c)}
    (hy : ExteriorAlgebra.map (F.reducedSubquotientProjection a hbc) y = v) :
    (detSubquotientEquiv hab hbc h (u ⊗ₜ v) : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a c)) =
      ExteriorAlgebra.map (F.reducedSubquotientInclusion hab c) u * y :=
  haveI := projective_reducedSubquotient ((smul_mono_right I (F.antitone hab)).trans h)
  haveI := projective_reducedSubquotient (h.trans (F.antitone hbc))
  haveI := projective_reducedSubquotient h
  coe_projectiveDeterminantShortExactEquiv_tmul _ _ _ u v hy

/-! ### The determinant line -/

variable (F) in
/-- The determinant line of the first `h` steps of a filtration with finite projective graded
pieces: the tensor product over `A ⧸ I` of the determinants of `N i ⧸ N (i + 1)` for `i < h`. -/
noncomputable abbrev detLine (h : ℕ) : Type _ :=
  ⨂[A ⧸ I] i : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))

variable (F) in
/-- The determinant line of `h + 1` steps is that of the first `h` steps tensored with the
determinant of the last graded piece. -/
noncomputable def detLineSuccEquiv (h : ℕ) :
    F.detLine h ⊗[A ⧸ I] F.detSubquotient (F.smul_le h) ≃ₗ[A ⧸ I] F.detLine (h + 1) :=
  PiTensorProduct.finSnocEquiv (A ⧸ I)
    fun i : Fin (h + 1) ↦ projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))

/-- The line of `h + 1` steps is obtained from that of `h` steps by appending the last factor to a
pure tensor. This is not a `simp` lemma, as the recursions below are stated for
`F.detLineSuccEquiv h (x ⊗ₜ u)`. -/
theorem detLineSuccEquiv_tprod_tmul (h : ℕ)
    (x : ∀ i : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1)))
    (u : F.detSubquotient (F.smul_le h)) :
    F.detLineSuccEquiv h (PiTensorProduct.tprod (A ⧸ I) x ⊗ₜ u) =
      PiTensorProduct.tprod (A ⧸ I) (Fin.snoc (α := fun i : Fin (h + 1) ↦
        projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) x u) :=
  PiTensorProduct.finSnocEquiv_tmul (A ⧸ I)
    (fun i : Fin (h + 1) ↦ projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) x u

/-- The inverse of `Ideal.Filtration.detLineSuccEquiv` splits off the last factor of a pure
tensor. -/
@[simp]
theorem detLineSuccEquiv_symm_tprod (h : ℕ)
    (x : ∀ i : Fin (h + 1), projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) :
    (F.detLineSuccEquiv h).symm (PiTensorProduct.tprod (A ⧸ I) x) =
      PiTensorProduct.tprod (A ⧸ I) (fun i : Fin h ↦ x i.castSucc) ⊗ₜ x (Fin.last h) :=
  PiTensorProduct.finSnocEquiv_symm_tprod (A ⧸ I)
    (fun i : Fin (h + 1) ↦ projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) x

/-- For `a ≤ b` with `I • N a ≤ N b`, the determinant line of `b` steps is that of the first `a`
steps tensored with the determinant of `N a / N b`. -/
noncomputable def detLineExtend (hab : a ≤ b) :
    ∀ h : I • F.N a ≤ F.N b,
      F.detLine a ⊗[A ⧸ I] F.detSubquotient h ≃ₗ[A ⧸ I] F.detLine b :=
  Nat.leRec (motive := fun b _ ↦ ∀ h : I • F.N a ≤ F.N b,
      F.detLine a ⊗[A ⧸ I] F.detSubquotient h ≃ₗ[A ⧸ I] F.detLine b)
    (fun _ ↦ (projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient a a)).lTensor
      (F.detLine a) ≪≫ₗ TensorProduct.rid (A ⧸ I) (F.detLine a))
    (fun b hab ih h ↦
      (detSubquotientEquiv hab b.le_succ h).symm.lTensor (F.detLine a) ≪≫ₗ
        (TensorProduct.comm (A ⧸ I) _ _).lTensor (F.detLine a) ≪≫ₗ
        (TensorProduct.assoc (A ⧸ I) _ _ _).symm ≪≫ₗ
        (ih (h.trans (F.mono b))).rTensor _ ≪≫ₗ F.detLineSuccEquiv b)
    hab

/-- Extending the line of `a` steps by the determinant of `N a / N a = 0` multiplies by the scalar
corresponding to `y`. -/
@[simp]
theorem detLineExtend_self_tmul (x : F.detLine a)
    (y : F.detSubquotient (a := a) (b := a) Submodule.smul_le_right) :
    detLineExtend (F := F) le_rfl Submodule.smul_le_right (x ⊗ₜ y) =
      projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient a a) y • x := by
  rw [detLineExtend, Nat.leRec_self]
  simp

/-- The recursion for `Ideal.Filtration.detLineExtend`: for `u` in the determinant of the submodule
`N b / N (b + 1)` and `v` in that of the quotient `N a / N b`, extend `x` by `v` to `b` steps and
then append the factor `u`. -/
@[simp]
theorem detLineExtend_succ_tmul (hab : a ≤ b) (h : I • F.N a ≤ F.N (b + 1)) (x : F.detLine a)
    (u : F.detSubquotient (F.smul_le b))
    (v : F.detSubquotient (h.trans (F.mono b))) :
    detLineExtend (hab.trans b.le_succ) h (x ⊗ₜ detSubquotientEquiv hab b.le_succ h (u ⊗ₜ v)) =
      F.detLineSuccEquiv b (detLineExtend hab (h.trans (F.mono b)) (x ⊗ₜ v) ⊗ₜ u) := by
  rw [detLineExtend, Nat.leRec_succ _ _ hab]
  simp [detLineExtend]

/-! ### Trivialisation when `I • N 0 ≤ N h` -/

/-- If `I • N 0 ≤ N h`, the determinant line of `h` steps is the determinant of `N 0 / N h`. In
particular it depends only on `N 0` and `N h`, not on the steps between them. -/
noncomputable def detLineEquivDetSubquotient {h : ℕ} (hh : I • F.N 0 ≤ F.N h) :
    F.detLine h ≃ₗ[A ⧸ I] F.detSubquotient hh :=
  (detLineExtend h.zero_le hh).symm ≪≫ₗ
    (PiTensorProduct.isEmptyEquiv (Fin 0)).rTensor _ ≪≫ₗ TensorProduct.lid (A ⧸ I) _

/-- The inverse of `Ideal.Filtration.detLineEquivDetSubquotient` extends the empty tensor by an
element of the determinant of `N 0 / N h`. -/
@[simp]
theorem detLineEquivDetSubquotient_symm_apply {h : ℕ} (hh : I • F.N 0 ≤ F.N h)
    (y : F.detSubquotient hh) :
    (detLineEquivDetSubquotient hh).symm y =
      detLineExtend h.zero_le hh (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ y) := by
  simp [detLineEquivDetSubquotient]

/-- `Ideal.Filtration.detLineEquivDetSubquotient` recovers `y` from the extension of the empty
tensor by `y`, and multiplies by the scalar corresponding to a general `x` in the line of no
steps. -/
@[simp]
theorem detLineEquivDetSubquotient_detLineExtend_tmul {h : ℕ} (hh : I • F.N 0 ≤ F.N h)
    (x : F.detLine 0) (y : F.detSubquotient hh) :
    detLineEquivDetSubquotient hh (detLineExtend h.zero_le hh (x ⊗ₜ y)) =
      PiTensorProduct.isEmptyEquiv (Fin 0) x • y := by
  simp [detLineEquivDetSubquotient]

/-- The recursion for `Ideal.Filtration.detLineEquivDetSubquotient`: the factor `u` of the last
graded piece `N h / N (h + 1)` is multiplied with the value on the first `h` steps, which lies in
the determinant of the quotient `N 0 / N h`. -/
@[simp]
theorem detLineEquivDetSubquotient_detLineSuccEquiv_tmul {h : ℕ} (hh : I • F.N 0 ≤ F.N (h + 1))
    (x : F.detLine h) (u : F.detSubquotient (F.smul_le h)) :
    detLineEquivDetSubquotient hh (F.detLineSuccEquiv h (x ⊗ₜ u)) =
      detSubquotientEquiv h.zero_le h.le_succ hh
        (u ⊗ₜ detLineEquivDetSubquotient (hh.trans (F.mono h)) x) := by
  rw [← LinearEquiv.eq_symm_apply, detLineEquivDetSubquotient_symm_apply, detLineExtend_succ_tmul,
    ← detLineEquivDetSubquotient_symm_apply, LinearEquiv.symm_apply_apply]

/-- For one step, `Ideal.Filtration.detLineEquivDetSubquotient` returns the only factor. -/
@[simp]
theorem detLineEquivDetSubquotient_one_tprod
    (x : ∀ i : Fin 1, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) :
    detLineEquivDetSubquotient (F.smul_le 0) (PiTensorProduct.tprod (A ⧸ I) x) = x 0 := by
  have hx : PiTensorProduct.tprod (A ⧸ I) x =
      F.detLineSuccEquiv 0 (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ x 0) := by
    rw [← LinearEquiv.symm_apply_eq, detLineSuccEquiv_symm_tprod]
    exact congrArg (fun y ↦ PiTensorProduct.tprod (A ⧸ I) y ⊗ₜ x 0) (Subsingleton.elim _ _)
  -- The empty tensor corresponds to the generator `1` of the determinant of `N 0 / N 0 = 0`.
  have h₁ : detLineEquivDetSubquotient (F := F) (h := 0) Submodule.smul_le_right
      (PiTensorProduct.tprod (A ⧸ I) isEmptyElim) =
        (projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient 0 0)).symm 1 := by
    rw [← LinearEquiv.eq_symm_apply, detLineEquivDetSubquotient_symm_apply, detLineExtend_self_tmul,
      LinearEquiv.apply_symm_apply, one_smul]
  rw [hx, detLineEquivDetSubquotient_detLineSuccEquiv_tmul]
  refine Subtype.ext ?_
  rw [coe_detSubquotientEquiv_tmul _ _ _ _ _ (y := 1) (by simp [h₁])]
  simp

/-- If `N a ≤ N b` for some `b ≥ a`, so that the filtration is constant from step `a` to step `b`,
the determinant line of `a` steps is that of `b` steps. -/
noncomputable def detLineEquivOfLe (hab : a ≤ b) (h : F.N a ≤ F.N b) :
    F.detLine a ≃ₗ[A ⧸ I] F.detLine b :=
  haveI := subsingleton_reducedSubquotient h
  (TensorProduct.rid (A ⧸ I) _).symm ≪≫ₗ
    (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
      (F.ReducedSubquotient a b)).symm.lTensor (F.detLine a) ≪≫ₗ
    detLineExtend hab (Submodule.smul_le_right.trans h)

/-- `Ideal.Filtration.detLineEquivOfLe` extends the line of `a` steps by the generator of the
determinant of the zero module `N a / N b`. -/
@[simp]
theorem detLineEquivOfLe_apply (hab : a ≤ b) (h : F.N a ≤ F.N b) (x : F.detLine a) :
    haveI := subsingleton_reducedSubquotient h
    detLineEquivOfLe hab h x = detLineExtend hab (Submodule.smul_le_right.trans h)
      (x ⊗ₜ (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
        (F.ReducedSubquotient a b)).symm 1) := by
  simp [detLineEquivOfLe]

/-! ### Transport along isomorphisms of modules -/

section Congr

variable {M' M'' : Type*} [AddCommGroup M'] [Module A M'] [AddCommGroup M''] [Module A M'']
  {G : I.Filtration M'} [G.HasFiniteProjectiveGradedPieces] {H : I.Filtration M''}
  [H.HasFiniteProjectiveGradedPieces] {h : ℕ}

/-- An isomorphism `e : M ≃ M'` that carries the steps of `F` up to step `h` onto those of `G`
identifies the determinant lines of `h` steps. -/
noncomputable def detLineCongr (e : M ≃ₗ[A] M')
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) : F.detLine h ≃ₗ[A ⧸ I] G.detLine h :=
  PiTensorProduct.congr fun i : Fin h ↦
    (reducedSubquotientCongr F G e (hG i i.isLt.le) (hG (i + 1) i.isLt)).projectiveDeterminantCongr

/-- Transport of the determinant line along `e` acts factorwise, by the determinants of the
isomorphisms of graded pieces induced by `e`. -/
@[simp]
theorem detLineCongr_tprod (e : M ≃ₗ[A] M') (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i)
    (x : ∀ i : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) :
    detLineCongr e hG (PiTensorProduct.tprod (A ⧸ I) x) =
      PiTensorProduct.tprod (A ⧸ I) fun i : Fin h ↦
        (reducedSubquotientCongr F G e (hG i i.isLt.le)
          (hG (i + 1) i.isLt)).projectiveDeterminantCongr (x i) := by
  simp [detLineCongr]

/-- Transport of the determinant line along the identity is the identity. -/
@[simp]
theorem detLineCongr_refl
    (hF : ∀ i ≤ h, (F.N i).map (LinearEquiv.refl A M).toLinearMap = F.N i) :
    detLineCongr (.refl A M) hF = .refl (A ⧸ I) (F.detLine h) := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_))
  simp

/-- The inverse of transport of the determinant line is transport along the inverse. -/
@[simp]
theorem detLineCongr_symm (e : M ≃ₗ[A] M') (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) :
    (detLineCongr e hG).symm =
      detLineCongr e.symm fun i hi ↦ (Submodule.map_symm_eq_iff e).2 (hG i hi) := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_))
  simp [detLineCongr]

/-- Transport of the determinant line along a composite is the composite of the transports. -/
theorem detLineCongr_trans (e : M ≃ₗ[A] M') (e' : M' ≃ₗ[A] M'')
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i)
    (hH : ∀ i ≤ h, (G.N i).map e'.toLinearMap = H.N i) :
    detLineCongr e hG ≪≫ₗ detLineCongr e' hH =
      detLineCongr (e ≪≫ₗ e') fun i hi ↦ by
        rw [LinearEquiv.coe_trans, Submodule.map_comp, hG i hi, hH i hi] := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_))
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, detLineCongr_tprod]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [← reducedSubquotientCongr_trans e e' (hG i i.isLt.le) (hG (i + 1) i.isLt)
    (hH i i.isLt.le) (hH (i + 1) i.isLt), LinearEquiv.projectiveDeterminantCongr_trans,
    LinearEquiv.trans_apply]

end Congr

/-! ### Refinement -/

section Refinement

variable {G : I.Filtration M} [G.HasFiniteProjectiveGradedPieces] {s : ℕ → ℕ}

/-- The inductive step of `Ideal.Filtration.detLineRefine`. -/
private noncomputable def detLineRefineSucc {h : ℕ} (hs : s h ≤ s (h + 1))
    (hF : F.N h = G.N (s h)) (hF' : F.N (h + 1) = G.N (s (h + 1)))
    (e : G.detLine (s 0) ⊗[A ⧸ I] F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h)) :
    G.detLine (s 0) ⊗[A ⧸ I] F.detLine (h + 1) ≃ₗ[A ⧸ I] G.detLine (s (h + 1)) :=
  have hI := smul_N_le_of_refinement hF hF'
  haveI := projective_reducedSubquotient hI
  (F.detLineSuccEquiv h).symm.lTensor (G.detLine (s 0)) ≪≫ₗ
    (TensorProduct.assoc (A ⧸ I) (G.detLine (s 0)) (F.detLine h)
      (F.detSubquotient (F.smul_le h))).symm ≪≫ₗ
    TensorProduct.congr e
      (reducedSubquotientCongr F G (.refl A M) (by simpa using hF)
        (by simpa using hF')).projectiveDeterminantCongr ≪≫ₗ
    detLineExtend hs hI

/-- **The determinant line is invariant under refinement.** If the first `h` steps of `F` are the
steps `s 0 ≤ s 1 ≤ ⋯ ≤ s h` of `G`, the determinant line of the first `s h` steps of `G` is that of
the first `s 0` steps of `G` tensored with that of the first `h` steps of `F`. -/
noncomputable def detLineRefine {h : ℕ} : ∀ (_ : ∀ i < h, s i ≤ s (i + 1))
    (_ : ∀ i ≤ h, F.N i = G.N (s i)),
    G.detLine (s 0) ⊗[A ⧸ I] F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h) :=
  Nat.rec (motive := fun h ↦ ∀ (_ : ∀ i < h, s i ≤ s (i + 1)) (_ : ∀ i ≤ h, F.N i = G.N (s i)),
      G.detLine (s 0) ⊗[A ⧸ I] F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h))
    (fun _ _ ↦ (PiTensorProduct.isEmptyEquiv (Fin 0)).lTensor (G.detLine (s 0)) ≪≫ₗ
      TensorProduct.rid (A ⧸ I) (G.detLine (s 0)))
    (fun h e hs hF ↦ detLineRefineSucc (hs h h.lt_succ_self) (hF h h.le_succ) (hF (h + 1) le_rfl)
      (e (fun i hi ↦ hs i (hi.trans h.lt_succ_self)) fun i hi ↦ hF i (hi.trans h.le_succ))) h

/-- For no steps of `F`, refinement multiplies by the scalar corresponding to `y`. -/
@[simp]
theorem detLineRefine_zero_tmul (hs : ∀ i < 0, s i ≤ s (i + 1)) (hF : ∀ i ≤ 0, F.N i = G.N (s i))
    (x : G.detLine (s 0)) (y : F.detLine 0) :
    detLineRefine hs hF (x ⊗ₜ y) = PiTensorProduct.isEmptyEquiv (Fin 0) y • x := by
  simp [detLineRefine]

/-- The recursion for `Ideal.Filtration.detLineRefine`: the factor `u` of the last graded piece
`N h / N (h + 1)` of `F`, read in the subquotient `N (s h) / N (s (h + 1))` of `G`, extends the line
of the first `s h` steps of `G`. -/
@[simp]
theorem detLineRefine_succ_tmul {h : ℕ} (hs : ∀ i < h + 1, s i ≤ s (i + 1))
    (hF : ∀ i ≤ h + 1, F.N i = G.N (s i)) (x : G.detLine (s 0)) (y : F.detLine h)
    (u : F.detSubquotient (F.smul_le h)) :
    haveI := projective_reducedSubquotient
      (smul_N_le_of_refinement (hF h h.le_succ) (hF (h + 1) le_rfl))
    detLineRefine hs hF (x ⊗ₜ F.detLineSuccEquiv h (y ⊗ₜ u)) =
      detLineExtend (hs h h.lt_succ_self)
        (smul_N_le_of_refinement (hF h h.le_succ) (hF (h + 1) le_rfl))
        (detLineRefine (fun i hi ↦ hs i (hi.trans h.lt_succ_self))
            (fun i hi ↦ hF i (hi.trans h.le_succ)) (x ⊗ₜ y) ⊗ₜ
          (reducedSubquotientCongr F G (.refl A M) (by simpa using hF h h.le_succ)
            (by simpa using hF (h + 1) le_rfl)).projectiveDeterminantCongr u) := by
  simp [detLineRefine, detLineRefineSucc]

/-- If the first `h` steps of `F` are the steps `0 = s 0 ≤ s 1 ≤ ⋯ ≤ s h` of `G`, the determinant
line of the first `h` steps of `F` is that of the first `s h` steps of `G`. -/
noncomputable def detLineRefineOfEqZero {h : ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hF : ∀ i ≤ h, F.N i = G.N (s i)) (h₀ : s 0 = 0) : F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h) :=
  haveI : IsEmpty (Fin (s 0)) := by rw [h₀]; infer_instance
  (TensorProduct.lid (A ⧸ I) _).symm ≪≫ₗ
    (PiTensorProduct.isEmptyEquiv (Fin (s 0))).symm.rTensor _ ≪≫ₗ detLineRefine hs hF

/-- `Ideal.Filtration.detLineRefineOfEqZero` is `Ideal.Filtration.detLineRefine` applied to the
empty tensor in the line of the first `s 0 = 0` steps of `G`. -/
@[simp]
theorem detLineRefineOfEqZero_apply {h : ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hF : ∀ i ≤ h, F.N i = G.N (s i)) (h₀ : s 0 = 0) (x : F.detLine h) :
    haveI : IsEmpty (Fin (s 0)) := by rw [h₀]; infer_instance
    detLineRefineOfEqZero hs hF h₀ x =
      detLineRefine hs hF (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ x) := by
  simp [detLineRefineOfEqZero]

/-- **Independence of the filtration.** If `F` and `G` start at the same submodule `N 0` and reach
the same submodule in `h` and `k` steps, and `I • N 0` lies in it, then their determinant lines are
isomorphic. -/
noncomputable def detLineEquivOfSmulLe {h k : ℕ} (h₀ : F.N 0 = G.N 0) (hk : F.N h = G.N k)
    (hI : I • F.N 0 ≤ F.N h) : F.detLine h ≃ₗ[A ⧸ I] G.detLine k :=
  have hI' : I • G.N 0 ≤ G.N k := by rwa [← h₀, ← hk]
  haveI := projective_reducedSubquotient hI
  haveI := projective_reducedSubquotient hI'
  detLineEquivDetSubquotient hI ≪≫ₗ
    (reducedSubquotientCongr F G (.refl A M) (by simpa using h₀)
      (by simpa using hk)).projectiveDeterminantCongr ≪≫ₗ
    (detLineEquivDetSubquotient hI').symm

/-- `Ideal.Filtration.detLineEquivOfSmulLe` reads an element of the line of `F` in the determinant
of `N 0 / N h`, and extends the empty tensor of `G` by it. -/
@[simp]
theorem detLineEquivOfSmulLe_apply {h k : ℕ} (h₀ : F.N 0 = G.N 0) (hk : F.N h = G.N k)
    (hI : I • F.N 0 ≤ F.N h) (x : F.detLine h) :
    have hI' : I • G.N 0 ≤ G.N k := by rwa [← h₀, ← hk]
    haveI := projective_reducedSubquotient hI
    haveI := projective_reducedSubquotient hI'
    detLineEquivOfSmulLe h₀ hk hI x =
      detLineExtend k.zero_le hI' (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ
        (reducedSubquotientCongr F G (.refl A M) (by simpa using h₀)
          (by simpa using hk)).projectiveDeterminantCongr
            (detLineEquivDetSubquotient hI x)) := by
  simp [detLineEquivOfSmulLe]

/-- The comparison of the determinant line of a filtration with itself is the identity. -/
@[simp]
theorem detLineEquivOfSmulLe_refl {h : ℕ} (hI : I • F.N 0 ≤ F.N h) :
    detLineEquivOfSmulLe (F := F) (G := F) rfl rfl hI = .refl (A ⧸ I) (F.detLine h) := by
  simp [detLineEquivOfSmulLe]

/-- The inverse of the comparison of the determinant lines of `F` and `G` is the comparison of those
of `G` and `F`. -/
@[simp]
theorem detLineEquivOfSmulLe_symm {h k : ℕ} (h₀ : F.N 0 = G.N 0) (hk : F.N h = G.N k)
    (hI : I • F.N 0 ≤ F.N h) :
    (detLineEquivOfSmulLe h₀ hk hI).symm =
      detLineEquivOfSmulLe h₀.symm hk.symm (by rwa [← h₀, ← hk]) := by
  ext x
  simp [detLineEquivOfSmulLe]

/-- **The cocycle condition**: the comparisons of the determinant lines of three filtrations with
the same ends compose. -/
theorem detLineEquivOfSmulLe_trans {H : I.Filtration M} [H.HasFiniteProjectiveGradedPieces]
    {h k l : ℕ} (h₀ : F.N 0 = G.N 0) (hk : F.N h = G.N k) (h₀' : G.N 0 = H.N 0)
    (hl : G.N k = H.N l) (hI : I • F.N 0 ≤ F.N h) :
    detLineEquivOfSmulLe h₀ hk hI ≪≫ₗ
        detLineEquivOfSmulLe h₀' hl (by rwa [← h₀, ← hk]) =
      detLineEquivOfSmulLe (h₀.trans h₀') (hk.trans hl) hI := by
  have := projective_reducedSubquotient hI
  have := projective_reducedSubquotient (F := G) (a := 0) (b := k) (by rwa [← h₀, ← hk])
  have := projective_reducedSubquotient (F := H) (a := 0) (b := l)
    (by rwa [← h₀', ← hl, ← h₀, ← hk])
  -- The two steps through the determinant of `N 0 / N k` of `G` cancel.
  have h := reducedSubquotientCongr_trans (F := F) (G := G) (H := H) (.refl A M) (.refl A M)
    (by simpa using h₀) (by simpa using hk) (by simpa using h₀') (by simpa using hl)
  ext x
  have hx := LinearEquiv.congr_fun (congrArg LinearEquiv.projectiveDeterminantCongr h)
    (detLineEquivDetSubquotient hI x)
  rw [LinearEquiv.projectiveDeterminantCongr_trans, LinearEquiv.trans_apply] at hx
  simp [detLineEquivOfSmulLe, hx]

end Refinement

/-! ### Base change -/

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']
  {G : J.Filtration M'} [G.HasFiniteProjectiveGradedPieces] (e : A' ⊗[A] M ≃ₗ[A'] M') {h : ℕ}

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
      projectiveDeterminantBaseChangeEquiv (A ⧸ I) (F.ReducedSubquotient i (i + 1)) (A' ⧸ J) ≪≫ₗ
        (reducedSubquotientBaseChangeEquiv e (hinj i i.isLt) (hG i i.isLt.le)
          (hG (i + 1) i.isLt)).projectiveDeterminantCongr

/-- The base change isomorphism of determinant lines on pure tensors: factorwise, it is the base
change of determinants followed by the comparison of graded pieces. -/
@[simp]
theorem detLineBaseChangeEquiv_tmul_tprod
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A')) (a : A' ⧸ J)
    (x : ∀ i : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) :
    detLineBaseChangeEquiv e hG hinj (a ⊗ₜ PiTensorProduct.tprod (A ⧸ I) x) =
      a • PiTensorProduct.tprod (A' ⧸ J) fun i : Fin h ↦
        (reducedSubquotientBaseChangeEquiv e (hinj i i.isLt) (hG i i.isLt.le)
          (hG (i + 1) i.isLt)).projectiveDeterminantCongr
            (projectiveDeterminantBaseChangeEquiv (A ⧸ I) (F.ReducedSubquotient i (i + 1)) (A' ⧸ J)
              (1 ⊗ₜ x i)) := by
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
  have : IsScalarTower (A ⧸ I) (A' ⧸ J) (B ⧸ K) := by
    refine .of_algebraMap_eq fun a ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A A' (A' ⧸ J), ← IsScalarTower.algebraMap_apply A' (A' ⧸ J),
      ← IsScalarTower.algebraMap_apply]
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | smul_tprod c x =>
    simp only [← smul_tmul, detLineBaseChangeEquiv_tmul_tprod, smul_assoc, one_smul]
    exact congrArg (c • r • PiTensorProduct.tprod (B ⧸ K) ·) <| funext fun i ↦
      projectiveDeterminantCongr_baseChangeEquiv_trans _ _ _ (fun m ↦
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
    exact congrArg (c • r • PiTensorProduct.tprod (A ⧸ I) ·) <| funext fun i ↦
      projectiveDeterminantCongr_baseChangeEquiv_self _ _
        (reducedSubquotientBaseChangeEquiv_self e f he _ _) (x i)

end BaseChange

end Ideal.Filtration
