/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.ShortExact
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

Base change of the determinant line and of these isomorphisms is in
`TauCeti.RingTheory.Filtration.DeterminantLine.BaseChange`.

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

## Main results

* `Ideal.Filtration.coe_detSubquotientEquiv_tmul`: the formula `u ⊗ v ↦ u ∧ y`, for any lift `y`
  of `v`, for the multiplicativity of determinants of subquotients.
* `Ideal.Filtration.detSubquotientEquiv_assoc_tmul`,
  `Ideal.Filtration.projectiveDeterminantCongr_detSubquotientEquiv_tmul`: this multiplicativity is
  associative, and natural for isomorphisms of modules.
* `Ideal.Filtration.detLineExtend_self_tmul`, `Ideal.Filtration.detLineExtend_succ_tmul`: the
  recursion that computes `Ideal.Filtration.detLineExtend`.
* `Ideal.Filtration.detLineExtend_trans_tmul`, `Ideal.Filtration.detLineEquivOfLe_trans`: extending
  the line from `a` to `b` and then to `c` steps is extending it from `a` to `c` steps.
* `Ideal.Filtration.detLineEquivDetSubquotient_detLineSuccEquiv_tmul`,
  `Ideal.Filtration.detLineEquivDetSubquotient_one_tprod`: the recursion that computes
  `Ideal.Filtration.detLineEquivDetSubquotient`, and its value for one step.
* `Ideal.Filtration.detLineRefine_zero_tmul`, `Ideal.Filtration.detLineRefine_succ_tmul`: the
  recursion that computes `Ideal.Filtration.detLineRefine`.
* `Ideal.Filtration.detLineRefine_trans_tmul`, `Ideal.Filtration.detLineRefineOfEqZero_trans`:
  invariance under refinement is compatible with refining twice.
* `Ideal.Filtration.detLineRefineOfEqZero_eq_detLineEquivOfSmulLe`: when `I • N 0 ≤ N h`, invariance
  under refinement is the comparison of filtrations with the same ends.
* `Ideal.Filtration.detLineEquivOfSmulLe_refl`, `Ideal.Filtration.detLineEquivOfSmulLe_symm`,
  `Ideal.Filtration.detLineEquivOfSmulLe_trans`: the comparisons of the lines of filtrations with
  the same ends satisfy the cocycle condition.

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
  {F : I.Filtration M} {a b c d : ℕ} [F.HasFiniteProjectiveGradedPieces]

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

/-- `Ideal.Filtration.detSubquotientEquiv` is `TauCeti.projectiveDeterminantShortExactEquiv` for the
short exact sequence `0 → N b / N c → N a / N c → N a / N b → 0`. -/
theorem detSubquotientEquiv_apply (hab : a ≤ b) (hbc : b ≤ c) (h : I • F.N a ≤ F.N c)
    (x : F.detSubquotient ((smul_mono_right I (F.antitone hab)).trans h) ⊗[A ⧸ I]
      F.detSubquotient (h.trans (F.antitone hbc))) :
    haveI := projective_reducedSubquotient ((smul_mono_right I (F.antitone hab)).trans h)
    haveI := projective_reducedSubquotient (h.trans (F.antitone hbc))
    haveI := projective_reducedSubquotient h
    detSubquotientEquiv hab hbc h x =
      projectiveDeterminantShortExactEquiv (reducedSubquotientInclusion_injective hab h)
        (exact_reducedSubquotientInclusion_projection hab hbc)
        (reducedSubquotientProjection_surjective a hbc) x :=
  (rfl)

/-- The determinant isomorphism of `0 → N b / N c → N a / N c → N a / N b → 0` sends `u ⊗ v` to
`u ∧ y`, for every lift `y` of `v` to the exterior algebra of `N a / N c`. -/
theorem coe_detSubquotientEquiv_tmul (hab : a ≤ b) (hbc : b ≤ c) (h : I • F.N a ≤ F.N c)
    (u : F.detSubquotient ((smul_mono_right I (F.antitone hab)).trans h))
    (v : F.detSubquotient (h.trans (F.antitone hbc)))
    {y : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a c)}
    (hy : ExteriorAlgebra.map (F.reducedSubquotientProjection a hbc) y = v) :
    (detSubquotientEquiv hab hbc h (u ⊗ₜ v) : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a c)) =
      ExteriorAlgebra.map (F.reducedSubquotientInclusion hab c) u * y := by
  have := projective_reducedSubquotient ((smul_mono_right I (F.antitone hab)).trans h)
  have := projective_reducedSubquotient (h.trans (F.antitone hbc))
  have := projective_reducedSubquotient h
  rw [detSubquotientEquiv_apply]
  exact coe_projectiveDeterminantShortExactEquiv_tmul _ _ _ u v hy

/-- For `N b / N b = 0`, the determinant isomorphism multiplies by the scalar corresponding to
`u`. -/
@[simp]
theorem detSubquotientEquiv_self_tmul (hab : a ≤ b) (h : I • F.N a ≤ F.N b)
    (u : F.detSubquotient (a := b) (b := b) Submodule.smul_le_right) (v : F.detSubquotient h) :
    detSubquotientEquiv hab le_rfl h (u ⊗ₜ v) =
      projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient b b) u • v := by
  obtain ⟨r, rfl⟩ := (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
    (F.ReducedSubquotient b b)).symm.surjective u
  refine Subtype.ext ?_
  rw [coe_detSubquotientEquiv_tmul hab le_rfl h _ v (y := v) (by simp),
    LinearEquiv.apply_symm_apply]
  simp [Algebra.smul_def]

/-- For `N a / N a = 0`, the determinant isomorphism multiplies by the scalar corresponding to
`v`. -/
@[simp]
theorem detSubquotientEquiv_tmul_self (hab : a ≤ b) (h : I • F.N a ≤ F.N b)
    (u : F.detSubquotient h) (v : F.detSubquotient (a := a) (b := a) Submodule.smul_le_right) :
    detSubquotientEquiv le_rfl hab h (u ⊗ₜ v) =
      projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient a a) v • u := by
  obtain ⟨r, rfl⟩ := (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
    (F.ReducedSubquotient a a)).symm.surjective v
  refine Subtype.ext ?_
  rw [coe_detSubquotientEquiv_tmul le_rfl hab h u _ (y := algebraMap (A ⧸ I) _ r) (by simp),
    LinearEquiv.apply_symm_apply]
  simp [Algebra.smul_def, Algebra.commutes]

/-- **Associativity of the determinants of subquotients**: for `a ≤ b ≤ c ≤ d` with
`I • N a ≤ N d`, the two ways to combine the determinants of `N c / N d`, `N b / N c` and
`N a / N b` to the determinant of `N a / N d` agree. -/
theorem detSubquotientEquiv_assoc_tmul (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : I • F.N a ≤ F.N d)
    (u : F.detSubquotient ((smul_mono_right I (F.antitone (hab.trans hbc))).trans h))
    (v : F.detSubquotient (((smul_mono_right I (F.antitone hab)).trans h).trans (F.antitone hcd)))
    (w : F.detSubquotient (h.trans (F.antitone (hbc.trans hcd)))) :
    detSubquotientEquiv hab (hbc.trans hcd) h
        (detSubquotientEquiv hbc hcd ((smul_mono_right I (F.antitone hab)).trans h) (u ⊗ₜ v) ⊗ₜ w) =
      detSubquotientEquiv (hab.trans hbc) hcd h
        (u ⊗ₜ detSubquotientEquiv hab hbc (h.trans (F.antitone hcd)) (v ⊗ₜ w)) := by
  -- Lift `v` to `N b / N d` and `w` to `N a / N d`; both sides are then `u ∧ y ∧ z`.
  obtain ⟨y, hy⟩ := ExteriorAlgebra.map_surjective_iff.2
    (F.reducedSubquotientProjection_surjective b hcd) v
  obtain ⟨z, hz⟩ := ExteriorAlgebra.map_surjective_iff.2
    (F.reducedSubquotientProjection_surjective a (hbc.trans hcd)) w
  have hz' : ExteriorAlgebra.map (F.reducedSubquotientProjection a hbc)
      (ExteriorAlgebra.map (F.reducedSubquotientProjection a hcd) z) = w := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, reducedSubquotientProjection_comp, hz]
  have hyz : ExteriorAlgebra.map (F.reducedSubquotientProjection a hcd)
      (ExteriorAlgebra.map (F.reducedSubquotientInclusion hab d) y * z) =
        detSubquotientEquiv hab hbc (h.trans (F.antitone hcd)) (v ⊗ₜ w) := by
    rw [coe_detSubquotientEquiv_tmul hab hbc _ v w hz', ← hy, map_mul]
    simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      reducedSubquotientProjection_comp_inclusion]
  refine Subtype.ext ?_
  rw [coe_detSubquotientEquiv_tmul _ _ _ _ _ hz, coe_detSubquotientEquiv_tmul _ _ _ _ _ hy,
    coe_detSubquotientEquiv_tmul _ _ _ _ _ hyz, map_mul, mul_assoc]
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, reducedSubquotientInclusion_comp]

/-- **Multiplicativity of determinants of subquotients is natural**: an isomorphism `e : M ≃ M'`
that carries the steps `a ≤ b ≤ c` of `F` onto the steps `i ≤ j ≤ k` of `G` commutes with
`Ideal.Filtration.detSubquotientEquiv`. -/
theorem projectiveDeterminantCongr_detSubquotientEquiv_tmul {M' : Type*} [AddCommGroup M']
    [Module A M'] {G : I.Filtration M'} [G.HasFiniteProjectiveGradedPieces] {i j k : ℕ}
    (e : M ≃ₗ[A] M') (hab : a ≤ b) (hbc : b ≤ c) (h : I • F.N a ≤ F.N c) (hij : i ≤ j) (hjk : j ≤ k)
    (h' : I • G.N i ≤ G.N k) (hi : (F.N a).map e.toLinearMap = G.N i)
    (hj : (F.N b).map e.toLinearMap = G.N j) (hk : (F.N c).map e.toLinearMap = G.N k)
    (u : F.detSubquotient ((smul_mono_right I (F.antitone hab)).trans h))
    (v : F.detSubquotient (h.trans (F.antitone hbc))) :
    haveI := projective_reducedSubquotient ((smul_mono_right I (F.antitone hab)).trans h)
    haveI := projective_reducedSubquotient (h.trans (F.antitone hbc))
    haveI := projective_reducedSubquotient h
    haveI := projective_reducedSubquotient ((smul_mono_right I (G.antitone hij)).trans h')
    haveI := projective_reducedSubquotient (h'.trans (G.antitone hjk))
    haveI := projective_reducedSubquotient h'
    (reducedSubquotientCongr F G e hi hk).projectiveDeterminantCongr
        (detSubquotientEquiv hab hbc h (u ⊗ₜ v)) =
      detSubquotientEquiv hij hjk h'
        ((reducedSubquotientCongr F G e hj hk).projectiveDeterminantCongr u ⊗ₜ
          (reducedSubquotientCongr F G e hi hj).projectiveDeterminantCongr v) := by
  have := projective_reducedSubquotient ((smul_mono_right I (F.antitone hab)).trans h)
  have := projective_reducedSubquotient (h.trans (F.antitone hbc))
  have := projective_reducedSubquotient h
  have := projective_reducedSubquotient ((smul_mono_right I (G.antitone hij)).trans h')
  have := projective_reducedSubquotient (h'.trans (G.antitone hjk))
  have := projective_reducedSubquotient h'
  rw [detSubquotientEquiv_apply, detSubquotientEquiv_apply, ← TensorProduct.congr_tmul]
  refine projectiveDeterminantCongr_projectiveDeterminantShortExactEquiv _ _ _ _ _ _ _ _ _ ?_ ?_ _
  · ext x
    simp
  · ext x
    simp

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

/-- Extending the line by one step appends the last factor. -/
theorem detLineExtend_le_succ_tmul (x : F.detLine a) (u : F.detSubquotient (F.smul_le a)) :
    detLineExtend a.le_succ (F.smul_le a) (x ⊗ₜ u) = F.detLineSuccEquiv a (x ⊗ₜ u) := by
  have hu : u = detSubquotientEquiv le_rfl a.le_succ (F.smul_le a) (u ⊗ₜ
      (projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient a a)).symm 1) := by
    simp
  conv_lhs => rw [hu]
  rw [detLineExtend_succ_tmul le_rfl, detLineExtend_self_tmul, LinearEquiv.apply_symm_apply,
    one_smul]

/-- **Extending the line in two steps**: for `a ≤ b ≤ c`, extending `x` by the determinant of
`N a / N c` is extending it first by the determinant of `N a / N b` and then by that of
`N b / N c`. -/
theorem detLineExtend_trans_tmul (hab : a ≤ b) (hbc : b ≤ c) (h : I • F.N a ≤ F.N c)
    (x : F.detLine a) (u : F.detSubquotient ((smul_mono_right I (F.antitone hab)).trans h))
    (v : F.detSubquotient (h.trans (F.antitone hbc))) :
    detLineExtend (hab.trans hbc) h (x ⊗ₜ detSubquotientEquiv hab hbc h (u ⊗ₜ v)) =
      detLineExtend hbc ((smul_mono_right I (F.antitone hab)).trans h)
        (detLineExtend hab (h.trans (F.antitone hbc)) (x ⊗ₜ v) ⊗ₜ u) := by
  induction c, hbc using Nat.le_induction with
  | base => rw [detSubquotientEquiv_self_tmul, detLineExtend_self_tmul, tmul_smul, map_smul]
  | succ c hbc ih =>
    obtain ⟨t, rfl⟩ := (detSubquotientEquiv hbc c.le_succ
      ((smul_mono_right I (F.antitone hab)).trans h)).surjective u
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, tmul_add, add_tmul, ht, ht']
    | tmul u w =>
      rw [detSubquotientEquiv_assoc_tmul hab hbc c.le_succ, detLineExtend_succ_tmul,
        detLineExtend_succ_tmul, ih]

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
theorem detLineEquivDetSubquotient_detLineExtend_zero_tmul {h : ℕ} (hh : I • F.N 0 ≤ F.N h)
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

/-- If the line of `h` steps is that of `a` steps extended by `v`, its value in the determinant of
`N 0 / N h` is the product of `v` and the value on the first `a` steps. This is not a `simp` lemma,
as `Ideal.Filtration.detLineEquivDetSubquotient_detLineExtend_zero_tmul` treats the case `a = 0`. -/
theorem detLineEquivDetSubquotient_detLineExtend_tmul {h : ℕ} (hah : a ≤ h) (hh : I • F.N 0 ≤ F.N h)
    (x : F.detLine a)
    (v : F.detSubquotient ((smul_mono_right I (F.antitone a.zero_le)).trans hh)) :
    detLineEquivDetSubquotient hh
        (detLineExtend hah ((smul_mono_right I (F.antitone a.zero_le)).trans hh) (x ⊗ₜ v)) =
      detSubquotientEquiv a.zero_le hah hh
        (v ⊗ₜ detLineEquivDetSubquotient (hh.trans (F.antitone hah)) x) := by
  rw [← LinearEquiv.eq_symm_apply, detLineEquivDetSubquotient_symm_apply, detLineExtend_trans_tmul,
    ← detLineEquivDetSubquotient_symm_apply, LinearEquiv.symm_apply_apply]

/-- For no steps, `Ideal.Filtration.detLineEquivDetSubquotient` reads a scalar as a constant of the
exterior algebra of `N 0 / N 0 = 0`. -/
theorem coe_detLineEquivDetSubquotient_of_isEmpty {h : ℕ} [IsEmpty (Fin h)]
    (hh : I • F.N 0 ≤ F.N h) (x : F.detLine h) :
    (detLineEquivDetSubquotient hh x : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient 0 h)) =
      algebraMap (A ⧸ I) _ (PiTensorProduct.isEmptyEquiv (Fin h) x) := by
  obtain rfl : h = 0 := Nat.eq_zero_of_not_pos fun hh ↦ isEmptyElim (⟨0, hh⟩ : Fin h)
  rw [← coe_projectiveDeterminantEquivOfSubsingleton_symm_apply]
  refine congrArg Subtype.val ?_
  rw [← LinearEquiv.eq_symm_apply, detLineEquivDetSubquotient_symm_apply, detLineExtend_self_tmul,
    LinearEquiv.apply_symm_apply, ← PiTensorProduct.isEmptyEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- For one step, `Ideal.Filtration.detLineEquivDetSubquotient` returns the only factor. -/
@[simp]
theorem detLineEquivDetSubquotient_one_tprod
    (x : ∀ i : Fin 1, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) :
    detLineEquivDetSubquotient (F.smul_le 0) (PiTensorProduct.tprod (A ⧸ I) x) = x 0 := by
  have hx : PiTensorProduct.tprod (A ⧸ I) x =
      F.detLineSuccEquiv 0 (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ x 0) := by
    rw [← LinearEquiv.symm_apply_eq, detLineSuccEquiv_symm_tprod]
    exact congrArg (fun y ↦ PiTensorProduct.tprod (A ⧸ I) y ⊗ₜ x 0) (Subsingleton.elim _ _)
  rw [hx, detLineEquivDetSubquotient_detLineSuccEquiv_tmul]
  refine Subtype.ext ?_
  rw [coe_detSubquotientEquiv_tmul _ _ _ _ _ (y := 1)
    (by simp [coe_detLineEquivDetSubquotient_of_isEmpty])]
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

/-- For `a = b`, `Ideal.Filtration.detLineEquivOfLe` is the identity. -/
@[simp]
theorem detLineEquivOfLe_refl (h : F.N a ≤ F.N a) :
    detLineEquivOfLe le_rfl h = .refl (A ⧸ I) (F.detLine a) := by
  ext x
  simp

/-- The isomorphisms `Ideal.Filtration.detLineEquivOfLe` for `a ≤ b` and `b ≤ c` compose to the one
for `a ≤ c`. -/
@[simp]
theorem detLineEquivOfLe_trans (hab : a ≤ b) (hbc : b ≤ c) (h : F.N a ≤ F.N b)
    (h' : F.N b ≤ F.N c) :
    detLineEquivOfLe hab h ≪≫ₗ detLineEquivOfLe hbc h' =
      detLineEquivOfLe (hab.trans hbc) (h.trans h') := by
  have := subsingleton_reducedSubquotient h
  have := subsingleton_reducedSubquotient h'
  have := subsingleton_reducedSubquotient (h.trans h')
  ext x
  rw [LinearEquiv.trans_apply, detLineEquivOfLe_apply, detLineEquivOfLe_apply,
    detLineEquivOfLe_apply, ← detLineExtend_trans_tmul hab hbc
      (Submodule.smul_le_right.trans (h.trans h'))]
  -- The generators `1` of the determinants of the zero modules multiply to `1`.
  refine congrArg (fun y ↦ detLineExtend (hab.trans hbc)
    (Submodule.smul_le_right.trans (h.trans h')) (x ⊗ₜ y)) (Subtype.ext ?_)
  rw [coe_detSubquotientEquiv_tmul _ _ _ _ _ (y := 1) (by simp)]
  simp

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
@[simp]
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

/-- Refinement commutes with extending the line: if `F` is refined by `G`, the determinant of
`N a / N b` of `F`, read in the subquotient `N (s a) / N (s b)` of `G`, extends the line of the
first `s a` steps of `G`. -/
theorem detLineRefine_detLineExtend_tmul (hab : a ≤ b) (hs : ∀ i < b, s i ≤ s (i + 1))
    (hF : ∀ i ≤ b, F.N i = G.N (s i)) (hsab : s a ≤ s b) (h : I • F.N a ≤ F.N b)
    (h' : I • G.N (s a) ≤ G.N (s b)) (x : G.detLine (s 0)) (y : F.detLine a)
    (v : F.detSubquotient h) :
    haveI := projective_reducedSubquotient h
    haveI := projective_reducedSubquotient h'
    detLineRefine hs hF (x ⊗ₜ detLineExtend hab h (y ⊗ₜ v)) =
      detLineExtend hsab h'
        (detLineRefine (fun i hi ↦ hs i (hi.trans_le hab)) (fun i hi ↦ hF i (hi.trans hab))
            (x ⊗ₜ y) ⊗ₜ
          (reducedSubquotientCongr F G (.refl A M) (by simpa using hF a hab)
            (by simpa using hF b le_rfl)).projectiveDeterminantCongr v) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsb : s a ≤ s b := monotoneOn_of_le_succ Set.ordConnected_Iic
      (fun i _ _ hi ↦ hs i hi) (Set.mem_Iic.2 (hab.trans b.le_succ)) (Set.mem_Iic.2 b.le_succ) hab
    have hI : I • G.N (s a) ≤ G.N (s b) := by
      rw [← hF a (hab.trans b.le_succ), ← hF b b.le_succ]
      exact h.trans (F.mono b)
    obtain ⟨t, rfl⟩ := (detSubquotientEquiv hab b.le_succ h).surjective v
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, tmul_add, ht, ht']
    | tmul u w =>
      rw [detLineExtend_succ_tmul, detLineRefine_succ_tmul,
        ih (fun i hi ↦ hs i (hi.trans b.lt_succ_self)) (fun i hi ↦ hF i (hi.trans b.le_succ)) hsb
          (h.trans (F.mono b)) hI,
        projectiveDeterminantCongr_detSubquotientEquiv_tmul (.refl A M) hab b.le_succ h hsb
          (hs b b.lt_succ_self) h' _ (by simpa using hF b b.le_succ),
        detLineExtend_trans_tmul]

/-- **Refining twice**: if `F` is refined by `G` along `s`, and `G` by `H` along `t`, the two
invariances under refinement compose to the one for `F` and `H` along `t ∘ s`. -/
theorem detLineRefine_trans_tmul {H : I.Filtration M} [H.HasFiniteProjectiveGradedPieces]
    {t : ℕ → ℕ} {h : ℕ} (hs : ∀ i < h, s i ≤ s (i + 1)) (hF : ∀ i ≤ h, F.N i = G.N (s i))
    (ht : ∀ i < s h, t i ≤ t (i + 1)) (hG : ∀ i ≤ s h, G.N i = H.N (t i)) (z : H.detLine (t 0))
    (x : G.detLine (s 0)) (y : F.detLine h) :
    have hs' : MonotoneOn s (Set.Iic h) :=
      monotoneOn_of_le_succ Set.ordConnected_Iic fun i _ _ hi ↦ hs i hi
    have ht' : MonotoneOn t (Set.Iic (s h)) :=
      monotoneOn_of_le_succ Set.ordConnected_Iic fun i _ _ hi ↦ ht i hi
    have h₀ : s 0 ≤ s h := hs' (Set.mem_Iic.2 h.zero_le) Set.self_mem_Iic h.zero_le
    detLineRefine ht hG (z ⊗ₜ detLineRefine hs hF (x ⊗ₜ y)) =
      detLineRefine (s := fun i ↦ t (s i))
        (fun i hi ↦ ht' (hs' hi.le Set.self_mem_Iic hi.le) (hs' hi Set.self_mem_Iic hi) (hs i hi))
        (fun i hi ↦ (hF i hi).trans (hG _ (hs' hi Set.self_mem_Iic hi)))
        (detLineRefine (fun i hi ↦ ht i (hi.trans_le h₀)) (fun i hi ↦ hG i (hi.trans h₀))
          (z ⊗ₜ x) ⊗ₜ y) := by
  intro hs' ht' h₀
  induction h with
  | zero => simp
  | succ h ih =>
    have hh : s h ≤ s (h + 1) := hs h h.lt_succ_self
    have hI := smul_N_le_of_refinement (hF h h.le_succ) (hF (h + 1) le_rfl)
    have hI' : I • H.N (t (s h)) ≤ H.N (t (s (h + 1))) := by rwa [← hG _ hh, ← hG _ le_rfl]
    obtain ⟨y, rfl⟩ := (F.detLineSuccEquiv h).surjective y
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
    | tmul y u =>
      have := projective_reducedSubquotient (F.smul_le h)
      have := projective_reducedSubquotient hI
      have := projective_reducedSubquotient hI'
      rw [detLineRefine_succ_tmul, detLineRefine_succ_tmul,
        detLineRefine_detLineExtend_tmul hh ht hG (ht' hh Set.self_mem_Iic hh) hI hI',
        ih (fun i hi ↦ hs i (hi.trans h.lt_succ_self)) (fun i hi ↦ hF i (hi.trans h.le_succ))
          (fun i hi ↦ ht i (hi.trans_le hh)) (fun i hi ↦ hG i (hi.trans hh)),
        ← LinearEquiv.trans_apply, ← LinearEquiv.projectiveDeterminantCongr_trans]
      simp only [reducedSubquotientCongr_trans, LinearEquiv.trans_refl]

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

/-- Refining a filtration by itself does not change the line. -/
@[simp]
theorem detLineRefineOfEqZero_refl (h : ℕ) :
    detLineRefineOfEqZero (F := F) (G := F) (s := fun i ↦ i) (h := h) (fun i _ ↦ i.le_succ)
      (fun _ _ ↦ rfl) rfl = .refl (A ⧸ I) (F.detLine h) := by
  ext x
  rw [LinearEquiv.refl_apply]
  induction h with
  | zero =>
    obtain ⟨r, rfl⟩ := (PiTensorProduct.isEmptyEquiv (R := A ⧸ I) (Fin 0)).symm.surjective x
    rw [detLineRefineOfEqZero_apply, detLineRefine_zero_tmul, LinearEquiv.apply_symm_apply,
      PiTensorProduct.isEmptyEquiv_symm_apply]
  | succ h ih =>
    obtain ⟨t, rfl⟩ := (F.detLineSuccEquiv h).surjective x
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul y u =>
      rw [detLineRefineOfEqZero_apply, detLineRefine_succ_tmul, ← detLineRefineOfEqZero_apply
        (fun i _ ↦ i.le_succ) (fun _ _ ↦ rfl) rfl, ih, reducedSubquotientCongr_refl,
        LinearEquiv.projectiveDeterminantCongr_refl, LinearEquiv.refl_apply,
        detLineExtend_le_succ_tmul]

/-- The invariances under refinement along `s` and along `t` compose to the one along `t ∘ s`. -/
theorem detLineRefineOfEqZero_trans {H : I.Filtration M} [H.HasFiniteProjectiveGradedPieces]
    {t : ℕ → ℕ} {h : ℕ} (hs : ∀ i < h, s i ≤ s (i + 1)) (hF : ∀ i ≤ h, F.N i = G.N (s i))
    (ht : ∀ i < s h, t i ≤ t (i + 1)) (hG : ∀ i ≤ s h, G.N i = H.N (t i)) (hs₀ : s 0 = 0)
    (ht₀ : t 0 = 0) :
    have hs' : MonotoneOn s (Set.Iic h) :=
      monotoneOn_of_le_succ Set.ordConnected_Iic fun i _ _ hi ↦ hs i hi
    have ht' : MonotoneOn t (Set.Iic (s h)) :=
      monotoneOn_of_le_succ Set.ordConnected_Iic fun i _ _ hi ↦ ht i hi
    detLineRefineOfEqZero hs hF hs₀ ≪≫ₗ detLineRefineOfEqZero ht hG ht₀ =
      detLineRefineOfEqZero (s := fun i ↦ t (s i))
        (fun i hi ↦ ht' (hs' hi.le Set.self_mem_Iic hi.le) (hs' hi Set.self_mem_Iic hi) (hs i hi))
        (fun i hi ↦ (hF i hi).trans (hG _ (hs' hi Set.self_mem_Iic hi)))
        (by rw [hs₀, ht₀]) := by
  intro hs' ht'
  -- For no steps, the refinement of the empty tensors is the empty tensor.
  have h₀ {n : ℕ} (hn : n = 0) [IsEmpty (Fin (t 0))] [IsEmpty (Fin n)] [IsEmpty (Fin (t n))]
      (ht : ∀ i < n, t i ≤ t (i + 1)) (hG : ∀ i ≤ n, G.N i = H.N (t i)) :
      detLineRefine ht hG (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ
        PiTensorProduct.tprod (A ⧸ I) isEmptyElim) =
          PiTensorProduct.tprod (A ⧸ I) isEmptyElim := by
    subst hn
    simp
  have : IsEmpty (Fin (s 0)) := by rw [hs₀]; infer_instance
  have : IsEmpty (Fin (t 0)) := by rw [ht₀]; infer_instance
  have : IsEmpty (Fin (t (s 0))) := by rw [hs₀, ht₀]; infer_instance
  ext x
  rw [LinearEquiv.trans_apply, detLineRefineOfEqZero_apply, detLineRefineOfEqZero_apply,
    detLineRefineOfEqZero_apply, detLineRefine_trans_tmul, h₀ hs₀]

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

/-- If `F` is refined by `G` and `I • N 0 ≤ N h`, invariance under refinement agrees with the
comparison `Ideal.Filtration.detLineEquivOfSmulLe` of filtrations with the same ends. -/
theorem detLineRefineOfEqZero_eq_detLineEquivOfSmulLe {h : ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hF : ∀ i ≤ h, F.N i = G.N (s i)) (h₀ : s 0 = 0) (hI : I • F.N 0 ≤ F.N h) :
    detLineRefineOfEqZero hs hF h₀ =
      detLineEquivOfSmulLe ((hF 0 h.zero_le).trans (congrArg G.N h₀)) (hF h le_rfl) hI := by
  have hF₀ : F.N 0 = G.N 0 := (hF 0 h.zero_le).trans (congrArg G.N h₀)
  have : IsEmpty (Fin (s 0)) := by rw [h₀]; infer_instance
  ext x
  -- Compare the two sides in the determinant of `N 0 / N (s h)` of `G`.
  have hI' : I • G.N 0 ≤ G.N (s h) := by rwa [← hF₀, ← hF h le_rfl]
  apply (detLineEquivDetSubquotient hI').injective
  rw [detLineEquivOfSmulLe_apply, detLineEquivDetSubquotient_detLineExtend_zero_tmul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, one_smul]
  induction h with
  | zero =>
    have := projective_reducedSubquotient hI
    have := projective_reducedSubquotient hI'
    refine Subtype.ext ?_
    rw [detLineRefineOfEqZero_apply, detLineRefine_zero_tmul, map_smul, Submodule.coe_smul,
      coe_detLineEquivDetSubquotient_of_isEmpty, LinearEquiv.coe_projectiveDeterminantCongr_apply,
      coe_detLineEquivDetSubquotient_of_isEmpty]
    simp [Algebra.smul_def]
  | succ h ih =>
    obtain ⟨t, rfl⟩ := (F.detLineSuccEquiv h).surjective x
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul y u =>
      have hI₁ : I • F.N 0 ≤ F.N h := hI.trans (F.mono h)
      have hh : s h ≤ s (h + 1) := hs h h.lt_succ_self
      rw [detLineEquivDetSubquotient_detLineSuccEquiv_tmul,
        projectiveDeterminantCongr_detSubquotientEquiv_tmul (.refl A M) h.zero_le h.le_succ hI
          (s h).zero_le hh hI' _ (by simpa using hF h h.le_succ),
        ← ih (fun i hi ↦ hs i (hi.trans h.lt_succ_self)) (fun i hi ↦ hF i (hi.trans h.le_succ)) hI₁
          y (hI'.trans (G.antitone hh)),
        detLineRefineOfEqZero_apply, detLineRefine_succ_tmul, detLineRefineOfEqZero_apply,
        detLineEquivDetSubquotient_detLineExtend_tmul]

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
@[simp]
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

end Ideal.Filtration
