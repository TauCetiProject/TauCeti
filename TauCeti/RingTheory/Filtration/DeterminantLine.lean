/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Quotient.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.ShortExact
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.Filtration.AssociatedGraded
public import TauCeti.RingTheory.PicardGroup.TensorPower
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# The determinant line of a filtration

Let `A` be a commutative ring with an ideal `I`, and let `M = N 0 ⊇ N 1 ⊇ ⋯` be an `I`-filtration
(`Ideal.Filtration`), so that `I • N i ≤ N (i + 1)` and each graded piece `N i ⧸ N (i + 1)` is an
`A ⧸ I`-module. When the graded pieces are finite projective over `A ⧸ I`
(`Ideal.Filtration.HasProjectiveGradedPieces`), this file defines the determinant line of the first
`h` steps,

`⨂ i < h, det (N i ⧸ N (i + 1))`,

an invertible `A ⧸ I`-module (`Ideal.Filtration.detLine`), and shows how it depends on the
filtration.

The basic fact is that the graded pieces between two steps `a ≤ b` can be merged when `I` kills
`N a / N b`. In that case `N a / N b` is an iterated extension of finite projective modules, so it
is finite projective, and by multiplicativity of determinants in short exact sequences the line of
`b` steps is the line of `a` steps tensored with `det (N a / N b)`
(`Ideal.Filtration.detLineExtend`). It follows that

* the line does not change when the filtration is refined (`Ideal.Filtration.detLineRefine`): one
  may insert further steps, for instance until all graded pieces have rank at most one;
* if `I • N 0 ≤ N h`, the line of `h` steps is `det (N 0 / N h)`, so it depends only on the two ends
  of the filtration (`Ideal.Filtration.detLineEquivDetSubquotient`,
  `Ideal.Filtration.detLineEquivOfSmulLe`).

If `I` does not kill `N 0 / N h`, this quotient has no determinant over `A ⧸ I`, and the line has to
be computed from the filtration.

## Implementation notes

The `A ⧸ I`-module structure on `N a / N b` is that of the base change `(A ⧸ I) ⊗[A] (N a / N b)`
(`Ideal.Filtration.ReducedSubquotient`), as in `Ideal.DemazureFiltration`. When `I • N a ≤ N b`
this is `N a / N b` itself (`Ideal.Filtration.bijective_mk_one_subquotient`). Without this
condition the base change is still finite, but it need not be projective: over `ℤ` with `I = (4)`,
the module `ℤ/8 × ℤ/2` is an extension of `ℤ/4` by `ℤ/4`, and its reduction is `ℤ/4 × ℤ/2`.

In all isomorphisms the determinant of the submodule comes before that of the quotient, following
`TauCeti.projectiveDeterminantShortExactEquiv`; no signs are introduced when factors are permuted.

## Main definitions

* `Ideal.Filtration.ReducedSubquotient`: the subquotient `N a / N b` over `A ⧸ I`.
* `Ideal.Filtration.HasProjectiveGradedPieces`: the graded pieces are finite projective over
  `A ⧸ I`.
* `Ideal.Filtration.detSubquotient`, `Ideal.Filtration.detSubquotientEquiv`: the determinant of
  `N a / N b` when `I • N a ≤ N b`, and its multiplicativity.
* `Ideal.Filtration.detLine`: the determinant line of the first `h` steps.
* `Ideal.Filtration.detLineExtend`: the line of `b` steps from that of `a` steps.
* `Ideal.Filtration.detLineEquivOfEqBot`: steps after the filtration reaches `0` do not change the
  line.
* `Ideal.Filtration.detLineRefine`, `Ideal.Filtration.detLineRefineOfEqZero`: invariance under
  refinement.
* `Ideal.Filtration.detLineEquivOfSmulLe`: independence of the filtration when `I • N 0 ≤ N h`.

## Main results

* `Ideal.Filtration.exact_reducedSubquotientInclusion_projection`,
  `Ideal.Filtration.reducedSubquotientInclusion_injective`: the short exact sequence
  `0 → N b / N c → N a / N c → N a / N b → 0` over `A ⧸ I`.
* `Ideal.Filtration.finite_reducedSubquotient`, `Ideal.Filtration.projective_reducedSubquotient`:
  the reduction of `N a / N b` modulo `I` is finite, and it is projective when `I • N a ≤ N b`.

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
  (F G : I.Filtration M) {a b c : ℕ}

/-! ### Reduced subquotients -/

/-- The subquotient `N a / N b` of an `I`-filtration, reduced modulo `I`. When `I • N a ≤ N b` it
is the subquotient itself, with its `A ⧸ I`-module structure. -/
abbrev ReducedSubquotient (a b : ℕ) : Type _ :=
  (A ⧸ I) ⊗[A] (F.N a).Subquotient (F.N b)

variable {F} in
/-- If `I • N a ≤ N b`, then `x ↦ 1 ⊗ x` identifies `N a / N b` with its reduction modulo `I`. -/
theorem bijective_mk_one_subquotient (h : I • F.N a ≤ F.N b) :
    Function.Bijective (TensorProduct.mk A (A ⧸ I) ((F.N a).Subquotient (F.N b)) 1) := by
  refine TensorProduct.mk_one_bijective_of_ker_le_annihilator Ideal.Quotient.mk_surjective ?_
  rw [Submodule.annihilator_subquotient, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  exact fun r hr ↦ Submodule.mem_colon.2 fun x hx ↦ h (Submodule.smul_mem_smul hr hx)

/-- The map `N b / N c → N a / N c` of reduced subquotients induced by the inclusion
`N b ≤ N a`, for `a ≤ b`. -/
noncomputable def reducedSubquotientInclusion (hab : a ≤ b) (c : ℕ) :
    F.ReducedSubquotient b c →ₗ[A ⧸ I] F.ReducedSubquotient a c :=
  (Submodule.Subquotient.map LinearMap.id (F.antitone hab) le_rfl).baseChange (A ⧸ I)

/-- The projection `N a / N c → N a / N b` of reduced subquotients, for `b ≤ c`. -/
noncomputable def reducedSubquotientProjection (a : ℕ) (hbc : b ≤ c) :
    F.ReducedSubquotient a c →ₗ[A ⧸ I] F.ReducedSubquotient a b :=
  (Submodule.Subquotient.map LinearMap.id le_rfl (F.antitone hbc)).baseChange (A ⧸ I)

variable {F}

theorem reducedSubquotientInclusion_injective (hab : a ≤ b) (h : I • F.N a ≤ F.N c) :
    Function.Injective (F.reducedSubquotientInclusion hab c) := by
  -- Both subquotients are killed by `I`, so the map is the inclusion `N b / N c → N a / N c`.
  have hb := bijective_mk_one_subquotient ((smul_mono_right I (F.antitone hab)).trans h)
  refine Function.Injective.of_comp_right ?_ hb.surjective
  have hcomp : F.reducedSubquotientInclusion hab c ∘
      TensorProduct.mk A (A ⧸ I) ((F.N b).Subquotient (F.N c)) 1 =
        TensorProduct.mk A (A ⧸ I) ((F.N a).Subquotient (F.N c)) 1 ∘
          Submodule.Subquotient.map LinearMap.id (F.antitone hab) le_rfl :=
    funext fun x ↦ by simp [reducedSubquotientInclusion]
  rw [hcomp]
  exact (bijective_mk_one_subquotient h).injective.comp
    ((Submodule.Subquotient.map_injective_iff _ _ _).2 inf_le_right)

theorem reducedSubquotientProjection_surjective (a : ℕ) (hbc : b ≤ c) :
    Function.Surjective (F.reducedSubquotientProjection a hbc) :=
  LinearMap.baseChange_surjective _ <| (Submodule.Subquotient.map_surjective_iff _ _ _).2 <| by
    simp

theorem exact_reducedSubquotientInclusion_projection (hab : a ≤ b) (hbc : b ≤ c) :
    Function.Exact (F.reducedSubquotientInclusion hab c)
      (F.reducedSubquotientProjection a hbc) := by
  have h := lTensor_exact (A ⧸ I)
    (Submodule.Subquotient.exact_map_id_map_id (F.antitone hab) (F.antitone hbc))
    ((Submodule.Subquotient.map_surjective_iff _ _ _).2 (by simp))
  simpa only [reducedSubquotientInclusion, reducedSubquotientProjection,
    LinearMap.baseChange_eq_lTensor] using h

/-! ### Filtrations with finite projective graded pieces -/

variable (F) in
/-- An `I`-filtration whose graded pieces `N i ⧸ N (i + 1)`, which are killed by `I`, are finite
projective over `A ⧸ I`. -/
class HasProjectiveGradedPieces : Prop where
  /-- The graded pieces are finite over `A ⧸ I`. -/
  finite_reducedSubquotient_succ (i : ℕ) : Module.Finite (A ⧸ I) (F.ReducedSubquotient i (i + 1))
  /-- The graded pieces are projective over `A ⧸ I`. -/
  projective_reducedSubquotient_succ (i : ℕ) :
    Module.Projective (A ⧸ I) (F.ReducedSubquotient i (i + 1))

attribute [instance] HasProjectiveGradedPieces.finite_reducedSubquotient_succ
  HasProjectiveGradedPieces.projective_reducedSubquotient_succ

/-- If `b ≤ a`, the reduced subquotient `N a / N b` is zero, as `N a ≤ N b`. -/
theorem subsingleton_reducedSubquotient (hba : b ≤ a) : Subsingleton (F.ReducedSubquotient a b) :=
  have : Subsingleton ((F.N a).Subquotient (F.N b)) :=
    Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 (F.antitone hba))
  inferInstance

/-- The reduced subquotient `N a / N a` is zero. -/
instance subsingleton_reducedSubquotient_self (a : ℕ) :
    Subsingleton (F.ReducedSubquotient a a) :=
  subsingleton_reducedSubquotient le_rfl

variable [F.HasProjectiveGradedPieces]

/-- If the graded pieces of a filtration are finite projective over `A ⧸ I`, then all reductions of
subquotients `N a / N b` modulo `I` are finite. -/
instance finite_reducedSubquotient (a b : ℕ) :
    Module.Finite (A ⧸ I) (F.ReducedSubquotient a b) := by
  obtain hba | hab := le_total b a
  · have := F.subsingleton_reducedSubquotient hba
    infer_instance
  induction b, hab using Nat.le_induction with
  | base => infer_instance
  | succ b hab ih =>
    exact .of_exact (exact_reducedSubquotientInclusion_projection hab b.le_succ)
      (reducedSubquotientProjection_surjective a b.le_succ)

/-- If the graded pieces of a filtration are finite projective over `A ⧸ I` and `I • N a ≤ N b`,
then `N a / N b` is projective over `A ⧸ I`. -/
theorem projective_reducedSubquotient (h : I • F.N a ≤ F.N b) :
    Module.Projective (A ⧸ I) (F.ReducedSubquotient a b) := by
  obtain hba | hab := le_total b a
  · have := F.subsingleton_reducedSubquotient hba
    infer_instance
  induction b, hab using Nat.le_induction with
  | base => infer_instance
  | succ b hab ih =>
    have := ih (h.trans (F.mono b))
    -- The sequence `0 → N b / N (b + 1) → N a / N (b + 1) → N a / N b → 0` splits.
    obtain ⟨e, -⟩ :=
      (exact_reducedSubquotientInclusion_projection hab b.le_succ).splitSurjectiveEquiv
        (reducedSubquotientInclusion_injective hab h)
        ⟨_, ((F.reducedSubquotientProjection a b.le_succ).exists_rightInverse_of_surjective
          (LinearMap.range_eq_top.2 (reducedSubquotientProjection_surjective a _))).choose_spec⟩
    exact .of_equiv' e.symm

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

@[simp]
theorem detLineSuccEquiv_tprod_tmul (h : ℕ)
    (x : ∀ i : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1)))
    (u : F.detSubquotient (F.smul_le h)) :
    F.detLineSuccEquiv h (PiTensorProduct.tprod (A ⧸ I) x ⊗ₜ u) =
      PiTensorProduct.tprod (A ⧸ I) (Fin.snoc (α := fun i : Fin (h + 1) ↦
        projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) x u) :=
  PiTensorProduct.finSnocEquiv_tmul (A ⧸ I)
    (fun i : Fin (h + 1) ↦ projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))) x u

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

theorem detLineExtend_self_tmul (x : F.detLine a)
    (y : F.detSubquotient (a := a) (b := a) Submodule.smul_le_right) :
    detLineExtend (F := F) le_rfl Submodule.smul_le_right (x ⊗ₜ y) =
      projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient a a) y • x := by
  rw [detLineExtend, Nat.leRec_self]
  simp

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

theorem detLineEquivDetSubquotient_symm_apply {h : ℕ} (hh : I • F.N 0 ≤ F.N h)
    (y : F.detSubquotient hh) :
    (detLineEquivDetSubquotient hh).symm y =
      detLineExtend h.zero_le hh (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ y) := by
  simp [detLineEquivDetSubquotient]

/-- If `N a = ⊥`, the determinant line of `a` steps is that of `b` steps for every `b ≥ a`. -/
noncomputable def detLineEquivOfEqBot (hab : a ≤ b) (ha : F.N a = ⊥) :
    F.detLine a ≃ₗ[A ⧸ I] F.detLine b :=
  have h : I • F.N a ≤ F.N b := by simp [ha]
  haveI : Subsingleton (F.N a) := (Submodule.subsingleton_iff_eq_bot).2 ha
  haveI := projective_reducedSubquotient h
  (TensorProduct.rid (A ⧸ I) _).symm ≪≫ₗ
    (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
      (F.ReducedSubquotient a b)).symm.lTensor (F.detLine a) ≪≫ₗ
    detLineExtend hab h

theorem detLineEquivOfEqBot_apply (hab : a ≤ b) (ha : F.N a = ⊥) (x : F.detLine a) :
    haveI : Subsingleton (F.N a) := Submodule.subsingleton_iff_eq_bot.2 ha
    haveI := projective_reducedSubquotient (by simp [ha] : I • F.N a ≤ F.N b)
    detLineEquivOfEqBot hab ha x = detLineExtend hab (by simp [ha] : I • F.N a ≤ F.N b)
      (x ⊗ₜ (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
        (F.ReducedSubquotient a b)).symm 1) := by
  simp [detLineEquivOfEqBot]

/-! ### Refinement -/

section Refinement

variable {G : I.Filtration M} {s : ℕ → ℕ}

variable (F G) in
omit [F.HasProjectiveGradedPieces] in
/-- Reduced subquotients of two filtrations with the same end steps are isomorphic. -/
noncomputable def reducedSubquotientCongr {i j k l : ℕ} (hi : F.N i = G.N k)
    (hj : F.N j = G.N l) : F.ReducedSubquotient i j ≃ₗ[A ⧸ I] G.ReducedSubquotient k l :=
  LinearEquiv.baseChange A (A ⧸ I) ((F.N i).Subquotient (F.N j)) ((G.N k).Subquotient (G.N l))
    (Submodule.subquotientEquivOfEq (F.N j) (F.N i) (G.N l) (G.N k) hj hi)

omit [F.HasProjectiveGradedPieces] in
/-- If the steps of `F` are the steps `s i` of `G`, then `I` kills `N (s i) / N (s (i + 1))`. -/
theorem smul_N_le_of_refinement (hF : ∀ i, F.N i = G.N (s i)) (i : ℕ) :
    I • G.N (s i) ≤ G.N (s (i + 1)) := by
  simpa only [hF] using F.smul_le i

omit [F.HasProjectiveGradedPieces] in
/-- A filtration refined by one with finite projective graded pieces has finite projective graded
pieces. -/
theorem HasProjectiveGradedPieces.of_refinement [G.HasProjectiveGradedPieces]
    (hF : ∀ i, F.N i = G.N (s i)) : F.HasProjectiveGradedPieces := by
  have e (i : ℕ) := (reducedSubquotientCongr F G (hF i) (hF (i + 1))).symm
  have (i : ℕ) := projective_reducedSubquotient (smul_N_le_of_refinement hF i)
  exact ⟨fun i ↦ .equiv (e i), fun i ↦ .of_equiv' (e i)⟩

variable [G.HasProjectiveGradedPieces]

/-- The inductive step of `Ideal.Filtration.detLineRefine`. -/
private noncomputable def detLineRefineSucc (hs : Monotone s) (hF : ∀ i, F.N i = G.N (s i)) (h : ℕ)
    (e : G.detLine (s 0) ⊗[A ⧸ I] F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h)) :
    G.detLine (s 0) ⊗[A ⧸ I] F.detLine (h + 1) ≃ₗ[A ⧸ I] G.detLine (s (h + 1)) :=
  have hI := smul_N_le_of_refinement hF h
  haveI := projective_reducedSubquotient hI
  (F.detLineSuccEquiv h).symm.lTensor (G.detLine (s 0)) ≪≫ₗ
    (TensorProduct.assoc (A ⧸ I) (G.detLine (s 0)) (F.detLine h)
      (F.detSubquotient (F.smul_le h))).symm ≪≫ₗ
    TensorProduct.congr e
      (reducedSubquotientCongr F G (hF h) (hF (h + 1))).projectiveDeterminantCongr ≪≫ₗ
    detLineExtend (hs h.le_succ) hI

/-- **The determinant line is invariant under refinement.** If the steps of `F` are the steps
`s 0 ≤ s 1 ≤ ⋯` of `G`, the determinant line of the first `s h` steps of `G` is that of the first
`s 0` steps of `G` tensored with that of the first `h` steps of `F`. -/
noncomputable def detLineRefine (hs : Monotone s) (hF : ∀ i, F.N i = G.N (s i)) (h : ℕ) :
    G.detLine (s 0) ⊗[A ⧸ I] F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h) :=
  Nat.rec (motive := fun h ↦ G.detLine (s 0) ⊗[A ⧸ I] F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h))
    ((PiTensorProduct.isEmptyEquiv (Fin 0)).lTensor (G.detLine (s 0)) ≪≫ₗ
      TensorProduct.rid (A ⧸ I) (G.detLine (s 0)))
    (detLineRefineSucc hs hF) h

theorem detLineRefine_zero_tmul (hs : Monotone s) (hF : ∀ i, F.N i = G.N (s i))
    (x : G.detLine (s 0)) (y : F.detLine 0) :
    detLineRefine hs hF 0 (x ⊗ₜ y) = PiTensorProduct.isEmptyEquiv (Fin 0) y • x := by
  simp [detLineRefine]

theorem detLineRefine_succ_tmul (hs : Monotone s) (hF : ∀ i, F.N i = G.N (s i)) (h : ℕ)
    (x : G.detLine (s 0)) (y : F.detLine h) (u : F.detSubquotient (F.smul_le h)) :
    haveI := projective_reducedSubquotient (smul_N_le_of_refinement hF h)
    detLineRefine hs hF (h + 1) (x ⊗ₜ F.detLineSuccEquiv h (y ⊗ₜ u)) =
      detLineExtend (hs h.le_succ) (smul_N_le_of_refinement hF h) (detLineRefine hs hF h (x ⊗ₜ y) ⊗ₜ
        (reducedSubquotientCongr F G (hF h) (hF (h + 1))).projectiveDeterminantCongr u) := by
  simp [detLineRefine, detLineRefineSucc]

/-- If the steps of `F` are the steps `0 = s 0 ≤ s 1 ≤ ⋯` of `G`, the determinant line of the
first `h` steps of `F` is that of the first `s h` steps of `G`. -/
noncomputable def detLineRefineOfEqZero (hs : Monotone s) (hF : ∀ i, F.N i = G.N (s i))
    (h₀ : s 0 = 0) (h : ℕ) : F.detLine h ≃ₗ[A ⧸ I] G.detLine (s h) :=
  haveI : IsEmpty (Fin (s 0)) := by rw [h₀]; infer_instance
  (TensorProduct.lid (A ⧸ I) _).symm ≪≫ₗ
    (PiTensorProduct.isEmptyEquiv (Fin (s 0))).symm.rTensor _ ≪≫ₗ detLineRefine hs hF h

theorem detLineRefineOfEqZero_apply (hs : Monotone s) (hF : ∀ i, F.N i = G.N (s i))
    (h₀ : s 0 = 0) (h : ℕ) (x : F.detLine h) :
    haveI : IsEmpty (Fin (s 0)) := by rw [h₀]; infer_instance
    detLineRefineOfEqZero hs hF h₀ h x =
      detLineRefine hs hF h (PiTensorProduct.tprod (A ⧸ I) isEmptyElim ⊗ₜ x) := by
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
    (reducedSubquotientCongr F G h₀ hk).projectiveDeterminantCongr ≪≫ₗ
    (detLineEquivDetSubquotient hI').symm

end Refinement

end Ideal.Filtration
