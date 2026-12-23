/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Filtration
public import TauCeti.Algebra.Module.Submodule.Quotient.Basic
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.TensorProduct.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Filtration.BaseChange

/-!
# Reduced subquotients of a filtration

Let `A` be a commutative ring with an ideal `I`, and let `N 0 ⊇ N 1 ⊇ ⋯` be an `I`-filtration of an
`A`-module (`Ideal.Filtration`), so that `I • N i ≤ N (i + 1)` and each graded piece `N i ⧸ N (i +
1)` is an `A ⧸ I`-module. This file studies the subquotients `N a / N b` between any two steps over
`A ⧸ I`, and shows that they are finite projective when the graded pieces are
(`Ideal.Filtration.HasFiniteProjectiveGradedPieces`) and `I • N a ≤ N b`: then `N a / N b` is an
iterated extension of finite projective `A ⧸ I`-modules.

## Implementation notes

The `A ⧸ I`-module structure on `N a / N b` is that of the base change `(A ⧸ I) ⊗[A] (N a / N b)`
(`Ideal.Filtration.ReducedSubquotient`), as in `Ideal.DemazureFiltration`. When `I • N a ≤ N b`
this is `N a / N b` itself (`Ideal.Filtration.mk_one_subquotient_bijective`). Without this
condition the base change is still finite, but it need not be projective: over `ℤ` with `I = (4)`,
the module `ℤ/8 × ℤ/2` is an extension of `ℤ/4` by `ℤ/4`, and its reduction is `ℤ/4 × ℤ/2`.

## Main definitions

* `Ideal.Filtration.ReducedSubquotient`: the subquotient `N a / N b` over `A ⧸ I`.
* `Ideal.Filtration.reducedSubquotientInclusion`, `Ideal.Filtration.reducedSubquotientProjection`:
  the maps `N b / N c → N a / N c` and `N a / N c → N a / N b` over `A ⧸ I`, for `a ≤ b ≤ c`.
* `Ideal.Filtration.reducedSubquotientCongr`: reduced subquotients of two filtrations with the same
  end steps are isomorphic.
* `Ideal.Filtration.reducedSubquotientSuccBaseChangeEquiv`: the graded pieces of the filtration by
  the base-changed steps, over `A' ⧸ I A'`, are the base changes of the graded pieces.
* `Ideal.Filtration.HasFiniteProjectiveGradedPieces`: the graded pieces are finite projective over
  `A ⧸ I`.

## Main results

* `Ideal.Filtration.exact_reducedSubquotientInclusion_projection`,
  `Ideal.Filtration.reducedSubquotientInclusion_injective`,
  `Ideal.Filtration.reducedSubquotientProjection_surjective`: the short exact sequence
  `0 → N b / N c → N a / N c → N a / N b → 0` over `A ⧸ I`, when `I • N a ≤ N c`.
* `Ideal.Filtration.finite_reducedSubquotient`, `Ideal.Filtration.projective_reducedSubquotient`:
  the reduction of `N a / N b` modulo `I` is finite, and it is projective when `I • N a ≤ N b`.
* `Ideal.Filtration.HasFiniteProjectiveGradedPieces.of_refinement`: a filtration refined by one with
  finite projective graded pieces has finite projective graded pieces.
* `Ideal.Filtration.HasFiniteProjectiveGradedPieces.baseChange`: so does the filtration by the
  base-changed steps, if `A' ⊗[A] N i → A' ⊗[A] M` is injective for all `i`.
-/

public section

open Module TensorProduct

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
theorem mk_one_subquotient_bijective (h : I • F.N a ≤ F.N b) :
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

/-- Reduced subquotients of two filtrations with the same end steps are isomorphic. -/
noncomputable def reducedSubquotientCongr {i j k l : ℕ} (hi : F.N i = G.N k)
    (hj : F.N j = G.N l) : F.ReducedSubquotient i j ≃ₗ[A ⧸ I] G.ReducedSubquotient k l :=
  LinearEquiv.baseChange A (A ⧸ I) ((F.N i).Subquotient (F.N j)) ((G.N k).Subquotient (G.N l))
    (Submodule.subquotientEquivOfEq (F.N j) (F.N i) (G.N l) (G.N k) hj hi)

variable {F G}

/-- The inclusion `N b / N c → N a / N c` sends `r ⊗ [x]` to `r ⊗ [x]`. -/
@[simp]
theorem reducedSubquotientInclusion_tmul (hab : a ≤ b) (c : ℕ) (r : A ⧸ I) (x : F.N b) :
    F.reducedSubquotientInclusion hab c (r ⊗ₜ Submodule.Quotient.mk x) =
      r ⊗ₜ Submodule.Quotient.mk ⟨x, F.antitone hab x.property⟩ := by
  simp [reducedSubquotientInclusion]

/-- The inclusion of `N a / N c` in itself is the identity. -/
@[simp]
theorem reducedSubquotientInclusion_self (a c : ℕ) :
    F.reducedSubquotientInclusion (le_refl a) c = LinearMap.id := by
  simp [reducedSubquotientInclusion]

/-- The projection `N a / N c → N a / N b` sends `r ⊗ [x]` to `r ⊗ [x]`. -/
@[simp]
theorem reducedSubquotientProjection_tmul (a : ℕ) (hbc : b ≤ c) (r : A ⧸ I) (x : F.N a) :
    F.reducedSubquotientProjection a hbc (r ⊗ₜ Submodule.Quotient.mk x) =
      r ⊗ₜ Submodule.Quotient.mk x := by
  simp [reducedSubquotientProjection]

/-- The projection of `N a / N b` onto itself is the identity. -/
@[simp]
theorem reducedSubquotientProjection_self (a b : ℕ) :
    F.reducedSubquotientProjection a (le_refl b) = LinearMap.id := by
  simp [reducedSubquotientProjection]

/-- The isomorphism of reduced subquotients with the same end steps sends `r ⊗ [x]` to
`r ⊗ [x]`. -/
@[simp]
theorem reducedSubquotientCongr_tmul {i j k l : ℕ} (hi : F.N i = G.N k) (hj : F.N j = G.N l)
    (r : A ⧸ I) (x : F.N i) :
    reducedSubquotientCongr F G hi hj (r ⊗ₜ Submodule.Quotient.mk x) =
      r ⊗ₜ Submodule.Quotient.mk ⟨x, hi ▸ x.property⟩ := by
  simp [reducedSubquotientCongr]

/-- If `I • N a ≤ N c`, the map `N b / N c → N a / N c` of reduced subquotients is injective, for
`a ≤ b`. The hypothesis is needed: for `N i = 2 ^ i ℤ` and `I = (2)`, the reduction modulo `2` of
`2ℤ / 4ℤ → ℤ / 4ℤ` is zero. -/
theorem reducedSubquotientInclusion_injective (hab : a ≤ b) (h : I • F.N a ≤ F.N c) :
    Function.Injective (F.reducedSubquotientInclusion hab c) := by
  -- Both subquotients are killed by `I`, so the map is the inclusion `N b / N c → N a / N c`.
  have hb := mk_one_subquotient_bijective ((smul_mono_right I (F.antitone hab)).trans h)
  refine Function.Injective.of_comp_right ?_ hb.surjective
  have hcomp : F.reducedSubquotientInclusion hab c ∘
      TensorProduct.mk A (A ⧸ I) ((F.N b).Subquotient (F.N c)) 1 =
        TensorProduct.mk A (A ⧸ I) ((F.N a).Subquotient (F.N c)) 1 ∘
          Submodule.Subquotient.map LinearMap.id (F.antitone hab) le_rfl :=
    funext fun x ↦ by simp [reducedSubquotientInclusion]
  rw [hcomp]
  exact (mk_one_subquotient_bijective h).injective.comp
    ((Submodule.Subquotient.map_injective_iff _ _ _).2 inf_le_right)

/-- The projection `N a / N c → N a / N b` of reduced subquotients is surjective, for `b ≤ c`. -/
theorem reducedSubquotientProjection_surjective (a : ℕ) (hbc : b ≤ c) :
    Function.Surjective (F.reducedSubquotientProjection a hbc) :=
  LinearMap.baseChange_surjective _ <| (Submodule.Subquotient.map_surjective_iff _ _ _).2 <| by
    simp

/-- For `a ≤ b ≤ c`, the sequence `N b / N c → N a / N c → N a / N b` of reduced subquotients is
exact. With `Ideal.Filtration.reducedSubquotientInclusion_injective` and
`Ideal.Filtration.reducedSubquotientProjection_surjective` it is a short exact sequence when
`I • N a ≤ N c`. -/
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
class HasFiniteProjectiveGradedPieces : Prop where
  /-- The graded pieces are finite over `A ⧸ I`. -/
  finite_reducedSubquotient_succ (i : ℕ) : Module.Finite (A ⧸ I) (F.ReducedSubquotient i (i + 1))
  /-- The graded pieces are projective over `A ⧸ I`. -/
  projective_reducedSubquotient_succ (i : ℕ) :
    Module.Projective (A ⧸ I) (F.ReducedSubquotient i (i + 1))

attribute [instance] HasFiniteProjectiveGradedPieces.finite_reducedSubquotient_succ
  HasFiniteProjectiveGradedPieces.projective_reducedSubquotient_succ

/-- If `N a ≤ N b`, the reduced subquotient `N a / N b` is zero. -/
theorem subsingleton_reducedSubquotient (h : F.N a ≤ F.N b) :
    Subsingleton (F.ReducedSubquotient a b) :=
  have : Subsingleton ((F.N a).Subquotient (F.N b)) :=
    Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 h)
  inferInstance

/-- The reduced subquotient `N a / N a` is zero. -/
instance subsingleton_reducedSubquotient_self (a : ℕ) :
    Subsingleton (F.ReducedSubquotient a a) :=
  subsingleton_reducedSubquotient le_rfl

section Projective

variable [F.HasFiniteProjectiveGradedPieces]

/-- If the graded pieces of a filtration are finite projective over `A ⧸ I`, then all reductions of
subquotients `N a / N b` modulo `I` are finite. -/
instance finite_reducedSubquotient (a b : ℕ) :
    Module.Finite (A ⧸ I) (F.ReducedSubquotient a b) := by
  obtain hba | hab := le_total b a
  · have := subsingleton_reducedSubquotient (F.antitone hba)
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
  · have := subsingleton_reducedSubquotient (F.antitone hba)
    infer_instance
  induction b, hab using Nat.le_induction with
  | base => infer_instance
  | succ b hab ih =>
    have := ih (h.trans (F.mono b))
    -- The sequence `0 → N b / N (b + 1) → N a / N (b + 1) → N a / N b → 0` splits.
    obtain ⟨e, -⟩ := (exact_reducedSubquotientInclusion_projection hab
      b.le_succ).exists_linearEquiv_prod_of_projective (reducedSubquotientInclusion_injective hab h)
        (reducedSubquotientProjection_surjective a _)
    exact .of_equiv' e.symm

end Projective

/-! ### Refinement -/

section Refinement

variable {s : ℕ → ℕ}

/-- If the steps of `F` are the steps `s i` of `G`, then `I` kills `N (s i) / N (s (i + 1))`. -/
theorem smul_N_le_of_refinement (hF : ∀ i, F.N i = G.N (s i)) (i : ℕ) :
    I • G.N (s i) ≤ G.N (s (i + 1)) := by
  simpa only [hF] using F.smul_le i

/-- A filtration refined by one with finite projective graded pieces has finite projective graded
pieces. -/
theorem HasFiniteProjectiveGradedPieces.of_refinement [G.HasFiniteProjectiveGradedPieces]
    (hF : ∀ i, F.N i = G.N (s i)) : F.HasFiniteProjectiveGradedPieces := by
  have e (i : ℕ) := (reducedSubquotientCongr F G (hF i) (hF (i + 1))).symm
  have (i : ℕ) := projective_reducedSubquotient (smul_N_le_of_refinement hF i)
  exact ⟨fun i ↦ .equiv (e i), fun i ↦ .of_equiv' (e i)⟩

end Refinement

/-! ### Base change -/

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A']
  {G : (I.map (algebraMap A A')).Filtration (A' ⊗[A] M)}

/-- If the steps `i` and `i + 1` of a filtration `G` of `A' ⊗[A] M` are the `A'`-spans of those of
`F`, and `A' ⊗[A] N i → A' ⊗[A] M` is injective, the `i`-th graded piece of `G` over `A' ⧸ I A'` is
the base change along `A ⧸ I → A' ⧸ I A'` of the `i`-th graded piece of `F`. -/
noncomputable def reducedSubquotientSuccBaseChangeEquiv {i : ℕ}
    (hinj : Function.Injective ((F.N i).subtype.lTensor A')) (hi : G.N i = (F.N i).baseChange A')
    (hi' : G.N (i + 1) = (F.N (i + 1)).baseChange A') :
    (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.ReducedSubquotient i (i + 1)
      ≃ₗ[A' ⧸ I.map (algebraMap A A')] G.ReducedSubquotient i (i + 1) :=
  AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A' ⧸ I.map (algebraMap A A'))
      (A' ⧸ I.map (algebraMap A A')) ((F.N i).Subquotient (F.N (i + 1))) ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A A' (A' ⧸ I.map (algebraMap A A'))
      (A' ⧸ I.map (algebraMap A A')) ((F.N i).Subquotient (F.N (i + 1)))).symm ≪≫ₗ
    LinearEquiv.baseChange A' (A' ⧸ I.map (algebraMap A A'))
      (A' ⊗[A] (F.N i).Subquotient (F.N (i + 1))) ((G.N i).Subquotient (G.N (i + 1)))
      (F.baseChangeGrEquiv hinj ≪≫ₗ
        Submodule.subquotientEquivOfEq ((F.N (i + 1)).baseChange A') ((F.N i).baseChange A')
          (G.N (i + 1)) (G.N i) hi'.symm hi.symm)

/-- The comparison of graded pieces sends `a ⊗ (1 ⊗ [x])` to `a ⊗ [1 ⊗ x]`. -/
@[simp]
theorem reducedSubquotientSuccBaseChangeEquiv_tmul {i : ℕ}
    (hinj : Function.Injective ((F.N i).subtype.lTensor A')) (hi : G.N i = (F.N i).baseChange A')
    (hi' : G.N (i + 1) = (F.N (i + 1)).baseChange A') (a : A' ⧸ I.map (algebraMap A A'))
    (x : F.N i) :
    reducedSubquotientSuccBaseChangeEquiv hinj hi hi' (a ⊗ₜ (1 ⊗ₜ Submodule.Quotient.mk x)) =
      a ⊗ₜ Submodule.Quotient.mk ⟨(1 : A') ⊗ₜ[A] (x : M), by
        rw [hi]; exact Submodule.tmul_mem_baseChange_of_mem 1 x.property⟩ := by
  simp [reducedSubquotientSuccBaseChangeEquiv]

/-- If the graded pieces of `F` are finite projective and `A' ⊗[A] N i → A' ⊗[A] M` is injective for
all `i`, the filtration of `A' ⊗[A] M` by the `A'`-spans of the steps of `F` has finite projective
graded pieces. -/
theorem HasFiniteProjectiveGradedPieces.baseChange [F.HasFiniteProjectiveGradedPieces]
    (hinj : ∀ i, Function.Injective ((F.N i).subtype.lTensor A'))
    (hG : ∀ i, G.N i = (F.N i).baseChange A') : G.HasFiniteProjectiveGradedPieces := by
  have e (i : ℕ) := reducedSubquotientSuccBaseChangeEquiv (hinj i) (hG i) (hG (i + 1))
  exact ⟨fun i ↦ .equiv (e i), fun i ↦ .of_equiv' (e i)⟩

end BaseChange

end Ideal.Filtration
