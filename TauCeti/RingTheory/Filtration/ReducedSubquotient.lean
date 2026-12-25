/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Filtration
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.TensorProduct.Submodule
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Subquotient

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
this is `N a / N b` itself (`Submodule.mk_one_subquotient_bijective`). Without this
condition the base change is still finite, but it need not be projective: over `ℤ` with `I = (4)`,
the module `ℤ/8 × ℤ/2` is an extension of `ℤ/4` by `ℤ/4`, and its reduction is `ℤ/4 × ℤ/2`.

## Main definitions

* `Ideal.Filtration.ReducedSubquotient`: the subquotient `N a / N b` over `A ⧸ I`.
* `Ideal.Filtration.reducedSubquotientInclusion`, `Ideal.Filtration.reducedSubquotientProjection`:
  the maps `N b / N c → N a / N c` and `N a / N c → N a / N b` over `A ⧸ I`, for `a ≤ b ≤ c`.
* `Ideal.Filtration.reducedSubquotientCongr`: an isomorphism of modules that carries two steps of
  one filtration onto two steps of another identifies their reduced subquotients.
* `Ideal.Filtration.reducedSubquotientBaseChangeEquiv`: the reduced subquotients of the filtration
  by the base-changed steps are base changes, if `A' ⊗[A] N a → A' ⊗[A] M` is injective.
* `Ideal.Filtration.HasFiniteProjectiveGradedPieces`: the graded pieces are finite projective over
  `A ⧸ I`.

## Main results

* `Ideal.Filtration.exact_reducedSubquotientInclusion_projection`,
  `Ideal.Filtration.reducedSubquotientInclusion_injective`,
  `Ideal.Filtration.reducedSubquotientProjection_surjective`: the short exact sequence
  `0 → N b / N c → N a / N c → N a / N b → 0` over `A ⧸ I`, when `I • N a ≤ N c`.
* `Ideal.Filtration.span_one_tmul_mk_eq_top_iff`: the classes of vectors from a set `s ⊆ N a` span
  the reduction of `N a / N b` modulo `I` exactly when `N a ≤ span s + N b`.
* `Ideal.Filtration.finite_reducedSubquotient`, `Ideal.Filtration.projective_reducedSubquotient`:
  the reduction of `N a / N b` modulo `I` is finite, and it is projective when `I • N a ≤ N b`.
* `Ideal.Filtration.HasFiniteProjectiveGradedPieces.of_refinement`,
  `Ideal.Filtration.HasFiniteProjectiveGradedPieces.baseChange`: finite projective graded pieces
  pass to filtrations by some of the steps, and to the filtration by the base-changed steps if
  `A' ⊗[A] N i → A' ⊗[A] M` is injective for all `i`.
-/

public section

open Module TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {M' : Type*} [AddCommGroup M'] [Module A M'] (F : I.Filtration M) (G : I.Filtration M')
  {a b c d i j k l : ℕ}

/-! ### Reduced subquotients -/

/-- The subquotient `N a / N b` of an `I`-filtration, reduced modulo `I`. When `I • N a ≤ N b` it
is the subquotient itself, with its `A ⧸ I`-module structure. -/
abbrev ReducedSubquotient (a b : ℕ) : Type _ :=
  (A ⧸ I) ⊗[A] (F.N a).Subquotient (F.N b)

/-- The map `N b / N c → N a / N c` of reduced subquotients induced by the inclusion
`N b ≤ N a`, for `a ≤ b`. -/
noncomputable def reducedSubquotientInclusion (hab : a ≤ b) (c : ℕ) :
    F.ReducedSubquotient b c →ₗ[A ⧸ I] F.ReducedSubquotient a c :=
  (Submodule.Subquotient.map LinearMap.id (F.antitone hab) le_rfl).baseChange (A ⧸ I)

/-- The projection `N a / N c → N a / N b` of reduced subquotients, for `b ≤ c`. -/
noncomputable def reducedSubquotientProjection (a : ℕ) (hbc : b ≤ c) :
    F.ReducedSubquotient a c →ₗ[A ⧸ I] F.ReducedSubquotient a b :=
  (Submodule.Subquotient.map LinearMap.id le_rfl (F.antitone hbc)).baseChange (A ⧸ I)

/-- An isomorphism `e : M ≃ M'` that carries two steps of `F` onto two steps of `G` identifies their
reduced subquotients. For `e` the identity, this compares two filtrations of `M` with the same end
steps. -/
noncomputable def reducedSubquotientCongr (e : M ≃ₗ[A] M') (hi : (F.N i).map e.toLinearMap = G.N k)
    (hj : (F.N j).map e.toLinearMap = G.N l) :
    F.ReducedSubquotient i j ≃ₗ[A ⧸ I] G.ReducedSubquotient k l :=
  LinearEquiv.baseChange A (A ⧸ I) ((F.N i).Subquotient (F.N j)) ((G.N k).Subquotient (G.N l))
    (Submodule.Subquotient.congr e hi hj)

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

/-- The inclusions `N c / N d → N b / N d → N a / N d` compose to the inclusion. -/
@[simp]
theorem reducedSubquotientInclusion_comp (hab : a ≤ b) (hbc : b ≤ c) (d : ℕ) :
    F.reducedSubquotientInclusion hab d ∘ₗ F.reducedSubquotientInclusion hbc d =
      F.reducedSubquotientInclusion (hab.trans hbc) d := by
  ext x
  simp

/-- The projections `N a / N d → N a / N c → N a / N b` compose to the projection. -/
@[simp]
theorem reducedSubquotientProjection_comp (a : ℕ) (hbc : b ≤ c) (hcd : c ≤ d) :
    F.reducedSubquotientProjection a hbc ∘ₗ F.reducedSubquotientProjection a hcd =
      F.reducedSubquotientProjection a (hbc.trans hcd) := by
  ext x
  simp

/-- The two maps `N b / N d → N a / N c`, through `N a / N d` and through `N b / N c`, agree. -/
theorem reducedSubquotientProjection_comp_inclusion (hab : a ≤ b) (hcd : c ≤ d) :
    F.reducedSubquotientProjection a hcd ∘ₗ F.reducedSubquotientInclusion hab d =
      F.reducedSubquotientInclusion hab c ∘ₗ F.reducedSubquotientProjection b hcd := by
  ext x
  simp

/-- The isomorphism of reduced subquotients induced by `e` sends `r ⊗ [x]` to `r ⊗ [e x]`. -/
@[simp]
theorem reducedSubquotientCongr_tmul (e : M ≃ₗ[A] M') (hi : (F.N i).map e.toLinearMap = G.N k)
    (hj : (F.N j).map e.toLinearMap = G.N l) (r : A ⧸ I) (x : F.N i) :
    reducedSubquotientCongr F G e hi hj (r ⊗ₜ Submodule.Quotient.mk x) =
      r ⊗ₜ Submodule.Quotient.mk ⟨e x, hi ▸ Submodule.mem_map_of_mem x.property⟩ := by
  simp [reducedSubquotientCongr]

/-- The identity induces the identity on reduced subquotients. -/
@[simp]
theorem reducedSubquotientCongr_refl (hi : (F.N i).map (LinearEquiv.refl A M).toLinearMap = F.N i)
    (hj : (F.N j).map (LinearEquiv.refl A M).toLinearMap = F.N j) :
    reducedSubquotientCongr F F (.refl A M) hi hj = .refl (A ⧸ I) _ := by
  refine LinearEquiv.toLinearMap_injective ?_
  ext x
  simp

/-- Isomorphisms of reduced subquotients compose as the isomorphisms of modules inducing them. -/
@[simp]
theorem reducedSubquotientCongr_trans {M'' : Type*} [AddCommGroup M''] [Module A M'']
    {H : I.Filtration M''} {m n : ℕ} (e : M ≃ₗ[A] M') (e' : M' ≃ₗ[A] M'')
    (hi : (F.N i).map e.toLinearMap = G.N k) (hj : (F.N j).map e.toLinearMap = G.N l)
    (hk : (G.N k).map e'.toLinearMap = H.N m) (hl : (G.N l).map e'.toLinearMap = H.N n) :
    reducedSubquotientCongr F G e hi hj ≪≫ₗ reducedSubquotientCongr G H e' hk hl =
      reducedSubquotientCongr F H (e ≪≫ₗ e')
        (by rw [LinearEquiv.coe_trans, Submodule.map_comp, hi, hk])
        (by rw [LinearEquiv.coe_trans, Submodule.map_comp, hj, hl]) := by
  refine LinearEquiv.toLinearMap_injective ?_
  ext x
  simp

/-- The inverse of the isomorphism of reduced subquotients induced by `e` is induced by `e⁻¹`. -/
@[simp]
theorem reducedSubquotientCongr_symm (e : M ≃ₗ[A] M') (hi : (F.N i).map e.toLinearMap = G.N k)
    (hj : (F.N j).map e.toLinearMap = G.N l) :
    (reducedSubquotientCongr F G e hi hj).symm =
      reducedSubquotientCongr G F e.symm ((Submodule.map_symm_eq_iff e).2 hi)
        ((Submodule.map_symm_eq_iff e).2 hj) := by
  refine LinearEquiv.toLinearMap_injective ?_
  ext x
  simp [LinearEquiv.symm_apply_eq]

/-- If `I • N a ≤ N c`, the map `N b / N c → N a / N c` of reduced subquotients is injective, for
`a ≤ b`. The hypothesis is needed: for `N i = 2 ^ i ℤ` and `I = (2)`, the reduction modulo `2` of
`2ℤ / 4ℤ → ℤ / 4ℤ` is zero. -/
theorem reducedSubquotientInclusion_injective (hab : a ≤ b) (h : I • F.N a ≤ F.N c) :
    Function.Injective (F.reducedSubquotientInclusion hab c) := by
  -- Both subquotients are killed by `I`, so the map is the inclusion `N b / N c → N a / N c`.
  have hb := Submodule.mk_one_subquotient_bijective ((smul_mono_right I (F.antitone hab)).trans h)
  refine Function.Injective.of_comp_right ?_ hb.surjective
  have hcomp : F.reducedSubquotientInclusion hab c ∘
      TensorProduct.mk A (A ⧸ I) ((F.N b).Subquotient (F.N c)) 1 =
        TensorProduct.mk A (A ⧸ I) ((F.N a).Subquotient (F.N c)) 1 ∘
          Submodule.Subquotient.map LinearMap.id (F.antitone hab) le_rfl :=
    funext fun x ↦ by simp [reducedSubquotientInclusion]
  rw [hcomp]
  exact (Submodule.mk_one_subquotient_bijective h).injective.comp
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

/-- **Generators of a reduced subquotient.** The classes of vectors from a set `s ⊆ N a` span the
reduced subquotient `N a / N b` over `A ⧸ I` exactly when `N a ≤ span s + N b`. No condition on `a`
and `b` is needed, since a power of `I` kills `N a / N b`. -/
theorem span_one_tmul_mk_eq_top_iff {s : Set M} (hs : s ⊆ F.N a) :
    Submodule.span (A ⧸ I)
        ((fun x : F.N a ↦ (1 ⊗ₜ Submodule.Quotient.mk x : F.ReducedSubquotient a b)) ''
          (Subtype.val ⁻¹' s)) = ⊤ ↔
      F.N a ≤ Submodule.span A s ⊔ F.N b := by
  -- Inside `N a`, the vectors from `s` generate modulo `N b` exactly under this condition.
  have hsup : Submodule.span A (Subtype.val ⁻¹' s) ⊔ (F.N b).comap (F.N a).subtype = ⊤ ↔
      F.N a ≤ Submodule.span A s ⊔ F.N b := by
    have hspan : Submodule.span A (Subtype.val ⁻¹' s) =
        (Submodule.span A s).comap (F.N a).subtype := by
      rw [← Submodule.comap_map_eq_of_injective (F.N a).injective_subtype (Submodule.span A _),
        Submodule.map_span, Submodule.coe_subtype,
        Set.image_preimage_eq_of_subset (by simpa using hs)]
    have hinf : (F.N b).comap (F.N a).subtype = (F.N b ⊓ F.N a).comap (F.N a).subtype := by simp
    rw [hspan, hinf, ← Submodule.comap_sup_of_injective (F.N a).injective_subtype
      (by simpa using Submodule.span_le.2 hs) (by simp), Submodule.comap_subtype_eq_top,
      ← sup_inf_assoc_of_le _ (Submodule.span_le.2 hs), le_inf_iff, and_iff_left le_rfl]
  -- The span over `A ⧸ I` is the base change of the span `P` of the classes in `N a / N b`.
  let q := ((F.N b).comap (F.N a).subtype).mkQ
  set P := (Submodule.span A (Subtype.val ⁻¹' s)).map q with hP
  have hspan : Submodule.span (A ⧸ I) ((fun x : F.N a ↦ (1 ⊗ₜ Submodule.Quotient.mk x :
      F.ReducedSubquotient a b)) '' (Subtype.val ⁻¹' s)) = P.baseChange (A ⧸ I) := by
    rw [hP, Submodule.map_span, Submodule.baseChange_span, Set.image_image]
    simp [q]
  rw [hspan, ← hsup, sup_comm, ← Submodule.map_mkQ_eq_top]
  refine ⟨fun h ↦ ?_, fun h ↦ (congrArg _ h).trans (Submodule.baseChange_top _)⟩
  -- If this is everything, then `I`, and so each power of `I`, acts surjectively on the quotient
  -- by `P`, but a power of `I` kills it.
  have := (Submodule.baseChange_eq_top_iff_subsingleton (A ⧸ I) P).1 h
  have hI : (I • ⊤ : Submodule A (_ ⧸ P)) = ⊤ := Submodule.Quotient.subsingleton_iff.1
    (TensorProduct.quotTensorEquivQuotSMul _ I).symm.toEquiv.subsingleton
  have hann : I ^ (b - a) ≤ Module.annihilator A ((F.N a).Subquotient (F.N b)) := by
    rw [Submodule.annihilator_subquotient]
    exact fun r hr ↦ Submodule.mem_colon.2 fun x hx ↦
      F.antitone le_tsub_add (F.pow_smul_le (b - a) a (Submodule.smul_mem_smul hr hx))
  have hbot : (I ^ (b - a) • ⊤ : Submodule A (_ ⧸ P)) = ⊥ := by
    rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
    exact hann.trans (P.mkQ.annihilator_le_of_surjective P.mkQ_surjective)
  have htop := Submodule.sup_pow_smul_top_eq_top (bot_sup_eq _ |>.trans hI) (b - a)
  rw [bot_sup_eq, hbot] at htop
  exact Submodule.Quotient.subsingleton_iff.1
    ((Submodule.subsingleton_iff A).1 (subsingleton_of_bot_eq_top htop))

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
    Submodule.Subquotient.subsingleton_iff.2 h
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

variable {G : I.Filtration M} {s : ℕ → ℕ}

/-- If two consecutive steps of `F` are the steps `j` and `k` of `G`, then `I` kills the subquotient
`N j / N k` of `G`. -/
theorem smul_N_le_of_refinement (hi : F.N i = G.N j) (hi' : F.N (i + 1) = G.N k) :
    I • G.N j ≤ G.N k := by
  simpa only [hi, hi'] using F.smul_le i

/-- A filtration refined by one with finite projective graded pieces has finite projective graded
pieces. -/
theorem HasFiniteProjectiveGradedPieces.of_refinement [G.HasFiniteProjectiveGradedPieces]
    (hF : ∀ i, F.N i = G.N (s i)) : F.HasFiniteProjectiveGradedPieces := by
  have e (i : ℕ) := (reducedSubquotientCongr F G (.refl A M) (by simpa using hF i)
    (by simpa using hF (i + 1))).symm
  have (i : ℕ) := projective_reducedSubquotient (smul_N_le_of_refinement (hF i) (hF (i + 1)))
  exact ⟨fun i ↦ .equiv (e i), fun i ↦ .of_equiv' (e i)⟩

end Refinement

/-! ### Base change -/

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']
  {G : J.Filtration M'} (e : A' ⊗[A] M ≃ₗ[A'] M')

/-- Let `J` be an ideal of an `A`-algebra `A'` such that `A' ⧸ J` is an algebra over `A ⧸ I`, for
instance `J = I A'`, and let `G` be a `J`-filtration of `M' ≃ A' ⊗[A] M`. If the steps `a` and `b`
of `G` are the `A'`-spans of those of `F`, and `A' ⊗[A] N a → A' ⊗[A] M` is injective, the reduced
subquotient `N a / N b` of `G` over `A' ⧸ J` is the base change along `A ⧸ I → A' ⧸ J` of that of
`F`. -/
noncomputable def reducedSubquotientBaseChangeEquiv
    (hinj : Function.Injective ((F.N a).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b) :
    (A' ⧸ J) ⊗[A ⧸ I] F.ReducedSubquotient a b ≃ₗ[A' ⧸ J] G.ReducedSubquotient a b :=
  AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A' ⧸ J) (A' ⧸ J)
      ((F.N a).Subquotient (F.N b)) ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A A' (A' ⧸ J) (A' ⧸ J)
      ((F.N a).Subquotient (F.N b))).symm ≪≫ₗ
    LinearEquiv.baseChange A' (A' ⧸ J) (A' ⊗[A] (F.N a).Subquotient (F.N b))
      ((G.N a).Subquotient (G.N b))
      (Submodule.baseChangeSubquotientEquiv hinj
        ((le_total a b).imp (F.antitone ·) (F.antitone ·)) ≪≫ₗ
        Submodule.Subquotient.congr e ha hb)

/-- The comparison of reduced subquotients sends `r ⊗ (1 ⊗ [x])` to `r ⊗ [e (1 ⊗ x)]`. -/
@[simp]
theorem reducedSubquotientBaseChangeEquiv_tmul
    (hinj : Function.Injective ((F.N a).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b) (r : A' ⧸ J) (x : F.N a) :
    reducedSubquotientBaseChangeEquiv e hinj ha hb (r ⊗ₜ (1 ⊗ₜ Submodule.Quotient.mk x)) =
      r ⊗ₜ Submodule.Quotient.mk ⟨e ((1 : A') ⊗ₜ[A] (x : M)), ha ▸ Submodule.mem_map_of_mem
        (Submodule.tmul_mem_baseChange_of_mem 1 x.property)⟩ := by
  simp [reducedSubquotientBaseChangeEquiv]

/-- **Base change of reduced subquotients along a tower** `A → A' → B`: if the isomorphisms
`e : A' ⊗[A] M ≃ M'`, `e' : B ⊗[A'] M' ≃ M''` and `e'' : B ⊗[A] M ≃ M''` satisfy
`e' (1 ⊗ e (1 ⊗ x)) = e'' (1 ⊗ x)`, the iterated base change is the base change to `B`. -/
theorem reducedSubquotientBaseChangeEquiv_trans {B : Type*} [CommRing B] [Algebra A B]
    [Algebra A' B] [IsScalarTower A A' B] {K : Ideal B} [Algebra (A ⧸ I) (B ⧸ K)]
    [IsScalarTower A (A ⧸ I) (B ⧸ K)] [Algebra (A' ⧸ J) (B ⧸ K)]
    [IsScalarTower A' (A' ⧸ J) (B ⧸ K)] {M'' : Type*} [AddCommGroup M''] [Module B M'']
    {H : K.Filtration M''} (e' : B ⊗[A'] M' ≃ₗ[B] M'') (e'' : B ⊗[A] M ≃ₗ[B] M'')
    (he : ∀ x, e' (1 ⊗ₜ e (1 ⊗ₜ x)) = e'' (1 ⊗ₜ x))
    (hinj : Function.Injective ((F.N a).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b)
    (hinj' : Function.Injective ((G.N a).subtype.lTensor B))
    (ha' : ((G.N a).baseChange B).map e'.toLinearMap = H.N a)
    (hb' : ((G.N b).baseChange B).map e'.toLinearMap = H.N b) (r : B ⧸ K)
    (x : F.ReducedSubquotient a b) :
    reducedSubquotientBaseChangeEquiv e' hinj' ha' hb'
        (r ⊗ₜ reducedSubquotientBaseChangeEquiv e hinj ha hb (1 ⊗ₜ x)) =
      reducedSubquotientBaseChangeEquiv e''
        (Submodule.lTensor_subtype_injective_of_baseChange e hinj (by rwa [ha]))
        (by rw [← ha', ← ha]; exact (Submodule.map_baseChange_baseChange _ _ _ he _).symm)
        (by rw [← hb', ← hb]; exact (Submodule.map_baseChange_baseChange _ _ _ he _).symm)
        (r ⊗ₜ x) := by
  obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq I x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [he]

/-- **Base change of reduced subquotients along the identity** of `A` is the isomorphism induced by
`f : M ≃ M'`, if `e : A ⊗[A] M ≃ M'` sends `1 ⊗ x` to `f x`. -/
theorem reducedSubquotientBaseChangeEquiv_self {M' : Type*} [AddCommGroup M'] [Module A M']
    {G : I.Filtration M'} (e : A ⊗[A] M ≃ₗ[A] M') (f : M ≃ₗ[A] M') (he : ∀ x, e (1 ⊗ₜ x) = f x)
    (ha : (F.N a).map f.toLinearMap = G.N a) (hb : (F.N b).map f.toLinearMap = G.N b)
    (x : F.ReducedSubquotient a b) :
    reducedSubquotientBaseChangeEquiv e
        (Module.Flat.lTensor_preserves_injective_linearMap _ (F.N a).injective_subtype)
        ((Submodule.map_baseChange_self _ _ he _).trans ha)
        ((Submodule.map_baseChange_self _ _ he _).trans hb) (1 ⊗ₜ x) =
      reducedSubquotientCongr F G f ha hb x := by
  obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq I x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [he]

/-- The inclusion `N b / N c → N a / N c` of reduced subquotients commutes with base change. -/
theorem reducedSubquotientInclusion_baseChange (hab : a ≤ b)
    (hinj : Function.Injective ((F.N a).subtype.lTensor A'))
    (hinj' : Function.Injective ((F.N b).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b)
    (hc : ((F.N c).baseChange A').map e.toLinearMap = G.N c) (r : A' ⧸ J)
    (x : F.ReducedSubquotient b c) :
    G.reducedSubquotientInclusion hab c (reducedSubquotientBaseChangeEquiv e hinj' hb hc (r ⊗ₜ x)) =
      reducedSubquotientBaseChangeEquiv e hinj ha hc
        (r ⊗ₜ F.reducedSubquotientInclusion hab c x) := by
  obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq I x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp

/-- The projection `N a / N c → N a / N b` of reduced subquotients commutes with base change. -/
theorem reducedSubquotientProjection_baseChange (hbc : b ≤ c)
    (hinj : Function.Injective ((F.N a).subtype.lTensor A'))
    (ha : ((F.N a).baseChange A').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange A').map e.toLinearMap = G.N b)
    (hc : ((F.N c).baseChange A').map e.toLinearMap = G.N c) (r : A' ⧸ J)
    (x : F.ReducedSubquotient a c) :
    G.reducedSubquotientProjection a hbc
        (reducedSubquotientBaseChangeEquiv e hinj ha hc (r ⊗ₜ x)) =
      reducedSubquotientBaseChangeEquiv e hinj ha hb
        (r ⊗ₜ F.reducedSubquotientProjection a hbc x) := by
  obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq I x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp

/-- **Base change of reduced subquotients is natural** for isomorphisms: if `f : M ≃ M₁` carries two
steps of `F` onto two steps of `F₁`, and `e`, `e₁` carry `f` to `f' : M' ≃ M₁'`, the base change of
the isomorphism of reduced subquotients induced by `f` is the one induced by `f'`. -/
theorem reducedSubquotientCongr_baseChange {M₁ M₁' : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₁'] [Module A' M₁'] {F₁ : I.Filtration M₁} {G₁ : J.Filtration M₁'}
    (e₁ : A' ⊗[A] M₁ ≃ₗ[A'] M₁') (f : M ≃ₗ[A] M₁) (f' : M' ≃ₗ[A'] M₁')
    (hf : ∀ x, f' (e (1 ⊗ₜ x)) = e₁ (1 ⊗ₜ f x))
    (hinj : Function.Injective ((F.N i).subtype.lTensor A'))
    (hi : ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hj : ((F.N j).baseChange A').map e.toLinearMap = G.N j)
    (hinj₁ : Function.Injective ((F₁.N k).subtype.lTensor A'))
    (hk : ((F₁.N k).baseChange A').map e₁.toLinearMap = G₁.N k)
    (hl : ((F₁.N l).baseChange A').map e₁.toLinearMap = G₁.N l)
    (hik : (F.N i).map f.toLinearMap = F₁.N k) (hjl : (F.N j).map f.toLinearMap = F₁.N l)
    (hik' : (G.N i).map f'.toLinearMap = G₁.N k) (hjl' : (G.N j).map f'.toLinearMap = G₁.N l)
    (r : A' ⧸ J) (x : F.ReducedSubquotient i j) :
    reducedSubquotientCongr G G₁ f' hik' hjl'
        (reducedSubquotientBaseChangeEquiv e hinj hi hj (r ⊗ₜ x)) =
      reducedSubquotientBaseChangeEquiv e₁ hinj₁ hk hl
        (r ⊗ₜ reducedSubquotientCongr F F₁ f hik hjl x) := by
  obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq I x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [hf]

/-- If the graded pieces of `F` are finite projective and `A' ⊗[A] N i → A' ⊗[A] M` is injective for
all `i`, a filtration of `M' ≃ A' ⊗[A] M` by the `A'`-spans of the steps of `F` has finite
projective graded pieces. -/
theorem HasFiniteProjectiveGradedPieces.baseChange [F.HasFiniteProjectiveGradedPieces]
    (hinj : ∀ i, Function.Injective ((F.N i).subtype.lTensor A'))
    (hG : ∀ i, ((F.N i).baseChange A').map e.toLinearMap = G.N i) :
    G.HasFiniteProjectiveGradedPieces := by
  have e' (i : ℕ) := reducedSubquotientBaseChangeEquiv e (hinj i) (hG i) (hG (i + 1))
  exact ⟨fun i ↦ .equiv (e' i), fun i ↦ .of_equiv' (e' i)⟩

end BaseChange

end Ideal.Filtration
