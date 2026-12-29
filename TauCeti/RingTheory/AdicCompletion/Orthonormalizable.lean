/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RingTheory.AdicCompletion.Bijective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.Flat.TensorProduct
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.Flat.Hom
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.ResidueBasis
import TauCeti.RingTheory.Ideal.Operations

/-!
# Orthonormalizable modules

Let `I` be an ideal of a commutative ring `R`. An `R`-module `V` is *orthonormalizable* for `I`
when it is `I`-adically complete and separated and every reduction `V ⧸ Iⁿ V` is free over
`R ⧸ Iⁿ`. For a complete local noetherian ring and its maximal ideal `𝔪`, these are the
underlying modules of Emerton's orthonormalizable admissible representations, the coefficient
families of the `p`-adic local Langlands correspondence over deformation rings. Over the ring of
integers `O` of a finite extension of `ℚ_p` they are the unit balls `c₀(ι, O)` of `p`-adic
Banach spaces with an orthonormal basis.

The main result is that such a module is the completion of the free module on any lift of a basis
of `V ⧸ I V` over `R ⧸ I` (`TauCeti.IsOrthonormalizable.adicCompletionEquivOfBasis`). The
reductions modulo `Iⁿ` of the comparison map are bijective because they are bijective modulo `I`
and the reductions of `V` are projective (`AdicCompletion.map_bijective_of_projective`). For a
finitely generated ideal this characterizes orthonormalizable modules as the completions of free
modules (`TauCeti.isOrthonormalizable_iff_exists_linearEquiv`).

## Main definitions

* `TauCeti.IsOrthonormalizable I V`: `V` is `I`-adically complete and every `V ⧸ Iⁿ V` is free
  over `R ⧸ Iⁿ`.
* `TauCeti.IsOrthonormalizable.adicCompletionEquivOfBasis`: the linear equivalence from the
  completion of the free module on a lifted basis.

## Main statements

* `TauCeti.IsOrthonormalizable.of_free`: a complete free module is orthonormalizable, as is a
  finite free module over a complete ring (`TauCeti.IsOrthonormalizable.of_finite_free`).
* `TauCeti.IsOrthonormalizable.adicCompletion`: for `I` finitely generated, the completion of a
  module whose reductions are free, such as a free module, is orthonormalizable.
* `TauCeti.IsOrthonormalizable.of_flat`: over a local ring, a flat module complete for the maximal
  ideal is orthonormalizable.
* `TauCeti.IsOrthonormalizable.bijective_map_linearCombination`: lifted bases induce a
  bijection on completions.
* `TauCeti.IsOrthonormalizable.exists_comp_comp_eq_self_and_sub_mem`: for a maximal ideal `I`,
  every map from a complete module to an orthonormalizable one has a generalized inverse `σ`, with
  `σ ∘ f ∘ σ = σ` exactly and `f ∘ σ ∘ f = f` modulo `I`.
* `TauCeti.isOrthonormalizable_iff_exists_linearEquiv`: for `I` finitely generated, `V` is
  orthonormalizable exactly when it is isomorphic to the completion of a free module.
* `TauCeti.IsOrthonormalizable.flat`: over a noetherian ring an orthonormalizable module is
  flat.
* `TauCeti.IsOrthonormalizable.isAdicComplete_tensorProduct_left` and
  `TauCeti.IsOrthonormalizable.isAdicComplete_tensorProduct_right`: over a noetherian ring,
  `V ⊗[R] M` and `M ⊗[R] V` are `I`-adically complete for every finite module `M`, so they need no
  further completion.
* `TauCeti.IsOrthonormalizable.lTensorHomToHomLTensor_bijective`: over a noetherian ring,
  `V ⊗[R] Hom(M, N) → Hom(M, V ⊗[R] N)` is bijective for every finite module `M`.
* `TauCeti.IsOrthonormalizable.baseChange`: for a finite `R`-algebra `B` over a noetherian ring,
  `B ⊗[R] V` is an orthonormalizable `B`-module for the extended ideal `I B`.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Appendix B, Definition B.1, Lemma B.2 and Lemma B.6.
-/

public section

open Module Submodule TensorProduct

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] {I : Ideal R} {V : Type v} [AddCommGroup V] [Module R V]
  {W : Type*} [AddCommGroup W] [Module R W]

/-- An `R`-module `V` is *orthonormalizable* for an ideal `I` when it is `I`-adically complete and
separated and every reduction `V ⧸ Iⁿ V` is free over `R ⧸ Iⁿ`. -/
@[mk_iff]
class IsOrthonormalizable (I : Ideal R) (V : Type v) [AddCommGroup V] [Module R V] : Prop where
  isAdicComplete : IsAdicComplete I V
  free_quotientSMulTop (n : ℕ) : Module.Free (R ⧸ I ^ n) (V ⧸ (I ^ n • ⊤ : Submodule R V))

namespace IsOrthonormalizable

attribute [instance] isAdicComplete free_quotientSMulTop

/-- The reduction modulo `I` of an orthonormalizable module is free over `R ⧸ I`. -/
instance free_quotientSMulTop_one [h : IsOrthonormalizable I V] :
    Module.Free (R ⧸ I) (V ⧸ (I • ⊤ : Submodule R V)) := by
  rw [← pow_one I]
  exact h.free_quotientSMulTop 1

/-- An `I`-adically complete free module is orthonormalizable. -/
theorem of_free [Module.Free R V] [IsAdicComplete I V] : IsOrthonormalizable I V where
  isAdicComplete := ‹_›
  free_quotientSMulTop _ := inferInstance

/-- The zero module is orthonormalizable. -/
instance of_subsingleton [Subsingleton V] : IsOrthonormalizable I V :=
  of_free

/-- A finite free module over an `I`-adically complete ring is orthonormalizable. In particular
the ring itself is. -/
instance of_finite_free [IsAdicComplete I R] [Module.Free R V] [Module.Finite R V] :
    IsOrthonormalizable I V :=
  have : IsAdicComplete I V := .of_finite_projective I V
  of_free

/-- Orthonormalizability is invariant under linear equivalence. -/
theorem of_linearEquiv [IsOrthonormalizable I V] (e : V ≃ₗ[R] W) : IsOrthonormalizable I W where
  isAdicComplete := .of_linearEquiv e
  free_quotientSMulTop _ := .of_equiv <|
    (e.quotientSMulTopCongr _).extendScalarsOfSurjective Ideal.Quotient.mk_surjective

/-- **Complete flat modules over a local ring are orthonormalizable.** Over a local ring with
maximal ideal `𝔪`, a flat `𝔪`-adically complete module `V` has reductions `V ⧸ 𝔪ⁿ V` flat over the
local ring `R ⧸ 𝔪ⁿ`, whose maximal ideal is nilpotent, so they are free of arbitrary rank. Neither
`V` nor `R` need be noetherian or finitely generated. -/
theorem of_flat [IsLocalRing R] [Module.Flat R V] [IsAdicComplete (IsLocalRing.maximalIdeal R) V] :
    IsOrthonormalizable (IsLocalRing.maximalIdeal R) V where
  isAdicComplete := ‹_›
  free_quotientSMulTop n := by
    set 𝔪 := IsLocalRing.maximalIdeal R
    rcases eq_or_ne n 0 with rfl | hn
    · have : Subsingleton (V ⧸ (𝔪 ^ 0 • ⊤ : Submodule R V)) := by
        simp [Submodule.Quotient.subsingleton_iff]
      exact Module.Free.of_subsingleton _ _
    have hle : 𝔪 ^ n ≤ 𝔪 := Ideal.pow_le_self hn
    have : Nontrivial (R ⧸ 𝔪 ^ n) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle)
    have : IsLocalRing (R ⧸ 𝔪 ^ n) := .of_surjective' _ Ideal.Quotient.mk_surjective
    refine free_of_flat_of_isNilpotent_maximalIdeal ⟨n, ?_⟩
    -- The maximal ideal of `R ⧸ 𝔪ⁿ` is the image of `𝔪`, whose `n`-th power is `0`.
    have hmax : IsLocalRing.maximalIdeal (R ⧸ 𝔪 ^ n) ≤ 𝔪.map (Ideal.Quotient.mk _) := by
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem _ fun hr ↦ hx (hr.map _)
    refine le_bot_iff.mp ((Ideal.pow_right_mono hmax n).trans ?_)
    rw [← Ideal.map_pow, Ideal.map_quotient_self]

/-- For a finitely generated ideal `I`, the `I`-adic completion of a module all of whose
reductions `M ⧸ Iⁿ M` are free over `R ⧸ Iⁿ`, such as a free module, is orthonormalizable: its
reductions are those of the module. -/
theorem adicCompletion (hI : I.FG) {M : Type*} [AddCommGroup M] [Module R M]
    [∀ n, Module.Free (R ⧸ I ^ n) (M ⧸ (I ^ n • ⊤ : Submodule R M))] :
    IsOrthonormalizable I (AdicCompletion I M) where
  isAdicComplete := AdicCompletion.isAdicComplete hI
  free_quotientSMulTop n := .of_equiv <|
    ((AdicCompletion.evalQuotientEquiv hI M n).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective).symm

/-- **Orthonormalizable modules over a noetherian ring are flat.** In particular, over a
noetherian ring the `I`-adic completion of a free module is flat. -/
theorem flat [IsNoetherianRing R] (I : Ideal R) [IsOrthonormalizable I V] : Module.Flat R V :=
  Module.Flat.of_forall_flat_quotient_pow_of_isAdicComplete (I := I) fun _ ↦ inferInstance

/-- **Finite tensor products with an orthonormalizable module are complete.** Over a noetherian
ring, `V ⊗[R] M` is `I`-adically complete for an orthonormalizable `V` and a finite module `M`.
This is Emerton's Lemma B.6 (2); `isAdicComplete_tensorProduct_right` is the form `M ⊗[R] V`. -/
instance isAdicComplete_tensorProduct_left [IsNoetherianRing R] [IsOrthonormalizable I V]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I (V ⊗[R] M) :=
  have := flat I (V := V)
  .tensorProduct_of_flat I

/-- **Finite tensor products with an orthonormalizable module are complete.** Over a noetherian
ring, `M ⊗[R] V` is `I`-adically complete for a finite module `M` and an orthonormalizable `V`.
This is Emerton's Lemma B.6 (2); `isAdicComplete_tensorProduct_left` is the form `V ⊗[R] M`. -/
instance isAdicComplete_tensorProduct_right [IsNoetherianRing R] [IsOrthonormalizable I V]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I (M ⊗[R] V) :=
  .of_linearEquiv (TensorProduct.comm R V M)

/-- **Linear maps out of a finite module commute with tensoring by an orthonormalizable module.**
Over a noetherian ring, for an orthonormalizable `V`, a finite module `M` and any module `N`, the
map `V ⊗[R] (M →ₗ[R] N) → (M →ₗ[R] V ⊗[R] N)` sending `v ⊗ f` to `m ↦ v ⊗ f m` is bijective.
This is Emerton's Lemma B.6 (3). -/
theorem lTensorHomToHomLTensor_bijective [IsNoetherianRing R] (I : Ideal R)
    [IsOrthonormalizable I V] (M N : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] :
    Function.Bijective (TensorProduct.lTensorHomToHomLTensor (RingHom.id R) M V N) :=
  have := flat I (V := V)
  have := Module.finitePresentation_of_finite R M
  TensorProduct.lTensorHomToHomLTensor_bijective M V N

/-- **Base change of an orthonormalizable module to a finite algebra.** Over a noetherian ring,
for a finite `R`-algebra `B` and an orthonormalizable `V`, the `B`-module `B ⊗[R] V` is
orthonormalizable for the extended ideal `I B`. This is Emerton's Lemma B.6 (4), which takes `R`
complete local, `I` its maximal ideal and `B` local; there `I B` and the maximal ideal of `B` define
the same adic topology on `B`. -/
theorem baseChange [IsNoetherianRing R] [IsOrthonormalizable I V] (B : Type*) [CommRing B]
    [Algebra R B] [Module.Finite R B] :
    IsOrthonormalizable (I.map (algebraMap R B)) (B ⊗[R] V) where
  isAdicComplete := (IsAdicComplete.map_algebraMap_iff I _).mpr inferInstance
  free_quotientSMulTop n := by
    rw [← Ideal.map_pow]
    -- `(B ⊗[R] V) ⧸ Iⁿ` is `(B ⧸ Iⁿ B) ⊗[R ⧸ Iⁿ] ((R ⧸ Iⁿ) ⊗[R] V)`, a base change of a free
    -- module.
    set J := (I ^ n).map (algebraMap R B)
    have : Module.Free (R ⧸ I ^ n) ((R ⧸ I ^ n) ⊗[R] V) :=
      .of_equiv ((I ^ n).isBaseChange_mkQ_smul_top V).equiv.symm
    exact .of_equiv <|
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ I ^ n) (B ⧸ J) (B ⧸ J) V).trans
        (J.quotSMulTopBaseChangeEquiv V).symm

section LiftedBasis

variable [IsOrthonormalizable I V] {ι : Type*}
  (b : Basis ι (R ⧸ I) (V ⧸ (I • ⊤ : Submodule R V))) (v : ι → V)
  (hv : ∀ i, Submodule.Quotient.mk (v i) = b i)

include hv in
/-- **Lifted bases.** Let `v` be a family in an orthonormalizable module `V` whose classes form a
basis of `V ⧸ I V` over `R ⧸ I`. Then the linear combinations of `v` induce a bijection from the
`I`-adic completion of the free module on `v` onto the completion of `V`. -/
theorem bijective_map_linearCombination :
    Function.Bijective (AdicCompletion.map I (Finsupp.linearCombination R v)) := by
  refine AdicCompletion.map_bijective_of_projective ?_ ?_
  · rw [Submodule.surjective_mkQ_comp_linearCombination_iff]
    simp_rw [hv]
    exact b.span_eq
  · -- A combination in `I V` has coefficients whose classes vanish, by independence of `b`.
    intro c hc
    rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_linearCombination_eq_linearCombination_mapRange hv] at hc
    have h0 := b.linearIndependent.finsuppLinearCombination_injective
      (hc.trans (map_zero _).symm)
    refine (Finsupp.basisSingleOne (R := R) (ι := ι)).mem_smul_top_iff.mpr fun i ↦ ?_
    simpa [Ideal.Quotient.eq_zero_iff_mem] using DFunLike.congr_fun h0 i

/-- **An orthonormalizable module is the completion of the free module on a lifted basis.** If
the classes of `v` form a basis of `V ⧸ I V` over `R ⧸ I`, then linear combinations of `v`
extend to a linear equivalence from the `I`-adic completion of the free module on `ι` onto
`V`. -/
noncomputable def adicCompletionEquivOfBasis : AdicCompletion I (ι →₀ R) ≃ₗ[R] V :=
  ((LinearEquiv.ofBijective _ (bijective_map_linearCombination b v hv)).restrictScalars R).trans
    (AdicCompletion.ofLinearEquiv I V).symm

/-- On the free module itself, `TauCeti.IsOrthonormalizable.adicCompletionEquivOfBasis` takes
linear combinations of the lifted basis. -/
@[simp]
theorem adicCompletionEquivOfBasis_of (c : ι →₀ R) :
    adicCompletionEquivOfBasis b v hv (AdicCompletion.of I _ c) =
      Finsupp.linearCombination R v c := by
  simp [adicCompletionEquivOfBasis, AdicCompletion.map_of]

end LiftedBasis

/-- Let `σ ∘ f` fix a family `v` whose images under `f` span the image of `f` modulo `I`. Then
`f ∘ σ ∘ f = f` modulo `I`. -/
private theorem sub_comp_comp_mem_smul_top {M : Type*} [AddCommGroup M] [Module R M]
    {f : M →ₗ[R] V} {σ : V →ₗ[R] M} {b : Set (V ⧸ (I • ⊤ : Submodule R V))} {v : b → M}
    (hv : ∀ t, Submodule.Quotient.mk (f (v t)) = (t : V ⧸ (I • ⊤ : Submodule R V)))
    (hσ : ∀ t, σ (f (v t)) = v t)
    (hspan : ∀ x, Submodule.Quotient.mk (f x) ∈ span (R ⧸ I) b) (x : M) :
    f x - f (σ (f x)) ∈ I • (⊤ : Submodule R V) := by
  -- Write `f x` modulo `I` as a combination of the `f (v t)`, lifted to `y` with `σ (f y) = y`.
  obtain ⟨n, c, g, hcg⟩ := mem_span_set'.mp (hspan x)
  choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (c i)
  set y := ∑ i, r i • v (g i)
  have hy : σ (f y) = y := by simp [y, hσ]
  have hxy : f x - f y ∈ I • (⊤ : Submodule R V) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, ← hcg]
    simp only [y, map_sum, map_smul, ← hr]
    rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Submodule.mkQ_apply, hv]
    rfl
  have : f x - f (σ (f x)) = (f x - f y) - f (σ (f x - f y)) := by
    rw [map_sub σ, map_sub f, hy]
    abel
  rw [this]
  exact sub_mem hxy (Submodule.smul_top_le_comap_smul_top I (f ∘ₗ σ) hxy)

/-- **Generalized inverses modulo a maximal ideal.** Let `I` be a maximal ideal, `V` an
orthonormalizable module for `I` and `f : M →ₗ[R] V` a linear map from an `I`-adically complete
module. There is `σ : V →ₗ[R] M` with `σ ∘ f ∘ σ = σ` on the nose and `f ∘ σ ∘ f = f` modulo `I V`.
So `σ ∘ f` and `f ∘ σ` are idempotents of `M` and `V`, between whose ranges `f` and `σ` are mutually
inverse isomorphisms, and `f` vanishes modulo `I` on the complementary summand `ker (σ ∘ f)`. -/
theorem exists_comp_comp_eq_self_and_sub_mem [I.IsMaximal] [IsOrthonormalizable I V] {M : Type*}
    [AddCommGroup M] [Module R M] [IsAdicComplete I M] (f : M →ₗ[R] V) :
    ∃ σ : V →ₗ[R] M, σ ∘ₗ f ∘ₗ σ = σ ∧ ∀ x, f x - f (σ (f x)) ∈ I • (⊤ : Submodule R V) := by
  classical
  let := Ideal.Quotient.field I
  -- Choose `v : b → M` such that the classes of `f ∘ v` are a basis `b` of the span of the image
  -- of `f` modulo `I`, and extend `b` to a basis `B` of `V ⧸ I V`.
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (R ⧸ I)
    (Set.range fun x ↦ (Submodule.Quotient.mk (f x) : V ⧸ (I • ⊤ : Submodule R V)))
  replace hli : LinearIndepOn (R ⧸ I) id b := linearIndependent_set_coe_iff.mp hli
  choose v hv using fun t : b ↦ hbs t.property
  simp only at hv
  let B := Basis.extend hli
  have hbB : b ⊆ hli.extend (Set.subset_univ b) := Basis.subset_extend hli
  choose u hu using fun t : hli.extend (Set.subset_univ b) ↦
    Submodule.Quotient.mk_surjective _ (t : V ⧸ (I • ⊤ : Submodule R V))
  -- Lift `B` to `w`, using `f ∘ v` on `b`, and let `σ` send `w` to `v` on `b` and to `0` elsewhere.
  let w : hli.extend (Set.subset_univ b) → V := fun t ↦
    if h : (t : V ⧸ (I • ⊤ : Submodule R V)) ∈ b then f (v ⟨t, h⟩) else u t
  have hw (t) : Submodule.Quotient.mk (w t) = B t := by
    rw [Basis.extend_apply_self]
    by_cases h : (t : V ⧸ (I • ⊤ : Submodule R V)) ∈ b
    · simpa [w, h] using hv ⟨t, h⟩
    · simpa [w, h] using hu t
  have hbij := bijective_map_linearCombination B w hw
  let s : hli.extend (Set.subset_univ b) → M := fun t ↦
    if h : (t : V ⧸ (I • ⊤ : Submodule R V)) ∈ b then v ⟨t, h⟩ else 0
  obtain ⟨σ, hσ⟩ := (AdicCompletion.bijective_comp_of_map_bijective hbij).2
    (Finsupp.linearCombination R s)
  have hσw (t) : σ (w t) = s t := by
    simpa using congr($hσ (Finsupp.single t 1))
  have hσfv (t : b) : σ (f (v t)) = v t := by
    simpa [w, s, t.property] using hσw ⟨t, hbB t.property⟩
  refine ⟨σ, AdicCompletion.injective_comp_of_map_surjective hbij.2 ?_,
    sub_comp_comp_mem_smul_top hv hσfv fun x ↦ hspan ▸ subset_span ⟨x, rfl⟩⟩
  -- Both sides agree on the lifted basis `w`.
  refine Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
    one_smul, hσw]
  by_cases h : (t : V ⧸ (I • ⊤ : Submodule R V)) ∈ b
  · simp [s, h, hσfv]
  · simp [s, h]

end IsOrthonormalizable

/-- **Orthonormalizable modules are the completions of free modules.** For a finitely generated
ideal `I`, a module is orthonormalizable exactly when it is isomorphic to the `I`-adic completion
of a free module. -/
theorem isOrthonormalizable_iff_exists_linearEquiv (hI : I.FG) :
    IsOrthonormalizable I V ↔ ∃ ι : Type v, Nonempty (AdicCompletion I (ι →₀ R) ≃ₗ[R] V) := by
  refine ⟨fun _ ↦ ?_, fun ⟨ι, ⟨e⟩⟩ ↦ ?_⟩
  · let b := Module.Free.chooseBasis (R ⧸ I) (V ⧸ (I • ⊤ : Submodule R V))
    choose v hv using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
    exact ⟨_, ⟨IsOrthonormalizable.adicCompletionEquivOfBasis b v hv⟩⟩
  · have := IsOrthonormalizable.adicCompletion (M := ι →₀ R) hI
    exact .of_linearEquiv e

end TauCeti
