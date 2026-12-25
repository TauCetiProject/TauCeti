/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Closed.Dualizable
public import TauCeti.RingTheory.Almost.Closed
public import TauCeti.RingTheory.Almost.Projective.Basic

/-!
# Almost finite projective almost modules are dualizable

Let `(V, m)` be a basic setup and `P` an almost finite projective `V`-module. For all almost
modules `X` and `Y` the natural morphism `alHom(P, X) ⊗ Y ⟶ alHom(P, X ⊗ Y)` is an isomorphism.
Consequently `P` is dualizable in the category of almost modules, with dual `alHom(P, V)`.

## Main results

* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isIso_ihomTensorComparison`
* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isIso_dualTensorIhom_app`
* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.exactPairing`
* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.hasLeftDual` and `.hasRightDual`

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lemma 2.4.29 and Lemma 2.4.31.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits

namespace TauCeti.Almost

variable {V : Type u} [CommRing V] {S : BasicSetup V}

namespace Module

/-- An almost module on which every element of the ideal of the setup acts as zero is zero. -/
theorem isZero_of_forall_smul_id_eq_zero {K : Module S}
    (h : ∀ ε ∈ S.ideal, ε • 𝟙 K = 0) : IsZero K := by
  let M := (toAlmost S).objPreimage K
  let e : (toAlmost S).obj M ≅ K := (toAlmost S).objObjPreimageIso K
  refine IsZero.of_iso ((isZero_toAlmost_obj_iff S M).2 ?_) e.symm
  have hM : ∀ ε ∈ S.ideal, S.IsAlmostZero (LinearMap.range (ε • 𝟙 M : M ⟶ M).hom) := by
    intro ε hε
    rw [← toAlmost_map_eq_zero_iff, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id,
      ← cancel_mono e.hom, zero_comp, Linear.smul_comp, Category.id_comp,
      ← Category.comp_id e.hom, ← Linear.comp_smul, h ε hε, comp_zero]
  refine BasicSetup.isAlmostZero_iff.2 fun ε hε x ↦ ?_
  rw [← S.isIdempotentElem.eq] at hε
  refine Submodule.mul_induction_on hε (fun a ha b hb ↦ ?_) fun a b ha hb ↦ ?_
  · have := BasicSetup.isAlmostZero_iff.1 (hM b hb) a ha ⟨b • x, x, rfl⟩
    rw [mul_smul]
    exact congrArg Subtype.val this
  · rw [add_smul, ha, hb, add_zero]

/-- A morphism of almost modules which has, for every `ε` in the ideal of the setup, an inverse up
to multiplication by `ε`, is an isomorphism. -/
theorem isIso_of_forall_exists_comp_eq_smul_id {X Y : Module S} (f : X ⟶ Y)
    (h : ∀ ε ∈ S.ideal, ∃ g : Y ⟶ X, f ≫ g = ε • 𝟙 X ∧ g ≫ f = ε • 𝟙 Y) : IsIso f := by
  have : Mono f := by
    refine Preadditive.mono_of_isZero_kernel f (isZero_of_forall_smul_id_eq_zero fun ε hε ↦ ?_)
    obtain ⟨g, hg, -⟩ := h ε hε
    rw [← cancel_mono (kernel.ι f), zero_comp, Linear.smul_comp, Category.id_comp,
      ← Category.comp_id (kernel.ι f), ← Linear.comp_smul, ← hg, kernel.condition_assoc,
      zero_comp]
  have : Epi f := by
    refine Preadditive.epi_of_isZero_cokernel f (isZero_of_forall_smul_id_eq_zero fun ε hε ↦ ?_)
    obtain ⟨g, -, hg⟩ := h ε hε
    rw [← cancel_epi (cokernel.π f), comp_zero, Linear.comp_smul, Category.comp_id,
      ← Category.id_comp (cokernel.π f), ← Linear.smul_comp, ← hg, Category.assoc,
      cokernel.condition, comp_zero]
  exact isIso_of_mono_of_epi f

end Module

namespace BasicSetup.IsAlmostFiniteProjective

variable {N : Type u} [AddCommGroup N] [_root_.Module V N]

/-- The `ε`-factorisation of an almost finite projective module, in almost modules: `ε • 𝟙` is a
finite sum of morphisms which factor through the tensor unit. -/
theorem exists_sum_comp_eq_smul_id (h : S.IsAlmostFiniteProjective N) {ε : V} (hε : ε ∈ S.ideal) :
    ∃ (n : ℕ) (u : Fin n → ((Module.toAlmost S).obj (ModuleCat.of V N) ⟶ 𝟙_ (Module S)))
      (v : Fin n → (𝟙_ (Module S) ⟶ (Module.toAlmost S).obj (ModuleCat.of V N))),
      ∑ i, u i ≫ v i = ε • 𝟙 _ := by
  obtain ⟨n, a, b, hab⟩ := isAlmostFiniteProjective_iff.1 h ε hε
  let p (i : Fin n) : ModuleCat.of V N ⟶ 𝟙_ (ModuleCat.{u} V) :=
    ModuleCat.ofHom (LinearMap.proj i ∘ₗ a)
  let q (i : Fin n) : 𝟙_ (ModuleCat.{u} V) ⟶ ModuleCat.of V N :=
    ModuleCat.ofHom (b ∘ₗ LinearMap.single V (fun _ : Fin n ↦ V) i)
  have key : ∑ i, p i ≫ q i = ε • 𝟙 (ModuleCat.of V N) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    simp only [p, q, ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
      ModuleCat.hom_ofHom, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.coe_single]
    rw [← map_sum, Finset.univ_sum_single]
    exact LinearMap.congr_fun hab x
  let η := Functor.Monoidal.εIso (Module.toAlmost S)
  refine ⟨n, fun i ↦ (Module.toAlmost S).map (p i) ≫ η.inv,
    fun i ↦ η.hom ≫ (Module.toAlmost S).map (q i), ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp]
  rw [← CategoryTheory.Functor.map_sum, key, CategoryTheory.Functor.map_smul,
      CategoryTheory.Functor.map_id]

/-- For `P` almost finite projective, `alHom(P, X) ⊗ Y ⟶ alHom(P, X ⊗ Y)` is an isomorphism. -/
theorem isIso_ihomTensorComparison (h : S.IsAlmostFiniteProjective N) (X Y : Module S) :
    IsIso (ihomTensorComparison ((Module.toAlmost S).obj (ModuleCat.of V N)) X Y) := by
  refine Module.isIso_of_forall_exists_comp_eq_smul_id _ fun ε hε ↦ ?_
  obtain ⟨n, u, v, huv⟩ := h.exists_sum_comp_eq_smul_id hε
  refine ⟨ihomTensorPseudoInverse u v X Y, ?_, ?_⟩
  · rw [ihomTensorComparison_comp_pseudoInverse, huv, pre_app_smul, pre_id, NatTrans.id_app,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  · rw [ihomTensorPseudoInverse_comp_comparison, huv, pre_app_smul, pre_id, NatTrans.id_app]

/-- For `P` almost finite projective, the dual-tensor comparison `alHom(P, V) ⊗ Z ⟶ alHom(P, Z)`
is an isomorphism. -/
theorem isIso_dualTensorIhom_app (h : S.IsAlmostFiniteProjective N) (Z : Module S) :
    IsIso ((TauCeti.dualTensorIhom ((Module.toAlmost S).obj (ModuleCat.of V N))).app Z) := by
  have := h.isIso_ihomTensorComparison (𝟙_ (Module S)) Z
  rw [dualTensorIhom_app_eq_ihomTensorComparison_comp]
  infer_instance

/-- An almost finite projective almost module `P` has the left dual `alHom(P, V)`. -/
@[instance_reducible]
noncomputable def exactPairing (h : S.IsAlmostFiniteProjective N) :
    ExactPairing ((ihom ((Module.toAlmost S).obj (ModuleCat.of V N))).obj (𝟙_ (Module S)))
      ((Module.toAlmost S).obj (ModuleCat.of V N)) :=
  have := h.isIso_dualTensorIhom_app ((Module.toAlmost S).obj (ModuleCat.of V N))
  TauCeti.exactPairingOfIsIsoDualTensorIhom

/-- The evaluation of this pairing is the evaluation of the internal hom into the unit. Not a
  `simp` lemma:
`simp` proves it by unfolding the pairing. -/
theorem exactPairing_evaluation (h : S.IsAlmostFiniteProjective N) :
    letI := h.exactPairing
    ExactPairing.evaluation
      ((ihom ((Module.toAlmost S).obj (ModuleCat.of V N))).obj (𝟙_ (Module S)))
      ((Module.toAlmost S).obj (ModuleCat.of V N)) =
      (ihom.ev ((Module.toAlmost S).obj (ModuleCat.of V N))).app (𝟙_ (Module S)) := by
  have := h.isIso_dualTensorIhom_app ((Module.toAlmost S).obj (ModuleCat.of V N))
  exact TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation

/-- An almost finite projective almost module has a left dual. -/
@[instance_reducible]
noncomputable def hasLeftDual (h : S.IsAlmostFiniteProjective N) :
    HasLeftDual ((Module.toAlmost S).obj (ModuleCat.of V N)) :=
  letI := h.exactPairing
  ⟨(ihom ((Module.toAlmost S).obj (ModuleCat.of V N))).obj (𝟙_ (Module S))⟩

/-- An almost finite projective almost module has a right dual. -/
@[instance_reducible]
noncomputable def hasRightDual (h : S.IsAlmostFiniteProjective N) :
    HasRightDual ((Module.toAlmost S).obj (ModuleCat.of V N)) :=
  letI := h.hasLeftDual
  BraidedCategory.hasRightDualOfHasLeftDual

end BasicSetup.IsAlmostFiniteProjective

end TauCeti.Almost
