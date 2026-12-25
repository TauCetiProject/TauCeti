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
import TauCeti.RingTheory.Almost.Hom

/-!
# Almost finite projective almost modules are dualizable

Let `(V, m)` be a basic setup and `P` an almost finite projective `V`-module. For all almost
modules `X` and `Y` the natural morphism `alHom(P, X) ⊗ Y ⟶ alHom(P, X ⊗ Y)` is an isomorphism.
Consequently `P` is dualizable in the category of almost modules, with dual `alHom(P, V)`.

## Main results

* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isIso_ihomTensorStrength`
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
theorem isIso_ihomTensorStrength (h : S.IsAlmostFiniteProjective N) (X Y : Module S) :
    IsIso (ihomTensorStrength ((Module.toAlmost S).obj (ModuleCat.of V N)) X Y) := by
  refine Module.isIso_of_forall_exists_comp_eq_smul_id S _ fun ε hε ↦ ?_
  obtain ⟨n, u, v, huv⟩ := h.exists_sum_comp_eq_smul_id hε
  refine ⟨ihomTensorToTensorIhom u v X Y, ?_, ?_⟩
  · rw [ihomTensorStrength_comp_ihomTensorToTensorIhom, huv, pre_app_smul, pre_id, NatTrans.id_app,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  · rw [ihomTensorToTensorIhom_comp_ihomTensorStrength, huv, pre_app_smul, pre_id, NatTrans.id_app]

/-- For `P` almost finite projective, the dual-tensor comparison `alHom(P, V) ⊗ Z ⟶ alHom(P, Z)`
is an isomorphism. -/
theorem isIso_dualTensorIhom_app (h : S.IsAlmostFiniteProjective N) (Z : Module S) :
    IsIso ((TauCeti.dualTensorIhom ((Module.toAlmost S).obj (ModuleCat.of V N))).app Z) := by
  have := h.isIso_ihomTensorStrength (𝟙_ (Module S)) Z
  rw [dualTensorIhom_app_eq_ihomTensorStrength_comp]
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

/-- The coevaluation of this pairing is the preimage of the identity of `P` under the dual-tensor
comparison. -/
theorem exactPairing_coevaluation (h : S.IsAlmostFiniteProjective N) :
    letI := h.exactPairing
    haveI := h.isIso_dualTensorIhom_app ((Module.toAlmost S).obj (ModuleCat.of V N))
    η_ ((ihom ((Module.toAlmost S).obj (ModuleCat.of V N))).obj (𝟙_ (Module S)))
      ((Module.toAlmost S).obj (ModuleCat.of V N)) =
      MonoidalClosed.id ((Module.toAlmost S).obj (ModuleCat.of V N)) ≫
        inv ((TauCeti.dualTensorIhom ((Module.toAlmost S).obj (ModuleCat.of V N))).app
          ((Module.toAlmost S).obj (ModuleCat.of V N))) := by
  have := h.isIso_dualTensorIhom_app ((Module.toAlmost S).obj (ModuleCat.of V N))
  exact TauCeti.exactPairingOfIsIsoDualTensorIhom_coevaluation

/-- An almost finite projective almost module has a left dual. The body is exposed so that the
dual and its pairing are those of `exactPairing` by definition. -/
-- `expose`: `hasLeftDual_exact` needs the body to state its type.
@[instance_reducible, expose]
noncomputable def hasLeftDual (h : S.IsAlmostFiniteProjective N) :
    HasLeftDual ((Module.toAlmost S).obj (ModuleCat.of V N)) :=
  letI := h.exactPairing
  ⟨(ihom ((Module.toAlmost S).obj (ModuleCat.of V N))).obj (𝟙_ (Module S))⟩

/-- The left dual given by `hasLeftDual` is `alHom(P, V)`. -/
@[simp]
theorem hasLeftDual_leftDual (h : S.IsAlmostFiniteProjective N) :
    h.hasLeftDual.leftDual =
      (ihom ((Module.toAlmost S).obj (ModuleCat.of V N))).obj (𝟙_ (Module S)) :=
  (rfl)

/-- The pairing of the left dual given by `hasLeftDual` is `exactPairing`. -/
theorem hasLeftDual_exact (h : S.IsAlmostFiniteProjective N) :
    h.hasLeftDual.exact = h.exactPairing :=
  (rfl)

/-- An almost finite projective almost module has a right dual. The body is exposed so that the
right dual and its pairing are those of the braided swap of `exactPairing` by definition. -/
-- `expose`: `hasRightDual_exact` needs the body to state its type.
@[instance_reducible, expose]
noncomputable def hasRightDual (h : S.IsAlmostFiniteProjective N) :
    HasRightDual ((Module.toAlmost S).obj (ModuleCat.of V N)) :=
  letI := h.hasLeftDual
  BraidedCategory.hasRightDualOfHasLeftDual

/-- The right dual given by `hasRightDual` is `alHom(P, V)`. -/
@[simp]
theorem hasRightDual_rightDual (h : S.IsAlmostFiniteProjective N) :
    h.hasRightDual.rightDual =
      (ihom ((Module.toAlmost S).obj (ModuleCat.of V N))).obj (𝟙_ (Module S)) :=
  (rfl)

/-- The pairing of the right dual given by `hasRightDual` is `exactPairing` with its two factors
swapped by the braiding. -/
theorem hasRightDual_exact (h : S.IsAlmostFiniteProjective N) :
    h.hasRightDual.exact =
      letI := h.exactPairing
      BraidedCategory.exactPairing_swap _ _ :=
  (rfl)

end BasicSetup.IsAlmostFiniteProjective

end TauCeti.Almost
