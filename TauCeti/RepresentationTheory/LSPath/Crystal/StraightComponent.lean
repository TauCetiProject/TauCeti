/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Normal
public import TauCeti.RepresentationTheory.LSPath.Crystal.Kashiwara
public import TauCeti.RepresentationTheory.LSPath.Crystal.Normal
import TauCeti.RepresentationTheory.LSPath.Realization.Faithful

/-!
# Lakshmibai–Seshadri paths and the Kashiwara crystal of paths

Let `D` be a Cartan datum whose simple roots, simple coroots and pairing are those of a finite
reduced root datum with a base, and let `λ` be a dominant weight. The normal crystal of
Lakshmibai–Seshadri paths of shape `λ` gives a Kashiwara crystal over `D`
(`TauCeti.NormalCrystal.toKashiwaraCrystal`). Drawing the paths in a vector space embeds it strictly
in the Kashiwara crystal of all piecewise linear paths with endpoint in the weight lattice
(`TauCeti.KashiwaraCrystal.path`), and the image is the connected component of the straight path to
`λ`. This is Littelmann's path-model theorem, as a strict isomorphism of Kashiwara crystals.

The ambient crystal does not depend on the root datum, and contains paths with minimal heights that
are not integers. `TauCeti.LSPath.toPLPathComponentIso` is the corresponding isomorphism of normal
crystals, onto a component of the crystal of integral paths.

## Main definitions

* `TauCeti.LSPath.toPathHom`: the strict embedding in the crystal of paths.
* `TauCeti.LSPath.toPathComponentIso`: the strict isomorphism with the component of the straight
  path.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  499--525.
* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

noncomputable section

namespace TauCeti.LSPath

open RootPairing

variable {ι κ X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {P : RootDatum κ X Y} {b : P.Base} [Finite κ] [P.IsReduced] {lam : X}
  (σ : D.BaseEquiv b) (hlam : lam ∈ dominantChamber P b)
  {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] {r : X →+ V} (hr : Function.Injective r) {F : ι → Module.Dual 𝕜 V}
  (hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜))

/-- **The Lakshmibai–Seshadri paths of dominant shape `λ` in the crystal of paths**: drawing a path
in `V` is a morphism of Kashiwara crystals. -/
def toPathHom : KashiwaraCrystal.Hom ((crystal hlam).toKashiwaraCrystal σ)
    (KashiwaraCrystal.path hr hF) where
  toFun π := some ⟨π.toPLPath 𝕜 r, PLPath.mem_integralEndpointPaths.2 ⟨_, apply_weight 𝕜 r π⟩⟩
  wt_of_toFun_eq_some {π ρ} h := by
    rw [KashiwaraCrystal.path_wt_eq_iff, ← Option.some_injective _ h,
      NormalCrystal.toKashiwaraCrystal_wt, crystal_wt, apply_weight 𝕜 r π]
  ε_of_toFun_eq_some {i π ρ} h := by
    rw [KashiwaraCrystal.path_ε, ← Option.some_injective _ h, NormalCrystal.toKashiwaraCrystal_ε,
      minHeight_toPLPath_eq_neg_crystal_ε hlam r (σ i) (F i)
        (fun x => by rw [hF, σ.coroot'_apply]), neg_neg, Int.floor_natCast]
  f_of_toFun_eq_some {i π π' ρ ρ'} hf h h' := by
    rw [NormalCrystal.toKashiwaraCrystal_f] at hf
    rw [KashiwaraCrystal.path_f_eq_some_iff, ← Option.some_injective _ h,
      ← Option.some_injective _ h', ← σ.root_apply,
      lower_toPLPath hlam r (σ i) (F i) (fun x => by rw [hF, σ.coroot'_apply]), hf, Option.map_some]

@[simp]
theorem toPathHom_apply (π : LSPath P b lam) :
    toPathHom σ hlam hr hF π =
      some ⟨π.toPLPath 𝕜 r, PLPath.mem_integralEndpointPaths.2 ⟨_, apply_weight 𝕜 r π⟩⟩ := (rfl)

/-- Drawing the paths is a strict morphism. -/
theorem isStrict_toPathHom : (toPathHom σ hlam hr hF).IsStrict :=
  KashiwaraCrystal.Hom.isStrict_of_isSeminormal ((crystal hlam).isSeminormal_toKashiwaraCrystal σ)
    (KashiwaraCrystal.isSeminormal_path hr hF) _ fun π => by simp

/-- Drawing the paths is an embedding. -/
theorem isEmbedding_toPathHom : (toPathHom σ hlam hr hF).IsEmbedding := by
  refine KashiwaraCrystal.Hom.isEmbedding_iff.2 ⟨fun π => by simp, fun π ρ h => ?_⟩
  rw [toPathHom_apply, toPathHom_apply] at h
  refine toPLPath_injective_of_compatible (F := fun j => F (σ.toEquiv.symm j)) hlam
    (fun j x => ?_) (congrArg Subtype.val (Option.some_injective _ h))
  rw [hF, ← σ.coroot'_apply, σ.apply_toEquiv_symm_apply]

/-- **Littelmann's path-model theorem as a strict isomorphism of Kashiwara crystals.** It goes from
the Lakshmibai–Seshadri paths of dominant shape `λ` to the connected component of the straight path
to `λ` in the crystal of all paths with endpoint in the weight lattice. -/
def toPathComponentIso :
    KashiwaraCrystal.StrictIso ((crystal hlam).toKashiwaraCrystal σ)
      ((KashiwaraCrystal.path hr hF).component
        ((KashiwaraCrystal.path hr hF).graph.connectedComponentMk
          ⟨PLPath.straight 𝕜 (r lam), PLPath.mem_integralEndpointPaths.2 ⟨lam, by simp⟩⟩)) :=
  (isStrict_toPathHom σ hlam hr hF).componentIso (x := straight lam)
    (KashiwaraCrystal.Hom.isEmbedding_iff.1 (isEmbedding_toPathHom σ hlam hr hF)).2
    (by simpa using connected_crystal_graph hlam) (by simp)

/-- The isomorphism, followed by the inclusion of the component, is `toPathHom`. -/
@[simp]
theorem some_toPathComponentIso_apply (π : LSPath P b lam) :
    some (toPathComponentIso σ hlam hr hF π).val = toPathHom σ hlam hr hF π := by
  rw [toPathComponentIso, KashiwaraCrystal.Hom.IsStrict.some_componentIso_apply]

/-- The isomorphism sends a Lakshmibai–Seshadri path to the path that it describes in `V`. -/
@[simp]
theorem val_val_toPathComponentIso_apply (π : LSPath P b lam) :
    (toPathComponentIso σ hlam hr hF π).val.val = π.toPLPath 𝕜 r :=
  congrArg Subtype.val <| Option.some_injective _ <|
    (some_toPathComponentIso_apply σ hlam hr hF π).trans (toPathHom_apply σ hlam hr hF π)

/-- `toPathHom` sends the image of `z` under the inverse isomorphism to `z`. -/
theorem toPathHom_toPathComponentIso_symm
    (z : (KashiwaraCrystal.path hr hF).graph.connectedComponentMk
      ⟨PLPath.straight 𝕜 (r lam), PLPath.mem_integralEndpointPaths.2 ⟨lam, by simp⟩⟩) :
    toPathHom σ hlam hr hF ((toPathComponentIso σ hlam hr hF).symm z) = some z.val := by
  rw [← some_toPathComponentIso_apply, KashiwaraCrystal.StrictIso.apply_symm_apply]

/-- The inverse isomorphism sends a path in the component to the Lakshmibai–Seshadri path that
describes it. -/
@[simp]
theorem toPLPath_toPathComponentIso_symm
    (z : (KashiwaraCrystal.path hr hF).graph.connectedComponentMk
      ⟨PLPath.straight 𝕜 (r lam), PLPath.mem_integralEndpointPaths.2 ⟨lam, by simp⟩⟩) :
    ((toPathComponentIso σ hlam hr hF).symm z).toPLPath 𝕜 r = z.val.val := by
  rw [← val_val_toPathComponentIso_apply σ hlam hr hF, KashiwaraCrystal.StrictIso.apply_symm_apply]

end TauCeti.LSPath
