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
* `TauCeti.LSPath.pathComponentIso`: the strict isomorphism with the component of the straight path.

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

include σ hF in
omit [Finite κ] [P.IsReduced] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
/-- The functional `Fᵢ` induces on the weights the coroot of `P` with index `σ i`. -/
private theorem apply_eq_coroot' (i : ι) (x : X) : F i (r x) = (P.coroot' (σ i) x : 𝕜) := by
  rw [hF, RootPairing.coroot', LinearMap.flip_apply, σ.toLinearMap_eq, σ.coroot_apply]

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
      minHeight_toPLPath_eq_neg_crystal_ε hlam r (σ i) (F i) (apply_eq_coroot' σ hF i), neg_neg,
      Int.floor_natCast]
  f_of_toFun_eq_some {i π π' ρ ρ'} hf h h' := by
    rw [NormalCrystal.toKashiwaraCrystal_f] at hf
    rw [KashiwaraCrystal.path_f_eq_some_iff, ← Option.some_injective _ h,
      ← Option.some_injective _ h', ← σ.root_apply,
      lower_toPLPath hlam r (σ i) (F i) (apply_eq_coroot' σ hF i), hf, Option.map_some]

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
  refine toPLPath_injective_of_compatible (F := fun j => F (σ.toEquiv.symm j)) hlam
    (fun j x => ?_) (congrArg Subtype.val (Option.some_injective _ h))
  rw [apply_eq_coroot' σ hF, σ.apply_toEquiv_symm_apply]

/-- The crystal graph of the Lakshmibai–Seshadri paths of dominant shape `λ` is connected. -/
theorem connected_toKashiwaraCrystal_graph :
    ((crystal hlam).toKashiwaraCrystal σ).graph.Connected := by
  rw [NormalCrystal.graph_toKashiwaraCrystal]
  exact connected_crystal_graph hlam

/-- The straight path to `λ` in `V` is drawn from the straight path of shape `λ`. -/
theorem toPathHom_straight :
    toPathHom σ hlam hr hF (straight lam) =
      some ⟨PLPath.straight 𝕜 (r lam), PLPath.mem_integralEndpointPaths.2 ⟨lam, by simp⟩⟩ := by
  rw [toPathHom_apply]
  exact congrArg some (Subtype.ext (toPLPath_straight 𝕜 r))

/-- **Littelmann's path-model theorem as a strict isomorphism of Kashiwara crystals.** It goes from
the Lakshmibai–Seshadri paths of dominant shape `λ` to the connected component of the straight path
to `λ` in the crystal of all paths with endpoint in the weight lattice. -/
def pathComponentIso :
    KashiwaraCrystal.StrictIso ((crystal hlam).toKashiwaraCrystal σ)
      ((KashiwaraCrystal.path hr hF).component
        ((KashiwaraCrystal.path hr hF).graph.connectedComponentMk
          ⟨PLPath.straight 𝕜 (r lam), PLPath.mem_integralEndpointPaths.2 ⟨lam, by simp⟩⟩)) :=
  (isStrict_toPathHom σ hlam hr hF).componentIso
    (KashiwaraCrystal.Hom.isEmbedding_iff.1 (isEmbedding_toPathHom σ hlam hr hF)).2
    (connected_toKashiwaraCrystal_graph σ hlam) (toPathHom_straight σ hlam hr hF)

/-- The isomorphism sends a Lakshmibai–Seshadri path to the path that it describes in `V`. -/
@[simp]
theorem val_val_pathComponentIso_apply (π : LSPath P b lam) :
    (pathComponentIso σ hlam hr hF π).val.val = π.toPLPath 𝕜 r :=
  congrArg Subtype.val <| Option.some_injective _ <|
    (KashiwaraCrystal.Hom.IsStrict.some_componentIso_apply _ _ _ _ π).trans
      (toPathHom_apply σ hlam hr hF π)

end TauCeti.LSPath
