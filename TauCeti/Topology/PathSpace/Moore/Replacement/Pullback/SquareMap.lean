/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback
import TauCeti.Topology.Homotopy.HomotopyPullback.Pasting
import TauCeti.Topology.PathSpace.Moore.CodRestrict

/-!
# Homotopy invariance of the pullback of a Moore-path replacement

For maps `p : E → B` and `f : D → B`, the pullback `TauCeti.MooreReplacementPullback p f` consists
of a point `d` of `D`, a point `e` of `E` and a Moore path in `B` from `p e` to `f d`. It is a model
of the homotopy pullback of `p` and `f`. This file proves that it is homotopy invariant: maps
`h : E → E'`, `g : B → B'` and `φ : D → D'` with `p' ∘ h = g ∘ p` and `f' ∘ φ = g ∘ f` induce a map
of pullbacks (`TauCeti.MooreReplacementPullback.squareMap`), which is a weak homotopy equivalence
if `h`, `g` and `φ` are (`TauCeti.MooreReplacementPullback.isWeakHomotopyEquivalence_squareMap`).

The Moore paths of a point of the pullback stay in the path components of the values of `p`. So `B`
can be replaced by any union `S` of path components which contains the values of `p` and `f`
(`TauCeti.MooreReplacementPullback.subtypeValHomeomorph`), even though the inclusion `S → B` need
not be a weak homotopy equivalence.

## Main definitions

* `TauCeti.MooreReplacementPullback.squareMap`: the map `(d, (e, γ)) ↦ (φ d, (h e, g ∘ γ))`.
* `TauCeti.MooreReplacementPullback.subtypeValHomeomorph`: restricting `B` to a union of path
  components does not change the pullback.

## Main results

* `TauCeti.MooreReplacementPullback.squareMap_id`,
  `TauCeti.MooreReplacementPullback.squareMap_comp`: functoriality. Over the identities of `B` and
  `D`, the map is `TauCeti.MooreReplacementPullback.mapOver`
  (`TauCeti.MooreReplacementPullback.squareMap_id_id`).
* `TauCeti.MooreReplacementPullback.isWeakHomotopyEquivalence_squareMap`: homotopy invariance.

## References

* D. Quillen, *Higher Algebraic K-Theory: I*, Lecture Notes in Mathematics 341, Springer, 1973, §1.
* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263.
-/

public section

noncomputable section

open ContinuousMap

namespace TauCeti.MooreReplacementPullback

open MooreReplacement
open scoped NNReal

section SquareMap

variable {E E' B B' D D' : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] [TopologicalSpace D] [TopologicalSpace D'] {p : C(E, B)} {p' : C(E', B')}
  {f : C(D, B)} {f' : C(D', B')}

/-- The defining square of the pullback of a Moore-path replacement commutes. -/
private theorem comp_pullbackFst_eq (p : C(E, B)) (f : C(D, B)) :
    f.comp (pullbackFst f (endpoint p)) = (endpoint p).comp (pullbackSnd f (endpoint p)) :=
  ContinuousMap.ext fun y ↦ by simp

/-- The defining square of the pullback of a Moore-path replacement is homotopy cartesian, since the
end point map is a Hurewicz fibration. -/
private theorem isHomotopyCartesian_pullback (p : C(E, B)) (f : C(D, B)) :
    IsHomotopyCartesian (comp_pullbackFst_eq p f).symm := by
  have h : HomotopyPullback.ofPullback f (endpoint p) =
      HomotopyPullback.liftStrict (comp_pullbackFst_eq p f) :=
    ContinuousMap.ext fun _ ↦ Subtype.ext <| by simp [Function.Pullback.fst, Function.Pullback.snd]
  exact IsHomotopyCartesian.symm ((isHomotopyCartesian_iff _).2 (h ▸
    (isHurewiczFibration_endpoint.{0} p).isWeakHomotopyEquivalence_ofPullback_right f))

/-- **The map of homotopy pullbacks induced by a map of cospans**: maps `h : E → E'`, `g : B → B'`
and `φ : D → D'` with `p' ∘ h = g ∘ p` and `f' ∘ φ = g ∘ f` give
`(d, (e, γ)) ↦ (φ d, (h e, g ∘ γ))`. -/
def squareMap (h : C(E, E')) (g : C(B, B')) (φ : C(D, D')) (hp : p'.comp h = g.comp p)
    (hf : f'.comp φ = g.comp f) : C(MooreReplacementPullback p f, MooreReplacementPullback p' f') :=
  mapPullback φ g (MooreReplacement.squareMap h g hp) (congrArg (⇑) hf)
    (congrArg (⇑) (endpoint_comp_squareMap h g hp))

@[simp]
theorem fst_squareMap (h : C(E, E')) (g : C(B, B')) (φ : C(D, D')) (hp : p'.comp h = g.comp p)
    (hf : f'.comp φ = g.comp f) (y : MooreReplacementPullback p f) :
    (squareMap h g φ hp hf y).fst = φ y.fst :=
  congrArg Prod.fst (coe_mapPullback_apply _ _ _ _ _ y)

@[simp]
theorem snd_squareMap (h : C(E, E')) (g : C(B, B')) (φ : C(D, D')) (hp : p'.comp h = g.comp p)
    (hf : f'.comp φ = g.comp f) (y : MooreReplacementPullback p f) :
    (squareMap h g φ hp hf y).snd = MooreReplacement.squareMap h g hp y.snd :=
  congrArg Prod.snd (coe_mapPullback_apply _ _ _ _ _ y)

/-- The induced map of homotopy pullbacks covers `φ` along the projections to `D` and `D'`. -/
@[simp]
theorem pullbackFst_comp_squareMap (h : C(E, E')) (g : C(B, B')) (φ : C(D, D'))
    (hp : p'.comp h = g.comp p) (hf : f'.comp φ = g.comp f) :
    (pullbackFst f' (endpoint p')).comp (squareMap h g φ hp hf) =
      φ.comp (pullbackFst f (endpoint p)) :=
  pullbackFst_comp_mapPullback _ _ _ _ _

/-- The induced map of homotopy pullbacks covers the induced map of replacements along the
projections to the total spaces. -/
@[simp]
theorem pullbackSnd_comp_squareMap (h : C(E, E')) (g : C(B, B')) (φ : C(D, D'))
    (hp : p'.comp h = g.comp p) (hf : f'.comp φ = g.comp f) :
    (pullbackSnd f' (endpoint p')).comp (squareMap h g φ hp hf) =
      (MooreReplacement.squareMap h g hp).comp (pullbackSnd f (endpoint p)) :=
  pullbackSnd_comp_mapPullback _ _ _ _ _

/-- The identity map of a cospan induces the identity of its homotopy pullback. -/
@[simp]
theorem squareMap_id :
    squareMap (.id E) (.id B) (.id D) ((comp_id p).trans (id_comp p).symm)
      ((comp_id f).trans (id_comp f).symm) = .id (MooreReplacementPullback p f) :=
  ContinuousMap.ext fun _ ↦ Function.Pullback.ext (by simp) <|
    MooreReplacement.ext (by simp) (by simp [MoorePath.map_id])

/-- A composite of maps of cospans induces the composite of the maps of homotopy pullbacks. -/
theorem squareMap_comp {E'' B'' D'' : Type*} [TopologicalSpace E''] [TopologicalSpace B'']
    [TopologicalSpace D''] {p'' : C(E'', B'')} {f'' : C(D'', B'')} (h : C(E, E')) (g : C(B, B'))
    (φ : C(D, D')) (h' : C(E', E'')) (g' : C(B', B'')) (φ' : C(D', D''))
    (hp : p'.comp h = g.comp p) (hf : f'.comp φ = g.comp f) (hp' : p''.comp h' = g'.comp p')
    (hf' : f''.comp φ' = g'.comp f') :
    squareMap (h'.comp h) (g'.comp g) (φ'.comp φ)
        (by rw [← comp_assoc, hp', comp_assoc, hp, comp_assoc])
        (by rw [← comp_assoc, hf', comp_assoc, hf, comp_assoc]) =
      (squareMap h' g' φ' hp' hf').comp (squareMap h g φ hp hf) :=
  ContinuousMap.ext fun _ ↦ Function.Pullback.ext (by simp) <|
    MooreReplacement.ext (by simp) (by simp [MoorePath.map_map])

/-- Over the identities of `B` and `D`, the induced map of homotopy pullbacks is the map `mapOver`
induced by a map over `B`. -/
theorem squareMap_id_id (h : C(E, E')) {q : C(E', B)} (hh : q.comp h = p) :
    squareMap h (.id B) (.id D) (hh.trans (id_comp p).symm) ((comp_id f).trans (id_comp f).symm) =
      mapOver f h hh :=
  ContinuousMap.ext fun _ ↦ Function.Pullback.ext (by simp) <|
    MooreReplacement.ext (by simp) (by simp [MoorePath.map_id])

/-- **Homotopy pullbacks are invariant under weak homotopy equivalences**: if `h`, `g` and `φ` are
weak homotopy equivalences, so is the map of homotopy pullbacks which they induce. -/
theorem isWeakHomotopyEquivalence_squareMap {h : C(E, E')} {g : C(B, B')} {φ : C(D, D')}
    (hh : h.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence)
    (hφ : φ.IsWeakHomotopyEquivalence) (hp : p'.comp h = g.comp p) (hf : f'.comp φ = g.comp f) :
    (squareMap h g φ hp hf).IsWeakHomotopyEquivalence := by
  -- The defining squares of the two homotopy pullbacks are homotopy cartesian.
  have hR := isHomotopyCartesian_pullback p f
  have hR' := isHomotopyCartesian_pullback p' f'
  -- The square of the replacements over `g` is homotopy cartesian as well, so the outer rectangle
  -- is. It is also the rectangle of the square over `φ` and the square of the second pullback.
  have hB : IsHomotopyCartesian (endpoint_comp_squareMap h g hp) :=
    (isHomotopyCartesian_iff_top_of_bot _ hg).2
      (MooreReplacement.isWeakHomotopyEquivalence_squareMap hh hp)
  have hL := pullbackFst_comp_squareMap h g φ hp hf
  exact (isHomotopyCartesian_iff_top_of_bot hL hφ).1 ((hR'.paste_horiz_iff hL).1
    ((hR.paste_horiz hB).congr_horiz (pullbackSnd_comp_squareMap h g φ hp hf).symm hf.symm _))

end SquareMap

section SubtypeVal

variable {E B D : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace D] {S : Set B}

/-- The Moore path of a point of a homotopy pullback stays in a union of path components which
contains the values of `p`. -/
private theorem path_snd_apply_mem {p : C(E, B)} {f : C(D, B)}
    (hS : ∀ b ∈ S, pathComponent b ⊆ S) (hp : ∀ e, p e ∈ S) (y : MooreReplacementPullback p f)
    (t : ℝ≥0) : y.snd.path t ∈ S :=
  hS _ (hp _) (y.snd.source_path ▸ (y.snd.path.joinedIn_source_apply (F := Set.univ)
    (fun _ ↦ Set.mem_univ _) t).joined)

/-- **The homotopy pullback only depends on the path components of the values of `p` and `f`.** Let
`S` be a union of path components of `B`, and let `p` and `f` have values in `S`, that is, factor
through maps `p₀` and `f₀` to `S`. Then the inclusion `S → B` induces a homeomorphism of the
homotopy pullback of `p₀` and `f₀` with the one of `p` and `f`. -/
def subtypeValHomeomorph (hS : ∀ b ∈ S, pathComponent b ⊆ S) {p₀ : C(E, S)} {f₀ : C(D, S)}
    {p : C(E, B)} {f : C(D, B)} (hp : (subtypeVal S).comp p₀ = p)
    (hf : (subtypeVal S).comp f₀ = f) :
    MooreReplacementPullback p₀ f₀ ≃ₜ MooreReplacementPullback p f where
  toFun := squareMap (.id E) (subtypeVal S) (.id D) ((comp_id p).trans hp.symm)
        ((comp_id f).trans hf.symm)
  invFun y := ⟨(y.fst, MooreReplacement.mk y.snd.point (MoorePath.codRestrictFamily
      ⟨fun y : MooreReplacementPullback p f ↦ y.snd.path, by fun_prop⟩ S
        (path_snd_apply_mem hS fun e ↦ by simp [← hp]) y)
      (Subtype.ext (by simp [← hp]))), Subtype.ext (by simp [endpoint_apply, ← hf])⟩
  left_inv y := by
    refine Function.Pullback.ext (by simp) (MooreReplacement.ext (by simp) ?_)
    exact MoorePath.map_subtypeVal_injective (by simp)
  right_inv y := Function.Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))
  continuous_toFun := (squareMap _ _ _ _ _).continuous
  continuous_invFun := (Function.Pullback.continuous_fst.prodMk (continuous_mk
    (MooreReplacement.continuous_point.comp Function.Pullback.continuous_snd)
    (MoorePath.codRestrictFamily _ S _).continuous _)).subtype_mk _

/-- The homeomorphism `subtypeValHomeomorph` is the map induced by the inclusion `S → B`. -/
@[simp]
theorem coe_subtypeValHomeomorph (hS : ∀ b ∈ S, pathComponent b ⊆ S) {p₀ : C(E, S)} {f₀ : C(D, S)}
    {p : C(E, B)} {f : C(D, B)} (hp : (subtypeVal S).comp p₀ = p)
    (hf : (subtypeVal S).comp f₀ = f) :
    ⇑(subtypeValHomeomorph hS hp hf) =
      squareMap (.id E) (subtypeVal S) (.id D) ((comp_id p).trans hp.symm)
        ((comp_id f).trans hf.symm) :=
  (rfl)

/-- The inverse of `subtypeValHomeomorph` keeps the point of `D`. -/
@[simp]
theorem fst_subtypeValHomeomorph_symm (hS : ∀ b ∈ S, pathComponent b ⊆ S) {p₀ : C(E, S)}
    {f₀ : C(D, S)} {p : C(E, B)} {f : C(D, B)} (hp : (subtypeVal S).comp p₀ = p)
    (hf : (subtypeVal S).comp f₀ = f) (y : MooreReplacementPullback p f) :
    ((subtypeValHomeomorph hS hp hf).symm y).fst = y.fst :=
  (rfl)

/-- The inverse of `subtypeValHomeomorph` keeps the point of `E`. -/
@[simp]
theorem point_snd_subtypeValHomeomorph_symm (hS : ∀ b ∈ S, pathComponent b ⊆ S) {p₀ : C(E, S)}
    {f₀ : C(D, S)} {p : C(E, B)} {f : C(D, B)} (hp : (subtypeVal S).comp p₀ = p)
    (hf : (subtypeVal S).comp f₀ = f) (y : MooreReplacementPullback p f) :
    ((subtypeValHomeomorph hS hp hf).symm y).snd.point = y.snd.point :=
  point_mk _ _ _

/-- The inverse of `subtypeValHomeomorph` keeps the Moore path, read in `S`. -/
@[simp]
theorem map_path_snd_subtypeValHomeomorph_symm (hS : ∀ b ∈ S, pathComponent b ⊆ S) {p₀ : C(E, S)}
    {f₀ : C(D, S)} {p : C(E, B)} {f : C(D, B)} (hp : (subtypeVal S).comp p₀ = p)
    (hf : (subtypeVal S).comp f₀ = f) (y : MooreReplacementPullback p f) :
    ((subtypeValHomeomorph hS hp hf).symm y).snd.path.map (subtypeVal S) = y.snd.path := by
  have h := congrArg (fun z ↦ z.snd.path) ((subtypeValHomeomorph hS hp hf).apply_symm_apply y)
  rwa [coe_subtypeValHomeomorph, snd_squareMap, path_squareMap] at h

end SubtypeVal

end TauCeti.MooreReplacementPullback
