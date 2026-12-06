/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.Pullback
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# Monodromy of a pulled-back covering map

Let `g : Z → Y` be a covering map and `f : X → Y` a continuous map. The projection
`X ×_Y Z → X` of the fibre product is again a covering map (`IsCoveringMap.pullback_fst`), and its
fibre over `x` is the fibre of `g` over `f x` (`Function.Pullback.fstPreimageEquiv`). Under that
identification of fibres, the monodromy of the pulled-back cover along a path `γ` of `X` is the
monodromy of `g` along the image path `f ∘ γ`. On fundamental groups,

`monodromy (f* g) = monodromy g ∘ FundamentalGroup.map f`

after transporting permutations along the fibre identification. So pulling back a cover
precomposes its monodromy representation with the map induced by `f` on fundamental groups.

The second projection `X ×_Y Z → Z` is a map of covers lying over `f`, so this is an instance of
the compatibility of monodromy with maps of covers over a map of bases
(`IsCoveringMap.coe_monodromy_map`).

## Main results

* `IsCoveringMap.fstPreimageEquiv_monodromy_pullback_fst`: monodromy of the pulled-back cover
  along a path class is monodromy of the original cover along its image.
* `IsCoveringMap.permCongrHom_comp_monodromyPerm_pullback_fst`: the monodromy representation of
  the pulled-back cover is the monodromy representation of the original cover composed with
  `FundamentalGroup.map f`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3 (covering spaces and
  the action of the fundamental group on a fibre).
-/

public section

open Function

namespace IsCoveringMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : Z → Y}

/-- **Monodromy of a pullback is monodromy along the image path.** Under the identification of the
fibre of `X ×_Y Z → X` over `x` with the fibre of `g` over `f x`, transporting a point of the
fibre along a path class `a` of `X` agrees with transporting it along the image of `a` under
`f`. -/
@[simp] theorem fstPreimageEquiv_monodromy_pullback_fst (hg : IsCoveringMap g) (hf : Continuous f)
    {x x' : X} (a : Path.Homotopic.Quotient x x')
    (e : (Pullback.fst : f.Pullback g → X) ⁻¹' {x}) :
    Pullback.fstPreimageEquiv x' ((hg.pullback_fst hf).monodromy a e) =
      hg.monodromy (a.map ⟨f, hf⟩) (Pullback.fstPreimageEquiv x e) :=
  Subtype.ext <| by
    rw [Pullback.fstPreimageEquiv_apply_coe, (hg.pullback_fst hf).coe_monodromy_map hg
      (g := ⟨Pullback.snd, Pullback.continuous_snd⟩) (f := ⟨f, hf⟩)
      (funext fun w ↦ w.property.symm) a e _ (Pullback.fstPreimageEquiv_apply_coe x e).symm,
      ContinuousMap.coe_mk]

/-- **The monodromy representation of a pullback.** Transported along the identification of the
fibre of `X ×_Y Z → X` over `x` with the fibre of `g` over `f x`, the monodromy representation of
the pulled-back cover is that of `g` at `f x`, precomposed with the map
`π₁(X, x) → π₁(Y, f x)` induced by `f`. -/
@[simp]
theorem permCongrHom_comp_monodromyPerm_pullback_fst (hg : IsCoveringMap g) (hf : Continuous f)
    (x : X) :
    ((Pullback.fstPreimageEquiv (f := f) (g := g) x).permCongrHom : _ →* _).comp
        ((hg.pullback_fst hf).monodromyPerm x) =
      (hg.monodromyPerm (f x)).comp (FundamentalGroup.map ⟨f, hf⟩ x) := by
  ext γ z
  simp only [MonoidHom.coe_comp, MonoidHom.coe_ofClass, comp_apply, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, coe_monodromyPerm]
  rw [hg.fstPreimageEquiv_monodromy_pullback_fst hf, Equiv.apply_symm_apply,
    FundamentalGroup.map_apply_asHom]

end IsCoveringMap
