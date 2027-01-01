/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.AddCircle
public import TauCeti.Topology.Homotopy.Isotopy.Comp
public import TauCeti.Topology.Homotopy.Isotopy.Torus

/-!
# Isotopy of homeomorphisms of the additive torus fixing the coordinate circles

Let `T² = Fin 2 → AddCircle 1`. Two homeomorphisms `g`, `k` of `T²` which agree on the two
coordinate circles `a ↦ ![a, 0]` and `b ↦ ![0, b]` are isotopic. This is the transport of
main's `Homeomorph.isotopic_of_apply_mk_one_eq` for `S¹ × S¹` along the homeomorphism
`T² ≃ₜ S¹ × S¹` given by the circle exponential `AddCircle.homeomorphCircle`.

The result is the additive-torus form of the Alexander method's last step for `T²`: the two
coordinate circles cut the torus into a disc, and homeomorphisms agreeing on them are isotopic.

## Main result

* `TauCeti.MappingTorus.homeomorph_isotopic_of_apply_coordinateCircles_eq`: two torus
  homeomorphisms agreeing on the coordinate circles are isotopic.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace MappingTorus

/-- The additive torus `Fin 2 → AddCircle 1` is homeomorphic to `Circle × Circle` via the
circle exponential in each coordinate. -/
private noncomputable def torusEquiv :
    (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ Circle × Circle :=
  (Homeomorph.piFinTwo (fun _ : Fin 2 => AddCircle (1 : ℝ))).trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
      (AddCircle.homeomorphCircle one_ne_zero))

private lemma torusEquiv_apply (x : Fin 2 → AddCircle (1 : ℝ)) :
    torusEquiv x =
      (AddCircle.homeomorphCircle one_ne_zero (x 0),
        AddCircle.homeomorphCircle one_ne_zero (x 1)) := by
  simp [torusEquiv, Homeomorph.piFinTwo]

private lemma torusEquiv_symm_apply (a b : Circle) :
    torusEquiv.symm (a, b) =
      ![ (AddCircle.homeomorphCircle one_ne_zero).symm a,
        (AddCircle.homeomorphCircle one_ne_zero).symm b] := by
  ext i
  fin_cases i <;> simp [torusEquiv, Homeomorph.piFinTwo]

/-- **Homeomorphisms of the additive torus agreeing on the coordinate circles are isotopic.**
If `g` and `k` agree on `a ↦ ![a, 0]` and `b ↦ ![0, b]`, then they are isotopic. -/
theorem homeomorph_isotopic_of_apply_coordinateCircles_eq
    (g k : (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)))
    (h₁ : ∀ a : AddCircle (1 : ℝ), g ![a, 0] = k ![a, 0])
    (h₂ : ∀ b : AddCircle (1 : ℝ), g ![0, b] = k ![0, b]) :
    Isotopic g.toContinuousMap k.toContinuousMap := by
  let e := torusEquiv
  let G : Circle × Circle ≃ₜ Circle × Circle := (e.symm.trans g).trans e
  let K : Circle × Circle ≃ₜ Circle × Circle := (e.symm.trans k).trans e
  have hG1 : ∀ a : Circle, G (a, 1) = K (a, 1) := by
    intro a
    let x : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm a
    have hx : e.symm (a, 1) = ![x, 0] := by
      rw [torusEquiv_symm_apply]
      simp [x]
    have h := h₁ x
    simp only [G, K, Homeomorph.trans_apply, hx, h]
  have hG2 : ∀ b : Circle, G (1, b) = K (1, b) := by
    intro b
    let y : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm b
    have hy : e.symm (1, b) = ![0, y] := by
      rw [torusEquiv_symm_apply]
      simp [y]
    have h := h₂ y
    simp only [G, K, Homeomorph.trans_apply, hy, h]
  have hGK : Isotopic G.toContinuousMap K.toContinuousMap :=
    Homeomorph.isotopic_of_apply_mk_one_eq G K hG1 hG2
  have hpost := (hGK.precomp_homeomorph e).postcomp_homeomorph e.symm
  have hg : e.symm.toContinuousMap.comp (G.toContinuousMap.comp e.toContinuousMap) =
      g.toContinuousMap := by
    ext x
    simp [G, e]
  have hk : e.symm.toContinuousMap.comp (K.toContinuousMap.comp e.toContinuousMap) =
      k.toContinuousMap := by
    ext x
    simp [K, e]
  rwa [hg, hk] at hpost

end MappingTorus

end TauCeti
