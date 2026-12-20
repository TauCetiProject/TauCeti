/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic

/-!
# Fibre homotopy equivalences and pairs

A fibre homotopy equivalence over `B` induces maps and inverse homotopies of pairs of
total spaces relative to the preimage of any subset of `B`. The homotopies stay over
the base and hence preserve these preimages at every time
(`TauCeti.mapsTo_preimage_homotopyWith`).
-/

public noncomputable section

open CategoryTheory ContinuousMap

namespace TauCeti

universe u v

variable {E E' : Type u} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  {p : C(E, B)} {q : C(E', B)}

/-- A homotopy through maps over `B` keeps the preimage of any subset of `B` inside itself at every
time. -/
theorem mapsTo_preimage_homotopyWith {f₀ f₁ : C(E, E)}
    (H : HomotopyWith f₀ f₁ fun f ↦ p.comp f = p) (S : Set B) (t : unitInterval) :
    Set.MapsTo (fun x ↦ H (t, x)) (p ⁻¹' S) (p ⁻¹' S) := fun x hx ↦ by
  rwa [Set.mem_preimage, apply_homotopyWith H t x]

namespace FiberHomotopyEquiv

variable (Φ : FiberHomotopyEquiv p q) (S : Set B)

/-- The map of pairs of total spaces relative to the preimages of a base subset. -/
def preimagePairMap :
    TopPair.ofSubset (X := TopCat.of E) (p ⁻¹' S) ⟶
      TopPair.ofSubset (X := TopCat.of E') (q ⁻¹' S) :=
  TopPair.ofSubsetMap (TopCat.ofHom Φ.toFun) fun x hx ↦ by
    simpa only [TopCat.hom_ofHom, Set.mem_preimage, ← ContinuousMap.comp_apply,
      Φ.comp_toFun] using hx

@[simp]
theorem preimagePairMap_fst :
    TopPair.Hom.fst (Φ.preimagePairMap S) = TopCat.ofHom Φ.toFun := by
  rw [preimagePairMap]
  exact TopPair.ofSubsetMap_fst (X := TopCat.of E) _ _

/-- The composite `Φ⁻¹ ∘ Φ` on `E` is homotopic to the identity through maps preserving the
preimage of any base subset, since the homotopy stays over the base. -/
theorem invFun_comp_toFun_homotopicWith_mapsTo_preimage :
    (Φ.invFun.comp Φ.toFun).HomotopicWith (.id E) fun k ↦ Set.MapsTo k (p ⁻¹' S) (p ⁻¹' S) :=
  let H := Φ.left_inv.some
  ⟨{ H.toHomotopy with prop' := mapsTo_preimage_homotopyWith H S }⟩

/-- The composite of the induced pair maps is homotopic to the identity as a map of pairs.
The homotopy is chosen from the fibre homotopy equivalence, so it preserves the preimage
of every base subset at every time. -/
def preimagePairCompHomotopy :
    TopPair.Homotopy (Φ.preimagePairMap S ≫ Φ.symm.preimagePairMap S) (𝟙 _) := by
  let H := (Φ.invFun_comp_toFun_homotopicWith_mapsTo_preimage S).some
  have hS (t : unitInterval) (x : E) (hx : x ∈ p ⁻¹' S) : H (t, x) ∈ p ⁻¹' S := H.prop t hx
  have hstart (h : Set.MapsTo (TopCat.ofHom (Φ.invFun.comp Φ.toFun))
      (p ⁻¹' S) (p ⁻¹' S)) :
      Φ.preimagePairMap S ≫ Φ.symm.preimagePairMap S =
        TopPair.ofSubsetMap (TopCat.ofHom (Φ.invFun.comp Φ.toFun)) h := by
    simp only [preimagePairMap, symm_toFun]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ h rfl
  -- ofSubsetHomotopy has induced subset maps as endpoints, not a composite and an
  -- identity in TopPair. Identify these endpoints explicitly before using it.
  rw [hstart (fun x hx ↦ H.apply_zero x ▸ hS 0 x hx),
    ← TopPair.ofSubsetMap_id (fun x hx ↦ H.apply_one x ▸ hS 1 x hx)]
  exact TopPair.ofSubsetHomotopy
    (g₀ := TopCat.ofHom (Φ.invFun.comp Φ.toFun)) (g₁ := 𝟙 (TopCat.of E))
    H.toHomotopy hS

end FiberHomotopyEquiv

end TauCeti
