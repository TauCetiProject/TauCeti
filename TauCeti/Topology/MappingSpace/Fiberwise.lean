/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.TopCat.Basic
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.Homotopy.Contractible

/-!
# Maps into the fibres of a continuous map

Let `p : E ⟶ B` be a continuous map and `K` a space. This file studies the space
`TopCat.Hom.fiberwiseMaps p K` of the maps `τ : K → E` for which `p ∘ τ` is constant, that is, of
the maps from `K` into a fibre of `p`, topologized as a subspace of the mapping space `C(K, E)`. A
constant map has this property, whence an inclusion of `E` in this space
(`TopCat.Hom.fiberwiseConst`).

The condition on `τ` is preserved by precomposition with any map `K' ⟶ K`
(`TopCat.Hom.fiberwisePrecomp`), and homotopic maps `K' ⟶ K` induce homotopic maps
(`TopCat.Hom.fiberwisePrecompHomotopy`). So if `K` is contractible the inclusion of the constant
maps is a homotopy equivalence (`TopCat.Hom.fiberwiseConstHomotopyEquiv`). Nothing is assumed about
`p`.

For `B` a point this is the statement that evaluation `C(K, E) → E` is a homotopy equivalence, for
which see `TauCeti.mappingSpaceEvalHomotopyEquiv`.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178, which uses the
  maps of simplices into the fibres of a fibration to construct the Serre spectral sequence.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- The space of maps `K → E` with values in a fibre of `p : E ⟶ B`, that is, whose composite with
`p` is constant, as a subspace of the mapping space `C(K, E)`. -/
abbrev fiberwiseMaps (K : TopCat.{u}) : TopCat.{u} :=
  TopCat.of {τ : C(K, E) // ∀ x y, p (τ x) = p (τ y)}

variable {K K' K'' : TopCat.{u}}

/-- Precomposition with `φ : K' ⟶ K`, from the maps `K → E` with values in a fibre of `p` to the
maps `K' → E` with values in a fibre of `p`. -/
def fiberwisePrecomp (φ : K' ⟶ K) : p.fiberwiseMaps K ⟶ p.fiberwiseMaps K' :=
  TopCat.ofHom ⟨fun τ ↦ ⟨τ.val.comp φ.hom, fun x y ↦ τ.property (φ x) (φ y)⟩,
    ((ContinuousMap.continuous_precomp φ.hom).comp continuous_subtypeVal).subtype_mk _⟩

/-- The map underlying `fiberwisePrecomp φ τ` is `τ ∘ φ`. -/
@[simp]
lemma coe_fiberwisePrecomp_apply (φ : K' ⟶ K) (τ : p.fiberwiseMaps K) :
    (p.fiberwisePrecomp φ τ).val = τ.val.comp φ.hom :=
  (rfl)

@[simp]
lemma fiberwisePrecomp_id (K : TopCat.{u}) : p.fiberwisePrecomp (𝟙 K) = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
lemma fiberwisePrecomp_comp (φ : K' ⟶ K) (ψ : K'' ⟶ K') :
    p.fiberwisePrecomp φ ≫ p.fiberwisePrecomp ψ = p.fiberwisePrecomp (ψ ≫ φ) :=
  (rfl)

/-- A homotopy between two maps `K' ⟶ K` induces a homotopy between the precompositions with them.
-/
def fiberwisePrecompHomotopy {φ ψ : K' ⟶ K} (H : TopCat.Homotopy φ ψ) :
    TopCat.Homotopy (p.fiberwisePrecomp φ) (p.fiberwisePrecomp ψ) where
  toFun x := ⟨x.2.val.comp (H.toContinuousMap.curry x.1), fun _ _ ↦ x.2.property _ _⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_comp_curry (Z := E) H.toContinuousMap).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  map_zero_left τ := Subtype.ext <| ContinuousMap.ext fun k ↦
    congrArg (τ.val : C(K, E)) (H.map_zero_left k)
  map_one_left τ := Subtype.ext <| ContinuousMap.ext fun k ↦
    congrArg (τ.val : C(K, E)) (H.map_one_left k)

/-- At time `t` the homotopy precomposes a map with the homotopy `H` at time `t`. -/
@[simp]
lemma coe_fiberwisePrecompHomotopy_apply {φ ψ : K' ⟶ K} (H : TopCat.Homotopy φ ψ)
    (t : unitInterval) (τ : p.fiberwiseMaps K) (k : K') :
    (p.fiberwisePrecompHomotopy H (t, τ)).val k = τ.val (H (t, k)) :=
  (rfl)

/-- The inclusion of `E`, as the constant maps, in the space of maps from `K` into the fibres of
`p : E ⟶ B`. -/
def fiberwiseConst (K : TopCat.{u}) : E ⟶ p.fiberwiseMaps K :=
  TopCat.ofHom ⟨fun e ↦ ⟨ContinuousMap.const K e, fun _ _ ↦ rfl⟩,
    ContinuousMap.continuous_const'.subtype_mk _⟩

/-- The map underlying `fiberwiseConst K e` is the constant map at `e`. -/
@[simp]
lemma coe_fiberwiseConst_apply (K : TopCat.{u}) (e : E) :
    (p.fiberwiseConst K e).val = ContinuousMap.const K e :=
  (rfl)

/-- Precomposition of a constant map is constant. -/
@[reassoc (attr := simp)]
lemma fiberwiseConst_comp_fiberwisePrecomp (φ : K' ⟶ K) :
    p.fiberwiseConst K ≫ p.fiberwisePrecomp φ = p.fiberwiseConst K' :=
  (rfl)

/-- **Maps from a contractible space into the fibres.** For `K` contractible, the inclusion of `E`,
as the constant maps, in the space of maps from `K` into the fibres of `p` is a homotopy
equivalence, with inverse the evaluation at a point `v` of `K`. -/
def fiberwiseConstHomotopyEquiv [ContractibleSpace K] (v : K) :
    ContinuousMap.HomotopyEquiv E (p.fiberwiseMaps K) where
  toFun := (p.fiberwiseConst K).hom
  invFun := ⟨fun τ ↦ τ.val v, (continuous_eval_const v).comp continuous_subtypeVal⟩
  left_inv := .refl _
  right_inv := by
    obtain ⟨F⟩ := ContinuousMap.homotopic_of_contractibleSpace (ContinuousMap.const K v)
      (ContinuousMap.id K)
    -- Evaluating `τ` at `v` and then taking the constant map is precomposing `τ` with the
    -- constant map at `v`, and `fiberwisePrecomp (𝟙 K)` is the identity. Both hold by definition:
    -- the first by eta for `Subtype` and `ContinuousMap`, the second is `fiberwisePrecomp_id`,
    -- proved by `rfl`. So the precomposition homotopy is a homotopy from `toFun.comp invFun` to
    -- the identity.
    exact ⟨p.fiberwisePrecompHomotopy (φ := TopCat.ofHom (ContinuousMap.const K v)) (ψ := 𝟙 K) F⟩

/-- The map underlying the homotopy equivalence is the inclusion of the constant maps. -/
@[simp]
lemma fiberwiseConstHomotopyEquiv_toFun [ContractibleSpace K] (v : K) :
    (p.fiberwiseConstHomotopyEquiv v).toFun = (p.fiberwiseConst K).hom :=
  (rfl)

/-- The inverse of the homotopy equivalence `fiberwiseConstHomotopyEquiv v` is evaluation at `v`. -/
@[simp]
lemma fiberwiseConstHomotopyEquiv_symm_apply [ContractibleSpace K] (v : K)
    (τ : p.fiberwiseMaps K) : (p.fiberwiseConstHomotopyEquiv v).symm τ = τ.val v :=
  (rfl)

end TopCat.Hom
