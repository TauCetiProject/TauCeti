/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.RingTheory.Finiteness.Cardinality
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Stalks.ConstantSheaf
public import TauCeti.Topology.Sheaves.Stalks.Pullback
public import TauCeti.Topology.Spectral.SpectralMap

/-!
# Constructible sheaves of modules on a topological space

Let `Λ` be a ring and `X` a topological space. A sheaf of `Λ`-modules `F` on `X` is *finite
constant* (`TopCat.Sheaf.IsFiniteConstant`) when it is isomorphic to the constant sheaf associated
with a finitely generated `Λ`-module, and *finite constant on* a subset `Z`
(`TopCat.Sheaf.IsFiniteConstantOn`) when its restriction to `Z`, that is its inverse image along
the inclusion of `Z` with the subspace topology, is finite constant. The sheaf `F` is
*constructible* (`TopCat.Sheaf.IsConstructible`) when `X` is the disjoint union of finitely many
constructible locally closed subsets on each of which `F` is finite constant.

On a spectral space the constructible subsets are the finite Boolean combinations of quasi-compact
open subsets, and this is the notion of constructible sheaf used for the étale cohomology of
diamonds: the étale sheaves on a strictly totally disconnected perfectoid space are the sheaves on
its underlying spectral space, and a constructible sheaf on a small `v`-stack is one whose pullback
to every such space is constructible. The definitions make sense on any topological space and for
any ring; spectrality enters only through the stability of constructible subsets under preimages
(`TopCat.Sheaf.IsConstructible.pullback`).

Finite constancy is invariant under isomorphism and stable under inverse images, so a sheaf finite
constant on `Z` is finite constant on every subset of `Z`. Since the stalks of a constant sheaf are
its value, the stalks of a constructible sheaf are finitely generated. Thus over a nontrivial ring
the constant sheaf on a nonempty space with value the free module `ℕ →₀ Λ` of countable rank is
constant but not constructible.

## Main declarations

* `TopCat.Sheaf.IsFiniteConstant`: the sheaf is isomorphic to a constant sheaf with finitely
  generated value.
* `TopCat.Sheaf.IsFiniteConstantOn`: the restriction of the sheaf to a subset is finite constant.
* `TopCat.Sheaf.IsConstructible`: a finite stratification by constructible locally closed subsets
  on which the sheaf is finite constant.
* `TopCat.Sheaf.IsFiniteConstant.pullback`, `TopCat.Sheaf.IsFiniteConstantOn.pullback`: stability
  under inverse images.
* `TopCat.Sheaf.nonempty_pullback_constantSheaf_iso_iff`: on a nonempty space, the inverse image of
  a constant sheaf has the same value and no other.
* `TopCat.Sheaf.nonempty_pullback_iso_constantSheaf_of_isZero`: the inverse image of a zero sheaf
  is constant with value the zero module.
* `TopCat.Sheaf.IsFiniteConstantOn.mono`: finite constancy passes to smaller subsets.
* `TopCat.Sheaf.isFiniteConstantOn_univ_iff`: finite constancy on the whole space.
* `TopCat.Sheaf.isConstructible_constantSheaf`: the constant sheaf with finitely generated value is
  constructible.
* `TopCat.Sheaf.IsConstructible.finite_stalk`: the stalks of a constructible sheaf are finitely
  generated.
* `TopCat.Sheaf.IsConstructible.pullback`: the inverse image of a constructible sheaf along a
  spectral map from a quasi-separated space to a quasi-compact space is constructible.
* `TopCat.Sheaf.not_isConstructible_constantSheaf_finsupp`: the constant sheaf with value
  `ℕ →₀ Λ` is not constructible.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 20.1, Remark 20.3 and
  Lemma 20.4.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Function

universe u

namespace TopCat.Sheaf

variable {Λ : Type u} [Ring Λ] {X Y : TopCat.{u}}

section FiniteConstant

/-- A sheaf of `Λ`-modules is *finite constant* when it is isomorphic to the constant sheaf
associated with a finitely generated `Λ`-module. -/
def IsFiniteConstant (F : X.Sheaf (ModuleCat.{u} Λ)) : Prop :=
  ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧
    Nonempty (F ≅ (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj M)

theorem isFiniteConstant_iff {F : X.Sheaf (ModuleCat.{u} Λ)} :
    F.IsFiniteConstant ↔ ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧
      Nonempty (F ≅ (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj M) :=
  Iff.rfl

/-- The constant sheaf associated with a finitely generated module is finite constant. -/
@[simp]
theorem isFiniteConstant_constantSheaf (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsFiniteConstant ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj M) :=
  ⟨M, inferInstance, ⟨Iso.refl _⟩⟩

/-- Finite constancy is invariant under isomorphism of sheaves. -/
theorem IsFiniteConstant.of_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} (e : F ≅ G)
    (hF : F.IsFiniteConstant) : G.IsFiniteConstant :=
  let ⟨M, hM, ⟨e'⟩⟩ := hF
  ⟨M, hM, ⟨e.symm ≪≫ e'⟩⟩

theorem isFiniteConstant_iff_of_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} (e : F ≅ G) :
    F.IsFiniteConstant ↔ G.IsFiniteConstant :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- A zero sheaf is finite constant, with value the zero module. -/
theorem isFiniteConstant_of_isZero {F : X.Sheaf (ModuleCat.{u} Λ)} (hF : IsZero F) :
    F.IsFiniteConstant :=
  -- The constant sheaf functor is a left adjoint, so it preserves zero objects.
  haveI := (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)
    isTerminalTop).isLeftAdjoint
  ⟨ModuleCat.of Λ PUnit, inferInstance,
    ⟨hF.iso (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _))⟩⟩

/-- The inverse image of a finite constant sheaf is finite constant, with the same value. -/
theorem IsFiniteConstant.pullback {F : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsFiniteConstant)
    (f : Y ⟶ X) : ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).obj F).IsFiniteConstant :=
  let ⟨M, hM, ⟨e⟩⟩ := hF
  -- `TopCat.Sheaf.pullback _ f` is by definition the sheaf pullback along `Opens.map f`.
  ⟨M, hM, ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).mapIso e ≪≫
    (Opens.map f).sheafPullbackConstantSheafIso (ModuleCat.{u} Λ) _ _ M⟩⟩

/-- On a nonempty space, the inverse image of the constant sheaf with value `M` is the constant
sheaf with value `N` exactly when `M ≅ N`. Thus the restriction of a constant sheaf to a nonempty
subset has the same value, and no other. -/
theorem nonempty_pullback_constantSheaf_iso_iff (f : Y ⟶ X) [Nonempty Y] (M N : ModuleCat.{u} Λ) :
    Nonempty ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj M) ≅
      (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} Λ)).obj N) ↔
      Nonempty (M ≅ N) :=
  -- `TopCat.Sheaf.pullback _ f` is by definition the sheaf pullback along `Opens.map f`.
  ⟨fun ⟨e⟩ ↦ nonempty_iso_of_constantSheaf_iso
      (((Opens.map f).sheafPullbackConstantSheafIso (ModuleCat.{u} Λ) _ _ M).symm ≪≫ e),
    fun ⟨e⟩ ↦ ⟨(Opens.map f).sheafPullbackConstantSheafIso (ModuleCat.{u} Λ) _ _ M ≪≫
      (constantSheaf _ _).mapIso e⟩⟩

/-- The inverse image of a zero sheaf, for instance its restriction to any subset including the
empty one, is the constant sheaf with value the zero module. -/
theorem nonempty_pullback_iso_constantSheaf_of_isZero {F : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : IsZero F) (f : Y ⟶ X) :
    Nonempty ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).obj F ≅
      (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ PUnit)) :=
  -- The constant sheaf functor is a left adjoint, so it preserves zero objects.
  haveI := (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)
    isTerminalTop).isLeftAdjoint
  ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).mapIso
      (hF.iso (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton (ModuleCat.of Λ PUnit)))) ≪≫
    (Opens.map f).sheafPullbackConstantSheafIso (ModuleCat.{u} Λ) _ _ _⟩

/-- The stalks of a finite constant sheaf are finitely generated. -/
theorem IsFiniteConstant.finite_stalk {F : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsFiniteConstant)
    (x : X) : Module.Finite Λ (F.presheaf.stalk x) :=
  let ⟨M, _, ⟨e⟩⟩ := hF
  Module.Finite.equiv (((Presheaf.stalkFunctor _ x).mapIso ((sheafToPresheaf _ _).mapIso e) ≪≫
    stalkConstantSheafIso M x).toLinearEquiv.symm)

end FiniteConstant

section FiniteConstantOn

/-- A sheaf of `Λ`-modules is *finite constant on* a subset `Z` when its restriction to `Z`, with
the subspace topology, is isomorphic to the constant sheaf associated with a finitely generated
`Λ`-module. -/
def IsFiniteConstantOn (F : X.Sheaf (ModuleCat.{u} Λ)) (Z : Set X) : Prop :=
  ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of Z ⟶ X)).obj F).IsFiniteConstant

/-- The constant-value criterion: `F` is finite constant on `Z` exactly when its restriction to `Z`
is isomorphic to the constant sheaf of a finitely generated module. -/
theorem isFiniteConstantOn_iff {F : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X} :
    F.IsFiniteConstantOn Z ↔ ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧
      Nonempty ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of Z ⟶ X)).obj F ≅
          (constantSheaf (Opens.grothendieckTopology (TopCat.of Z)) (ModuleCat.{u} Λ)).obj M) :=
  Iff.rfl

/-- Finite constancy on a subset is invariant under isomorphism of sheaves. -/
theorem IsFiniteConstantOn.of_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X} (e : F ≅ G)
    (hF : F.IsFiniteConstantOn Z) : G.IsFiniteConstantOn Z :=
  IsFiniteConstant.of_iso ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) _).mapIso e) hF

theorem isFiniteConstantOn_iff_of_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X} (e : F ≅ G) :
    F.IsFiniteConstantOn Z ↔ G.IsFiniteConstantOn Z :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- If `F` is finite constant on `Z`, then its inverse image along any continuous map with values
in `Z` is finite constant. -/
theorem IsFiniteConstantOn.isFiniteConstant_pullback {F : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X}
    (hF : F.IsFiniteConstantOn Z) {T : TopCat.{u}} (φ : T ⟶ X) (hφ : ∀ t, φ t ∈ Z) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) φ).obj F).IsFiniteConstant :=
  -- `φ` factors through the inclusion of `Z`.
  (IsFiniteConstant.pullback hF (TopCat.ofHom ⟨fun t ↦ ⟨φ t, hφ t⟩, by fun_prop⟩)).of_iso
    ((pullbackCompIsoOfEq (ModuleCat.{u} Λ) (h := φ) rfl).app F)

/-- A sheaf finite constant on `Z` is finite constant on every subset of `Z`. -/
theorem IsFiniteConstantOn.mono {F : X.Sheaf (ModuleCat.{u} Λ)} {Z Z' : Set X}
    (hF : F.IsFiniteConstantOn Z) (hZ : Z' ⊆ Z) : F.IsFiniteConstantOn Z' :=
  hF.isFiniteConstant_pullback _ fun z ↦ hZ z.property

/-- The inverse image along `f` of a sheaf finite constant on `Z` is finite constant on
`f ⁻¹' Z`. -/
theorem IsFiniteConstantOn.pullback {F : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X}
    (hF : F.IsFiniteConstantOn Z) (f : Y ⟶ X) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).obj F).IsFiniteConstantOn (f ⁻¹' Z) :=
  (hF.isFiniteConstant_pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ ≫ f :
      TopCat.of ↑(f ⁻¹' Z) ⟶ X) fun y ↦ y.property).of_iso
    ((pullbackCompIsoOfEq (ModuleCat.{u} Λ) rfl).app F).symm

/-- A finite constant sheaf is finite constant on every subset. -/
theorem IsFiniteConstant.isFiniteConstantOn {F : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsFiniteConstant) (Z : Set X) : F.IsFiniteConstantOn Z :=
  hF.pullback _

/-- A sheaf is finite constant on the whole space exactly when it is finite constant. -/
@[simp]
theorem isFiniteConstantOn_univ_iff {F : X.Sheaf (ModuleCat.{u} Λ)} :
    F.IsFiniteConstantOn Set.univ ↔ F.IsFiniteConstant :=
  ⟨fun hF ↦ (hF.isFiniteConstant_pullback (𝟙 X) fun _ ↦ Set.mem_univ _).of_iso
    ((pullbackIdIso (ModuleCat.{u} Λ) X).app F), fun hF ↦ hF.isFiniteConstantOn _⟩

/-- If `F` is finite constant on `Z`, its stalks at the points of `Z` are finitely generated. -/
theorem IsFiniteConstantOn.finite_stalk {F : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X}
    (hF : F.IsFiniteConstantOn Z) {x : X} (hx : x ∈ Z) : Module.Finite Λ (F.presheaf.stalk x) :=
  haveI := IsFiniteConstant.finite_stalk hF ⟨x, hx⟩
  Module.Finite.equiv (stalkPullbackIso (ModuleCat.{u} Λ)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of Z ⟶ X) F
      ⟨x, hx⟩).toLinearEquiv.symm

end FiniteConstantOn

section Constructible

/-- A sheaf of `Λ`-modules is *constructible* when the space is the union of finitely many
pairwise disjoint constructible locally closed subsets on each of which the sheaf is finite
constant. -/
def IsConstructible (F : X.Sheaf (ModuleCat.{u} Λ)) : Prop :=
  ∃ (n : ℕ) (Z : Fin n → Set X),
    (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
    Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧ ∀ i, F.IsFiniteConstantOn (Z i)

theorem isConstructible_iff {F : X.Sheaf (ModuleCat.{u} Λ)} :
    F.IsConstructible ↔ ∃ (n : ℕ) (Z : Fin n → Set X),
      (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧ ∀ i, F.IsFiniteConstantOn (Z i) :=
  Iff.rfl

/-- Constructibility is invariant under isomorphism of sheaves. -/
theorem IsConstructible.of_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} (e : F ≅ G)
    (hF : F.IsConstructible) : G.IsConstructible :=
  let ⟨n, Z, hZ, hd, hU, hc⟩ := hF
  ⟨n, Z, hZ, hd, hU, fun i ↦ (hc i).of_iso e⟩

theorem isConstructible_iff_of_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} (e : F ≅ G) :
    F.IsConstructible ↔ G.IsConstructible :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- A finite constant sheaf is constructible, with the whole space as its only stratum. -/
theorem IsFiniteConstant.isConstructible {F : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsFiniteConstant) : F.IsConstructible :=
  ⟨1, fun _ ↦ Set.univ, fun _ ↦ ⟨.univ, isClosed_univ.isLocallyClosed⟩,
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, Set.iUnion_const _,
    fun _ ↦ hF.isFiniteConstantOn _⟩

/-- The constant sheaf associated with a finitely generated module is constructible. -/
@[simp]
theorem isConstructible_constantSheaf (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsConstructible ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj M) :=
  (isFiniteConstant_constantSheaf M).isConstructible

/-- A zero sheaf is constructible. -/
theorem isConstructible_of_isZero {F : X.Sheaf (ModuleCat.{u} Λ)} (hF : IsZero F) :
    F.IsConstructible :=
  (isFiniteConstant_of_isZero hF).isConstructible

/-- The stalks of a constructible sheaf are finitely generated. -/
theorem IsConstructible.finite_stalk {F : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (x : X) : Module.Finite Λ (F.presheaf.stalk x) := by
  obtain ⟨n, Z, -, -, hU, hc⟩ := hF
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU ▸ Set.mem_univ x)
  exact (hc i).finite_stalk hi

/-- The inverse image of a constructible sheaf along a spectral map from a quasi-separated space
to a quasi-compact space, for instance a spectral map of spectral spaces, is constructible: the
preimages of the strata stratify the source. -/
theorem IsConstructible.pullback [CompactSpace X] [QuasiSeparatedSpace Y]
    {F : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible) (f : Y ⟶ X) (hf : IsSpectralMap f) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).obj F).IsConstructible := by
  obtain ⟨n, Z, hZ, hd, hU, hc⟩ := hF
  refine ⟨n, fun i ↦ f ⁻¹' Z i, fun i ↦ ⟨hf.isConstructible_preimage (hZ i).1,
    (hZ i).2.preimage hf.continuous⟩, fun i j hij ↦ (hd hij).preimage f, ?_,
    fun i ↦ (hc i).pullback f⟩
  rw [← Set.preimage_iUnion, hU, Set.preimage_univ]

/-- Over a nontrivial ring, the constant sheaf on a nonempty space whose value is the free module
`ℕ →₀ Λ` of countable rank is not constructible: its stalks are not finitely generated. -/
theorem not_isConstructible_constantSheaf_finsupp [Nonempty X] [Nontrivial Λ] :
    ¬ IsConstructible ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj
      (ModuleCat.of Λ (ℕ →₀ Λ))) := fun hF ↦
  have := hF.finite_stalk (Classical.arbitrary X)
  have : Module.Finite Λ (ℕ →₀ Λ) := Module.Finite.equiv
    (stalkConstantSheafIso (ModuleCat.of Λ (ℕ →₀ Λ)) (Classical.arbitrary X)).toLinearEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ Λ (ℕ →₀ Λ))
  not_finite ℕ

end Constructible

end TopCat.Sheaf
