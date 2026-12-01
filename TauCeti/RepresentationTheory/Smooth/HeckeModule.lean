/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.HeckeAction
public import TauCeti.RingTheory.Idempotented.NondegMod
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport

/-!
# Smooth representations as nondegenerate Hecke modules

Let `G` be a locally profinite group, `A` a commutative ring such that `G` has a cofinal family of
compact open subgroups of pro-order invertible in `A` (`TauCeti.HasCofinalUnitProOrder A G`), and
`μ` an `A`-valued Haar measure giving one compact open subgroup `U₀` a unit volume. For a compact
open subgroup `U` of invertible pro-order the volume `μ(U)` is then a unit
(`TauCeti.HaarMeasureWithValues.isUnit_apply_toCompactOpens_of_hasUnitProOrder`), so the
normalized indicator `e_U = μ(U)⁻¹ 1_U` is an idempotent of the Hecke algebra `H(G, A)`.

This file proves the first half of the equivalence between smooth representations and
nondegenerate `H(G, A)`-modules:

* `H(G, A)` is idempotented, with the `e_U` as local units
  (`TauCeti.HeckeAlgebra.isIdempotented`);
* on a smooth representation `V`, `e_U` acts as the identity on `V^U` and its image is `V^U`, so
  `V^U = e_U · V` (`TauCeti.HaarMeasureWithValues.integratedAction_normalizedIndicator_eq_self_iff`,
  `TauCeti.HaarMeasureWithValues.exists_integratedAction_normalizedIndicator_eq_iff`);
* the integrated action makes `V` a module over the unitization `A ⊕ H(G, A)`
  (`TauCeti.HaarMeasureWithValues.heckeModule`), which is nondegenerate
  (`TauCeti.HaarMeasureWithValues.isNondegenerate_heckeModule`), and intertwining maps commute
  with the integrated action, giving a functor `SmoothRep A G ⥤ NondegMod A H(G, A)`
  (`TauCeti.HaarMeasureWithValues.heckeModuleFunctor`).

## Main definitions

* `TauCeti.HaarMeasureWithValues.integratedActionAlgHom μ ρ`: the integrated action extended to
  a unital `A`-algebra map `A ⊕ H(G, A) → End_A(V)`.
* `TauCeti.HaarMeasureWithValues.heckeModule μ ρ`: `V` as a module over `A ⊕ H(G, A)`.
* `TauCeti.HaarMeasureWithValues.heckeModuleFunctor`: the functor
  `SmoothRep A G ⥤ NondegMod A H(G, A)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2 and Lemma 4, pp. 12–13.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Propositions 1–2, pp. 35–37.
-/

public section

open CategoryTheory LocallyConstant Representation

universe w u v

namespace TauCeti

namespace HaarMeasureWithValues

section Volume

variable {A G : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If an `A`-valued Haar measure gives some compact open subgroup a unit volume, then every
compact open subgroup of invertible pro-order in `A` has unit volume. -/
theorem isUnit_apply_toCompactOpens_of_hasUnitProOrder (μ : HaarMeasureWithValues A G)
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) (hUA : HasUnitProOrder A U) :
    IsUnit (μ (U.toCompactOpens hU)) := by
  have h := μ.hasUnitProOrder_of_isUnit U₀ hU₀ h₀
  rw [μ.apply_eq_normalized_mul hU₀ h]
  exact ((isUnit_normalized_apply_toCompactOpens_iff hU₀ h U hU).2 hUA).mul h₀

end Volume

section Action

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid V] [Module A V] (μ : HaarMeasureWithValues A G)
  (ρ : Representation A G V) [ρ.IsSmooth] {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}
  (h : IsUnit (μ (U.toCompactOpens hU)))

/-- The normalized indicator `e_U` acts as the identity on the vectors fixed by `U`. -/
theorem integratedAction_normalizedIndicator_of_forall {v : V} (hv : ∀ g ∈ U, ρ g v = v) :
    integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v =
      v := by
  rw [HeckeAlgebra.normalizedIndicator_eq_smul, HeckeAlgebra.toCompactlySupported_smul,
    map_smul, LinearMap.smul_apply]
  change (↑h.unit⁻¹ : A) • integratedAction μ ρ
    ⟨compactOpenIndicator (U.toCompactOpens hU) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩
      v = v
  rw [integratedAction_compactOpenIndicator μ ρ _ 1
      fun g hg ↦ hv g (OpenSubgroup.mem_toCompactOpens.1 hg), one_smul, smul_smul,
    h.val_inv_mul, one_smul]

/-- The vectors `e_U · v` are fixed by `U`. -/
theorem le_stabilizer_integratedAction_normalizedIndicator (v : V) :
    (U : Subgroup G) ≤ ρ.stabilizer
      (integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v) :=
  le_stabilizer_integratedAction μ ρ (fun u hu ↦ by
    ext x
    rw [compactlySupportedRep_apply_coe, smul_eq_mul,
      HeckeAlgebra.normalizedIndicator_apply_mul_left h ((U : Subgroup G).inv_mem hu)]) v

/-- A vector is fixed by `e_U` exactly when it is fixed by `U`. -/
theorem integratedAction_normalizedIndicator_eq_self_iff {v : V} :
    integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v = v ↔
      ∀ g ∈ U, ρ g v = v := by
  refine ⟨fun hv g hg ↦ ?_, integratedAction_normalizedIndicator_of_forall μ ρ h⟩
  rw [← hv]
  exact le_stabilizer_integratedAction_normalizedIndicator μ ρ h v hg

/-- **`V^U = e_U · V`.** The image of the action of `e_U` is the subspace of `U`-fixed
vectors. -/
theorem exists_integratedAction_normalizedIndicator_eq_iff {w : V} :
    (∃ v, integratedAction μ ρ (HeckeAlgebra.normalizedIndicator μ U hU h).toCompactlySupported v =
      w) ↔ ∀ g ∈ U, ρ g w = w := by
  refine ⟨?_, fun hw ↦ ⟨w, integratedAction_normalizedIndicator_of_forall μ ρ h hw⟩⟩
  rintro ⟨v, rfl⟩ g hg
  exact le_stabilizer_integratedAction_normalizedIndicator μ ρ h v hg

omit [T2Space G] in
/-- Intertwining maps commute with the integrated action. -/
theorem integratedAction_intertwiningMap {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ)
    (f : compactlySupported A G A) (v : V) :
    φ (integratedAction μ ρ f v) = integratedAction μ σ f (φ v) := by
  rw [integratedAction_apply, integratedAction_apply]
  change φ.toLinearMap _ = _
  rw [← integral_comp_comm]
  congr 1
  ext g
  simp only [compactlySupported.map_apply, orbitIntegrand_apply, map_smul,
    IntertwiningMap.toLinearMap_apply, φ.isIntertwining]

/-- The integrated action extended to a unital `A`-algebra map `A ⊕ H(G, A) → End_A(V)` on the
unitization of the Hecke algebra. -/
noncomputable def integratedActionAlgHom :
    Unitization A (HeckeAlgebra μ) →ₐ[A] Module.End A V :=
  Unitization.lift (integratedActionHom μ ρ)

/-- An element `a + f` of the unitization acts by `a • v + f · v`. -/
theorem integratedActionAlgHom_apply (x : Unitization A (HeckeAlgebra μ)) (v : V) :
    integratedActionAlgHom μ ρ x v =
      x.fst • v + integratedAction μ ρ x.snd.toCompactlySupported v := by
  simp [integratedActionAlgHom, Unitization.lift_apply, Module.algebraMap_end_apply]

/-- An element of the Hecke algebra acts on `V` through the integrated action. -/
@[simp]
theorem integratedActionAlgHom_inr (f : HeckeAlgebra μ) (v : V) :
    integratedActionAlgHom μ ρ f v = integratedAction μ ρ f.toCompactlySupported v := by
  simp [integratedActionAlgHom_apply]

/-- Intertwining maps commute with the action of the unitization `A ⊕ H(G, A)`. -/
theorem intertwiningMap_integratedActionAlgHom {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ)
    (x : Unitization A (HeckeAlgebra μ)) (v : V) :
    φ (integratedActionAlgHom μ ρ x v) = integratedActionAlgHom μ σ x (φ v) := by
  rw [integratedActionAlgHom_apply, integratedActionAlgHom_apply, map_add, map_smul,
    integratedAction_intertwiningMap]

end Action

section Module

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)
  {V : Type w} [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]

/-- A smooth representation `V` as a module over the unitization `A ⊕ H(G, A)` of the Hecke
algebra, through the integrated action `f · v = ∫ f(g) ρ(g) v dμ(g)`. -/
@[expose] noncomputable def heckeModule : ModuleCat.{w} (Unitization A (HeckeAlgebra μ)) :=
  letI := Module.compHom V (integratedActionAlgHom μ ρ).toRingHom
  ModuleCat.of _ V

/-- The underlying type of `heckeModule μ ρ` is `V`. -/
theorem heckeModule_carrier : (heckeModule μ ρ : Type w) = V :=
  rfl

/-- The action of `A ⊕ H(G, A)` on `heckeModule μ ρ` is `integratedActionAlgHom μ ρ`. -/
theorem heckeModule_smul (x : Unitization A (HeckeAlgebra μ)) (v : heckeModule μ ρ) :
    x • v = (integratedActionAlgHom μ ρ x (v : V) : heckeModule μ ρ) :=
  rfl

/-- **Smooth representations are nondegenerate Hecke modules.** If `G` has a cofinal family of
compact open subgroups of invertible pro-order in `A` and `μ` gives a compact open subgroup a unit
volume, then every vector `v` of a smooth representation is `e_U · v` for a small compact open
subgroup `U`, so `H(G, A) · V = V`. -/
theorem isNondegenerate_heckeModule (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    IsNondegenerate A (HeckeAlgebra μ) (heckeModule μ ρ) := by
  rw [isNondegenerate_iff_nondegeneratePart_eq_top, eq_top_iff]
  intro (v : V) _
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  have hunit := μ.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀ hKc hKu
  have hv : integratedActionAlgHom μ ρ (HeckeAlgebra.normalizedIndicator μ K hKc hunit) v = v := by
    rw [integratedActionAlgHom_inr]
    exact integratedAction_normalizedIndicator_of_forall μ ρ hunit fun g hg ↦ hK hg
  rw [← hv]
  exact inr_smul_mem_nondegeneratePart (A := A) (M := heckeModule μ ρ) _ v

/-- An intertwining map of smooth representations as a morphism of modules over
`A ⊕ H(G, A)`. -/
@[expose] noncomputable def heckeModuleMap {W : Type w} [AddCommGroup W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ) :
    heckeModule μ ρ ⟶ heckeModule μ σ :=
  ModuleCat.ofHom (X := heckeModule μ ρ) (Y := heckeModule μ σ)
    { toFun := fun v ↦ (φ (v : V) : W)
      map_add' := fun v₁ v₂ ↦ map_add φ (v₁ : V) v₂
      map_smul' := fun x v ↦ intertwiningMap_integratedActionAlgHom μ ρ φ x v }

/-- `heckeModuleMap μ ρ φ` is `φ` on underlying vectors. -/
@[simp]
theorem heckeModuleMap_apply {W : Type w} [AddCommGroup W] [Module A W]
    {σ : Representation A G W} [σ.IsSmooth] (φ : ρ.IntertwiningMap σ) (v : heckeModule μ ρ) :
    (heckeModuleMap μ ρ φ).hom v = (φ (v : V) : heckeModule μ σ) :=
  rfl

/-- The functor `SmoothRep A G ⥤ NondegMod A H(G, A)` sending a smooth representation to its
underlying module with the integrated action of the Hecke algebra
`f · v = ∫ f(g) ρ(g) v dμ(g)`. -/
noncomputable def heckeModuleFunctor (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    SmoothRep.{w} A G ⥤ NondegMod.{w} A (HeckeAlgebra μ) where
  obj V := ⟨heckeModule μ V.obj.ρ,
    (nondegenerateModuleProperty_iff _).2 (isNondegenerate_heckeModule μ V.obj.ρ hG hU₀ h₀)⟩
  map f := ObjectProperty.homMk (heckeModuleMap μ _ f.hom.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

end Module

end HaarMeasureWithValues

namespace HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] {μ : HaarMeasureWithValues A G}

/-- **The Hecke algebra is idempotented.** If `G` has a cofinal family of compact open subgroups
of invertible pro-order in `A` and `μ` gives a compact open subgroup a unit volume, then every
finite subset of `H(G, A)` has a local unit `e_U = μ(U)⁻¹ 1_U` for `U` a small compact open
subgroup of invertible pro-order. -/
theorem isIdempotented (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    IsIdempotented (HeckeAlgebra μ) := by
  refine ⟨fun s ↦ ?_⟩
  have hinv (f : HeckeAlgebra μ) : ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ x,
      f.toCompactlySupported.val (u * x) = f.toCompactlySupported.val x ∧
        f.toCompactlySupported.val (x * u) = f.toCompactlySupported.val x := by
    obtain ⟨U, -, hU⟩ := exists_isCompact_openSubgroup_forall_mul_eq
      (mem_compactlySupported.1 f.toCompactlySupported.property)
    exact ⟨U, hU⟩
  choose U hU using hinv
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le (s.inf U)
  have hunit := μ.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀ hKc hKu
  refine ⟨normalizedIndicator μ K hKc hunit, isIdempotentElem_normalizedIndicator hunit,
    fun f hf ↦ ⟨(normalizedIndicator_mul_eq_iff hunit f).2 fun g hg x ↦ ?_,
      (mul_normalizedIndicator_eq_iff hunit f).2 fun g hg x ↦ ?_⟩⟩
  · exact (hU f g (IsConcreteLE.le_iff.1 (Finset.inf_le (f := U) hf) (hK hg)) x).1
  · exact (hU f g (IsConcreteLE.le_iff.1 (Finset.inf_le (f := U) hf) (hK hg)) x).2

end HeckeAlgebra

end TauCeti
