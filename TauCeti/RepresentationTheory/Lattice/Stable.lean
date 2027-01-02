/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Module.Lattice.Localization
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Stable lattices in a representation

Let `K` be a commutative `O`-algebra, in most applications the fraction field of `O`, and let `ρ`
be a representation over `K` of a monoid `G` on `V`. A *stable lattice* of `ρ` is a full
`O`-lattice `L ⊆ V` with `ρ g L ⊆ L` for all `g` (`Representation.IsStableLattice`). When `G` is a
group the inclusions are equalities (`Representation.IsStableLattice.map_apply_eq`). A stable
lattice is the same as a subrepresentation of `ρ` over `O` carried by a full lattice
(`Representation.isStableLattice_iff_exists_subrepresentation`); the predicate is convenient for
sets of lattices in a fixed space.

Equivalences of representations carry stable lattices to stable lattices. Two stable lattices of
`ρ` are in the same class when an equivariant automorphism of `V` carries one to the other
(`Representation.stableLatticeSetoid`). Multiples of a stable lattice by units of `K` are stable and
in the same class. When `K` is a localization of `O`, two stable lattices are in the same class
exactly when they are isomorphic as representations over `O`
(`Subrepresentation.exists_equiv_map_eq_iff`), since an equivariant isomorphism of lattices extends
to the ambient space.

## Main definitions

* `Representation.IsStableLattice`: stable full lattices.
* `Representation.stableLatticeSetoid`: the equivalence of stable lattices under equivariant
  automorphisms of the ambient representation.

## Main results

* `Representation.Equiv.isStableLattice_map_iff`: equivalences preserve and reflect stable
  lattices.
* `Representation.IsStableLattice.map`, `Representation.IsStableLattice.comap`: images under
  surjective and preimages under injective intertwining maps, when `K` is a localization of `O`,
  for instance its fraction field. For preimages `O` is moreover Noetherian.
* `Representation.IsStableLattice.smul`, `Representation.exists_equiv_map_eq_smul`: a multiple
  `a • L` of a stable lattice by a unit `a` of `K` is stable, and is the image of `L` under an
  equivariant automorphism.
* `Representation.finite_quotient_stableLatticeSetoid_iff`: there are finitely many classes exactly
  when finitely many stable lattices represent all of them.
* `Representation.Equiv.finite_quotient_stableLatticeSetoid`: finiteness of the number of classes
  depends only on the equivalence class of the representation.
-/

public section

open scoped Pointwise

namespace Representation

section Semimodule

variable {O K G V W : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] [Monoid G]
  [AddCommMonoid V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommMonoid W] [Module K W] [Module O W] [IsScalarTower O K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- Multiplication by a unit `a` of `K` is an equivariant automorphism, so it carries every
`O`-submodule `L` onto `a • L`. In particular a stable lattice is in the same class as its
multiples. -/
theorem exists_equiv_map_eq_smul (ρ : Representation K G V) (a : Kˣ) (L : Submodule O V) :
    ∃ e : ρ.Equiv ρ, L.map (e.toLinearMap.restrictScalars O) = a • L := by
  refine ⟨.mk (LinearEquiv.smulOfUnit a) fun g ↦ LinearMap.ext fun v ↦ by
    simp [LinearEquiv.smulOfUnit_apply], ?_⟩
  ext v
  simp [LinearEquiv.smulOfUnit_apply, Submodule.mem_smul_pointwise_iff_exists, Units.smul_def]

/-- **Classes of stable lattices are isomorphism classes.** Let `K` be a localization of `O`, for
instance its fraction field. Stable lattices `L` of `ρ` and `M` of `σ` are isomorphic as
representations over `O` exactly when an equivalence `ρ ≃ σ` carries `L` onto `M`. For `σ = ρ` this
is the relation `Representation.stableLatticeSetoid`. Only the fact that `L` and `M` span the
ambient spaces over `K` is used. -/
theorem _root_.Subrepresentation.exists_equiv_map_eq_iff
    (L : Subrepresentation (ρ.restrictScalars O)) (M : Subrepresentation (σ.restrictScalars O))
    (S : Submonoid O) [IsLocalization S K] (hL : Submodule.span K (L.toSubmodule : Set V) = ⊤)
    (hM : Submodule.span K (M.toSubmodule : Set W) = ⊤) :
    (∃ e : ρ.Equiv σ, L.toSubmodule.map (e.toLinearMap.restrictScalars O) = M.toSubmodule) ↔
      Nonempty (L.toRepresentation.Equiv M.toRepresentation) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(e.restrictScalars O).ofSubrepresentations L M ?_⟩
    rw [Equiv.restrictScalars_toLinearEquiv, LinearEquiv.restrictScalars_toLinearMap,
      Equiv.toLinearEquiv_toLinearMap]
    exact he
  · rintro ⟨e⟩
    -- the inclusions of `L` and `M` are localizations at `S`, so `e` extends to `V ≃ W`
    have := L.toSubmodule.isLocalizedModule_subtype_of_span_eq_top S hL
    have := M.toSubmodule.isLocalizedModule_subtype_of_span_eq_top S hM
    let E : V ≃ₗ[K] W := IsLocalizedModule.mapEquiv S L.toSubmodule.subtype M.toSubmodule.subtype K
      e.toLinearEquiv
    have hE (x : L.toSubmodule) : E x = e x := by
      simpa [E] using IsLocalizedModule.map_apply S L.toSubmodule.subtype M.toSubmodule.subtype
        e.toLinearEquiv.toLinearMap x
    refine ⟨.mk E fun g ↦ LinearMap.ext_on hL fun x hx ↦ ?_, ?_⟩
    · have h := congrArg Subtype.val (e.toIntertwiningMap.isIntertwining _ _ g ⟨x, hx⟩)
      have h' := hE (L.toRepresentation g ⟨x, hx⟩)
      rw [Subrepresentation.coe_toRepresentation_apply, restrictScalars_apply] at h h'
      simpa [hE ⟨x, hx⟩] using h'.trans h
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp [hE ⟨x, hx⟩]
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, by simp [hE]⟩

end Semimodule

variable {O K G V W : Type*} [CommRing O] [CommRing K] [Algebra O K] [Monoid G]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- A **stable lattice** of a representation `ρ` over `K` is a full `O`-lattice in the
representation space which every operator `ρ g` maps into itself. -/
structure IsStableLattice (ρ : Representation K G V) (L : Submodule O V) : Prop where
  /-- A stable lattice is a full lattice: it is finitely generated, it spans `V` over `K`, and
  `O`-linearly independent subsets of it are `K`-linearly independent. The last condition is
  automatic when `K` is the fraction field of `O`. -/
  isFullLattice : L.IsFullLattice K
  /-- Every operator of the representation maps a stable lattice into itself. -/
  apply_mem (g : G) {x : V} (hx : x ∈ L) : ρ g x ∈ L

namespace IsStableLattice

variable {L : Submodule O V}

/-- A stable lattice, as a subrepresentation over the coefficient ring `O`. -/
def toSubrepresentation (h : ρ.IsStableLattice L) : Subrepresentation (ρ.restrictScalars O) where
  toSubmodule := L
  apply_mem_toSubmodule g v hv := by
    rw [restrictScalars_apply]
    exact h.apply_mem g hv

/-- The submodule underlying a stable lattice viewed as a subrepresentation is the lattice. -/
@[simp]
theorem toSubmodule_toSubrepresentation (h : ρ.IsStableLattice L) :
    h.toSubrepresentation.toSubmodule = L :=
  (rfl)

/-- The vectors of a stable lattice viewed as a subrepresentation are those of the lattice. -/
@[simp]
theorem mem_toSubrepresentation (h : ρ.IsStableLattice L) {x : V} :
    x ∈ h.toSubrepresentation ↔ x ∈ L :=
  (Iff.rfl)

/-- A stable lattice is finitely generated. -/
theorem fg (h : ρ.IsStableLattice L) : L.FG :=
  have := h.isFullLattice
  Submodule.IsLattice.fg K L

/-- A stable lattice spans the representation space over `K`. -/
theorem span_eq_top (h : ρ.IsStableLattice L) : Submodule.span K (L : Set V) = ⊤ :=
  h.isFullLattice.span_eq_top

/-- The operators of a representation of a group map a stable lattice onto itself. -/
theorem map_apply_eq {Γ : Type*} [Group Γ] {ρ : Representation K Γ V} (h : ρ.IsStableLattice L)
    (γ : Γ) : L.map ((ρ γ).restrictScalars O) = L := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx ↦ h.apply_mem γ hx) fun x hx ↦ ?_
  exact ⟨ρ γ⁻¹ x, h.apply_mem γ⁻¹ hx, by simp⟩

/-- When `K` is a localization of `O`, for instance its fraction field, a surjective intertwining
map takes a stable lattice to a stable lattice. -/
theorem map (h : ρ.IsStableLattice L) (S : Submonoid O) [IsLocalization S K]
    (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f) :
    σ.IsStableLattice (L.map (f.toLinearMap.restrictScalars O)) where
  isFullLattice :=
    have := h.isFullLattice
    Submodule.isFullLattice_map_of_isLocalization L S f.toLinearMap hf
  apply_mem g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, h.apply_mem g hx, f.isIntertwining _ _ g x⟩

/-- When `K` is a localization of a Noetherian ring `O`, for instance its total ring of fractions,
the preimage of a stable lattice under an injective intertwining map is a stable lattice. -/
theorem comap [IsNoetherianRing O] {M : Submodule O W} (h : σ.IsStableLattice M)
    (S : Submonoid O) [IsLocalization S K] (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) :
    ρ.IsStableLattice (M.comap (f.toLinearMap.restrictScalars O)) where
  isFullLattice :=
    have := h.isFullLattice
    Submodule.isFullLattice_comap_of_isLocalization S M f.toLinearMap hf
  apply_mem g x hx := by
    have := h.apply_mem g hx
    rwa [LinearMap.restrictScalars_apply, IntertwiningMap.toLinearMap_apply,
      ← f.isIntertwining] at this

end IsStableLattice

/-- A subrepresentation over `O` carried by a full lattice is a stable lattice. -/
theorem _root_.Subrepresentation.isStableLattice (L : Subrepresentation (ρ.restrictScalars O))
    [hL : L.toSubmodule.IsFullLattice K] : ρ.IsStableLattice L.toSubmodule where
  isFullLattice := hL
  apply_mem g x hx := by simpa using L.apply_mem_toSubmodule g hx

/-- The stable lattices of `ρ` are the full lattices which carry a subrepresentation over `O`. -/
theorem isStableLattice_iff_exists_subrepresentation {L : Submodule O V} :
    ρ.IsStableLattice L ↔
      ∃ M : Subrepresentation (ρ.restrictScalars O),
        M.toSubmodule = L ∧ L.IsFullLattice K := by
  refine ⟨fun h ↦ ⟨h.toSubrepresentation, h.toSubmodule_toSubrepresentation, h.isFullLattice⟩, ?_⟩
  rintro ⟨M, rfl, hM⟩
  exact M.isStableLattice

/-- An equivalence of representations carries a stable lattice to a stable lattice. For a merely
surjective intertwining map over a localization of `O`, see `Representation.IsStableLattice.map`. -/
theorem IsStableLattice.map_equiv {L : Submodule O V} (h : ρ.IsStableLattice L) (e : ρ.Equiv σ) :
    σ.IsStableLattice (L.map (e.toLinearMap.restrictScalars O)) where
  isFullLattice := by
    have := h.isFullLattice
    rw [← Equiv.toLinearEquiv_toLinearMap]
    exact Submodule.IsFullLattice.map L e.toLinearEquiv
  apply_mem g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, h.apply_mem g hx, e.toIntertwiningMap.isIntertwining _ _ g x⟩

/-- An equivalence of representations preserves and reflects stable lattices. -/
@[simp]
theorem Equiv.isStableLattice_map_iff (e : ρ.Equiv σ) {L : Submodule O V} :
    σ.IsStableLattice (L.map (e.toLinearMap.restrictScalars O)) ↔ ρ.IsStableLattice L :=
  ⟨fun h ↦ by simpa only [Equiv.map_symm_map_restrictScalars] using h.map_equiv e.symm,
    fun h ↦ h.map_equiv e⟩

/-- The multiple of a stable lattice by a unit of `K` is a stable lattice. -/
theorem IsStableLattice.smul {L : Submodule O V} (h : ρ.IsStableLattice L) (a : Kˣ) :
    ρ.IsStableLattice (a • L) := by
  obtain ⟨e, he⟩ := ρ.exists_equiv_map_eq_smul a L
  exact he ▸ h.map_equiv e

variable (O ρ) in
/-- Two stable lattices of `ρ` are equivalent when an equivariant automorphism of the ambient space
carries one onto the other. -/
def stableLatticeSetoid : Setoid {L : Submodule O V // ρ.IsStableLattice L} where
  r L M := ∃ e : ρ.Equiv ρ, L.val.map (e.toLinearMap.restrictScalars O) = M.val
  iseqv := by
    refine ⟨fun L ↦ ⟨.refl ρ, by ext; simp⟩, ?_, ?_⟩
    · rintro L M ⟨e, he⟩
      exact ⟨e.symm, by rw [← he, Equiv.map_symm_map_restrictScalars]⟩
    · rintro L M N ⟨e, he⟩ ⟨e', he'⟩
      exact ⟨e.trans e', by rw [Equiv.map_trans_restrictScalars, he, he']⟩

/-- Stable lattices are equivalent exactly when an equivariant automorphism of the ambient space
carries one onto the other. -/
theorem stableLatticeSetoid_iff {L M : {L : Submodule O V // ρ.IsStableLattice L}} :
    stableLatticeSetoid O ρ L M ↔
      ∃ e : ρ.Equiv ρ, L.val.map (e.toLinearMap.restrictScalars O) = M.val :=
  Iff.rfl

/-- If equivariant automorphisms move every stable lattice into one finite set, then there are
finitely many classes of stable lattices. -/
theorem finite_quotient_stableLatticeSetoid_of_finite {F : Set (Submodule O V)} (hF : F.Finite)
    (h : ∀ L, ρ.IsStableLattice L →
      ∃ e : ρ.Equiv ρ, L.map (e.toLinearMap.restrictScalars O) ∈ F) :
    Finite (Quotient (stableLatticeSetoid O ρ)) := by
  have := hF.to_subtype
  choose e he using fun L : {L : Submodule O V // ρ.IsStableLattice L} ↦ h L.val L.property
  refine Finite.of_injective (β := F) (fun q ↦ ⟨_, he q.out⟩) fun q q' hq ↦ ?_
  replace hq : q.out.val.map ((e q.out).toLinearMap.restrictScalars O) =
      q'.out.val.map ((e q'.out).toLinearMap.restrictScalars O) := congrArg Subtype.val hq
  have hout : stableLatticeSetoid O ρ q.out q'.out := by
    refine stableLatticeSetoid_iff.2 ⟨(e q.out).trans (e q'.out).symm, ?_⟩
    rw [Equiv.map_trans_restrictScalars, hq, Equiv.map_symm_map_restrictScalars]
  simpa using Quotient.sound hout

/-- There are finitely many classes of stable lattices exactly when a finite set of stable lattices
represents every stable lattice up to an equivariant automorphism of the ambient space. The finite
set is empty when there is no stable lattice. -/
theorem finite_quotient_stableLatticeSetoid_iff :
    Finite (Quotient (stableLatticeSetoid O ρ)) ↔
      ∃ F : Finset (Submodule O V), (∀ L ∈ F, ρ.IsStableLattice L) ∧
        ∀ L, ρ.IsStableLattice L →
          ∃ L₀ ∈ F, ∃ e : ρ.Equiv ρ, L₀.map (e.toLinearMap.restrictScalars O) = L := by
  classical
  constructor
  · intro _
    refine ⟨(Set.finite_range fun q : Quotient (stableLatticeSetoid O ρ) ↦ q.out.val).toFinset,
      ?_, fun L hL ↦ ⟨(Quotient.mk (stableLatticeSetoid O ρ) ⟨L, hL⟩).out.val, by simp, ?_⟩⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_range, forall_exists_index]
      rintro _ q rfl
      exact q.out.property
    · exact stableLatticeSetoid_iff.1 (Quotient.mk_out (s := stableLatticeSetoid O ρ) ⟨L, hL⟩)
  · rintro ⟨F, -, h⟩
    refine finite_quotient_stableLatticeSetoid_of_finite F.finite_toSet fun L hL ↦ ?_
    obtain ⟨L₀, hL₀, e, rfl⟩ := h L hL
    exact ⟨e.symm, by rwa [Equiv.map_symm_map_restrictScalars]⟩

/-- Equivalent representations have finitely many classes of stable lattices simultaneously. -/
theorem Equiv.finite_quotient_stableLatticeSetoid (e : ρ.Equiv σ)
    [h : Finite (Quotient (stableLatticeSetoid O ρ))] :
    Finite (Quotient (stableLatticeSetoid O σ)) := by
  obtain ⟨F, -, hF⟩ := finite_quotient_stableLatticeSetoid_iff.1 h
  refine finite_quotient_stableLatticeSetoid_of_finite
    (F.finite_toSet.image (Submodule.map (e.toLinearMap.restrictScalars O))) fun L hL ↦ ?_
  obtain ⟨L₀, hL₀, a, ha⟩ := hF _ (hL.map_equiv e.symm)
  exact ⟨(e.symm.trans a.symm).trans e, L₀, hL₀, by
    rw [Equiv.map_trans_restrictScalars, Equiv.map_trans_restrictScalars, ← ha,
      Equiv.map_symm_map_restrictScalars]⟩

end Representation
