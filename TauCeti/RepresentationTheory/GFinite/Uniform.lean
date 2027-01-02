/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Isotypic
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.Span.Range
import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# Uniformly `G`-finite subspaces

Let `ρ` be a representation of a monoid `G` on a vector space `V`. A subspace `P` of `V`, not
assumed stable, is **uniformly `G`-finite** if the restrictions of the operators `ρ g` to `P` span
a finite-dimensional space of linear maps `P → V`. Equivalently, there are finitely many `s i : G`
such that every `ρ g` agrees on `P` with a linear combination of the `ρ (s i)`, whose coefficients
do not depend on the vector. Each vector of `P` is then `G`-finite, but the space `P` can be
infinite-dimensional.

The main example is the isotypic component `ρ.isotypicComponent σ` of a finite-dimensional
representation `σ`, irreducible or not: the sum of the images of all intertwining maps from `σ` to
`ρ`.

## Main definitions

* `Representation.IsUniformlyGFiniteOn ρ P`: the subspace `P` is uniformly `G`-finite.

## Main results

* `Representation.isUniformlyGFiniteOn_iff_exists_fin`: the characterization by finitely many
  elements.
* `Representation.IsUniformlyGFiniteOn.sup` and `Representation.IsUniformlyGFiniteOn.comp`: sums of
  uniformly finite subspaces, and pullback along a monoid homomorphism.
* `Representation.isUniformlyGFiniteOn_isotypicComponent`: the isotypic component of a
  finite-dimensional representation is uniformly `G`-finite.
* `Representation.isGFinite_iff_exists_mem_isotypicComponent`: a vector is `G`-finite if and only if
  it lies in the isotypic component of some finite-dimensional representation.
-/

public section

namespace Representation

open Module Submodule

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W} {P Q : Submodule k V}

variable (ρ P) in
/-- The subspace `P` is **uniformly `G`-finite** if the restrictions to `P` of the operators `ρ g`
span a finite-dimensional space of linear maps. -/
def IsUniformlyGFiniteOn : Prop :=
  FiniteDimensional k (span k (Set.range fun g ↦ (ρ g).domRestrict P))

theorem isUniformlyGFiniteOn_iff :
    ρ.IsUniformlyGFiniteOn P ↔
      FiniteDimensional k (span k (Set.range fun g ↦ (ρ g).domRestrict P)) :=
  (Iff.rfl)

/-- If the restrictions to `P` of all operators `ρ g` lie in a finite-dimensional space of linear
maps, then `P` is uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.of_forall_domRestrict_mem {S : Submodule k (P →ₗ[k] V)}
    [FiniteDimensional k S] (h : ∀ g, (ρ g).domRestrict P ∈ S) : ρ.IsUniformlyGFiniteOn P :=
  Submodule.finiteDimensional_of_le (S₂ := S) (span_le.2 (Set.range_subset_iff.2 h))

/-- A subspace `P` is uniformly `G`-finite if and only if there are finitely many `s i : G` such
that every `ρ g` agrees on `P` with a linear combination of the `ρ (s i)`. -/
theorem isUniformlyGFiniteOn_iff_exists_fin :
    ρ.IsUniformlyGFiniteOn P ↔ ∃ (n : ℕ) (s : Fin n → G), ∀ g, ∃ c : Fin n → k, ∀ v ∈ P,
      ρ g v = ∑ i, c i • ρ (s i) v := by
  refine isUniformlyGFiniteOn_iff.trans (finite_span_range_iff_exists_fin.trans ?_)
  simp [LinearMap.ext_iff]

/-- A subspace of a uniformly `G`-finite subspace is uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.mono (h : ρ.IsUniformlyGFiniteOn P) (hQ : Q ≤ P) :
    ρ.IsUniformlyGFiniteOn Q := by
  obtain ⟨n, s, hs⟩ := isUniformlyGFiniteOn_iff_exists_fin.1 h
  exact isUniformlyGFiniteOn_iff_exists_fin.2 ⟨n, s, fun g ↦
    (hs g).imp fun _ hc v hv ↦ hc v (hQ hv)⟩

/-- The vectors of a uniformly `G`-finite subspace are `G`-finite. -/
theorem IsUniformlyGFiniteOn.isGFinite (h : ρ.IsUniformlyGFiniteOn P) {v : V} (hv : v ∈ P) :
    ρ.IsGFinite v := by
  obtain ⟨n, s, hs⟩ := isUniformlyGFiniteOn_iff_exists_fin.1 h
  exact (ρ.isGFinite_iff v).2 <| finite_span_range_iff_exists_fin.2
    ⟨n, s, fun g ↦ (hs g).imp fun _ hc ↦ hc v hv⟩

/-- A uniformly `G`-finite subspace is uniformly finite after pullback along a monoid homomorphism.
-/
theorem IsUniformlyGFiniteOn.comp {H : Type*} [Monoid H] (p : H →* G)
    (h : ρ.IsUniformlyGFiniteOn P) : IsUniformlyGFiniteOn (ρ.comp p) P := by
  have := isUniformlyGFiniteOn_iff.1 h
  exact .of_forall_domRestrict_mem (S := span k (Set.range fun g ↦ (ρ g).domRestrict P))
    fun g ↦ subset_span ⟨p g, rfl⟩

/-- The sum of two uniformly `G`-finite subspaces is uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.sup (hP : ρ.IsUniformlyGFiniteOn P) (hQ : ρ.IsUniformlyGFiniteOn Q) :
    ρ.IsUniformlyGFiniteOn (P ⊔ Q) := by
  rw [isUniformlyGFiniteOn_iff, FiniteDimensional, Module.Finite.iff_fg] at hP hQ
  -- A linear map on `P ⊔ Q` is determined by its restrictions to `P` and `Q`.
  let r : (↥(P ⊔ Q) →ₗ[k] V) →ₗ[k] (P →ₗ[k] V) × (Q →ₗ[k] V) :=
    (LinearMap.lcomp k V (inclusion le_sup_left)).prod
      (LinearMap.lcomp k V (inclusion le_sup_right))
  have hr : Function.Injective r := by
    refine fun φ ψ h ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.1 hx
    have h₁ := congr($h.1 ⟨p, hp⟩)
    have h₂ := congr($h.2 ⟨q, hq⟩)
    have hpq : (⟨p + q, hx⟩ : ↥(P ⊔ Q)) =
        inclusion le_sup_left ⟨p, hp⟩ + inclusion le_sup_right ⟨q, hq⟩ := by ext; simp
    rw [hpq, map_add, map_add]
    exact congr($h₁ + $h₂)
  let S := (span k (Set.range fun g ↦ (ρ g).domRestrict P)).prod
    (span k (Set.range fun g ↦ (ρ g).domRestrict Q))
  have : FiniteDimensional k S := Module.Finite.iff_fg.2 (_root_.Submodule.FG.prod hP hQ)
  have : FiniteDimensional k (S.comap r) :=
    .of_injective (r.restrict (p := S.comap r) (q := S) fun _ h ↦ h)
      fun _ _ h ↦ Subtype.ext (hr congr(($h).val))
  have hrg (g : G) : r ((ρ g).domRestrict (P ⊔ Q)) =
      ((ρ g).domRestrict P, (ρ g).domRestrict Q) := by
    ext <;> simp [r]
  refine .of_forall_domRestrict_mem (S := S.comap r) fun g ↦ ?_
  rw [mem_comap, hrg, mem_prod]
  exact ⟨subset_span ⟨g, rfl⟩, subset_span ⟨g, rfl⟩⟩

/-- The line through a vector is uniformly `G`-finite if and only if the vector is `G`-finite. -/
@[simp]
theorem isUniformlyGFiniteOn_span_singleton_iff {v : V} :
    ρ.IsUniformlyGFiniteOn (k ∙ v) ↔ ρ.IsGFinite v := by
  refine ⟨fun h ↦ h.isGFinite (mem_span_singleton_self v), fun h ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := finite_span_range_iff_exists_fin.1 ((ρ.isGFinite_iff v).1 h)
  refine isUniformlyGFiniteOn_iff_exists_fin.2 ⟨n, s, fun g ↦ (hs g).imp fun c hc w hw ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hw
  simp only [map_smul, hc, Finset.smul_sum, smul_comm a]

/-- Every subspace of a finite-dimensional representation is uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.of_finiteDimensional [FiniteDimensional k V] :
    ρ.IsUniformlyGFiniteOn P :=
  isUniformlyGFiniteOn_iff.2 inferInstance

/-- A finite-dimensional subspace that is stable under `G` is uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.of_forall_apply_mem [FiniteDimensional k P]
    (h : ∀ g, ∀ v ∈ P, ρ g v ∈ P) : ρ.IsUniformlyGFiniteOn P :=
  .of_forall_domRestrict_mem (S := LinearMap.range (P.subtype.compRight k (M := P)))
    fun g ↦ ⟨(ρ g).restrict (h g), rfl⟩

/-- Let `Φ` be a linear family of operators on `V`, indexed by a vector space `M`, that vanish on
the subspace `P` for indices in a subspace `N` of finite codimension. If every `ρ g` agrees on `P`
with a member of the family, then `P` is uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.of_forall_exists_linearMap_apply_eq {M : Type*} [AddCommGroup M]
    [Module k M] (Φ : M →ₗ[k] End k V) {N : Submodule k M} (hN : N.CoFG)
    (hP : ∀ v ∈ P, ∀ a ∈ N, Φ a v = 0) (h : ∀ g, ∃ a, ∀ v ∈ P, ρ g v = Φ a v) :
    ρ.IsUniformlyGFiniteOn P := by
  let Ψ : M →ₗ[k] P →ₗ[k] V := LinearMap.lcomp k V P.subtype ∘ₗ Φ
  have : FiniteDimensional k (LinearMap.range Ψ) :=
    Module.Finite.iff_fg.2 <| range_fg_iff_ker_cofg.2 <|
      hN.of_le fun a ha ↦ LinearMap.ext fun v ↦ hP v v.property a ha
  refine .of_forall_domRestrict_mem (S := LinearMap.range Ψ) fun g ↦ ?_
  obtain ⟨a, ha⟩ := h g
  exact ⟨a, LinearMap.ext fun v ↦ (ha v v.property).symm⟩

/-! ### Isotypic components -/

/-- The isotypic component of a finite-dimensional representation `σ`, irreducible or not, is a
uniformly `G`-finite subspace. -/
theorem isUniformlyGFiniteOn_isotypicComponent [FiniteDimensional k W] :
    ρ.IsUniformlyGFiniteOn (ρ.isotypicComponent σ) := by
  obtain ⟨n, s, hs⟩ := isUniformlyGFiniteOn_iff_exists_fin.1
    (IsUniformlyGFiniteOn.of_finiteDimensional (ρ := σ) (P := ⊤))
  refine isUniformlyGFiniteOn_iff_exists_fin.2 ⟨n, s, fun g ↦ (hs g).imp fun c hc ↦ ?_⟩
  suffices ρ.isotypicComponent σ ≤ LinearMap.eqLocus (ρ g) (∑ i, c i • ρ (s i)) from
    fun v hv ↦ by simpa using this hv
  refine (ρ.isotypicComponent_le_iff σ).2 fun φ ↦ ?_
  rintro _ ⟨w, rfl⟩
  simp [← φ.isIntertwining, hc w mem_top]

/-- A vector is `G`-finite if and only if it lies in the isotypic component of some
finite-dimensional representation. -/
theorem isGFinite_iff_exists_mem_isotypicComponent {v : V} :
    ρ.IsGFinite v ↔
      ∃ (n : ℕ) (σ : Representation k G (Fin n → k)), v ∈ ρ.isotypicComponent σ := by
  refine ⟨fun h ↦ ?_, fun ⟨n, σ, h⟩ ↦ isUniformlyGFiniteOn_isotypicComponent.isGFinite h⟩
  obtain ⟨S, _, hvS⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 h
  have hv : v ∈ ρ.isotypicComponent S.toRepresentation := by
    simpa using apply_mem_isotypicComponent S.subtype ⟨v, hvS⟩
  -- Transport the representation on `S` to coordinates.
  let e := (finBasis k S.toSubmodule).equivFun
  let π := (S.toRepresentation.transportEquiv e).symm
  exact ⟨_, S.toRepresentation.transport e,
    isotypicComponent_le_of_surjective π.toIntertwiningMap π.surjective hv⟩

end Representation
