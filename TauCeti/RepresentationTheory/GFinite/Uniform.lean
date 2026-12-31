/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RingTheory.Finiteness.Cofinite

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
  refine ⟨fun h ↦ ?_, fun ⟨n, s, h⟩ ↦ ?_⟩
  · rw [isUniformlyGFiniteOn_iff] at h
    obtain ⟨f, hf, hspan, -⟩ := exists_fun_fin_finrank_span_eq k
      (Set.range fun g ↦ (ρ g).domRestrict P)
    choose s hs using hf
    refine ⟨_, s, fun g ↦ ?_⟩
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun k).1
      (hspan ▸ subset_span (Set.mem_range_self g))
    refine ⟨c, fun v hv ↦ ?_⟩
    simpa [← hs] using congr($hc.symm ⟨v, hv⟩)
  · have := FiniteDimensional.span_of_finite k (Set.finite_range fun i ↦ (ρ (s i)).domRestrict P)
    refine .of_forall_domRestrict_mem (S := span k (Set.range fun i ↦ (ρ (s i)).domRestrict P))
      fun g ↦ (mem_span_range_iff_exists_fun k).2 ?_
    obtain ⟨c, hc⟩ := h g
    exact ⟨c, LinearMap.ext fun v ↦ by simp [hc v v.property]⟩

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
  have := FiniteDimensional.span_of_finite k (Set.finite_range fun i ↦ ρ (s i) v)
  refine .of_forall_apply_mem (W := span k (Set.range fun i ↦ ρ (s i) v)) fun g ↦ ?_
  obtain ⟨c, hc⟩ := hs g
  rw [hc v hv]
  exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- The line through a vector is uniformly `G`-finite if and only if the vector is `G`-finite. -/
@[simp]
theorem isUniformlyGFiniteOn_span_singleton_iff {v : V} :
    ρ.IsUniformlyGFiniteOn (k ∙ v) ↔ ρ.IsGFinite v := by
  refine ⟨fun h ↦ h.isGFinite (mem_span_singleton_self v), fun h ↦ ?_⟩
  rw [isGFinite_iff] at h
  obtain ⟨f, hf, hspan, -⟩ := exists_fun_fin_finrank_span_eq k (Set.range fun g ↦ ρ g v)
  choose s hs using hf
  refine isUniformlyGFiniteOn_iff_exists_fin.2 ⟨_, s, fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun k).1
    (hspan ▸ subset_span (Set.mem_range_self g))
  refine ⟨c, fun w hw ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hw
  simp only [map_smul, hs, smul_comm _ a, ← Finset.smul_sum, hc]

/-- Every subspace of a finite-dimensional representation is uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.of_finiteDimensional [FiniteDimensional k V] :
    ρ.IsUniformlyGFiniteOn P :=
  isUniformlyGFiniteOn_iff.2 inferInstance

/-- Let a commutative algebra `A` act on `V`, and let an ideal of finite codimension in `A` kill the
subspace `P`. If every `ρ g` agrees on `P` with the action of an element of `A`, then `P` is
uniformly `G`-finite. -/
theorem IsUniformlyGFiniteOn.of_forall_exists_algHom_apply_eq {A : Type*} [CommRing A] [Algebra k A]
    (Φ : A →ₐ[k] End k V) {𝔞 : Ideal A} (h𝔞 : Module.Finite k (A ⧸ 𝔞))
    (hP : ∀ v ∈ P, ∀ a ∈ 𝔞, Φ a v = 0) (h : ∀ g, ∃ a, ∀ v ∈ P, ρ g v = Φ a v) :
    ρ.IsUniformlyGFiniteOn P := by
  let Ψ : A →ₗ[k] P →ₗ[k] V := LinearMap.lcomp k V P.subtype ∘ₗ Φ.toLinearMap
  have : FiniteDimensional k (LinearMap.range Ψ) :=
    Module.Finite.iff_fg.2 <| range_fg_iff_ker_cofg.2 <|
      ((cofg_restrictScalars_iff_finite_quotient k 𝔞).2 h𝔞).of_le fun a ha ↦
        LinearMap.ext fun v ↦ hP v v.property a ha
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
