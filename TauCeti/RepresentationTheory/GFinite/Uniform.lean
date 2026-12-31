/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.RingTheory.Finiteness.Cofinite

/-!
# Uniformly `G`-finite subspaces and vectors of a fixed type

Let `ρ` be a representation of a monoid `G` on a vector space `V`. A subspace `P` of `V`, not
assumed stable, is **uniformly `G`-finite** if the restrictions of the operators `ρ g` to `P` span
a finite-dimensional space of linear maps `P → V`. Equivalently, there are finitely many `s i : G`
such that every `ρ g` agrees on `P` with a linear combination of the `ρ (s i)`, whose coefficients
do not depend on the vector. Each vector of `P` is then `G`-finite, but the space `P` can be
infinite-dimensional.

The main example is the space of vectors of type `σ`, for a finite-dimensional representation `σ`:
the sum of the images of all intertwining maps from `σ` to `ρ`. For a compact group and a direct sum
`σ` of finitely many irreducible representations, it is the sum of the isotypic subspaces of these
types.

## Main definitions

* `Representation.IsGFiniteOn ρ P`: the subspace `P` is uniformly `G`-finite.
* `Representation.typeSubmodule ρ σ`: the vectors of `ρ` of type `σ`.

## Main results

* `Representation.isGFiniteOn_iff_exists_fin`: the characterization by finitely many elements.
* `Representation.isGFiniteOn_typeSubmodule`: the vectors of a finite-dimensional type form a
  uniformly `G`-finite subspace.
* `Representation.isGFinite_iff_exists_mem_typeSubmodule`: a vector is `G`-finite if and only if it
  is of some finite-dimensional type.
-/

public section

namespace Representation

open Module Submodule

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W} {P Q : Submodule k V}

variable (ρ P) in
/-- The subspace `P` is **uniformly `G`-finite** if the restrictions to `P` of the operators `ρ g`
span a finite-dimensional space of linear maps. -/
def IsGFiniteOn : Prop :=
  FiniteDimensional k (span k (Set.range fun g ↦ (ρ g).domRestrict P))

theorem isGFiniteOn_iff :
    ρ.IsGFiniteOn P ↔ FiniteDimensional k (span k (Set.range fun g ↦ (ρ g).domRestrict P)) :=
  (Iff.rfl)

/-- If the restrictions to `P` of all operators `ρ g` lie in a finite-dimensional space of linear
maps, then `P` is uniformly `G`-finite. -/
theorem IsGFiniteOn.of_forall_domRestrict_mem {S : Submodule k (P →ₗ[k] V)} [FiniteDimensional k S]
    (h : ∀ g, (ρ g).domRestrict P ∈ S) : ρ.IsGFiniteOn P :=
  Submodule.finiteDimensional_of_le (S₂ := S) (span_le.2 (Set.range_subset_iff.2 h))

/-- A subspace `P` is uniformly `G`-finite if and only if there are finitely many `s i : G` such
that every `ρ g` agrees on `P` with a linear combination of the `ρ (s i)`. -/
theorem isGFiniteOn_iff_exists_fin :
    ρ.IsGFiniteOn P ↔ ∃ (n : ℕ) (s : Fin n → G), ∀ g, ∃ c : Fin n → k, ∀ v ∈ P,
      ρ g v = ∑ i, c i • ρ (s i) v := by
  refine ⟨fun h ↦ ?_, fun ⟨n, s, h⟩ ↦ ?_⟩
  · rw [isGFiniteOn_iff] at h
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
theorem IsGFiniteOn.mono (h : ρ.IsGFiniteOn P) (hQ : Q ≤ P) : ρ.IsGFiniteOn Q := by
  obtain ⟨n, s, hs⟩ := isGFiniteOn_iff_exists_fin.1 h
  exact isGFiniteOn_iff_exists_fin.2 ⟨n, s, fun g ↦ (hs g).imp fun _ hc v hv ↦ hc v (hQ hv)⟩

/-- The vectors of a uniformly `G`-finite subspace are `G`-finite. -/
theorem IsGFiniteOn.isGFinite (h : ρ.IsGFiniteOn P) {v : V} (hv : v ∈ P) : ρ.IsGFinite v := by
  obtain ⟨n, s, hs⟩ := isGFiniteOn_iff_exists_fin.1 h
  have := FiniteDimensional.span_of_finite k (Set.finite_range fun i ↦ ρ (s i) v)
  refine .of_forall_apply_mem (W := span k (Set.range fun i ↦ ρ (s i) v)) fun g ↦ ?_
  obtain ⟨c, hc⟩ := hs g
  rw [hc v hv]
  exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- The line through a vector is uniformly `G`-finite if and only if the vector is `G`-finite. -/
@[simp]
theorem isGFiniteOn_span_singleton_iff {v : V} : ρ.IsGFiniteOn (k ∙ v) ↔ ρ.IsGFinite v := by
  refine ⟨fun h ↦ h.isGFinite (mem_span_singleton_self v), fun h ↦ ?_⟩
  rw [isGFinite_iff] at h
  obtain ⟨f, hf, hspan, -⟩ := exists_fun_fin_finrank_span_eq k (Set.range fun g ↦ ρ g v)
  choose s hs using hf
  refine isGFiniteOn_iff_exists_fin.2 ⟨_, s, fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun k).1
    (hspan ▸ subset_span (Set.mem_range_self g))
  refine ⟨c, fun w hw ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hw
  simp only [map_smul, hs, smul_comm _ a, ← Finset.smul_sum, hc]

/-- Every subspace of a finite-dimensional representation is uniformly `G`-finite. -/
theorem IsGFiniteOn.of_finiteDimensional [FiniteDimensional k V] : ρ.IsGFiniteOn P :=
  isGFiniteOn_iff.2 inferInstance

/-- Let a commutative algebra `A` act on `V`, and let an ideal of finite codimension in `A` kill the
subspace `P`. If every `ρ g` agrees on `P` with the action of an element of `A`, then `P` is
uniformly `G`-finite. -/
theorem IsGFiniteOn.of_forall_exists_algHom_apply_eq {A : Type*} [CommRing A] [Algebra k A]
    (Φ : A →ₐ[k] End k V) {𝔞 : Ideal A} (h𝔞 : Module.Finite k (A ⧸ 𝔞))
    (hP : ∀ v ∈ P, ∀ a ∈ 𝔞, Φ a v = 0) (h : ∀ g, ∃ a, ∀ v ∈ P, ρ g v = Φ a v) :
    ρ.IsGFiniteOn P := by
  let Ψ : A →ₗ[k] P →ₗ[k] V := LinearMap.lcomp k V P.subtype ∘ₗ Φ.toLinearMap
  have : FiniteDimensional k (LinearMap.range Ψ) :=
    Module.Finite.iff_fg.2 <| range_fg_iff_ker_cofg.2 <|
      ((cofg_restrictScalars_iff_finite_quotient k 𝔞).2 h𝔞).of_le fun a ha ↦
        LinearMap.ext fun v ↦ hP v v.property a ha
  refine .of_forall_domRestrict_mem (S := LinearMap.range Ψ) fun g ↦ ?_
  obtain ⟨a, ha⟩ := h g
  exact ⟨a, LinearMap.ext fun v ↦ (ha v v.property).symm⟩

/-! ### Vectors of a fixed type -/

variable (ρ σ) in
/-- The vectors of `ρ` **of type `σ`**: the sum of the images of the intertwining maps from `σ` to
`ρ`. -/
def typeSubmodule : Submodule k V :=
  ⨆ φ : IntertwiningMap σ ρ, LinearMap.range φ.toLinearMap

theorem typeSubmodule_def :
    ρ.typeSubmodule σ = ⨆ φ : IntertwiningMap σ ρ, LinearMap.range φ.toLinearMap :=
  (rfl)

theorem typeSubmodule_le_iff :
    ρ.typeSubmodule σ ≤ P ↔ ∀ (φ : IntertwiningMap σ ρ) (w : W), φ w ∈ P := by
  simp only [typeSubmodule_def, iSup_le_iff]
  exact forall_congr' fun φ ↦ ⟨fun h w ↦ h ⟨w, rfl⟩, by rintro h _ ⟨w, rfl⟩; exact h w⟩

/-- The values of an intertwining map from `σ` are of type `σ`. -/
@[simp]
theorem _root_.Representation.IntertwiningMap.apply_mem_typeSubmodule (φ : IntertwiningMap σ ρ)
    (w : W) : φ w ∈ ρ.typeSubmodule σ :=
  typeSubmodule_le_iff.1 le_rfl φ w

/-- If `τ` is a quotient of `σ`, then the vectors of type `τ` are of type `σ`. In particular the
vectors of the types in a finite family are all of the type given by the direct sum. -/
theorem typeSubmodule_mono {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k G U}
    (π : IntertwiningMap σ τ) (hπ : Function.Surjective π) :
    ρ.typeSubmodule τ ≤ ρ.typeSubmodule σ := by
  refine typeSubmodule_le_iff.2 fun φ u ↦ ?_
  obtain ⟨w, rfl⟩ := hπ u
  exact (φ.comp π).apply_mem_typeSubmodule w

/-- The vectors of type `σ` form a stable subspace. -/
theorem apply_mem_typeSubmodule (g : G) {v : V} (hv : v ∈ ρ.typeSubmodule σ) :
    ρ g v ∈ ρ.typeSubmodule σ := by
  suffices ρ.typeSubmodule σ ≤ (ρ.typeSubmodule σ).comap (ρ g) from this hv
  refine typeSubmodule_le_iff.2 fun φ w ↦ ?_
  rw [mem_comap, ← φ.isIntertwining]
  exact φ.apply_mem_typeSubmodule _

/-- The vectors of a finite-dimensional type form a uniformly `G`-finite subspace. -/
theorem isGFiniteOn_typeSubmodule [FiniteDimensional k W] :
    ρ.IsGFiniteOn (ρ.typeSubmodule σ) := by
  obtain ⟨n, s, hs⟩ := isGFiniteOn_iff_exists_fin.1 (IsGFiniteOn.of_finiteDimensional (ρ := σ)
    (P := ⊤))
  refine isGFiniteOn_iff_exists_fin.2 ⟨n, s, fun g ↦ (hs g).imp fun c hc ↦ ?_⟩
  suffices ρ.typeSubmodule σ ≤ LinearMap.eqLocus (ρ g) (∑ i, c i • ρ (s i)) from
    fun v hv ↦ by simpa using this hv
  refine typeSubmodule_le_iff.2 fun φ w ↦ ?_
  simp [← φ.isIntertwining, hc w mem_top]

/-- Every vector is of the type given by the span of its orbit. That type is finite-dimensional
exactly when the vector is `G`-finite. -/
theorem mem_typeSubmodule_cyclicSubrepresentation (v : V) :
    v ∈ ρ.typeSubmodule (cyclicSubrepresentation ρ v).toRepresentation := by
  simpa using (cyclicSubrepresentation ρ v).subtype.apply_mem_typeSubmodule
    ⟨v, mem_cyclicSubrepresentation_self v⟩

/-- A vector is `G`-finite if and only if it is of some finite-dimensional type. -/
theorem isGFinite_iff_exists_mem_typeSubmodule {v : V} :
    ρ.IsGFinite v ↔ ∃ (n : ℕ) (σ : Representation k G (Fin n → k)), v ∈ ρ.typeSubmodule σ := by
  refine ⟨fun h ↦ ?_, fun ⟨n, σ, h⟩ ↦ isGFiniteOn_typeSubmodule.isGFinite h⟩
  let τ := (cyclicSubrepresentation ρ v).toRepresentation
  have : FiniteDimensional k (cyclicSubrepresentation ρ v).toSubmodule := by
    rwa [toSubmodule_cyclicSubrepresentation, ← isGFinite_iff]
  let e := (finBasis k (cyclicSubrepresentation ρ v).toSubmodule).equivFun
  let σ : Representation k G (Fin _ → k) := e.conjRingEquiv.toMulEquiv.toMonoidHom.comp τ
  let π : IntertwiningMap σ τ := ⟨e.symm, fun g ↦ by ext; simp [σ]⟩
  exact ⟨_, σ, typeSubmodule_mono π e.symm.surjective (mem_typeSubmodule_cyclicSubrepresentation v)⟩

end Representation
