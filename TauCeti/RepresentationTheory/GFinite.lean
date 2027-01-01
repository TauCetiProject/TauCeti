/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.Span.FiniteRange
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# `G`-finite vectors of a representation

A vector `v` of a representation `ρ` of a monoid `G` on a vector space `V` is **`G`-finite** when
its orbit `{ρ g v | g ∈ G}` spans a finite-dimensional subspace, equivalently when `v` lies in a
finite-dimensional subrepresentation. The `G`-finite vectors form a submodule
`Representation.gFiniteSubmodule ρ`, which is invariant under `ρ` and is carried into the
`G`-finite vectors of the target by every intertwining map.

The notion is purely algebraic: no topology on `G` or `V` enters. For a strongly continuous Banach
representation of a compact group, this is the space of `K`-finite vectors of harmonic analysis
(for `G = K` a maximal compact subgroup), and the theorem that it is dense is
`ContRepresentation.dense_gFiniteSubmodule` in
`TauCeti/RepresentationTheory/Compact/GFiniteDensity.lean`.

## Main definitions

* `Representation.IsGFinite ρ v`: the orbit of `v` spans a finite-dimensional subspace.
* `Representation.gFiniteSubmodule ρ`: the submodule of `G`-finite vectors, the case of the family
  `ρ` of `TauCeti.finiteSpanRangeSubmodule` from `TauCeti/LinearAlgebra/Span/FiniteRange.lean`.
* `Representation.gFiniteSubrepresentation ρ`: the same vectors, as a subrepresentation of `ρ`.

## Main statements

* `Representation.IsGFinite.of_apply_eq`: a vector whose orbit is the image under a linear map of a
  family spanning a finite-dimensional subspace is `G`-finite.
* `Representation.IsGFinite.of_forall_apply_mem`: a vector whose orbit lies in a
  finite-dimensional submodule is `G`-finite.
* `Representation.isGFinite_comp_iff_of_surjective`: pullback along a surjective homomorphism
  preserves and reflects finiteness of a vector.
* `Representation.isGFinite_comp_subtype_iff`: finiteness under a group is finiteness under a
  subgroup of finite index.
* `Representation.IsGFinite.finiteDimensional_cyclicSubrepresentation`: a `G`-finite vector
  generates a finite-dimensional subrepresentation.
* `Representation.isGFinite_iff_exists_subrepresentation`: a vector is `G`-finite exactly when it
  lies in a finite-dimensional subrepresentation.
* `Representation.IsGFinite.exists_basis_forall_dual_apply_eq`: it lies in a subrepresentation with
  a finite basis whose coordinates extend to linear forms on the whole space.
* `Representation.exists_finiteDimensional_subrepresentation_of_finset`: finitely many `G`-finite
  vectors lie in a common finite-dimensional subrepresentation.
* `Representation.exists_finiteDimensional_subrepresentation_ge`: a finite-dimensional space of
  `G`-finite vectors lies in a finite-dimensional subrepresentation that is stable under every
  operator commuting with `G` and preserving the given space.
* `Representation.IsGFinite.add`, `Representation.IsGFinite.smul`, `Representation.IsGFinite.zero`:
  the `G`-finite vectors are closed under the linear operations.
* `Representation.IsGFinite.apply` and `Representation.apply_mem_gFiniteSubmodule`: the `G`-finite
  vectors are invariant under the representation.
* `Representation.IsGFinite.map` and `Representation.map_gFiniteSubmodule_le`: intertwining maps
  preserve `G`-finiteness.
* `Representation.IsGFinite.of_injective`: injective intertwining maps reflect `G`-finiteness.
* `Subrepresentation.isGFinite_toRepresentation_iff`: a vector of a subrepresentation is
  `G`-finite for the restriction exactly when it is `G`-finite in the ambient representation.
* `Representation.isGFinite_subrepresentation_iff`: the same for the restriction of a representation
  to an invariant submodule.
* `Representation.gFiniteSubmodule_eq_top`: every vector of a finite-dimensional representation is
  `G`-finite.
* `Representation.isGFinite_gFiniteSubrepresentation`: every vector of the `G`-finite
  subrepresentation is `G`-finite for the restricted representation.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §1.4 (`K`-finite vectors).
-/

public section

namespace Representation

open TauCeti

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] (ρ : Representation k G V) (σ : Representation k G W)

/-- A vector `v` is **`G`-finite** for the representation `ρ` when its orbit `{ρ g v | g ∈ G}`
spans a finite-dimensional subspace of `V`. -/
def IsGFinite (v : V) : Prop :=
  FiniteDimensional k (Submodule.span k (Set.range fun g : G => ρ g v))

/-- Unfolding `G`-finiteness: the orbit spans a finite-dimensional subspace. -/
theorem isGFinite_iff (v : V) :
    ρ.IsGFinite v ↔ FiniteDimensional k (Submodule.span k (Set.range fun g : G => ρ g v)) :=
  (Iff.rfl)

/-- The **`G`-finite vectors** of a representation, as a submodule: the vectors whose images under
the family of maps `ρ g` span a finite-dimensional subspace. -/
def gFiniteSubmodule : Submodule k V :=
  finiteSpanRangeSubmodule fun g : G => ρ g

/-- Membership in the `G`-finite submodule is `G`-finiteness. -/
@[simp]
theorem mem_gFiniteSubmodule {v : V} : v ∈ ρ.gFiniteSubmodule ↔ ρ.IsGFinite v :=
  mem_finiteSpanRangeSubmodule.trans (ρ.isGFinite_iff v).symm

variable {ρ} in
/-- A vector whose whole orbit lies in a finite-dimensional submodule is `G`-finite. -/
theorem IsGFinite.of_forall_apply_mem {W : Submodule k V} [FiniteDimensional k W] {v : V}
    (h : ∀ g, ρ g v ∈ W) : ρ.IsGFinite v :=
  Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (Set.range_subset_iff.2 h))

variable {ρ} in
/-- A vector with finite-dimensional orbit span keeps this property after pullback
along any monoid homomorphism. -/
theorem IsGFinite.comp {H : Type*} [Monoid H] (p : H →* G) {v : V} (hv : ρ.IsGFinite v) :
    IsGFinite (ρ.comp p) v := by
  have := (ρ.isGFinite_iff v).mp hv
  apply IsGFinite.of_forall_apply_mem (W := Submodule.span k (Set.range fun g : G ↦ ρ g v))
  intro h
  rw [MonoidHom.comp_apply]
  exact Submodule.subset_span (Set.mem_range_self (p h))

variable {ρ} in
/-- Pullback along a surjective homomorphism preserves and reflects finiteness of a vector. -/
theorem isGFinite_comp_iff_of_surjective {H : Type*} [Monoid H] {p : H →* G}
    (hp : Function.Surjective p) {v : V} : IsGFinite (ρ.comp p) v ↔ ρ.IsGFinite v := by
  refine ⟨fun hv ↦ ?_, .comp p⟩
  have := (isGFinite_iff _ v).1 hv
  refine .of_forall_apply_mem (W := Submodule.span k (Set.range fun h ↦ ρ.comp p h v))
    (hp.forall.2 fun h ↦ ?_)
  rw [← MonoidHom.comp_apply]
  exact Submodule.subset_span (Set.mem_range_self h)

/-- For a group, finiteness of a vector can be tested on a subgroup of finite index. -/
@[simp]
theorem isGFinite_comp_subtype_iff {G : Type*} [Group G] {ρ : Representation k G V}
    {H : Subgroup G} [H.FiniteIndex] {v : V} :
    IsGFinite (ρ.comp H.subtype) v ↔ ρ.IsGFinite v := by
  refine ⟨fun hv ↦ ?_, .comp H.subtype⟩
  have := (isGFinite_iff _ v).1 hv
  -- The orbit lies in the sum of the translates of the span of the `H`-orbit by representatives.
  refine .of_forall_apply_mem (W := ⨆ q : G ⧸ H,
    (Submodule.span k (Set.range fun h ↦ ρ.comp H.subtype h v)).map (ρ q.out)) fun g ↦ ?_
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  refine Submodule.mem_iSup_of_mem (g : G ⧸ H)
    ⟨ρ ↑h⁻¹ v, Submodule.subset_span ⟨h⁻¹, by simp⟩, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, hh, Subgroup.coe_inv, mul_inv_cancel_right]

variable {ρ} in
/-- A `G`-finite vector generates a finite-dimensional subrepresentation. -/
theorem IsGFinite.finiteDimensional_cyclicSubrepresentation {v : V} (hv : ρ.IsGFinite v) :
    FiniteDimensional k (cyclicSubrepresentation ρ v).toSubmodule := by
  rw [toSubmodule_cyclicSubrepresentation]
  exact (ρ.isGFinite_iff v).1 hv

/-- A vector is `G`-finite exactly when it lies in a finite-dimensional subrepresentation: the
span of its orbit is one. -/
theorem isGFinite_iff_exists_subrepresentation (v : V) :
    ρ.IsGFinite v ↔ ∃ W : Subrepresentation ρ, FiniteDimensional k W.toSubmodule ∧ v ∈ W := by
  refine ⟨fun hv => ⟨cyclicSubrepresentation ρ v, hv.finiteDimensional_cyclicSubrepresentation,
    mem_cyclicSubrepresentation_self v⟩,
    fun ⟨W, _, hvW⟩ => IsGFinite.of_forall_apply_mem fun g => W.apply_mem_toSubmodule g hvW⟩

variable {ρ} in
/-- A `G`-finite vector lies in a subrepresentation with a finite basis whose coordinates are
restrictions of linear forms on `V`. -/
theorem IsGFinite.exists_basis_forall_dual_apply_eq {v : V} (hv : ρ.IsGFinite v) :
    ∃ (W : Subrepresentation ρ) (n : ℕ) (b : Module.Basis (Fin n) k W.toSubmodule)
      (c : Fin n → Module.Dual k V), v ∈ W ∧ ∀ i (w : W.toSubmodule), c i w = b.repr w i := by
  obtain ⟨W, _, hvW⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 hv
  let b := Module.finBasis k W.toSubmodule
  choose c hc using fun i ↦ (b.coord i).exists_extend
  refine ⟨W, _, b, c, hvW, fun i w ↦ ?_⟩
  rw [← b.coord_apply, ← hc, LinearMap.comp_apply, Submodule.subtype_apply]

variable {ρ} in
/-- Finitely many `G`-finite vectors lie in a common finite-dimensional subrepresentation. -/
theorem exists_finiteDimensional_subrepresentation_of_finset (s : Finset V)
    (hs : ∀ v ∈ s, ρ.IsGFinite v) :
    ∃ W : Subrepresentation ρ, FiniteDimensional k W.toSubmodule ∧ ∀ v ∈ s, v ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ?_, by simp⟩
    rw [Subrepresentation.toSubmodule_bot]
    infer_instance
  | insert v s _ ih =>
    obtain ⟨W, hW, hsW⟩ := ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)
    obtain ⟨W', hW', hvW'⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1
      (hs v (Finset.mem_insert_self v s))
    refine ⟨W' ⊔ W, ?_, fun w hw ↦ ?_⟩
    · rw [Subrepresentation.toSubmodule_sup]
      infer_instance
    · obtain rfl | hw := Finset.mem_insert.1 hw
      · exact (le_sup_left : W' ≤ W' ⊔ W) hvW'
      · exact (le_sup_right : W ≤ W' ⊔ W) (hsW w hw)

variable {ρ} in
/-- A finite-dimensional space `S` of `G`-finite vectors lies in a finite-dimensional
subrepresentation `W` that inherits the commuting symmetries of `S`: every operator that commutes
with `G` and preserves `S` also preserves `W`. -/
theorem exists_finiteDimensional_subrepresentation_ge (S : Submodule k V) [FiniteDimensional k S]
    (hS : ∀ v ∈ S, ρ.IsGFinite v) :
    ∃ W : Subrepresentation ρ, FiniteDimensional k W.toSubmodule ∧ S ≤ W.toSubmodule ∧
      ∀ T : Module.End k V, (∀ g, Commute T (ρ g)) → S ≤ S.comap T →
        W.toSubmodule ≤ W.toSubmodule.comap T := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional k S›
  obtain ⟨P, _, hP⟩ := exists_finiteDimensional_subrepresentation_of_finset s
    fun v hv ↦ hS v (hs ▸ Submodule.subset_span hv)
  have hSP : S ≤ P.toSubmodule := hs ▸ Submodule.span_le.2 hP
  -- `W` is the sum of the translates of `S`.
  refine ⟨⟨⨆ g, S.map (ρ g), fun g v hv ↦ ?_⟩, ?_, ?_, fun T hT hTS ↦ iSup_le fun g ↦ ?_⟩
  · refine (iSup_le fun h ↦ ?_ : ⨆ g, S.map (ρ g) ≤ (⨆ g, S.map (ρ g)).comap (ρ g)) hv
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem (g * h) ⟨w, hw, by simp⟩
  · exact Submodule.finiteDimensional_of_le (S₂ := P.toSubmodule) <| iSup_le fun g ↦
      Submodule.map_le_iff_le_comap.2 fun w hw ↦ P.apply_mem_toSubmodule g (hSP hw)
  · exact fun v hv ↦ Submodule.mem_iSup_of_mem 1 ⟨v, hv, by simp⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem g ⟨T w, hTS hw, (LinearMap.congr_fun (hT g).eq w).symm⟩

variable {ρ σ}

/-- A vector in a finite-dimensional invariant submodule is `G`-finite. -/
theorem IsGFinite.of_mem {W : Submodule k V} [FiniteDimensional k W]
    (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) {v : V} (hv : v ∈ W) : ρ.IsGFinite v :=
  IsGFinite.of_forall_apply_mem fun g => hW g v hv

/-- Every vector of a finite-dimensional representation is `G`-finite. -/
theorem IsGFinite.of_finiteDimensional [FiniteDimensional k V] (v : V) : ρ.IsGFinite v :=
  Submodule.finiteDimensional_of_le le_top

/-- The zero vector is `G`-finite. -/
@[simp]
theorem IsGFinite.zero : ρ.IsGFinite 0 :=
  ρ.mem_gFiniteSubmodule.1 ρ.gFiniteSubmodule.zero_mem

/-- A sum of `G`-finite vectors is `G`-finite. -/
theorem IsGFinite.add {v w : V} (hv : ρ.IsGFinite v) (hw : ρ.IsGFinite w) :
    ρ.IsGFinite (v + w) :=
  ρ.mem_gFiniteSubmodule.1 <|
    ρ.gFiniteSubmodule.add_mem (ρ.mem_gFiniteSubmodule.2 hv) (ρ.mem_gFiniteSubmodule.2 hw)

/-- A scalar multiple of a `G`-finite vector is `G`-finite. -/
theorem IsGFinite.smul {v : V} (hv : ρ.IsGFinite v) (c : k) : ρ.IsGFinite (c • v) :=
  ρ.mem_gFiniteSubmodule.1 <| ρ.gFiniteSubmodule.smul_mem c (ρ.mem_gFiniteSubmodule.2 hv)

/-- The image of a `G`-finite vector under the representation is `G`-finite. -/
theorem IsGFinite.apply {v : V} (hv : ρ.IsGFinite v) (g : G) : ρ.IsGFinite (ρ g v) := by
  rw [isGFinite_iff] at hv
  exact IsGFinite.of_forall_apply_mem (W := Submodule.span k (Set.range fun g : G => ρ g v))
    fun h => Submodule.subset_span ⟨h * g, by simp⟩

/-- A vector whose orbit is the image under a linear map `f` of a family `u` spanning a
finite-dimensional subspace is `G`-finite. -/
theorem IsGFinite.of_apply_eq {M : Type*} [AddCommGroup M] [Module k M] (f : M →ₗ[k] V)
    {u : G → M} [FiniteDimensional k (Submodule.span k (Set.range u))] {v : V}
    (h : ∀ g, ρ g v = f (u g)) : ρ.IsGFinite v := by
  rw [isGFinite_iff, show Set.range (fun g : G => ρ g v) = f '' Set.range u by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext h), Submodule.span_image]
  infer_instance

/-- An intertwining map carries `G`-finite vectors to `G`-finite vectors. -/
theorem IsGFinite.map (f : IntertwiningMap ρ σ) {v : V} (hv : ρ.IsGFinite v) :
    σ.IsGFinite (f v) := by
  rw [isGFinite_iff] at hv
  exact IsGFinite.of_apply_eq f.toLinearMap fun g =>
    (IntertwiningMap.isIntertwining _ _ f g v).symm

/-- An injective intertwining map reflects `G`-finiteness: a vector whose image is `G`-finite is
`G`-finite. -/
theorem IsGFinite.of_injective (f : IntertwiningMap ρ σ) (hf : Function.Injective f) {v : V}
    (hv : σ.IsGFinite (f v)) : ρ.IsGFinite v := by
  rw [isGFinite_iff] at hv ⊢
  have : FiniteDimensional k
      ((Submodule.span k (Set.range fun g : G => ρ g v)).map f.toLinearMap) := by
    rwa [Submodule.map_span, ← Set.range_comp,
      show ⇑f.toLinearMap ∘ (fun g : G => ρ g v) = fun g => σ g (f v) from
        funext fun g => IntertwiningMap.isIntertwining _ _ f g v]
  exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective _ hf _).symm

/-- A vector of a subrepresentation is `G`-finite for the restricted representation exactly when
it is `G`-finite in the ambient representation. -/
theorem _root_.Subrepresentation.isGFinite_toRepresentation_iff (S : Subrepresentation ρ)
    (v : S.toSubmodule) : S.toRepresentation.IsGFinite v ↔ ρ.IsGFinite v :=
  ⟨fun h => by simpa using h.map S.subtype,
    fun h => IsGFinite.of_injective S.subtype S.subtype_injective (by simpa using h)⟩

/-- A vector of an invariant submodule is `G`-finite for the restricted representation exactly when
it is `G`-finite in the ambient representation. -/
@[simp]
theorem isGFinite_subrepresentation_iff (W : Submodule k V) (hW : ∀ g, W ≤ W.comap (ρ g)) (v : W) :
    (ρ.subrepresentation W hW).IsGFinite v ↔ ρ.IsGFinite (v : V) := by
  let S : Subrepresentation ρ := ⟨W, fun g _ hv ↦ hW g hv⟩
  rw [← S.toRepresentation_eq_subrepresentation]
  exact S.isGFinite_toRepresentation_iff v

variable (ρ)

/-- The `G`-finite vectors are invariant under the representation. -/
theorem apply_mem_gFiniteSubmodule {v : V} (hv : v ∈ ρ.gFiniteSubmodule) (g : G) :
    ρ g v ∈ ρ.gFiniteSubmodule :=
  ρ.mem_gFiniteSubmodule.2 ((ρ.mem_gFiniteSubmodule.1 hv).apply g)

variable {ρ} in
/-- An intertwining map carries the `G`-finite vectors into the `G`-finite vectors. -/
theorem map_gFiniteSubmodule_le (f : IntertwiningMap ρ σ) :
    ρ.gFiniteSubmodule.map f.toLinearMap ≤ σ.gFiniteSubmodule := by
  rintro _ ⟨v, hv, rfl⟩
  exact σ.mem_gFiniteSubmodule.2 ((ρ.mem_gFiniteSubmodule.1 hv).map f)

/-- In a finite-dimensional representation every vector is `G`-finite. -/
@[simp]
theorem gFiniteSubmodule_eq_top [FiniteDimensional k V] : ρ.gFiniteSubmodule = ⊤ :=
  eq_top_iff.2 fun v _ => ρ.mem_gFiniteSubmodule.2 (IsGFinite.of_finiteDimensional v)

/-- The **`G`-finite vectors** of a representation, as a subrepresentation. -/
def gFiniteSubrepresentation : Subrepresentation ρ where
  toSubmodule := ρ.gFiniteSubmodule
  apply_mem_toSubmodule g _ hv := ρ.apply_mem_gFiniteSubmodule hv g

@[simp]
theorem toSubmodule_gFiniteSubrepresentation :
    ρ.gFiniteSubrepresentation.toSubmodule = ρ.gFiniteSubmodule :=
  (rfl)

/-- Membership in the `G`-finite subrepresentation is `G`-finiteness. -/
@[simp]
theorem mem_gFiniteSubrepresentation {v : V} :
    v ∈ ρ.gFiniteSubrepresentation ↔ ρ.IsGFinite v :=
  ρ.mem_gFiniteSubmodule

/-- Every vector of the `G`-finite subrepresentation is `G`-finite for the restricted
representation. -/
theorem isGFinite_gFiniteSubrepresentation (v : ρ.gFiniteSubrepresentation.toSubmodule) :
    ρ.gFiniteSubrepresentation.toRepresentation.IsGFinite v :=
  (ρ.gFiniteSubrepresentation.isGFinite_toRepresentation_iff v).2 (ρ.mem_gFiniteSubmodule.1 v.prop)

end Representation
