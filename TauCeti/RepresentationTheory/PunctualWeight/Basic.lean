/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import TauCeti.NumberTheory.WeilNumber.GradedPure
public import TauCeti.RepresentationTheory.Subrepresentation.Comap
public import TauCeti.RepresentationTheory.Subrepresentation.Core

/-!
# The weight filtration of a representation with Frobenius elements

Let `K` be a field of characteristic zero, `q` a real number and `ρ` a finite-dimensional
representation of a monoid `G` over `K`. Suppose given a family of elements `Φ x ∈ G` with degrees
`d x ≥ 1`. In the motivating example `G` is the fundamental group of a curve over a finite field
with `q` elements, `ρ` is the monodromy representation of a lisse `ℓ`-adic sheaf, `x` runs through
closed points of the curve, `Φ x` is a geometric Frobenius at `x`, and `d x` is the degree of `x`,
so that the residue field at `x` has `q ^ d x` elements. Here the family is arbitrary.

Deligne calls such a sheaf *punctually pure of weight `n`* if for every `x` the eigenvalues of
`ρ (Φ x)` are Weil numbers of weight `n` relative to `q ^ d x`. A *weight filtration* of `ρ`
(`Representation.IsWeightFiltration`) is an increasing filtration by subrepresentations, running
from `0` to everything, whose graded piece of degree `a` is punctually pure of weight `a`.

For a nonempty family a weight filtration is unique. Its step of degree `a` is, for *every* `x`, the
sum of the parts of `ρ (Φ x)` of weight at most `a`; it is the largest subrepresentation on which
all weights of all `ρ (Φ x)` are at most `a`. This largest subrepresentation makes sense for every
`ρ`, and defines a filtration `Representation.weightFiltration`, functorial in `ρ`. So `ρ` has a
weight filtration exactly when `Representation.weightFiltration` is one. Consequently the dimension
of the graded piece of degree `a` is the multiplicity of the weight `a` in `ρ (Φ x)`, which does not
depend on `x`.

A representation need not have a weight filtration, even if every `ρ (Φ x)` is mixed: on a line the
weight of `ρ (Φ x)` may depend on `x`. For semisimple representations see
`TauCeti.RepresentationTheory.PunctualWeight.Semisimple`.

## Main definitions

* `Representation.weightFiltration ρ q Φ d a`: the largest subrepresentation on which the weights of
  every `ρ (Φ x)` are at most `a`.
* `Representation.IsWeightFiltration q Φ d Fil`: `Fil` is an increasing filtration of `ρ` from `0`
  to everything with graded piece of degree `a` punctually pure of weight `a`.

## Main results

* `Representation.le_weightFiltration_iff`: the universal property of
  `Representation.weightFiltration`.
* `Representation.IntertwiningMap.weightFiltration_le_comap`: its functoriality.
* `Representation.isWeightFiltration_of_forall_isPure`: the one-step weight filtration of a
  punctually pure representation.
* `Representation.IsWeightFiltration.toSubmodule_eq_biSup_weightPart`: the steps of a weight
  filtration are the sums of weight parts of `ρ (Φ x)`, for every `x`.
* `Representation.IsWeightFiltration.eq_weightFiltration`,
  `Representation.IsWeightFiltration.unique`: uniqueness.
* `Representation.isWeightFiltration_iff`: a criterion through the weight parts of the `ρ (Φ x)`.
* `Representation.IsWeightFiltration.count_weightMultiset`,
  `Representation.IsWeightFiltration.weightMultiset_eq`: the weights of `ρ (Φ x)` and their
  multiplicities do not depend on `x`.
* `Representation.IsWeightFiltration.isStrict`: intertwining maps are strict for weight filtrations.
* `Representation.IsWeightFiltration.comap`,
  `Representation.IsWeightFiltration.of_surjective`: weight filtrations of subrepresentations and of
  quotients.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2 and (3.4.1).
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Proposition 2.7.
-/

public section

open Module TauCeti

namespace Representation

variable {K G V W X : Type*} [Field K] [Algebra ℚ K] [Monoid G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {q : ℝ}
  {ρ : Representation K G V} {σ : Representation K G W} {Φ : X → G} {d : X → ℕ+} {a : ℤ}

/-! ### The largest subrepresentation of weights at most `a` -/

variable (ρ q Φ d) in
/-- The step of degree `a` of the *weight filtration* of `ρ`: the vectors all of whose translates
lie, for every `x`, in the sum of the parts of `ρ (Φ x)` of weight at most `a` relative to
`q ^ d x`. It is the largest subrepresentation on which the weights of every `ρ (Φ x)` are at most
`a` (`Representation.le_weightFiltration_iff`). -/
noncomputable def weightFiltration (a : ℤ) : Subrepresentation ρ :=
  Subrepresentation.core ρ (⨅ x, ⨆ k ≤ a, weightPart (q ^ (d x : ℕ)) k (ρ (Φ x)))

@[simp]
theorem mem_weightFiltration {v : V} :
    v ∈ ρ.weightFiltration q Φ d a ↔
      ∀ g x, ρ g v ∈ ⨆ k ≤ a, weightPart (q ^ (d x : ℕ)) k (ρ (Φ x)) := by
  simp only [weightFiltration, Subrepresentation.mem_core, Submodule.mem_iInf]

/-- The step of degree `a` lies in the sum of the parts of weight at most `a` of each `ρ (Φ x)`. -/
theorem toSubmodule_weightFiltration_le (x : X) :
    (ρ.weightFiltration q Φ d a).toSubmodule ≤
      ⨆ k ≤ a, weightPart (q ^ (d x : ℕ)) k (ρ (Φ x)) :=
  Subrepresentation.toSubmodule_core_le.trans (iInf_le _ x)

variable (ρ q Φ d) in
/-- The weight filtration is increasing. -/
theorem weightFiltration_mono : Monotone (ρ.weightFiltration q Φ d) := fun _ _ hab ↦
  Subrepresentation.core_mono ρ (iInf_mono fun _ ↦ biSup_mono fun _ hk ↦ hk.trans hab)

/-- A subrepresentation `S` lies in the step of degree `a` exactly when it lies in the sum of the
parts of weight at most `a` of each `ρ (Φ x)`. -/
theorem le_weightFiltration_iff_toSubmodule_le {S : Subrepresentation ρ} :
    S ≤ ρ.weightFiltration q Φ d a ↔
      ∀ x, S.toSubmodule ≤ ⨆ k ≤ a, weightPart (q ^ (d x : ℕ)) k (ρ (Φ x)) := by
  rw [weightFiltration, Subrepresentation.le_core_iff, le_iInf_iff]

/-- **The step of degree `a` is the largest subrepresentation of weights at most `a`.** A
subrepresentation `S` lies in it exactly when for every `x` all characteristic roots of `Φ x` on `S`
are Weil numbers of weight at most `a` relative to `q ^ d x`. -/
theorem le_weightFiltration_iff {S : Subrepresentation ρ} :
    S ≤ ρ.weightFiltration q Φ d a ↔
      ∀ x, ∀ α ∈ (S.toRepresentation (Φ x)).charpoly.aroots (AlgebraicClosure K),
        ∃ k ≤ a, IsWeilNumber (q ^ (d x : ℕ)) k α := by
  rw [le_weightFiltration_iff_toSubmodule_le]
  refine forall_congr' fun x ↦ ?_
  -- The inclusion of `S` is strict for the filtrations by the weights of `Φ x`.
  have h := S.subtype.toLinearMap.isStrict_biSup_weightPart (q := q ^ (d x : ℕ))
    (S.subtype.isIntertwining' (Φ x)).symm
  rw [Subrepresentation.toLinearMap_subtype] at h
  rw [← Submodule.comap_subtype_eq_top,
    h.comap_eq_of_injective S.toSubmodule.injective_subtype a]
  simpa only [Set.mem_Iic] using
    biSup_weightPart_eq_top_iff (F := S.toRepresentation (Φ x)) (s := Set.Iic a)

/-- **Functoriality.** An intertwining map carries the step of degree `a` into the step of
degree `a`. -/
theorem IntertwiningMap.weightFiltration_le_comap (f : IntertwiningMap ρ σ) :
    ρ.weightFiltration q Φ d a ≤ (σ.weightFiltration q Φ d a).comap f := fun v hv ↦ by
  rw [Subrepresentation.mem_comap]
  exact f.apply_mem_core fun g ↦ (Submodule.mem_iInf _).2 fun x ↦
    (f.toLinearMap.isStrict_biSup_weightPart (f.isIntertwining' (Φ x)).symm).le_comap a
      (mem_weightFiltration.1 hv g x)

/-! ### Weight filtrations -/

variable (q Φ d) in
/-- A *weight filtration* of `ρ`, with respect to the elements `Φ x` of degrees `d x`: an increasing
filtration by subrepresentations, running from `0` to the whole representation, such that for every
`x` the endomorphism induced by `ρ (Φ x)` on the graded piece `Fil a ⧸ Fil (a - 1)` is pure of
weight `a` relative to `q ^ d x`, for every `a`. -/
structure IsWeightFiltration (Fil : ℤ → Subrepresentation ρ) : Prop where
  /-- The filtration is increasing. -/
  monotone : Monotone Fil
  /-- The filtration starts at `0`. -/
  exists_eq_bot : ∃ a, Fil a = ⊥
  /-- The filtration ends at the whole representation. -/
  exists_eq_top : ∃ b, Fil b = ⊤
  /-- The graded piece of degree `a` is punctually pure of weight `a`. -/
  isGradedPure (x : X) :
    IsGradedPure (q ^ (d x : ℕ)) 0 (fun a ↦ (Fil a).toSubmodule) (ρ (Φ x))

/-- A representation that is punctually pure of weight `n` has the weight filtration that jumps from
`0` to everything in degree `n`. -/
theorem isWeightFiltration_of_forall_isPure {n : ℤ}
    (h : ∀ x, IsPure (q ^ (d x : ℕ)) n (ρ (Φ x))) :
    IsWeightFiltration q Φ d fun a ↦ if a < n then (⊥ : Subrepresentation ρ) else ⊤ where
  monotone a b hab := by
    rcases lt_or_ge a n with ha | ha
    · simp [ha]
    · simp [ha.not_gt, (ha.trans hab).not_gt]
  exists_eq_bot := ⟨n - 1, by simp⟩
  exists_eq_top := ⟨n, by simp⟩
  isGradedPure x := by
    refine (isGradedPure_iff_isPure_of_eq_bot_of_eq_top (c := n) (fun a ha ↦ ?_) fun a ha ↦ ?_).2
      (by rw [zero_add]; exact h x)
    · rw [ite_eq_left ha, Subrepresentation.toSubmodule_bot]
    · rw [ite_eq_right ha.not_gt, Subrepresentation.toSubmodule_top]

namespace IsWeightFiltration

variable {Fil Fil' : ℤ → Subrepresentation ρ}

/-- The filtration by the underlying subspaces is increasing, starts at `0` and ends at the whole
space. -/
private theorem toSubmodule_filtration (h : IsWeightFiltration q Φ d Fil) :
    Monotone (fun a ↦ (Fil a).toSubmodule) ∧ (∃ a, (Fil a).toSubmodule = ⊥) ∧
      ∃ b, (Fil b).toSubmodule = ⊤ :=
  ⟨fun _ _ hab ↦ Subrepresentation.toSubmodule_le_toSubmodule.2 (h.monotone hab),
    h.exists_eq_bot.imp fun _ ha ↦ by simp [ha], h.exists_eq_top.imp fun _ hb ↦ by simp [hb]⟩

/-- If `ρ` has a weight filtration, every `ρ (Φ x)` is mixed. -/
theorem isMixed (h : IsWeightFiltration q Φ d Fil) (x : X) :
    IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) := by
  obtain ⟨hmono, ⟨a, ha⟩, b, hb⟩ := h.toSubmodule_filtration
  exact (h.isGradedPure x).isMixed (le_max_left a b) ha
    (top_unique (hb.ge.trans (hmono (le_max_right a b))))

/-- **The steps of a weight filtration.** For every `x`, the step of degree `a` is the sum of the
parts of `ρ (Φ x)` of weight at most `a`. -/
theorem toSubmodule_eq_biSup_weightPart (h : IsWeightFiltration q Φ d Fil) (x : X) (a : ℤ) :
    (Fil a).toSubmodule = ⨆ k ≤ a, weightPart (q ^ (d x : ℕ)) k (ρ (Φ x)) := by
  obtain ⟨hmono, ⟨a₀, ha₀⟩, b₀, hb₀⟩ := h.toSubmodule_filtration
  simpa only [zero_add] using (h.isGradedPure x).eq_biSup_weightPart hmono ha₀ hb₀ a

/-- **A weight filtration is the filtration by the largest subrepresentations of bounded weights.**
The family `Φ` must be nonempty: there is no condition on the graded pieces otherwise. -/
theorem eq_weightFiltration [Nonempty X] (h : IsWeightFiltration q Φ d Fil) :
    Fil = ρ.weightFiltration q Φ d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine funext fun a ↦ le_antisymm
    (le_weightFiltration_iff_toSubmodule_le.2 fun y ↦ (h.toSubmodule_eq_biSup_weightPart y a).le) ?_
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, h.toSubmodule_eq_biSup_weightPart x a]
  exact toSubmodule_weightFiltration_le x

/-- **The weight filtration is unique**, for a nonempty family `Φ`. -/
theorem unique [Nonempty X] (h : IsWeightFiltration q Φ d Fil)
    (h' : IsWeightFiltration q Φ d Fil') : Fil = Fil' :=
  h.eq_weightFiltration.trans h'.eq_weightFiltration.symm

/-- **Multiplicities of weights.** The multiplicity of `a` among the weights of `ρ (Φ x)` is the
dimension of the graded piece of degree `a` of the weight filtration, for every `x`. -/
theorem count_weightMultiset (h : IsWeightFiltration q Φ d Fil) (x : X) (a : ℤ) :
    (weightMultiset (q ^ (d x : ℕ)) (ρ (Φ x))).count a =
      finrank K (GradedPiece (fun a ↦ (Fil a).toSubmodule) a) := by
  obtain ⟨hmono, ⟨a₀, ha₀⟩, b₀, hb₀⟩ := h.toSubmodule_filtration
  simpa only [zero_add] using (h.isGradedPure x).count_weightMultiset_add hmono ha₀ hb₀ a

/-- **The weights do not depend on the place.** If `ρ` has a weight filtration, the weights of
`ρ (Φ x)` relative to `q ^ d x`, with multiplicities, are the same for all `x`. -/
theorem weightMultiset_eq (h : IsWeightFiltration q Φ d Fil) (x y : X) :
    weightMultiset (q ^ (d x : ℕ)) (ρ (Φ x)) = weightMultiset (q ^ (d y : ℕ)) (ρ (Φ y)) :=
  Multiset.ext.2 fun a ↦ by rw [h.count_weightMultiset, h.count_weightMultiset]

/-- **Strictness.** Intertwining maps are strict for weight filtrations: the image of the step of
degree `a` is the intersection of the range with the step of degree `a`. The family `Φ` must be
nonempty, as there is no condition on the graded pieces otherwise. -/
theorem isStrict [Nonempty X] {FilW : ℤ → Subrepresentation σ} (h : IsWeightFiltration q Φ d Fil)
    (h' : IsWeightFiltration q Φ d FilW) (f : IntertwiningMap ρ σ) :
    f.toLinearMap.IsStrict (fun a ↦ (Fil a).toSubmodule) fun a ↦ (FilW a).toSubmodule := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simp only [h.toSubmodule_eq_biSup_weightPart x, h'.toSubmodule_eq_biSup_weightPart x]
  exact f.toLinearMap.isStrict_biSup_weightPart (f.isIntertwining' (Φ x)).symm

/-- The preimage of a weight filtration under an injective intertwining map is a weight filtration.
In particular a weight filtration of `ρ` induces one on every subrepresentation. -/
theorem comap {FilW : ℤ → Subrepresentation σ} (h : IsWeightFiltration q Φ d FilW)
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    IsWeightFiltration q Φ d fun a ↦ (FilW a).comap f where
  monotone _ _ hab := Subrepresentation.comap_mono f (h.monotone hab)
  exists_eq_bot := h.exists_eq_bot.imp fun a ha ↦ by
    rw [ha, Subrepresentation.comap_bot, ← Subrepresentation.toSubmodule_inj,
      IntertwiningMap.ker_toSubmodule, Subrepresentation.toSubmodule_bot]
    exact LinearMap.ker_eq_bot.2 hf
  exists_eq_top := h.exists_eq_top.imp fun b hb ↦ by rw [hb, Subrepresentation.comap_top]
  isGradedPure x := by
    simpa only [Subrepresentation.toSubmodule_comap] using
      (h.isGradedPure x).comap f.toLinearMap (f.isIntertwining' (Φ x)).symm

/-- The image of a weight filtration under a surjective intertwining map is a weight filtration.
In particular a weight filtration of `ρ` induces one on every quotient. -/
theorem of_surjective {FilW : ℤ → Subrepresentation σ} (h : IsWeightFiltration q Φ d Fil)
    (f : IntertwiningMap ρ σ) (hf : Function.Surjective f)
    (hFil : ∀ a, (FilW a).toSubmodule = (Fil a).toSubmodule.map f.toLinearMap) :
    IsWeightFiltration q Φ d FilW where
  monotone a b hab := by
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, hFil, hFil]
    exact Submodule.map_mono (Subrepresentation.toSubmodule_le_toSubmodule.2 (h.monotone hab))
  exists_eq_bot := h.exists_eq_bot.imp fun a ha ↦ Subrepresentation.toSubmodule_injective <| by
    rw [hFil, ha, Subrepresentation.toSubmodule_bot, Submodule.map_bot,
      Subrepresentation.toSubmodule_bot]
  exists_eq_top := h.exists_eq_top.imp fun b hb ↦ Subrepresentation.toSubmodule_injective <| by
    rw [hFil, hb, Subrepresentation.toSubmodule_top, Submodule.map_top,
      Subrepresentation.toSubmodule_top, LinearMap.range_eq_top.2 hf]
  isGradedPure x := by
    simpa only [hFil] using (h.isGradedPure x).map f.toLinearMap (f.isIntertwining' (Φ x)).symm

end IsWeightFiltration

/-- **Criterion for a weight filtration**, for a nonempty family `Φ`: a family of subrepresentations
`Fil` is a weight filtration exactly when every `ρ (Φ x)` is mixed and, for every `x`, the step
`Fil a` is the sum of the parts of `ρ (Φ x)` of weight at most `a`. -/
theorem isWeightFiltration_iff [Nonempty X] {Fil : ℤ → Subrepresentation ρ} :
    IsWeightFiltration q Φ d Fil ↔ ∀ x, IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) ∧
      ∀ a, (Fil a).toSubmodule = ⨆ k ≤ a, weightPart (q ^ (d x : ℕ)) k (ρ (Φ x)) := by
  refine ⟨fun h x ↦ ⟨h.isMixed x, h.toSubmodule_eq_biSup_weightPart x⟩, fun h ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨fun a b hab ↦ ?_, ?_, ?_, fun y ↦ ?_⟩
  · rw [← Subrepresentation.toSubmodule_le_toSubmodule, (h x).2, (h x).2]
    exact biSup_mono fun _ hk ↦ hk.trans hab
  · refine (eventually_biSup_weightPart_eq_bot (q := q ^ (d x : ℕ)) (φ := ρ (Φ x))).exists.imp
      fun a ha ↦ Subrepresentation.toSubmodule_injective ?_
    rw [(h x).2, ha, Subrepresentation.toSubmodule_bot]
  · refine (h x).1.eventually_biSup_weightPart_eq_top.exists.imp
      fun a ha ↦ Subrepresentation.toSubmodule_injective ?_
    rw [(h x).2, ha, Subrepresentation.toSubmodule_top]
  · simp only [(h y).2]
    exact isGradedPure_biSup_weightPart

/-- For a nonempty family `Φ`, if `ρ` has some weight filtration, then
`Representation.weightFiltration` is one. -/
theorem isWeightFiltration_weightFiltration_iff [Nonempty X] :
    IsWeightFiltration q Φ d (ρ.weightFiltration q Φ d) ↔
      ∃ Fil : ℤ → Subrepresentation ρ, IsWeightFiltration q Φ d Fil :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h.eq_weightFiltration ▸ h⟩

end Representation
