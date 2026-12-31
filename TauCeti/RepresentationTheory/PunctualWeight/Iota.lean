/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import TauCeti.LinearAlgebra.Eigenspace.Weight.Filtration
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Semisimplification

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Core

/-!
# Punctual `ι`-weights of a representation

Let `ρ` be a finite-dimensional representation of a monoid `G` over an algebraically closed field
`K` with an embedding `ι : K → ℂ`. Let `q` be a real number and `Φ x ∈ G` elements of degrees `d x`,
such as geometric Frobenius elements at the closed points of a curve over a finite field with `q`
elements. The `ι`-weight of an eigenvalue `α` of `ρ (Φ x)` is the real number
`2 log |ι α| / log (q ^ d x)` (`TauCeti.iotaWeight`). Following Deligne, a representation is
punctually `ι`-pure of weight `β` if all these numbers, for all `x`, are equal to `β`.

For the monodromy representation of a lisse `ℓ`-adic sheaf on a smooth curve over a finite field,
every irreducible constituent is punctually `ι`-pure of some real weight. This is a theorem of L.
Lafforgue; here it is a hypothesis. Lafforgue's theorem writes a constituent as the twist, by a
character `χ` with `χ (Φ x) = b ^ d x`, of a representation that is pure of weight `0`, so the
weight of the constituent is the `ι`-weight of `b` relative to `q`
(`Representation.exists_isIotaPure_add_of_charTwist`).

Under this hypothesis the `ι`-weights are properties of `ρ` and not of a single `Φ x`:

* If `ρ` is semisimple, the decompositions of the space by the `ι`-weights of the various `ρ (Φ x)`
  coincide, and their summands are subrepresentations. So every `ρ g` preserves the filtration by
  the `ι`-weights of each `ρ (Φ x)`.
* For arbitrary `ρ`, the multiset of `ι`-weights of `ρ (Φ x)` does not depend on `x`. For example,
  if all `ι`-weights are zero at one `x`, then they are zero at every `x`.

Integrality of the weights can also be detected at an element `φ` which is not one of the `Φ x`,
such as a lift of Frobenius at a missing point of the curve. By Deligne's theorem on local
monodromy, a constituent of weight `β` has at `φ` eigenvalues of `ι`-weights in `β + ℤ`. If the
`ι`-weights of `ρ φ` are integers, then all weights `β` that occur are integers, and `ρ (Φ x)` has
integral `ι`-weights for every `x`.

The file `TauCeti.RepresentationTheory.PunctualWeight.Semisimple` treats integral weights at all
embeddings simultaneously, which are weights of Weil numbers. Here `ι` is fixed, the eigenvalues
need not be algebraic, and the weights are real.

## Main results

* `Representation.exists_forall_toSubmodule_eq_iotaWeightPart`,
  `Representation.exists_forall_toSubmodule_eq_weightFiltration`: the decomposition and the
  filtration of a semisimple representation by `ι`-weights consist of subrepresentations and do not
  depend on `x`.
* `Representation.mapsTo_weightFiltration_iotaWeight`: every `ρ g` preserves the filtration.
* `Representation.map_iotaWeight_roots_charpoly_eq`: the `ι`-weights with their multiplicities do
  not depend on `x`.
* `Representation.iotaWeight_of_forall_hasEigenvalue`: a property of the `ι`-weights at one `x`
  holds at every `x`.
* `Representation.exists_isIotaPure_intCast_of_apply`: integrality of the `ι`-weights at one further
  element implies integrality at every `x`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§1.2, 1.8 and 3.4.
* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Théorème VII.6, Proposition VII.7 and Corollaire VII.8.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, proof of Theorem 5.4.
* W. Sawin, N. Templier, *On the Ramanujan conjecture for automorphic forms over function fields I.
  Geometry*, J. Amer. Math. Soc. 34 (2021), arXiv:1805.12231v4, §11, Lemma 11.4.
-/

public section

open Module TauCeti

namespace Representation

variable {K G V X : Type*} [Field K] [IsAlgClosed K] [Monoid G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ι : K →+* ℂ} {q : ℝ} {ρ : Representation K G V} {Φ : X → G} {d : X → ℕ+}

/-- **The `ι`-weight decomposition of a semisimple representation.** Suppose that each irreducible
subrepresentation of the semisimple representation `ρ` is punctually `ι`-pure of some real weight.
Then `ρ` has subrepresentations `S β`, for real `β`, which are at the same time the `ι`-weight-`β`
parts of all `ρ (Φ x)`. -/
theorem exists_forall_toSubmodule_eq_iotaWeightPart [ρ.IsSemisimpleRepresentation]
    (h : ∀ τ : Subrepresentation ρ, τ.toRepresentation.IsIrreducible → ∃ β, ∀ x α,
      End.HasEigenvalue (τ.toRepresentation (Φ x)) α → IsIotaPure ι (q ^ (d x : ℕ)) β α) :
    ∃ S : ℝ → Subrepresentation ρ, ∀ x β,
      (S β).toSubmodule = iotaWeightPart ι (q ^ (d x : ℕ)) β (ρ (Φ x)) := by
  have hle (τ : Subrepresentation ρ) (hτ : τ.toRepresentation.IsIrreducible) :
      ∃ β, ∀ x, τ.toSubmodule ≤ iotaWeightPart ι (q ^ (d x : ℕ)) β (ρ (Φ x)) := by
    refine (h τ hτ).imp fun β hβ x ↦ le_iotaWeightPart (τ.apply_mem_toSubmodule (Φ x))
      (IsAlgClosed.splits _) fun α hα ↦ hβ x α ?_
    rw [Subrepresentation.toRepresentation_apply]
    exact (End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots hα)
  exact ⟨fun β ↦ .core ρ (⨅ x, iotaWeightPart ι (q ^ (d x : ℕ)) β (ρ (Φ x))), fun _ β ↦
    Subrepresentation.toSubmodule_core_iInf_eq iSupIndep_iotaWeightPart hle β⟩

/-- **The filtration by `ι`-weights of a semisimple representation.** Suppose that each irreducible
subrepresentation of the semisimple representation `ρ` is punctually `ι`-pure of some real weight.
Then `ρ` has subrepresentations `W r`, for real `r`, which are at the same time the steps at `r` of
the filtrations of all `ρ (Φ x)` by the `ι`-weights of their eigenvalues. -/
theorem exists_forall_toSubmodule_eq_weightFiltration [ρ.IsSemisimpleRepresentation]
    (h : ∀ τ : Subrepresentation ρ, τ.toRepresentation.IsIrreducible → ∃ β, ∀ x α,
      End.HasEigenvalue (τ.toRepresentation (Φ x)) α → IsIotaPure ι (q ^ (d x : ℕ)) β α) :
    ∃ W : ℝ → Subrepresentation ρ, ∀ x r,
      (W r).toSubmodule = End.weightFiltration (ρ (Φ x)) (iotaWeight ι (q ^ (d x : ℕ))) r := by
  obtain ⟨S, hS⟩ := exists_forall_toSubmodule_eq_iotaWeightPart h
  have h0 (x : X) : ¬End.HasEigenvalue (ρ (Φ x)) 0 := fun h0 ↦ by
    obtain ⟨τ, hτ, hτ0⟩ := (ρ.hasEigenvalue_iff_exists_isIrreducible).1 h0
    obtain ⟨β, hβ⟩ := h τ hτ
    exact (hβ x 0 hτ0).ne_zero rfl
  refine ⟨fun r ↦ ⟨⨆ β ≤ r, (S β).toSubmodule, fun g v hv ↦ ?_⟩, fun x r ↦ ?_⟩
  · have hle : ⨆ β ≤ r, (S β).toSubmodule ≤ (⨆ β ≤ r, (S β).toSubmodule).comap (ρ g) :=
      iSup₂_le fun β hβ w hw ↦ Submodule.mem_iSup_of_mem β <|
        Submodule.mem_iSup_of_mem hβ ((S β).apply_mem_toSubmodule g hw)
    exact hle hv
  · simp only [weightFiltration_iotaWeight_eq_biSup (h0 x), hS x]

/-- Suppose that each irreducible subrepresentation of the semisimple representation `ρ` is
punctually `ι`-pure of some real weight. Then every `ρ g` preserves the filtration of each `ρ (Φ x)`
by the `ι`-weights of its eigenvalues. -/
theorem mapsTo_weightFiltration_iotaWeight [ρ.IsSemisimpleRepresentation]
    (h : ∀ τ : Subrepresentation ρ, τ.toRepresentation.IsIrreducible → ∃ β, ∀ x α,
      End.HasEigenvalue (τ.toRepresentation (Φ x)) α → IsIotaPure ι (q ^ (d x : ℕ)) β α)
    (g : G) (x : X) (r : ℝ) :
    Set.MapsTo (ρ g) (End.weightFiltration (ρ (Φ x)) (iotaWeight ι (q ^ (d x : ℕ))) r)
      (End.weightFiltration (ρ (Φ x)) (iotaWeight ι (q ^ (d x : ℕ))) r) := by
  obtain ⟨W, hW⟩ := exists_forall_toSubmodule_eq_weightFiltration h
  rw [← hW x r]
  exact fun _ hv ↦ (W r).apply_mem_toSubmodule g hv

/-- **The `ι`-weights do not depend on the place.** Suppose that each irreducible constituent of
`ρ`, that is, each irreducible subrepresentation of its semisimplification, is punctually `ι`-pure
of some real weight. Then the `ι`-weights of the eigenvalues of `ρ (Φ x)`, counted with
multiplicity, do not depend on `x`. The representation `ρ` need not be semisimple. -/
theorem map_iotaWeight_roots_charpoly_eq
    (h : ∀ τ : Subrepresentation ρ.semisimplification, τ.toRepresentation.IsIrreducible →
      ∃ β, ∀ x α, End.HasEigenvalue (τ.toRepresentation (Φ x)) α →
        IsIotaPure ι (q ^ (d x : ℕ)) β α) (x y : X) :
    (ρ (Φ x)).charpoly.roots.map (iotaWeight ι (q ^ (d x : ℕ))) =
      (ρ (Φ y)).charpoly.roots.map (iotaWeight ι (q ^ (d y : ℕ))) := by
  classical
  obtain ⟨S, hS⟩ := exists_forall_toSubmodule_eq_iotaWeightPart h
  -- The multiplicity of the weight `β` is the dimension of `S β`.
  have key (z : X) (β : ℝ) : ((ρ (Φ z)).charpoly.roots.map
      (iotaWeight ι (q ^ (d z : ℕ)))).count β = finrank K (S β).toSubmodule := by
    rw [hS z, finrank_iotaWeightPart, charpoly_semisimplification_apply, Multiset.count_map,
      Multiset.countP_eq_card_filter]
    refine congrArg _ (Multiset.filter_congr fun α hα ↦ ?_)
    have h0 : α ≠ 0 := by
      obtain ⟨τ, hτ, hα'⟩ := (ρ.hasEigenvalue_iff_exists_isIrreducible_semisimplification).1
        ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots hα))
      exact ((h τ hτ).choose_spec z α hα').ne_zero
    rw [isIotaPure_iff, and_iff_right h0, eq_comm]
  exact Multiset.ext' fun β ↦ (key x β).trans (key y β).symm

/-- **Properties of the `ι`-weights spread from one place to all places.** Suppose that each
irreducible constituent of `ρ` is punctually `ι`-pure of some real weight. If the `ι`-weights of the
eigenvalues of one `ρ (Φ x₀)` have a property `P`, for instance if they are zero, then so do those
of every `ρ (Φ x)`. -/
theorem iotaWeight_of_forall_hasEigenvalue
    (h : ∀ τ : Subrepresentation ρ.semisimplification, τ.toRepresentation.IsIrreducible →
      ∃ β, ∀ x α, End.HasEigenvalue (τ.toRepresentation (Φ x)) α →
        IsIotaPure ι (q ^ (d x : ℕ)) β α) {P : ℝ → Prop} {x₀ : X}
    (h₀ : ∀ α, End.HasEigenvalue (ρ (Φ x₀)) α → P (iotaWeight ι (q ^ (d x₀ : ℕ)) α)) {x : X} {α : K}
    (hα : End.HasEigenvalue (ρ (Φ x)) α) : P (iotaWeight ι (q ^ (d x : ℕ)) α) := by
  have hroots (x : X) (α : K) : α ∈ (ρ (Φ x)).charpoly.roots ↔ End.HasEigenvalue (ρ (Φ x)) α := by
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      End.hasEigenvalue_iff_isRoot_charpoly]
  have hmem := Multiset.mem_map_of_mem (iotaWeight ι (q ^ (d x : ℕ))) ((hroots x α).2 hα)
  rw [map_iotaWeight_roots_charpoly_eq h x x₀] at hmem
  obtain ⟨α₀, hα₀, hw⟩ := Multiset.mem_map.1 hmem
  exact hw ▸ h₀ α₀ ((hroots x₀ α₀).1 hα₀)

/-- **One place with integral `ι`-weights makes all `ι`-weights integral.** Let `φ` be a further
element of `G` of degree `e`. Suppose that each irreducible constituent of `ρ` is punctually
`ι`-pure of some real weight `β` and that its eigenvalues at `φ` have `ι`-weights in `β + ℤ`. If the
eigenvalues of `ρ φ` have integral `ι`-weights, then so do those of every `ρ (Φ x)`. -/
theorem exists_isIotaPure_intCast_of_apply {φ : G} {e : ℕ+}
    (h : ∀ τ : Subrepresentation ρ.semisimplification, τ.toRepresentation.IsIrreducible →
      ∃ β, (∀ x α, End.HasEigenvalue (τ.toRepresentation (Φ x)) α →
          IsIotaPure ι (q ^ (d x : ℕ)) β α) ∧
        ∀ α, End.HasEigenvalue (τ.toRepresentation φ) α →
          ∃ n : ℤ, IsIotaPure ι (q ^ (e : ℕ)) (β + n) α)
    (hφ : ∀ α, End.HasEigenvalue (ρ φ) α → ∃ n : ℤ, IsIotaPure ι (q ^ (e : ℕ)) n α) {x : X} {α : K}
    (hα : End.HasEigenvalue (ρ (Φ x)) α) : ∃ n : ℤ, IsIotaPure ι (q ^ (d x : ℕ)) n α := by
  obtain ⟨τ, hτ, hατ⟩ := ρ.hasEigenvalue_iff_exists_isIrreducible_semisimplification.1 hα
  obtain ⟨β, hβ, hβφ⟩ := h τ hτ
  -- The constituent containing `α` has an eigenvalue at `φ`.
  have := hτ.nontrivial
  obtain ⟨α', hα'⟩ := End.exists_eigenvalue (τ.toRepresentation φ)
  obtain ⟨m, hm⟩ := hβφ α' hα'
  obtain ⟨n, hn⟩ :=
    hφ α' (ρ.hasEigenvalue_iff_exists_isIrreducible_semisimplification.2 ⟨τ, hτ, hα'⟩)
  refine ⟨n - m, ?_⟩
  rw [Int.cast_sub, ← eq_sub_of_add_eq (hm.unique hn)]
  exact hβ x α hατ

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- **The `ι`-weights of a twist.** Let `χ` be a character with `χ g = b ^ n` for some `n ≥ 1`, and
let `α` be an eigenvalue of `ρ g`. If every eigenvalue of `g` on the twist of `ρ` by `χ⁻¹` is
`ι`-pure of a weight in the set `s`, relative to `q ^ n`, then `α` is `ι`-pure of weight
`iotaWeight ι q b + γ` for some `γ` in `s`. -/
theorem exists_isIotaPure_add_of_charTwist {χ : G →* Kˣ} {b : Kˣ} {g : G} {n : ℕ} (hn : n ≠ 0)
    (hχ : χ g = b ^ n) {s : Set ℝ}
    (h : ∀ α, End.HasEigenvalue (charTwist χ⁻¹ ρ g) α → ∃ γ ∈ s, IsIotaPure ι (q ^ n) γ α)
    {α : K} (hα : End.HasEigenvalue (ρ g) α) :
    ∃ γ ∈ s, IsIotaPure ι (q ^ n) (iotaWeight ι q (b : K) + γ) α := by
  obtain ⟨γ, hγs, hγ⟩ := h (((b ^ n : Kˣ) : K)⁻¹ * α) <| by
    rw [charTwist_apply, inv_apply, hχ, Units.val_inv_eq_inv_val]
    exact (End.hasEigenvalue_smul_iff _ (.of_ne_zero (inv_ne_zero (Units.ne_zero _))) α).2 hα
  refine ⟨γ, hγs, ?_⟩
  have hb : IsIotaPure ι (q ^ n) (iotaWeight ι q (b : K)) ((b ^ n : Kˣ) : K) := by
    rw [Units.val_pow_eq_pow_val]
    exact (isIotaPure_pow_pow_iff hn).2 (isIotaPure_iotaWeight b.ne_zero)
  simpa using hb.mul hγ

end Representation
