/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Basis.Isotypic.Basic
import Mathlib.Algebra.Algebra.RestrictScalars
import TauCeti.RingTheory.Ideal.Operations.LinearEquiv

/-!
# Crystal bases of spaces with an isotypic decomposition

Let `e : ⨁ V_λ ⊗ H_λ ≃ M` be a linear equivalence that intertwines lowering operators `Fₖ` and
raising operators `Eₖ` on the `V_λ` with operators on `M`. Let the `V_λ` have raising bases `β_λ`
(`TauCeti.IsRaisingBasis`) whose distinguished members `u_λ` have different weights. Let the weight
spaces `P_μ` of `M` be independent, and let `e` map `c ⊗ h` into `P_μ` for every member `c` of
weight `μ` of `β_λ`. Under these hypotheses we transport the uniqueness of crystal bases of
`⨁ V_λ ⊗ H_λ` (`TauCeti.IsCrystalBasis.exists_basis_of_isotypic`) to `M`.

Let `(L, B)` be a crystal basis of `M` over a local ring `O` with maximal ideal `𝔪` and fraction
field `K`, and let `L_λ` be the `O`-span of `β_λ`. Suppose that all `H_λ` are finite-dimensional, or
that `O` is a principal ideal ring and the quotient map from `O` to its residue field has a ring
homomorphism as a section. Then `L` is the image of a direct sum of copies of the `L_λ`, and modulo
`𝔪 L` the set `B` agrees with the image of the union of the corresponding copies of the `β_λ`. The
copies are indexed by the highest members of `B`, which are those of the weight of some `u_λ` that
all `Eₖ` map into `𝔪 L`.

The example is a module `M` in `O_int` over a quantized enveloping algebra, where `H_λ` is the space
of homomorphisms from the irreducible module `V(λ)` to `M` and `e` is evaluation. Then a basis of
`H_λ` is a family of embeddings of `V(λ)` in `M`.

The lattices in the `H_λ` do not occur in the statements, so the `H_λ` need only be vector spaces
over `K`.

## Main results

All results are under the hypotheses of the first paragraph, for a crystal basis `(L, B)` of `M`
over a local ring `O`.

* `TauCeti.IsCrystalBasis.nonempty_basis_of_isotypicEquiv`,
  `TauCeti.IsCrystalBasis.finrank_eq_card_of_isotypicEquiv`: the dimension of `H_λ` is the number of
  highest members of `B` of the weight of `u_λ`, if `O` is a principal ideal ring or `H_λ` is
  finite-dimensional.
* `TauCeti.IsCrystalBasis.exists_basis_of_isotypicEquiv`: the decomposition of `L`, and of `B`
  modulo `𝔪 L`, if all `H_λ` are finite-dimensional, or if `O` is a principal ideal ring and the
  quotient map to its residue field has a ring homomorphism as a section.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.Module IsLocalRing _root_.DirectSum TensorProduct

namespace TauCeti

variable {Λ κ X K O : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra O K]
  {V H : Λ → Type*} {ι : Λ → Type*}
  [∀ l, AddCommGroup (V l)] [∀ l, Module K (V l)] [∀ l, Module O (V l)]
  [∀ l, IsScalarTower O K (V l)] [∀ l, AddCommGroup (H l)] [∀ l, Module K (H l)]
  {M : Type*} [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M]
  {F E : ∀ l, κ → End K (V l)} {shift : κ → X → X} {β : ∀ l, Basis (ι l) K (V l)}
  {wt : ∀ l, ι l → X} {u : ∀ l, ι l} {F' E' : κ → End K M} {P : X → Submodule K M}
  {L : Submodule O M} {B : Set M} [DecidableEq Λ] {e : (⨁ l, V l ⊗[K] H l) ≃ₗ[K] M}
  (hβ : ∀ l, IsRaisingBasis O (F l) (E l) shift (β l) (wt l) (u l))
  (hwt : Function.Injective fun l => wt l (u l)) (h : IsCrystalBasis F' E' P L B)
  (hP : iSupIndep P) (he : ∀ l j h, e (isotypicIncl β l j h) ∈ P (wt l j))
  (heF : ∀ k x, e (isotypicMap H (fun l => F l k) x) = F' k (e x))
  (heE : ∀ k x, e (isotypicMap H (fun l => E l k) x) = E' k (e x))

include h hP he heF heE

/-- The inverse image of a crystal basis under `e`. -/
private theorem isCrystalBasis_map_symm :
    IsCrystalBasis (fun k => isotypicMap H fun l => F l k) (fun k => isotypicMap H fun l => E l k)
      (isotypicWeightSpace H β wt) (L.map (e.symm.restrictScalars O).toLinearMap) (e.symm '' B) :=
  h.map e.symm
    (fun k => Function.Semiconj.inverse_left (heF k) e.symm_apply_apply e.apply_symm_apply)
    (fun k => Function.Semiconj.inverse_left (heE k) e.symm_apply_apply e.apply_symm_apply)
    fun μ y hy => (hP.apply_mem_iff_mem_isotypicWeightSpace he).mp
      (by rwa [LinearEquiv.apply_symm_apply])

omit h heF in
/-- The highest members of the inverse image of `B` are the inverse images of those of `B`. -/
private theorem mem_isotypicHighest_map_symm_iff [∀ l, Module O (H l)]
    [∀ l, IsScalarTower O K (H l)] {l : Λ} {x : ⨁ l, V l ⊗[K] H l} :
    x ∈ isotypicHighest E β wt u (L.map (e.symm.restrictScalars O).toLinearMap) (e.symm '' B) l ↔
      e x ∈ {b | b ∈ B ∧ b ∈ P (wt l (u l)) ∧ ∀ k, E' k b ∈ maximalIdeal O • L} := by
  rw [mem_isotypicHighest_iff, LinearEquiv.image_symm_eq_preimage, Set.mem_preimage,
    ← hP.apply_mem_iff_mem_isotypicWeightSpace he]
  simp only [LinearEquiv.mem_smul_map_iff, LinearEquiv.restrictScalars_symm_apply,
    LinearEquiv.symm_symm, heE, Set.mem_ofPred_eq]

include hβ hwt

/-- **Multiplicities are numbers of highest members.** Let `e : ⨁ V_λ ⊗ H_λ ≃ M` intertwine
operators `Fₖ`, `Eₖ` on the `V_λ` with operators on `M`, let each `V_λ` have a raising basis `β_λ`
with distinguished member `u_λ`, and let the weights of the `u_λ` be different. Let the subspaces
`P_μ` of `M` be independent, and let `e` map `c ⊗ h` into `P_μ` for every member `c` of weight `μ`
of `β_λ`. Let `(L, B)` be a crystal basis of `M` over a local ring `O` with maximal ideal `𝔪` and
fraction field `K`, for the operators on `M` and the `P_μ`. If `O` is a principal ideal ring or
`H_λ` is finite-dimensional, then `H_λ` has a basis indexed by the members of `B` of the weight of
`u_λ` that all raising operators map into `𝔪 L`. -/
theorem IsCrystalBasis.nonempty_basis_of_isotypicEquiv {l : Λ}
    (hO : IsPrincipalIdealRing O ∨ FiniteDimensional K (H l)) :
    Nonempty (Basis {b | b ∈ B ∧ b ∈ P (wt l (u l)) ∧ ∀ k, E' k b ∈ maximalIdeal O • L} K
      (H l)) := by
  let _ (l : Λ) : Module O (H l) := Module.restrictScalars O K (H l)
  have (l : Λ) : IsScalarTower O K (H l) := IsScalarTower.restrictScalars O K (H l)
  exact ((isCrystalBasis_map_symm h hP he heF heE).nonempty_basis_isotypicHighest hβ hwt hO).map
    fun t => t.reindex (e.toEquiv.subtypeEquiv fun _ => mem_isotypicHighest_map_symm_iff hP he heE)

/-- Under the hypotheses of `TauCeti.IsCrystalBasis.nonempty_basis_of_isotypicEquiv`, the dimension
of `H_λ` is the number of members of `B` of the weight of `u_λ` that all raising operators map into
`𝔪 L`, as natural numbers: if `H_λ` is infinite-dimensional, both sides are `0`. -/
theorem IsCrystalBasis.finrank_eq_card_of_isotypicEquiv {l : Λ}
    (hO : IsPrincipalIdealRing O ∨ FiniteDimensional K (H l)) :
    finrank K (H l) =
      Nat.card {b | b ∈ B ∧ b ∈ P (wt l (u l)) ∧ ∀ k, E' k b ∈ maximalIdeal O • L} :=
  (h.nonempty_basis_of_isotypicEquiv hβ hwt hP he heF heE hO).elim finrank_eq_nat_card_basis

/-- **Uniqueness of crystal bases.** Let `e : ⨁ V_λ ⊗ H_λ ≃ M` intertwine operators `Fₖ`, `Eₖ` on
the `V_λ` with operators on `M`, let each `V_λ` have a raising basis `β_λ` with distinguished member
`u_λ`, and let the weights of the `u_λ` be different. Let the subspaces `P_μ` of `M` be independent,
and let `e` map `c ⊗ h` into `P_μ` for every member `c` of weight `μ` of `β_λ`. Let `(L, B)` be a
crystal basis of `M` over a local ring `O` with maximal ideal `𝔪` and fraction field `K`, for the
operators on `M` and the `P_μ`. Suppose that `O` is a principal ideal ring and the quotient map from
`O` to its residue field has a ring homomorphism as a section, or that all `H_λ` are
finite-dimensional. Then the `H_λ` have bases `t`, indexed by the members of `B` of the weight of
`u_λ` that all raising operators map into `𝔪 L`, such that

* the `e (c ⊗ t_b)` for `c` in `β_λ` generate `L` over `O`;
* `e (u_λ ⊗ t_b)` is `b` modulo `𝔪 L`;
* modulo `𝔪 L`, the `e (c ⊗ t_b)` for `c` in `β_λ` are the members of `B`. -/
theorem IsCrystalBasis.exists_basis_of_isotypicEquiv
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ l, FiniteDimensional K (H l)) :
    ∃ t : ∀ l, Basis {b | b ∈ B ∧ b ∈ P (wt l (u l)) ∧ ∀ k, E' k b ∈ maximalIdeal O • L} K (H l),
      Submodule.span O (Set.range fun p : Σ l, ι l ×
        {b | b ∈ B ∧ b ∈ P (wt l (u l)) ∧ ∀ k, E' k b ∈ maximalIdeal O • L} =>
          e (isotypicIncl β p.1 p.2.1 (t p.1 p.2.2))) = L ∧
      (∀ l b, e (isotypicIncl β l (u l) (t l b)) - b ∈ maximalIdeal O • L) ∧
      (∀ l j b, ∃ b' ∈ B, e (isotypicIncl β l j (t l b)) - b' ∈ maximalIdeal O • L) ∧
      ∀ b' ∈ B, ∃ l j b, e (isotypicIncl β l j (t l b)) - b' ∈ maximalIdeal O • L := by
  let _ (l : Λ) : Module O (H l) := Module.restrictScalars O K (H l)
  have (l : Λ) : IsScalarTower O K (H l) := IsScalarTower.restrictScalars O K (H l)
  have h' := isCrystalBasis_map_symm h hP he heF heE
  obtain ⟨t, hspan, hu, hB, hB'⟩ := h'.exists_basis_of_isotypic hβ hwt hO
  simp only [← isotypicIncl_apply, LinearEquiv.mem_smul_map_iff,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_symm, map_sub] at hu hB hB'
  let σ (l : Λ) := e.toEquiv.subtypeEquiv fun _ =>
    mem_isotypicHighest_map_symm_iff (B := B) (L := L) (u := u) (l := l) hP he heE
  have hσ (l b) : e ((σ l).symm b) = b := congrArg Subtype.val ((σ l).apply_symm_apply b)
  refine ⟨fun l => (t l).reindex (σ l), ?_, fun l b => ?_, fun l j b => ?_, fun b' hb' => ?_⟩
  · have hs := span_range_isotypicIncl_eq hβ hwt h'.F_mem h'.E_mem h'.le_iSup
      (t := fun l => (t l).reindex (σ l)) fun l => by rw [Basis.range_reindex, hspan]
    have hL := (Submodule.map_symm_eq_iff (e.restrictScalars O)).mp hs.symm
    rwa [Submodule.map_span, ← Set.range_comp] at hL
  · rw [Basis.reindex_apply]
    simpa only [hσ] using hu l ((σ l).symm b)
  · obtain ⟨_, ⟨b', hb', rfl⟩, hb⟩ := hB l j ((σ l).symm b)
    exact ⟨b', hb', by rwa [Basis.reindex_apply, ← e.apply_symm_apply b']⟩
  · obtain ⟨l, j, b, hb⟩ := hB' _ (Set.mem_image_of_mem _ hb')
    exact ⟨l, j, σ l b, by
      rwa [Basis.reindex_apply, Equiv.symm_apply_apply, ← e.apply_symm_apply b']⟩

end TauCeti
