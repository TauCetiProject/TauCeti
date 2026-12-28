/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Monomial
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.FactorPerm
import TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder
import TauCeti.RepresentationTheory.Homological.TateCohomology.CyclicTrivial

/-!
# Tate cohomology of a tensor power for a group of prime order

Let a group `G` act on a finite set `ι`, and let it permute the factors of the tensor power
`⨂[k] _ : ι, M` of a `k`-module `M`. If `G` has prime order and permutes `ι` transitively, for
instance if `G` is cyclic of order `p` and permutes `p` factors cyclically, then the Tate
cohomology of the tensor power of a free module is that of `M` with the trivial action.

For the proof, let `b` be a basis of `M`. The tensors `⨂ₜ i, b (w i)`, for the words `w` in the
index set of `b`, form a basis of the tensor power which `G` permutes. The constant words are fixed,
and because `G` has prime order it acts freely on the others, which therefore do not contribute to
Tate cohomology (`TauCeti.TateCohomology.isIso_map_of_monomialBasis`). The span of the constant
words is a copy of `M`, through the linear map `b j ↦ ⨂ₜ i, b j`
(`TauCeti.factorPermDiagonal`).

## Main definitions

* `TauCeti.factorPermRetraction`: the retraction of the diagonal `TauCeti.factorPermDiagonal` which
  kills the tensors of the nonconstant words.

## Main results

* `TauCeti.TateCohomology.isIso_map_factorPermDiagonal`: for `G` of prime order acting
  transitively on `ι`, the diagonal of a basis induces isomorphisms on Tate cohomology. So does its
  retraction (`TauCeti.TateCohomology.isIso_map_factorPermRetraction`).
* `TauCeti.TateCohomology.finrank_factorPermRep`: if moreover the order of `G` vanishes in `k`,
  every Tate cohomology group of the tensor power has the rank of `M`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. **221** (2018), §III.1,
  for the Tate diagonal, whose algebraic form this computation is.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MulAction Module
open scoped TensorProduct

namespace TauCeti

variable {k : Type u} (G ι : Type u) {M : Type u} [CommRing k] [Group G] [MulAction G ι]
  [AddCommGroup M] [Module k M] {J : Type*} (b : Basis J k M) [Finite ι]

private theorem factorPermDiagonal_hom_eq_piTensorProduct (j : J) :
    (factorPermDiagonal G ι b).hom (b j) =
      Basis.piTensorProduct (fun _ : ι ↦ b) (Function.const ι j) := by
  rw [factorPermDiagonal_hom_basis, Basis.piTensorProduct_apply]
  simp only [Function.const_apply]

private theorem exists_ρ_piTensorProduct (g : G) (w : ι → J) :
    letI := arrowAction (G := G) (A := ι) (B := J)
    ∃ u : k, (factorPermRep k G ι M).ρ g (Basis.piTensorProduct (fun _ : ι ↦ b) w) =
      u • Basis.piTensorProduct (fun _ : ι ↦ b) (g • w) := by
  let := arrowAction (G := G) (A := ι) (B := J)
  refine ⟨1, ?_⟩
  rw [one_smul, factorPermRep_ρ_piTensorProduct, arrowAction_smul_eq_comp, Function.comp_def]

variable [Nonempty ι]

/-- **The retraction onto the constant words.** For a basis `b` of `M`, the morphism from the tensor
power to `M` with the trivial action which sends `⨂ₜ i, b j` to `b j` and the tensors of the
nonconstant words in `b` to zero. -/
def factorPermRetraction : factorPermRep k G ι M ⟶ Rep.trivial k G M :=
  letI := arrowAction (G := G) (A := ι) (B := J)
  TateCohomology.monomialRetraction (factorPermDiagonal G ι b) b
    (Basis.piTensorProduct fun _ : ι ↦ b) Function.const_injective
    (factorPermDiagonal_hom_eq_piTensorProduct G ι b) (exists_ρ_piTensorProduct G ι b)

/-- The retraction onto the constant words is a retraction of the diagonal. -/
@[reassoc (attr := simp)]
theorem factorPermDiagonal_comp_factorPermRetraction :
    factorPermDiagonal G ι b ≫ factorPermRetraction G ι b = 𝟙 _ := by
  rw [factorPermRetraction, TateCohomology.comp_monomialRetraction]

/-- The retraction sends the diagonal tensor `⨂ₜ i, b j` to `b j`. -/
theorem factorPermRetraction_hom_tprod_basis (j : J) :
    (factorPermRetraction G ι b).hom (⨂ₜ[k] _ : ι, b j) = b j := by
  rw [← factorPermDiagonal_hom_basis G ι b j, ← Rep.comp_apply,
    factorPermDiagonal_comp_factorPermRetraction, Rep.id_apply]

/-- The retraction kills the tensors of the nonconstant words in `b`. -/
theorem factorPermRetraction_hom_tprod_of_notMem {w : ι → J}
    (hw : w ∉ Set.range (Function.const ι)) :
    (factorPermRetraction G ι b).hom (⨂ₜ[k] i, b (w i)) = 0 := by
  let := arrowAction (G := G) (A := ι) (B := J)
  rw [factorPermRetraction, ← Basis.piTensorProduct_apply (fun _ : ι ↦ b) w,
    TateCohomology.monomialRetraction_hom_of_notMem (hx := hw)]

/-- The coordinates of the retraction are the coordinates at the constant words. -/
theorem repr_factorPermRetraction_hom (z : ⨂[k] _ : ι, M) (j : J) :
    b.repr ((factorPermRetraction G ι b).hom z) j =
      (Basis.piTensorProduct fun _ : ι ↦ b).repr z (Function.const ι j) := by
  classical
  have h : b.coord j ∘ₗ (factorPermRetraction G ι b).hom.toLinearMap =
      (Basis.piTensorProduct fun _ : ι ↦ b).coord (Function.const ι j) := by
    refine (Basis.piTensorProduct fun _ : ι ↦ b).ext fun w ↦ ?_
    rw [Basis.coord_apply, Basis.repr_self, LinearMap.comp_apply, Basis.coord_apply,
      Representation.IntertwiningMap.coe_toLinearMap, Basis.piTensorProduct_apply]
    by_cases hw : w ∈ Set.range (Function.const ι)
    · obtain ⟨j', rfl⟩ := hw
      simp only [Function.const_apply]
      rw [factorPermRetraction_hom_tprod_basis]
      simp [Finsupp.single_apply, Function.const_inj]
    · rw [factorPermRetraction_hom_tprod_of_notMem G ι b hw,
        Finsupp.single_eq_of_ne fun h ↦ hw ⟨j, h⟩, map_zero, zero_apply]
  exact LinearMap.congr_fun h z

namespace TateCohomology

variable [Fintype G] [IsPretransitive G ι]

omit [Finite ι] in
/-- **Tate cohomology of a tensor power for a group of prime order.** Let `G` be a group of prime
order which permutes a nonempty set `ι` transitively, and let `b` be a basis of `M`. The diagonal
`b j ↦ ⨂ₜ i, b j` induces an isomorphism from the Tate cohomology of `M` with the trivial action to
that of the tensor power `⨂[k] _ : ι, M`, in every degree. -/
theorem isIso_map_factorPermDiagonal (hG : (Nat.card G).Prime) (n : ℤ) :
    IsIso ((tateCohomologyFunctor n).map (factorPermDiagonal G ι b)) := by
  have : Finite ι := Finite.of_surjective _ (surjective_smul G (Classical.arbitrary ι))
  let := arrowAction (G := G) (A := ι) (B := J)
  exact isIso_map_of_monomialBasis _ b (Basis.piTensorProduct fun _ : ι ↦ b)
    Function.const_injective (factorPermDiagonal_hom_eq_piTensorProduct G ι b)
    (exists_ρ_piTensorProduct G ι b)
    (fun w hw ↦ stabilizer_arrowAction_eq_bot_of_prime_card hG hw) n

/-- For `G` of prime order permuting `ι` transitively, the retraction onto the constant words
induces isomorphisms on Tate cohomology. -/
theorem isIso_map_factorPermRetraction (hG : (Nat.card G).Prime) (n : ℤ) :
    IsIso ((tateCohomologyFunctor n).map (factorPermRetraction G ι b)) := by
  have := isIso_map_factorPermDiagonal G ι b hG n
  refine IsIso.of_isIso_fac_left (f := (tateCohomologyFunctor n).map (factorPermDiagonal G ι b))
    (h := 𝟙 _) ?_
  rw [← Functor.map_comp, factorPermDiagonal_comp_factorPermRetraction,
    CategoryTheory.Functor.map_id]

variable (k M)

omit [Finite ι] in
/-- If the order of `G` is a prime which vanishes in `k`, and `G` permutes `ι` transitively, then
every Tate cohomology group of the tensor power `⨂[k] _ : ι, M` of a free module has the rank
of `M`. -/
theorem finrank_factorPermRep [Module.Free k M] (hG : (Nat.card G).Prime)
    (hk : (Nat.card G : k) = 0) (n : ℤ) :
    finrank k (tateCohomology (factorPermRep k G ι M) n) = finrank k M := by
  have : Fact (Nat.card G).Prime := ⟨hG⟩
  have := isCyclic_of_prime_card (α := G) rfl
  have := isIso_map_factorPermDiagonal G ι (Free.chooseBasis k M) hG n
  rw [← (asIso ((tateCohomologyFunctor n).map
    (factorPermDiagonal G ι (Free.chooseBasis k M)))).toLinearEquiv.finrank_eq]
  exact Rep.FiniteCyclicGroup.finrank_tateCohomology_trivial_of_isTorsionBy k M
    (fun m ↦ by rw [hk, zero_smul]) n

end TateCohomology

end TauCeti
