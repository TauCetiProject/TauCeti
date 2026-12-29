/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.TateCohomology.TensorPower.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Invariants

/-!
# The algebraic Tate diagonal

Let `G` be a group of prime order which permutes a finite nonempty set `ι` transitively, and let
`M` be a `k`-module. The diagonal tensor `⨂ₜ i, m` of an element `m` of `M` is invariant under the
permutations of the factors. The map `m ↦ ⨂ₜ i, m` is not additive, but the failure
`⨂ₜ i, (m + n) - ⨂ₜ i, m - ⨂ₜ i, n` is a sum over nonconstant words in `m` and `n`, which `G`
permutes freely, so it is a norm. The **Tate diagonal**

`Δ : M → Ĥ⁰(G, ⨂[k] _ : ι, M)`, `m ↦ [⨂ₜ i, m]`

is therefore additive (`TauCeti.TateCohomology.tateDiagonal`). It is natural in `M`, and it
satisfies the Frobenius law `Δ (r • m) = r ^ card ι • Δ m`.

For a free module we compute it: the isomorphism from `Ĥ⁰(G, ⨂[k] _ : ι, M)` to `Ĥ⁰(G, M)` defined
by a basis carries `Δ m` to the class of the element whose coordinates are the `card ι`-th powers of
the coordinates of `m` (`TauCeti.TateCohomology.map_factorPermRetraction_diagonalClass`). So `Δ` is
bijective if the order of `G` vanishes in `k` and the `card ι`-th power map of `k` is bijective, for
instance if `k` is a perfect field of characteristic `card ι`
(`TauCeti.TateCohomology.tateDiagonal_bijective`).

Additivity is reduced by naturality to the sum of the two basis vectors of `k²`, where it can be
read off from the coordinates.

## Main definitions

* `TauCeti.TateCohomology.diagonalClass`: the class of `⨂ₜ i, m`, for any finite group.
* `TauCeti.TateCohomology.tateDiagonal`: the Tate diagonal, as an additive map.

## Main results

* `TauCeti.TateCohomology.map_factorPermMap_diagonalClass`: naturality.
* `TauCeti.TateCohomology.diagonalClass_smul`: the Frobenius law.
* `TauCeti.TateCohomology.map_factorPermRetraction_diagonalClass`: the formula in coordinates.
* `TauCeti.TateCohomology.tateDiagonal_bijective`: the Tate diagonal of a free module is bijective
  under the above conditions on `k`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. **221** (2018), §III.1.
-/

public section

noncomputable section

universe u

open CategoryTheory MulAction Module
open scoped TensorProduct

namespace TauCeti.TateCohomology

variable {k : Type u} (G ι : Type u) {M N : Type u} [CommRing k] [Group G] [MulAction G ι]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Fintype G]

/-- The class of the diagonal tensor `⨂ₜ i, m` in the Tate cohomology of the tensor power. -/
def diagonalClass (m : M) : tateCohomology (factorPermRep k G ι M) 0 :=
  H0π (factorPermRep k G ι M) ⟨⨂ₜ[k] _ : ι, m, fun g ↦ factorPermRep_ρ_tprod_const k G ι g m⟩

/-- `diagonalClass G ι m` is the class of the invariant tensor `⨂ₜ i, m`. -/
theorem diagonalClass_def (m : M) :
    diagonalClass G ι m = H0π (factorPermRep k G ι M)
      ⟨⨂ₜ[k] _ : ι, m, fun g ↦ factorPermRep_ρ_tprod_const k G ι g m⟩ :=
  (rfl)

/-- The class of a diagonal tensor is natural in the module. -/
@[simp]
theorem map_factorPermMap_diagonalClass (f : M →ₗ[k] N) (m : M) :
    (tateCohomologyFunctor 0).map (factorPermMap G ι f) (diagonalClass G ι m) =
      diagonalClass G ι (f m) := by
  rw [diagonalClass_def, diagonalClass_def, H0π_comp_tateCohomologyFunctor_map_apply]
  refine congrArg (H0π (factorPermRep k G ι N)) (Subtype.ext ?_)
  refine (Rep.invariantsFunctor_map_hom_apply_coe (factorPermMap G ι f) _).trans ?_
  rw [factorPermMap_hom_apply, PiTensorProduct.map_tprod]

variable {G ι}

/-- The class of a diagonal tensor satisfies the Frobenius law `Δ (r • m) = r ^ card ι • Δ m`. -/
theorem diagonalClass_smul [Fintype ι] (r : k) (m : M) :
    diagonalClass (k := k) G ι (r • m) = r ^ Fintype.card ι • diagonalClass G ι m := by
  rw [diagonalClass_def, diagonalClass_def, ← map_smul]
  refine congrArg (H0π (factorPermRep k G ι M)) (Subtype.ext ?_)
  exact ((PiTensorProduct.tprod k).map_smul_univ (fun _ : ι ↦ r) fun _ ↦ m).trans (by simp)

variable [Nonempty ι]

/-- **The Tate diagonal in coordinates.** For a basis `b` of `M`, the map on Tate cohomology induced
by the retraction of the tensor power onto the span of the constant words carries the class of
`⨂ₜ i, m` to the class of the element of `M` whose coordinates are the `card ι`-th powers of those
of `m`. For `G` of prime order acting transitively on `ι`, this map is an isomorphism
(`isIso_map_factorPermRetraction`). -/
theorem map_factorPermRetraction_diagonalClass [Fintype ι] {J : Type*} (b : Basis J k M) (m : M) :
    (tateCohomologyFunctor 0).map (factorPermRetraction G ι b) (diagonalClass G ι m) =
      H0π (Rep.trivial k G M) ⟨b.repr.symm ((b.repr m).mapRange (· ^ Fintype.card ι)
        (zero_pow Fintype.card_ne_zero)), fun _ ↦ rfl⟩ := by
  rw [diagonalClass_def, H0π_comp_tateCohomologyFunctor_map_apply]
  refine congrArg (H0π (Rep.trivial k G M)) (Subtype.ext ?_)
  refine (Rep.invariantsFunctor_map_hom_apply_coe (factorPermRetraction G ι b) _).trans ?_
  refine b.repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [repr_factorPermRetraction_hom]
  simp

variable [IsPretransitive G ι]

/-- For a group of prime order permuting the factors transitively, the class of the diagonal tensor
is additive. -/
theorem diagonalClass_add (hG : (Nat.card G).Prime) (m n : M) :
    diagonalClass (k := k) G ι (m + n) = diagonalClass G ι m + diagonalClass G ι n := by
  have : Finite ι := Finite.of_surjective _ (surjective_smul G (Classical.arbitrary ι))
  have := Fintype.ofFinite ι
  -- By naturality it is enough to add the two basis vectors of `k × k`.
  let f : k × k →ₗ[k] M :=
    (LinearMap.toSpanSingleton k M m).coprod (LinearMap.toSpanSingleton k M n)
  have key : diagonalClass (k := k) G ι ((1, 0) + (0, 1) : k × k) =
      diagonalClass G ι (1, 0) + diagonalClass G ι (0, 1) := by
    have := isIso_map_factorPermRetraction G ι (Basis.finTwoProd k) hG 0
    refine (ModuleCat.mono_iff_injective ((tateCohomologyFunctor 0).map
      (factorPermRetraction G ι (Basis.finTwoProd k)))).1 inferInstance ?_
    rw [map_add, map_factorPermRetraction_diagonalClass, map_factorPermRetraction_diagonalClass,
      map_factorPermRetraction_diagonalClass, ← map_add]
    refine congrArg (H0π (Rep.trivial k G (k × k))) (Subtype.ext ?_)
    refine (Basis.finTwoProd k).repr.injective (Finsupp.ext fun j ↦ ?_)
    fin_cases j <;> simp
  have h := congrArg ((tateCohomologyFunctor 0).map (factorPermMap G ι f)) key
  rw [map_add, map_factorPermMap_diagonalClass, map_factorPermMap_diagonalClass,
    map_factorPermMap_diagonalClass] at h
  simpa [f] using h

variable (k G ι M) in
/-- **The Tate diagonal** `Δ : M → Ĥ⁰(G, ⨂[k] _ : ι, M)`, for a group `G` of prime order permuting
`ι` transitively: the additive map sending `m` to the class of `⨂ₜ i, m`. -/
def tateDiagonal (hG : (Nat.card G).Prime) :
    M →+ tateCohomology (factorPermRep k G ι M) 0 :=
  AddMonoidHom.mk' (diagonalClass G ι) (diagonalClass_add hG)

/-- The Tate diagonal sends `m` to the class of `⨂ₜ i, m`. -/
@[simp]
theorem tateDiagonal_apply (hG : (Nat.card G).Prime) (m : M) :
    tateDiagonal k G ι M hG m = diagonalClass G ι m :=
  (rfl)

/-- **The Tate diagonal of a free module is bijective** if the order of `G` vanishes in `k` and the
`card ι`-th power map of `k` is bijective. For `card ι = p` prime this holds if `k` is a perfect
ring of characteristic `p`. -/
theorem tateDiagonal_bijective [Fintype ι] [Module.Free k M] (hG : (Nat.card G).Prime)
    (hk : (Nat.card G : k) = 0) (hpow : Function.Bijective fun r : k ↦ r ^ Fintype.card ι) :
    Function.Bijective (tateDiagonal k G ι M hG) := by
  let b := Free.chooseBasis k M
  have := isIso_map_factorPermRetraction G ι b hG 0
  have hr := ConcreteCategory.bijective_of_isIso
    ((tateCohomologyFunctor 0).map (factorPermRetraction G ι b))
  refine (Function.Bijective.of_comp_iff' hr _).1 ?_
  have h := (H0π_trivial_bijective (R := k) (G := G) (A := M) fun m ↦ by rw [hk, zero_smul]).comp
    (b.repr.symm.bijective.comp ((Finsupp.mapRange_bijective
      (fun r : k ↦ r ^ Fintype.card ι) (zero_pow Fintype.card_ne_zero) hpow).comp b.repr.bijective))
  convert h using 1
  funext m
  rw [Function.comp_apply, tateDiagonal_apply, map_factorPermRetraction_diagonalClass]
  simp only [Function.comp_apply]

end TauCeti.TateCohomology
