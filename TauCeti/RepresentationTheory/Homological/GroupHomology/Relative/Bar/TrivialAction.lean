/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.HochschildSerre
public import TauCeti.RepresentationTheory.Tensor.Tower

import TauCeti.RepresentationTheory.Coinvariants

/-!
# Relative `H₁` with trivial action

If a group `G` acts trivially on `M`, the class `[g] ⊗ m` in the relative homology `H₁(G, H; M)` of
a subgroup `H` is additive in `g`. Hence `H₁(G, H; M) ≅ M ⊗ A` for the largest abelian quotient `A`
of `G` in which `H` becomes trivial. The quotient is given here by any surjection `π : G →* A` onto
an abelian group with kernel `[G, G] H`. This is the relative, `k`-linear analogue of Mathlib's
`groupHomology.H1AddEquivOfIsTrivial`, and the construction of `TauCeti.RelativeBarH1.tensorEquiv`
follows it.

Now let `N` be a normal subgroup of `G` with `HN = G` which acts trivially on `M`, and let
`π : N →* A` be the largest abelian quotient of `N` in which `N ∩ H` becomes trivial. If `H` acts on
`A` compatibly with its conjugation action on `N`, the Hochschild–Serre edge isomorphism
`TauCeti.RelativeBarH1.coresCoinvariantsEquiv` becomes

`(M ⊗ A)_H ≅ H₁(G, H; M)`, `m ⊗ π(n) ↦ [n] ⊗ m`,

for the diagonal action of `H` on `M ⊗ A`.

For example, let `K/ℚ` be a cyclotomic field, `L` an unramified abelian extension of `K` which is
Galois over `ℚ` and `H` a complement of `N = Gal(L/K)` in `G = Gal(L/ℚ)`. By class field theory `A`
is a quotient of the class group of `K`, and for a Tate twist `M` which is trivial over `K` the
relative homology `H₁(G, H; M)` consists of twisted coinvariants of this quotient.

## Main definitions

* `TauCeti.RelativeBarH1.tensorEquiv`: `H₁(G, H; M) ≅ M ⊗ A` for a trivial action.
* `TauCeti.RelativeBarH1.coinvariantsTensorEquiv`: `(M ⊗ A)_H ≅ H₁(G, H; M)` if `HN = G` and `N`
  acts trivially on `M`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §§2.8 and 7.5.
-/

public section

noncomputable section

open CategoryTheory Representation TensorProduct

universe u v w

namespace TauCeti

namespace RelativeBarH1

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {A : Type*} [CommGroup A]

/-! ### The computation for a trivial action -/

section Trivial

variable {H : Subgroup G} (M : Rep.{w} k G) [M.IsTrivial] (π : G →* A)

/-- For a trivial action of `G` on `M` and a homomorphism `π : G →* A` to an abelian group which is
trivial on `H`, the map `H₁(G, H; M) → M ⊗ A`, `[g] ⊗ m ↦ m ⊗ π(g)`. -/
def toTensor (hH : H ≤ π.ker) : RelativeBarH1 H M →ₗ[k] M.V ⊗[ℤ] Additive A :=
  lift (fun g ↦ (AlgebraTensorModule.mk ℤ k M.V (Additive A)).flip (.ofMul (π g)))
    (fun g g' m ↦ by simp [isTrivial_apply M.ρ])
    (fun h hh ↦ by rw [MonoidHom.mem_ker.1 (hH hh), ofMul_one, map_zero])

variable {M π} in
@[simp]
lemma toTensor_mk (hH : H ≤ π.ker) (g : G) (m : M.V) :
    toTensor M π hH (mk H M g m) = m ⊗ₜ .ofMul (π g) :=
  lift_mk ..

variable (H) in
/-- For a trivial action, `g ↦ ([g] ⊗ ·)` is a homomorphism. -/
private def mkHom : G →* Multiplicative (M.V →ₗ[k] RelativeBarH1 H M) where
  toFun g := .ofAdd (mk H M g)
  map_one' := by rw [mk_one, ofAdd_zero]
  map_mul' g g' := by
    rw [← ofAdd_add]
    exact congrArg _ (LinearMap.ext fun m ↦ by simp [mk_mul_apply, isTrivial_apply M.ρ])

variable {π}

private lemma ker_le_ker_mkHom (hker : π.ker = commutator G ⊔ H) : π.ker ≤ (mkHom H M).ker :=
  hker ▸ sup_le (Group.Abelianization.commutator_le_ker _) fun _ hh ↦
    by simp [MonoidHom.mem_ker, mkHom, mk_eq_zero_of_mem hh]

/-- **Relative `H₁` for a trivial action**: if `G` acts trivially on `M` and `π : G →* A` is a
surjection onto an abelian group with kernel `[G, G] H`, then `[g] ⊗ m ↦ m ⊗ π(g)` is an isomorphism
`H₁(G, H; M) ≅ M ⊗ A`. -/
def tensorEquiv (hπ : Function.Surjective π) (hker : π.ker = commutator G ⊔ H) :
    RelativeBarH1 H M ≃ₗ[k] M.V ⊗[ℤ] Additive A :=
  .ofLinearMap (toTensor M π (hker ▸ le_sup_right))
    (AlgebraTensorModule.lift (LinearMap.flip (AddMonoidHom.toIntLinearMap
      (π.liftOfSurjective hπ ⟨mkHom H M, ker_le_ker_mkHom M hker⟩).toAdditiveLeft)))
    (AlgebraTensorModule.ext fun m a ↦ by
      obtain ⟨g, hg⟩ := hπ a.toMul
      obtain rfl : .ofMul (π g) = a := by rw [hg, ofMul_toMul]
      simp [mkHom])
    (hom_ext fun g ↦ LinearMap.ext fun m ↦ by simp [mkHom])

@[simp]
lemma tensorEquiv_mk (hπ : Function.Surjective π) (hker : π.ker = commutator G ⊔ H) (g : G)
    (m : M.V) : tensorEquiv M hπ hker (mk H M g m) = m ⊗ₜ .ofMul (π g) := by
  rw [tensorEquiv, LinearEquiv.coe_ofLinearMap, toTensor_mk]

@[simp]
lemma tensorEquiv_symm_tmul (hπ : Function.Surjective π) (hker : π.ker = commutator G ⊔ H) (g : G)
    (m : M.V) : (tensorEquiv M hπ hker).symm (m ⊗ₜ .ofMul (π g)) = mk H M g m := by
  rw [LinearEquiv.symm_apply_eq, tensorEquiv_mk]

end Trivial

/-! ### The edge isomorphism for a normal subgroup acting trivially -/

section Coinvariants

variable {H N : Subgroup G} [N.Normal] (M : Rep.{w} k G) [(Rep.res N.subtype M).IsTrivial]
  [MulDistribMulAction H A] {π : N →* A}

/-- If `N` acts trivially on `M`, the isomorphism `H₁(N, N ∩ H; M) ≅ M ⊗ A` is equivariant for the
conjugation action of `H` and the diagonal action on `M ⊗ A`. -/
lemma tensorEquiv_conjNormalRepresentation (hπ : Function.Surjective π)
    (hker : π.ker = commutator N ⊔ H.subgroupOf N)
    (hconj : ∀ (h : H) (n : N), π (MulAut.conjNormal (h : G) n) = h • π n) (h : H)
    (x : RelativeBarH1 (H.subgroupOf N) (Rep.res N.subtype M)) :
    tensorEquiv (Rep.res N.subtype M) hπ hker (conjNormalRepresentation H N M h x) =
      towerTprod (M.ρ.comp H.subtype) (ofMulDistribMulAction H A) h
        (tensorEquiv (Rep.res N.subtype M) hπ hker x) := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mk n m =>
    rw [conjNormalRepresentation_mk, tensorEquiv_mk, tensorEquiv_mk, hconj]
    -- `rw` does not find the pattern: the tensors have their first factor in the carrier of
    -- `Rep.res N.subtype M`, which is that of `M` by definition.
    exact (towerTprod_apply_tmul (M.ρ.comp H.subtype) (ofMulDistribMulAction H A) h m _).symm

/-- `tensorEquiv` for the pair `(N, N ∩ H)`, as an intertwining map for the actions of `H`. -/
private def tensorIntertwining (hπ : Function.Surjective π)
    (hker : π.ker = commutator N ⊔ H.subgroupOf N)
    (hconj : ∀ (h : H) (n : N), π (MulAut.conjNormal (h : G) n) = h • π n) :
    IntertwiningMap (conjNormalRepresentation H N M)
      (towerTprod (M.ρ.comp H.subtype) (ofMulDistribMulAction H A)) where
  __ := (tensorEquiv (Rep.res N.subtype M) hπ hker).toLinearMap
  isIntertwining' h := LinearMap.ext (tensorEquiv_conjNormalRepresentation M hπ hker hconj h)

private lemma coe_tensorIntertwining (hπ : Function.Surjective π)
    (hker : π.ker = commutator N ⊔ H.subgroupOf N)
    (hconj : ∀ (h : H) (n : N), π (MulAut.conjNormal (h : G) n) = h • π n) :
    ⇑(tensorIntertwining M hπ hker hconj) = tensorEquiv (Rep.res N.subtype M) hπ hker :=
  rfl

/-- **Relative `H₁` as twisted coinvariants**: let `N` be a normal subgroup of `G` with `HN = G`
which acts trivially on `M`, and let `π : N →* A` be a surjection onto an abelian group with kernel
`[N, N] (N ∩ H)`, equivariant for the conjugation action of `H` on `N` and an action of `H` on `A`.
Then `m ⊗ π(n) ↦ [n] ⊗ m` is an isomorphism `(M ⊗ A)_H ≅ H₁(G, H; M)`, for the diagonal action of
`H` on `M ⊗ A`. -/
def coinvariantsTensorEquiv (hHN : H ⊔ N = ⊤) (hπ : Function.Surjective π)
    (hker : π.ker = commutator N ⊔ H.subgroupOf N)
    (hconj : ∀ (h : H) (n : N), π (MulAut.conjNormal (h : G) n) = h • π n) :
    Coinvariants (towerTprod (M.ρ.comp H.subtype) (ofMulDistribMulAction H A)) ≃ₗ[k]
      RelativeBarH1 H M :=
  (LinearEquiv.ofBijective _ ((tensorIntertwining M hπ hker hconj).coinvariantsMap_bijective
    (coe_tensorIntertwining M hπ hker hconj ▸ LinearEquiv.bijective _))).symm ≪≫ₗ
      coresCoinvariantsEquiv M hHN

@[simp]
lemma coinvariantsTensorEquiv_symm_mk (hHN : H ⊔ N = ⊤) (hπ : Function.Surjective π)
    (hker : π.ker = commutator N ⊔ H.subgroupOf N)
    (hconj : ∀ (h : H) (n : N), π (MulAut.conjNormal (h : G) n) = h • π n) (n : N) (m : M.V) :
    (coinvariantsTensorEquiv M hHN hπ hker hconj).symm (mk H M n m) =
      Coinvariants.mk _ (m ⊗ₜ .ofMul (π n)) := by
  rw [coinvariantsTensorEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    coresCoinvariantsEquiv_symm_mk_coe, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    Coinvariants.map_mk, coe_tensorIntertwining, tensorEquiv_mk]

@[simp]
lemma coinvariantsTensorEquiv_mk_tmul (hHN : H ⊔ N = ⊤) (hπ : Function.Surjective π)
    (hker : π.ker = commutator N ⊔ H.subgroupOf N)
    (hconj : ∀ (h : H) (n : N), π (MulAut.conjNormal (h : G) n) = h • π n) (n : N) (m : M.V) :
    coinvariantsTensorEquiv M hHN hπ hker hconj (Coinvariants.mk _ (m ⊗ₜ .ofMul (π n))) =
      mk H M n m := by
  rw [← LinearEquiv.eq_symm_apply, coinvariantsTensorEquiv_symm_mk]

end Coinvariants

end RelativeBarH1

end TauCeti
