/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.TendstoCofinite
public import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Fibre sums of permutation representations

Let a group `G` act on sets `X` and `Y`, and let `f : X →[G] Y` be an equivariant map with finite
fibres (`Filter.TendstoCofinite f`). Besides the linear extension `k[X] ⟶ k[Y]`,
`[x] ↦ [f x]` (`MulActionHom.toRepRes`), the map `f` induces a morphism of permutation
representations in the other direction,
`k[Y] ⟶ k[X]`, `[y] ↦ ∑_{f x = y} [x]`
(`MulActionHom.toRepFiberSum`), the sum of the basis vectors over the fibre. On coefficients it is
precomposition with `f`, the map `Filter.TendstoCofinite.lcomapDomain` of finitely supported
functions (`MulActionHom.coeff_toRepFiberSum_hom_apply`): it is the transpose of the linear
extension for the pairings of `k[X]` and `k[Y]` given by their standard bases. Like the linear
extension, it is functorial: contravariantly, the fibre sum of `g ∘ f` being the fibre sum of `g`
followed by that of `f` (`MulActionHom.toRepFiberSum_id`, `MulActionHom.toRepFiberSum_comp`).

Composing the two maps counts or relates fibres. The linear extension followed by the fibre sum
sends `[x]` to the sum over the fibre through `x`
(`MulActionHom.toRepRes_comp_toRepFiberSum_hom_single`), and the fibre sum followed by the linear
extension multiplies `[y]` by the cardinality of its fibre
(`MulActionHom.toRepFiberSum_comp_toRepRes_hom_single`). The linear extension of a map `g`
followed by the fibre sum of `f` vanishes when the ranges of `g` and `f` are disjoint
(`MulActionHom.toRepRes_comp_toRepFiberSum_eq_zero`).

For the endpoint maps of a graph these give the adjacency operators: summing over the edges with a
given source and taking their targets sends a vertex to the sum of its out-neighbours.

## Main definitions

* `MulActionHom.toRepFiberSum k f`: the fibre sum `k[Y] ⟶ k[X]` of an equivariant map `f` with
  finite fibres.

## Main results

* `MulActionHom.coeff_toRepFiberSum_hom_apply`: the coefficients of a fibre sum.
* `MulActionHom.toRepFiberSum_hom_single`: the fibre sum on a basis vector.
* `MulActionHom.toRepFiberSum_id`, `MulActionHom.toRepFiberSum_comp`: functoriality.
* `MulActionHom.toRepRes_comp_toRepFiberSum_hom_single`: the linear extension followed by the
  fibre sum sends a basis vector to the sum over its fibre.
* `MulActionHom.toRepRes_comp_toRepFiberSum_sub_id_hom_single`: the same minus the identity sends
  a basis vector to the sum over the other points of its fibre.
* `MulActionHom.toRepFiberSum_comp_toRepRes_hom_single`: the fibre sum followed by the linear
  extension multiplies by the cardinality of the fibre.
* `MulActionHom.toRepRes_comp_toRepFiberSum_eq_zero`: for maps with disjoint ranges, the linear
  extension of one followed by the fibre sum of the other vanishes.
-/

public section

noncomputable section

open CategoryTheory

namespace MulActionHom

universe u v w

variable (k : Type u) [Ring k] {G : Type v} [Group G] {X Y Z : Type w} [MulAction G X]
  [MulAction G Y] [MulAction G Z]

/-- The identity has finite fibres. -/
instance tendstoCofinite_id : Filter.TendstoCofinite (MulActionHom.id G (X := X)) :=
  inferInstanceAs (Filter.TendstoCofinite _root_.id)

/-- A composite of maps with finite fibres has finite fibres. -/
instance tendstoCofinite_comp (g : Y →[G] Z) (f : X →[G] Y) [Filter.TendstoCofinite g]
    [Filter.TendstoCofinite f] : Filter.TendstoCofinite (g.comp f) :=
  inferInstanceAs (Filter.TendstoCofinite (g ∘ f))

/-- **The fibre sum.** For an equivariant map `f : X →[G] Y` with finite fibres, the morphism of
permutation representations `k[Y] ⟶ k[X]` sending the basis vector `[y]` to the sum of the basis
vectors `[x]` over the fibre `f x = y` (`MulActionHom.toRepFiberSum_hom_single`). On coefficients
it is precomposition with `f`, `Filter.TendstoCofinite.lcomapDomain`
(`MulActionHom.coeff_toRepFiberSum_hom_apply`), the transpose of the linear extension
`MulActionHom.toRepRes` of `f`. -/
def toRepFiberSum (f : X →[G] Y) [Filter.TendstoCofinite f] :
    Rep.ofMulAction k G Y ⟶ Rep.ofMulAction k G X :=
  Rep.ofHom
    { toLinearMap := (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
        Filter.TendstoCofinite.lcomapDomain k k f ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
      isIntertwining' g := LinearMap.ext fun c ↦ MonoidAlgebra.ext <| Finsupp.ext fun x ↦ by
        simp [Representation.coeff_ofMulAction, map_smul] }

/-- On coefficients, the fibre sum is precomposition with `f`: the coefficient of the fibre sum of
`c` at `x` is the coefficient of `c` at `f x`. -/
@[simp]
theorem coeff_toRepFiberSum_hom_apply (f : X →[G] Y) [Filter.TendstoCofinite f]
    (c : MonoidAlgebra k Y) (x : X) :
    ((f.toRepFiberSum k).hom c).coeff x = c.coeff (f x) := by
  simp [toRepFiberSum]

/-- The fibre sum sends `r` times the basis vector at `y` to the sum of `r` times the basis
vectors over the fibre of `y`. -/
@[simp]
theorem toRepFiberSum_hom_single (f : X →[G] Y) [Filter.TendstoCofinite f] (y : Y) (r : k) :
    (f.toRepFiberSum k).hom (MonoidAlgebra.single y r) =
      ∑ x ∈ (Filter.TendstoCofinite.finite_preimage_singleton f y).toFinset,
        MonoidAlgebra.single x r := by
  classical
  refine MonoidAlgebra.ext <| Finsupp.ext fun x ↦ ?_
  rw [coeff_toRepFiberSum_hom_apply, MonoidAlgebra.coeff_sum, _root_.sum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  simp [eq_comm]

/-- The fibre sum of the identity is the identity. -/
@[simp]
theorem toRepFiberSum_id :
    (MulActionHom.id G (X := X)).toRepFiberSum k = 𝟙 (Rep.ofMulAction k G X) := by
  refine Rep.ofMulAction_hom_ext fun x ↦ MonoidAlgebra.ext <| Finsupp.ext fun x' ↦ ?_
  rw [coeff_toRepFiberSum_hom_apply, Rep.hom_id, Representation.IntertwiningMap.id_apply,
    MulActionHom.id_apply]

/-- The fibre sum of `g ∘ f` is the fibre sum of `g` followed by the fibre sum of `f`. -/
@[simp]
theorem toRepFiberSum_comp (g : Y →[G] Z) (f : X →[G] Y) [Filter.TendstoCofinite g]
    [Filter.TendstoCofinite f] :
    (g.comp f).toRepFiberSum k = g.toRepFiberSum k ≫ f.toRepFiberSum k := by
  refine Rep.ofMulAction_hom_ext fun z ↦ MonoidAlgebra.ext <| Finsupp.ext fun x ↦ ?_
  rw [coeff_toRepFiberSum_hom_apply, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    coeff_toRepFiberSum_hom_apply, coeff_toRepFiberSum_hom_apply, MulActionHom.comp_apply]

/-- The linear extension followed by the fibre sum sends the basis vector at `x` to the sum of the
basis vectors over the fibre through `x`. -/
theorem toRepRes_comp_toRepFiberSum_hom_single (f : X →[G] Y) [Filter.TendstoCofinite f] (x : X)
    (r : k) :
    (f.toRepRes (φ := MonoidHom.id G) ≫ f.toRepFiberSum k).hom (MonoidAlgebra.single x r) =
      ∑ x' ∈ (Filter.TendstoCofinite.finite_preimage_singleton f (f x)).toFinset,
        MonoidAlgebra.single x' r := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, toRepRes_hom_single]
  exact toRepFiberSum_hom_single k f (f x) r

/-- The linear extension followed by the fibre sum, minus the identity, sends the basis vector at
`x` to the sum of the basis vectors at the other points of the fibre through `x`. -/
theorem toRepRes_comp_toRepFiberSum_sub_id_hom_single [DecidableEq X] (f : X →[G] Y)
    [Filter.TendstoCofinite f] (x : X) (r : k) :
    (f.toRepRes (φ := MonoidHom.id G) ≫ f.toRepFiberSum k - 𝟙 _).hom
        (MonoidAlgebra.single x r) =
      ∑ x' ∈ (Filter.TendstoCofinite.finite_preimage_singleton f (f x)).toFinset.erase x,
        MonoidAlgebra.single x' r := by
  rw [Rep.sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply,
    toRepRes_comp_toRepFiberSum_hom_single, Rep.hom_id, Representation.IntertwiningMap.id_apply,
    Finset.sum_erase_eq_sub (by simp)]

/-- The fibre sum followed by the linear extension multiplies the basis vector at `y` by the
cardinality of the fibre of `y`. -/
theorem toRepFiberSum_comp_toRepRes_hom_single (f : X →[G] Y) [Filter.TendstoCofinite f] (y : Y)
    (r : k) :
    (f.toRepFiberSum k ≫ f.toRepRes (φ := MonoidHom.id G)).hom (MonoidAlgebra.single y r) =
      (f ⁻¹' {y}).ncard • MonoidAlgebra.single y r := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, toRepFiberSum_hom_single, map_sum,
    Set.ncard_eq_toFinset_card _ (Filter.TendstoCofinite.finite_preimage_singleton f y),
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [toRepRes_hom_single]
  exact congrArg (MonoidAlgebra.single · r) hx

/-- If the ranges of `g` and `f` are disjoint, the linear extension of `g` followed by the fibre
sum of `f` vanishes: the fibre of `f` over a point `g z` is empty. -/
theorem toRepRes_comp_toRepFiberSum_eq_zero (g : Z →[G] Y) (f : X →[G] Y)
    [Filter.TendstoCofinite f] (h : ∀ z x, g z ≠ f x) :
    g.toRepRes (k := k) (φ := MonoidHom.id G) ≫ f.toRepFiberSum k = 0 := by
  refine Rep.ofMulAction_hom_ext fun z ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, toRepRes_hom_single, Rep.zero_hom,
    Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
  refine (toRepFiberSum_hom_single k f _ 1).trans (Finset.sum_eq_zero fun x hx ↦ ?_)
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact absurd hx.symm (h z x)

end MulActionHom
