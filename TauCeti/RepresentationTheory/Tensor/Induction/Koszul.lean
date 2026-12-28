/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.KoszulReindex
public import TauCeti.RepresentationTheory.Tensor.Induction.Basic

/-!
# Koszul-signed tensor induction

Let a group `D` act on a `ℤ`-graded module `M` by maps of degree zero, and let `ι` be a finite
linear order. The permutation wreath product `(ι → D) ⋊ Equiv.Perm ι` acts on the tensor power
`⨂[R] _ : ι, M` by acting with the base coordinates in the factors after reindexing the factors
with Koszul signs: on homogeneous factors `m i` of degrees `p i`,

```text
(a, σ) • (⨂ₜ i, m i) = σ.reindexKoszulSign p • ⨂ₜ i, a i • m (σ⁻¹ i).
```

Composed with the monomial homomorphism of a transversal of a finite-index subgroup `U ≤ G`, this
is the Koszul-signed tensor induction from `U` to `G`, for a chosen order of the cosets.

Unlike the unsigned actions `Representation.wreathTensor` and
`Subgroup.tensorInducedRepresentation`, these actions commute with the Koszul-signed tensor
differential `TauCeti.PiTensorProduct.signedDifferential` of a differential of degree one commuting
with `D`.
So the tensor power of a complex of `D`-modules, or the tensor induction of a complex of
`U`-modules, is a complex of representations over any commutative ring, not only when `2 = 0`.
This is the setting of the Evens norm on even-degree cohomology: a diagonal tensor of an
invariant element of even degree is invariant under the signed action
(`Representation.koszulWreathTensor_apply_tprod_const_of_even`). When `M` is killed by two, the
signs disappear and the actions are the unsigned ones.

## Main definitions

* `Representation.koszulWreathTensor`: the Koszul-signed wreath-product representation on a tensor
  power of a graded representation.
* `Subgroup.koszulTensorInducedRepresentation`: Koszul-signed tensor induction along a chosen
  transversal.

## Main results

* `Representation.signedDifferential_comp_koszulWreathTensor` and
  `Subgroup.signedDifferential_comp_koszulTensorInducedRepresentation`: the actions commute with
  the signed tensor differential.
* `Representation.koszulWreathTensor_eq_wreathTensor` and
  `Subgroup.koszulTensorInducedRepresentation_eq_tensorInducedRepresentation`: in characteristic
  two they are the unsigned actions.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §§2–5.
-/

public section

open scoped TensorProduct

universe u v w x

namespace Representation

variable {R : Type u} {D : Type v} {M : Type w} [CommRing R] [Group D] [AddCommGroup M]
  [Module R M] (ρ : Representation R D M) (𝒢 : TauCeti.InternalGrading R M ℤ)
  (hρ : ∀ g, LinearMap.IsHomogeneous (ρ g) 𝒢.piece 𝒢.piece 0)
  (ι : Type x) [Fintype ι] [LinearOrder ι]

/-- The **Koszul-signed wreath-product representation** on a tensor power of a graded
representation `ρ` acting by maps of degree zero: the top permutation reindexes the factors with
Koszul signs (`TauCeti.PiTensorProduct.koszulReindex`), and the base coordinates act factorwise. -/
noncomputable def koszulWreathTensor :
    Representation R (TauCeti.WreathProduct D ι) (⨂[R] _ : ι, M) where
  toFun a := PiTensorProduct.map (fun i ↦ ρ (a.left i)) ∘ₗ
    TauCeti.PiTensorProduct.koszulReindex 𝒢 a.right
  map_one' := by
    rw [SemidirectProduct.one_right, TauCeti.PiTensorProduct.koszulReindex_one, LinearMap.comp_id]
    simp only [SemidirectProduct.one_left, Pi.one_apply, map_one, Module.End.one_eq_id]
    exact PiTensorProduct.map_id
  map_mul' a b := by
    -- Move the base coordinates of `b` past the signed reindexing along the top of `a`.
    have hleft : (fun i ↦ ρ ((a * b).left i)) =
        fun i ↦ ρ (a.left i) ∘ₗ ρ (b.left (a.right.symm i)) := by
      funext i
      rw [TauCeti.PermutationWreathProduct.mul_left, map_mul, Module.End.mul_eq_comp,
        Equiv.Perm.smul_def, Equiv.Perm.inv_def]
    rw [Module.End.mul_eq_comp, hleft, PiTensorProduct.map_comp, SemidirectProduct.mul_right,
      TauCeti.PiTensorProduct.koszulReindex_mul, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc (TauCeti.PiTensorProduct.koszulReindex 𝒢 b.right)
        (PiTensorProduct.map fun i ↦ ρ (b.left i)),
      TauCeti.PiTensorProduct.koszulReindex_comp_map 𝒢 𝒢 _ (fun i ↦ hρ _), LinearMap.comp_assoc]

/-- The signed wreath-product action reindexes the factors with Koszul signs and then acts with the
base coordinates in every factor. -/
theorem koszulWreathTensor_apply (a : TauCeti.WreathProduct D ι) :
    ρ.koszulWreathTensor 𝒢 hρ ι a = PiTensorProduct.map (fun i ↦ ρ (a.left i)) ∘ₗ
      TauCeti.PiTensorProduct.koszulReindex 𝒢 a.right :=
  (rfl)

/-- The signed wreath-product action on a pure tensor of homogeneous factors of degrees `p`. -/
theorem koszulWreathTensor_apply_tprod_of_mem (a : TauCeti.WreathProduct D ι) {p : ι → ℤ}
    {m : ι → M} (hm : ∀ i, m i ∈ 𝒢.piece (p i)) :
    ρ.koszulWreathTensor 𝒢 hρ ι a (PiTensorProduct.tprod R m) =
      a.right.reindexKoszulSign p •
        PiTensorProduct.tprod R fun i ↦ ρ (a.left i) (m (a.right.symm i)) := by
  rw [koszulWreathTensor_apply, LinearMap.comp_apply,
    TauCeti.PiTensorProduct.koszulReindex_tprod_of_mem 𝒢 a.right hm, map_zsmul_unit,
    PiTensorProduct.map_tprod]

/-- A diagonal tensor of an invariant element of even degree is invariant under the signed
wreath-product action. -/
theorem koszulWreathTensor_apply_tprod_const_of_even (a : TauCeti.WreathProduct D ι) {q : ℤ}
    (hq : Even q) {z : M} (hz : z ∈ 𝒢.piece q) (hinv : ∀ g, ρ g z = z) :
    ρ.koszulWreathTensor 𝒢 hρ ι a (PiTensorProduct.tprod R fun _ ↦ z) =
      PiTensorProduct.tprod R fun _ ↦ z := by
  rw [koszulWreathTensor_apply, LinearMap.comp_apply,
    TauCeti.PiTensorProduct.koszulReindex_tprod_of_even 𝒢 a.right (p := fun _ ↦ q)
      (fun _ ↦ hz) fun _ ↦ hq,
    PiTensorProduct.map_tprod]
  simp only [hinv]

/-- The signed wreath-product action preserves the total degree. -/
theorem isHomogeneous_koszulWreathTensor (a : TauCeti.WreathProduct D ι) :
    LinearMap.IsHomogeneous (ρ.koszulWreathTensor 𝒢 hρ ι a)
      (TauCeti.PiTensorProduct.totalDegreePiece ι fun _ ↦ 𝒢.piece)
      (TauCeti.PiTensorProduct.totalDegreePiece ι fun _ ↦ 𝒢.piece) 0 := by
  have h := (TauCeti.PiTensorProduct.isHomogeneous_map fun i ↦ hρ (a.left i)).comp
    (TauCeti.PiTensorProduct.isHomogeneous_koszulReindex 𝒢 a.right)
  rwa [Finset.sum_const_zero, add_zero, ← koszulWreathTensor_apply] at h

/-- **The signed wreath-product action commutes with the signed tensor differential** of a
differential of degree one commuting with the action of `D`. -/
theorem signedDifferential_comp_koszulWreathTensor (d : Module.End R M)
    (hd : LinearMap.IsHomogeneous d 𝒢.piece 𝒢.piece 1) (hdρ : ∀ g, d ∘ₗ ρ g = ρ g ∘ₗ d)
    (a : TauCeti.WreathProduct D ι) :
    TauCeti.PiTensorProduct.signedDifferential (fun _ : ι ↦ 𝒢) (fun _ ↦ d) ∘ₗ
        ρ.koszulWreathTensor 𝒢 hρ ι a =
      ρ.koszulWreathTensor 𝒢 hρ ι a ∘ₗ
        TauCeti.PiTensorProduct.signedDifferential (fun _ : ι ↦ 𝒢) (fun _ ↦ d) := by
  rw [koszulWreathTensor_apply, ← LinearMap.comp_assoc,
    TauCeti.PiTensorProduct.signedDifferential_comp_map _ _ (fun _ ↦ 𝒢) (fun _ ↦ d) _
      (fun i ↦ hρ (a.left i)) fun i ↦ hdρ (a.left i),
    LinearMap.comp_assoc, TauCeti.PiTensorProduct.signedDifferential_comp_koszulReindex 𝒢 d hd,
    LinearMap.comp_assoc]

/-- When `M` is killed by two, the signed wreath-product action is the unsigned one. -/
theorem koszulWreathTensor_eq_wreathTensor (hM : ∀ m : M, m + m = 0) :
    ρ.koszulWreathTensor 𝒢 hρ ι = ρ.wreathTensor ι := by
  ext a : 1
  rw [koszulWreathTensor_apply, wreathTensor_apply,
    TauCeti.PiTensorProduct.koszulReindex_eq_reindex 𝒢 hM]

end Representation

namespace Subgroup

variable {R : Type u} {G : Type v} [CommRing R] [Group G] (U : Subgroup G)
  (s : U.LeftTransversal) {M : Type w} [AddCommGroup M] [Module R M]
  (ρ : Representation R U M) (𝒢 : TauCeti.InternalGrading R M ℤ)
  (hρ : ∀ g, LinearMap.IsHomogeneous (ρ g) 𝒢.piece 𝒢.piece 0)
  [Fintype (G ⧸ U)] [LinearOrder (G ⧸ U)]

/-- **Koszul-signed tensor induction** from a subgroup with a chosen transversal and a chosen order
of the cosets: the signed wreath-product representation pulled back along the monomial
homomorphism. -/
noncomputable def koszulTensorInducedRepresentation : Representation R G (⨂[R] _ : G ⧸ U, M) :=
  (ρ.koszulWreathTensor 𝒢 hρ (G ⧸ U)).comp (U.monomialHom s)

/-- The signed tensor-induced action is the signed wreath-product action pulled back along the
monomial homomorphism. -/
theorem koszulTensorInducedRepresentation_apply (g : G) :
    U.koszulTensorInducedRepresentation s ρ 𝒢 hρ g =
      ρ.koszulWreathTensor 𝒢 hρ (G ⧸ U) (U.monomialHom s g) :=
  (rfl)

/-- The signed tensor-induced action on a pure tensor of homogeneous factors of degrees `p`: the
factor at the coset `x` is acted on by the transversal word at `x`, the tensor coordinates are
translated by `g⁻¹`, and the sign is the reindexing sign of the translation by `g`. -/
theorem koszulTensorInducedRepresentation_apply_tprod_of_mem (g : G) {p : G ⧸ U → ℤ}
    {m : G ⧸ U → M} (hm : ∀ x, m x ∈ 𝒢.piece (p x)) :
    U.koszulTensorInducedRepresentation s ρ 𝒢 hρ g (PiTensorProduct.tprod R m) =
      (U.monomialHom s g).right.reindexKoszulSign p •
        PiTensorProduct.tprod R fun x ↦ ρ ((U.monomialHom s g).left x) (m (g⁻¹ • x)) := by
  rw [koszulTensorInducedRepresentation_apply,
    Representation.koszulWreathTensor_apply_tprod_of_mem _ _ _ _ _ hm]
  congr 2
  funext x
  rw [← Equiv.Perm.coe_inv, monomialHom_right_inv]

/-- A diagonal tensor of an invariant element of even degree is invariant under signed tensor
induction. -/
theorem koszulTensorInducedRepresentation_apply_tprod_const_of_even (g : G) {q : ℤ} (hq : Even q)
    {z : M} (hz : z ∈ 𝒢.piece q) (hinv : ∀ u, ρ u z = z) :
    U.koszulTensorInducedRepresentation s ρ 𝒢 hρ g (PiTensorProduct.tprod R fun _ ↦ z) =
      PiTensorProduct.tprod R fun _ ↦ z :=
  Representation.koszulWreathTensor_apply_tprod_const_of_even ρ 𝒢 hρ (G ⧸ U) _ hq hz hinv

/-- Signed tensor induction preserves the total degree. -/
theorem isHomogeneous_koszulTensorInducedRepresentation (g : G) :
    LinearMap.IsHomogeneous (U.koszulTensorInducedRepresentation s ρ 𝒢 hρ g)
      (TauCeti.PiTensorProduct.totalDegreePiece (G ⧸ U) fun _ ↦ 𝒢.piece)
      (TauCeti.PiTensorProduct.totalDegreePiece (G ⧸ U) fun _ ↦ 𝒢.piece) 0 :=
  Representation.isHomogeneous_koszulWreathTensor ρ 𝒢 hρ (G ⧸ U) _

/-- **Signed tensor induction commutes with the signed tensor differential** of a differential of
degree one commuting with the action of `U`. -/
theorem signedDifferential_comp_koszulTensorInducedRepresentation (d : Module.End R M)
    (hd : LinearMap.IsHomogeneous d 𝒢.piece 𝒢.piece 1) (hdρ : ∀ u, d ∘ₗ ρ u = ρ u ∘ₗ d)
    (g : G) :
    TauCeti.PiTensorProduct.signedDifferential (fun _ : G ⧸ U ↦ 𝒢) (fun _ ↦ d) ∘ₗ
        U.koszulTensorInducedRepresentation s ρ 𝒢 hρ g =
      U.koszulTensorInducedRepresentation s ρ 𝒢 hρ g ∘ₗ
        TauCeti.PiTensorProduct.signedDifferential (fun _ : G ⧸ U ↦ 𝒢) (fun _ ↦ d) :=
  Representation.signedDifferential_comp_koszulWreathTensor ρ 𝒢 hρ (G ⧸ U) d hd hdρ _

/-- When `M` is killed by two, signed tensor induction is the unsigned tensor induction. -/
theorem koszulTensorInducedRepresentation_eq_tensorInducedRepresentation
    (hM : ∀ m : M, m + m = 0) :
    U.koszulTensorInducedRepresentation s ρ 𝒢 hρ = U.tensorInducedRepresentation s ρ := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun z ↦ ?_
  rw [koszulTensorInducedRepresentation_apply,
    Representation.koszulWreathTensor_eq_wreathTensor ρ 𝒢 hρ (G ⧸ U) hM,
    tensorInducedRepresentation_apply]

end Subgroup
