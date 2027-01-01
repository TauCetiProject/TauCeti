/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.RepresentationTheory.Tensor.Induction.Basic
import TauCeti.RepresentationTheory.Tensor.Induction.Trace
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The representation `σ ≀ τ` of a wreath product

Let `σ` be a representation of a group `D` on `M` and `τ` a representation of the symmetric group
`Equiv.Perm ι` on `N`. The representation `σ ≀ τ` of the permutation wreath product
`(ι → D) ⋊ Equiv.Perm ι` acts on `(⨂ i : ι, M) ⊗ N` by

```text
(a, v) • ((⨂ₜ i, m i) ⊗ₜ n) = (⨂ₜ i, σ (a i) (m (v⁻¹ i))) ⊗ₜ τ v n.
```

It is the tensor product of the wreath tensor power `Representation.wreathTensor` of `σ` with the
pullback of `τ` along the projection to the top group (`Representation.wreathRep_eq_tprod`). It is
defined as the restriction along `w ↦ (w, v)`, for `w = (a, v)`, of the external tensor product
`Representation.externalTensor` of `σ.wreathTensor ι` and `τ`, a representation of
`((ι → D) ⋊ Equiv.Perm ι) × Equiv.Perm ι`. Its functoriality in `σ` and in `τ`, for intertwining
maps and for equivalences, is that of the wreath tensor power and of the external tensor product.

For finite-dimensional complex representations `σ` and `τ` and `D = Sₖ`, `ι = Fin m` with `k ≥ 1`,
inducing `σ ≀ τ` from `Sₖ ≀ Sₘ` to `Sₘₖ` corresponds under the Frobenius characteristic to the
plethysm of the symmetric function of `τ` with that of `σ`.

For finite `ι` and free modules `M` and `N` over a commutative semiring satisfying the strong rank
condition, the space of `σ ≀ τ` has dimension `(dim M) ^ |ι| * dim N`
(`Representation.finrank_asModule_wreathRep`).

## Main definitions

* `Representation.wreathRep`: the representation `σ ≀ τ`.
* `Representation.IntertwiningMap.wreathRep` and `Representation.Equiv.wreathRep`: the
  intertwining map `σ ≀ τ → σ' ≀ τ'`, or the equivalence, induced by an intertwining map, or an
  equivalence, in each argument.

## Main results

* `Representation.finrank_asModule_wreathRep`: for finite `ι` and free modules `M` and `N`, the
  representation `σ ≀ τ` has dimension `(dim M) ^ |ι| * dim N`.

* `Representation.wreathRep_eq_tprod`: `σ ≀ τ` as a tensor product of two representations of the
  wreath product.
* `Representation.character_wreathRep_eq_mul`: when the tensor power and `N` are free over a
  commutative ring, the character of `σ ≀ τ` is the product of the character of `σ.wreathTensor ι`
  and the character of `τ` at the top permutation.
* `Representation.character_wreathRep`: for finite `ι` and free modules `M` and `N` of any rank,
  the character at `w = (a, v)` is `χ_τ(v)` times the product, over the cycles of `v`, of `χ_σ`
  at the cycle product of `w` along the cycle. For empty `ι` this leaves just `χ_τ(v)`.
  `Representation.character_wreathRep_eq_mul_prod_of_rep` is the same formula for any choice of
  the points of the cycles at which the cycle products are read.

## References

* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications 16 (1981), Chapter 4.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), Chapter I,
  Appendices A and B.
-/

public section

open scoped TensorProduct

namespace Representation

section CommSemiring

variable {R D ι M M' N N' : Type*} [CommSemiring R] [Group D]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- **The representation `σ ≀ τ`** of the wreath product `(ι → D) ⋊ Equiv.Perm ι` on
`(⨂ i : ι, M) ⊗ N`. The base group acts through `σ` in each tensor factor `M`; the top group
permutes these factors and acts on `N` through `τ`. -/
noncomputable def wreathRep (σ : Representation R D M) (τ : Representation R (Equiv.Perm ι) N) :
    Representation R (TauCeti.WreathProduct D ι) ((⨂[R] _ : ι, M) ⊗[R] N) :=
  ((σ.wreathTensor ι).externalTensor τ).comp
    ((MonoidHom.id (TauCeti.WreathProduct D ι)).prod SemidirectProduct.rightHom)

/-- An element of the wreath product acts on `(⨂ i : ι, M) ⊗ N` through the wreath tensor power on
the first factor and through its top permutation on the second. -/
@[simp]
theorem wreathRep_apply (σ : Representation R D M) (τ : Representation R (Equiv.Perm ι) N)
    (w : TauCeti.WreathProduct D ι) :
    σ.wreathRep τ w = TensorProduct.map (σ.wreathTensor ι w) (τ w.right) :=
  externalTensor_apply _ _ _

/-- `σ ≀ τ` is the tensor product of the wreath tensor power of `σ` with the pullback of `τ` along
the projection of the wreath product to its top group. -/
theorem wreathRep_eq_tprod (σ : Representation R D M) (τ : Representation R (Equiv.Perm ι) N) :
    σ.wreathRep τ = (σ.wreathTensor ι).tprod (τ.comp SemidirectProduct.rightHom) :=
  MonoidHom.ext fun w ↦ by simp

variable {σ : Representation R D M} {σ' : Representation R D M'}
  {τ : Representation R (Equiv.Perm ι) N} {τ' : Representation R (Equiv.Perm ι) N'}

/-! ### The dimension -/

/-- **The dimension of `σ ≀ τ`.** For finite `ι` and free modules `M` and `N` over a commutative
semiring satisfying the strong rank condition, the representation `σ ≀ τ` has dimension
`(dim M) ^ |ι| * dim N`. This holds for modules of any rank, with `finrank` equal to `0` for a free
module of infinite rank. -/
theorem finrank_asModule_wreathRep [Fintype ι] [StrongRankCondition R] [Module.Free R M]
    [Module.Free R N] (σ : Representation R D M) (τ : Representation R (Equiv.Perm ι) N) :
    Module.finrank R (σ.wreathRep τ).asModule =
      Module.finrank R M ^ Fintype.card ι * Module.finrank R N := by
  rw [(σ.wreathRep τ).asModuleEquiv.finrank_eq, Module.finrank_tensorProduct,
    Module.finrank_piTensorProduct, Finset.prod_const, Finset.card_univ]

/-! ### Functoriality -/

namespace IntertwiningMap

/-- **Functoriality of `σ ≀ τ`.** Intertwining maps `f : σ → σ'` and `g : τ → τ'` give the
intertwining map `σ ≀ τ → σ' ≀ τ'` applying `f` in each tensor factor `M` and `g` on `N`. -/
noncomputable def wreathRep (f : σ.IntertwiningMap σ') (g : τ.IntertwiningMap τ') :
    (σ.wreathRep τ).IntertwiningMap (σ'.wreathRep τ') :=
  ((f.wreathTensor ι).externalTensor g).res
    ((MonoidHom.id (TauCeti.WreathProduct D ι)).prod SemidirectProduct.rightHom)

/-- The map `σ ≀ τ → σ' ≀ τ'` on a tensor `x ⊗ n`. -/
@[simp]
theorem wreathRep_tmul (f : σ.IntertwiningMap σ') (g : τ.IntertwiningMap τ')
    (x : ⨂[R] _ : ι, M) (n : N) :
    f.wreathRep g (x ⊗ₜ n) = f.wreathTensor ι x ⊗ₜ g n :=
  (congrFun (coe_res _ _) _).trans (externalTensor_tmul _ _ x n)

/-- The linear map underlying `f.wreathRep g` is the tensor product of the linear maps underlying
`f.wreathTensor ι` and `g`. -/
@[simp]
theorem toLinearMap_wreathRep (f : σ.IntertwiningMap σ') (g : τ.IntertwiningMap τ') :
    (f.wreathRep g).toLinearMap =
      TensorProduct.map (f.wreathTensor ι).toLinearMap g.toLinearMap :=
  TensorProduct.ext' (wreathRep_tmul f g)

/-- Identity maps in both arguments give the identity map of `σ ≀ τ`. -/
@[simp]
theorem wreathRep_id :
    (IntertwiningMap.id σ).wreathRep (IntertwiningMap.id τ) =
      IntertwiningMap.id (σ.wreathRep τ) := by
  simp only [wreathRep, Representation.wreathRep, wreathTensor_id, externalTensor_id, res_id]

/-- Composing in both arguments gives the composite of the maps between the `σ ≀ τ`. -/
theorem wreathRep_comp {M'' N'' : Type*} [AddCommMonoid M''] [Module R M'']
    [AddCommMonoid N''] [Module R N''] {σ'' : Representation R D M''}
    {τ'' : Representation R (Equiv.Perm ι) N''} (f' : σ'.IntertwiningMap σ'')
    (f : σ.IntertwiningMap σ') (g' : τ'.IntertwiningMap τ'') (g : τ.IntertwiningMap τ') :
    (f'.comp f).wreathRep (g'.comp g) = (f'.wreathRep g').comp (f.wreathRep g) := by
  simp only [wreathRep, Representation.wreathRep, wreathTensor_comp, externalTensor_comp, res_comp]

end IntertwiningMap

namespace Equiv

/-- Equivalences `e₁ : σ ≃ σ'` and `e₂ : τ ≃ τ'` give the equivalence `σ ≀ τ ≃ σ' ≀ τ'` applying
`e₁` in each tensor factor `M` and `e₂` on `N`. -/
noncomputable def wreathRep (e₁ : σ.Equiv σ') (e₂ : τ.Equiv τ') :
    (σ.wreathRep τ).Equiv (σ'.wreathRep τ') :=
  ((e₁.wreathTensor ι).externalTensor e₂).res
    ((MonoidHom.id (TauCeti.WreathProduct D ι)).prod SemidirectProduct.rightHom)

/-- The equivalence `σ ≀ τ ≃ σ' ≀ τ'` on a tensor `x ⊗ n`. -/
@[simp]
theorem wreathRep_tmul (e₁ : σ.Equiv σ') (e₂ : τ.Equiv τ') (x : ⨂[R] _ : ι, M) (n : N) :
    e₁.wreathRep e₂ (x ⊗ₜ n) = e₁.wreathTensor ι x ⊗ₜ e₂ n :=
  (res_apply _ _ _).trans (externalTensor_tmul _ _ x n)

/-- The intertwining map underlying `e₁.wreathRep e₂` is given by the intertwining maps underlying
`e₁` and `e₂`. -/
@[simp]
theorem toIntertwiningMap_wreathRep (e₁ : σ.Equiv σ') (e₂ : τ.Equiv τ') :
    (e₁.wreathRep e₂).toIntertwiningMap =
      e₁.toIntertwiningMap.wreathRep e₂.toIntertwiningMap := by
  simp only [wreathRep, IntertwiningMap.wreathRep, Representation.wreathRep,
    toIntertwiningMap_res, toIntertwiningMap_externalTensor, toIntertwiningMap_wreathTensor]

/-- Identity equivalences in both arguments give the identity equivalence of `σ ≀ τ`. -/
@[simp]
theorem wreathRep_refl :
    (Equiv.refl σ).wreathRep (Equiv.refl τ) = Equiv.refl (σ.wreathRep τ) := by
  simp only [wreathRep, Representation.wreathRep, wreathTensor_refl, externalTensor_refl, res_refl]

/-- Composing equivalences in both arguments gives the composite of the equivalences. -/
theorem wreathRep_trans {M'' N'' : Type*} [AddCommMonoid M''] [Module R M'']
    [AddCommMonoid N''] [Module R N''] {σ'' : Representation R D M''}
    {τ'' : Representation R (Equiv.Perm ι) N''} (e₁ : σ.Equiv σ') (e₁' : σ'.Equiv σ'')
    (e₂ : τ.Equiv τ') (e₂' : τ'.Equiv τ'') :
    (e₁.trans e₁').wreathRep (e₂.trans e₂') =
      (e₁.wreathRep e₂).trans (e₁'.wreathRep e₂') := by
  simp only [wreathRep, Representation.wreathRep, wreathTensor_trans, externalTensor_trans,
    res_trans]

/-- The inverse of `e₁.wreathRep e₂` is given by the inverses of `e₁` and `e₂`. -/
@[simp]
theorem wreathRep_symm (e₁ : σ.Equiv σ') (e₂ : τ.Equiv τ') :
    (e₁.wreathRep e₂).symm = e₁.symm.wreathRep e₂.symm := by
  simp only [wreathRep, Representation.wreathRep, symm_res, externalTensor_symm, wreathTensor_symm]

end Equiv

end CommSemiring

/-! ### The character -/

variable {R D ι M N : Type*} [CommRing R] [Group D]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Free R N]
  (σ : Representation R D M) (τ : Representation R (Equiv.Perm ι) N)
  (w : TauCeti.WreathProduct D ι)

/-- **The character of `σ ≀ τ`** at `w` is the character of the wreath tensor power of `σ` at `w`
times the character of `τ` at the top permutation of `w`. For finite `ι`, freeness of `M` gives
freeness of the tensor power. -/
@[simp]
theorem character_wreathRep_eq_mul [Module.Free R (⨂[R] _ : ι, M)] :
    (σ.wreathRep τ).character w = (σ.wreathTensor ι).character w * τ.character w.right :=
  char_externalTensor (σ.wreathTensor ι) τ (w, w.right)

variable [Finite ι] [Module.Free R M]
  [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers w.right) ι)]

/-- The character of `σ ≀ τ` at `w = (a, v)` is the character of `τ` at `v` times the product, over
the cycles `q` of `v`, of the character of `σ` at the cycle product of `w` read at any point `r q`
of `q`. `Representation.character_wreathRep` is the case of the representatives `Quotient.out`. -/
theorem character_wreathRep_eq_mul_prod_of_rep
    {r : MulAction.orbitRel.Quotient (Subgroup.zpowers w.right) ι → ι}
    (hr : ∀ q, Quotient.mk'' (r q) = q) :
    (σ.wreathRep τ).character w =
      τ.character w.right * ∏ q : MulAction.orbitRel.Quotient (Subgroup.zpowers w.right) ι,
        σ.character (w.cycleProduct (r q)) := by
  rw [character_wreathRep_eq_mul, character_wreathTensor_eq_prod_of_rep σ ι w hr, mul_comm]

/-- **The character of `σ ≀ τ` in terms of cycle products.** At `w = (a, v)` it is the character of
`τ` at `v` times the product, over the cycles of `v`, of the character of `σ` at the cycle product
of `w` read at the representative `Quotient.out` of the cycle. -/
theorem character_wreathRep :
    (σ.wreathRep τ).character w =
      τ.character w.right * ∏ q : MulAction.orbitRel.Quotient (Subgroup.zpowers w.right) ι,
        σ.character (w.cycleProduct q.out) :=
  character_wreathRep_eq_mul_prod_of_rep σ τ w Quotient.out_eq'

end Representation
