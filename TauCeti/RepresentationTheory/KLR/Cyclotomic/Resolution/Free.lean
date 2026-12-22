/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Polynomial
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
import TauCeti.RepresentationTheory.KLR.OneStrand

/-!
# The cyclotomic resolution terms are free over polynomial scalars

Impose the cyclotomic relations on a consecutive block of `n` out of `n + 1` strands. The
resulting partial quotient of `Rₙ₊₁` is a module over the polynomial ring `(R^Λₙ)ᵐᵒᵖ[X]`:
`R^Λₙ` acts on the right through the block and `X` acts by the dot on the remaining strand
(`TauCeti.KLR.BlockCyclotomicModule.polynomialModule`). This file proves that this module is
free (`TauCeti.KLR.BlockCyclotomicModule.free_polynomialModule`). This covers both presenting
terms of cyclotomic induction: `K₀`, with the block on the first `n` strands, and `K₁`, with the
block on the last `n` strands. It is the freeness input to Kang–Kashiwara, Theorem 4.5, which
deduces projectivity of `R^Λ(ν + αᵢ)e(ν, i)` over `R^Λ(ν)` from the injectivity of the
resolution differential between these two free modules.

The result holds over any commutative coefficient ring and for all parameters, including when
the cyclotomic quotient vanishes.

## Implementation notes

`Rₙ₊₁` is free as a right `Rₙ ⊗ R₁`-module on the shuffle crossings `ψ_û`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv`), and `R₁ ≅ ∏_I k[X]`
(`TauCeti.KLR.QuiverHeckeAlgebra.oneStrandEquiv`). Sending the coordinate `z ⊗ w` of a shuffle
to `([z]ᵒᵖ · w_c(X))_c`, for `c ∈ I`, defines coordinates on `Rₙ₊₁` with values in a product of
copies of `(R^Λₙ)ᵐᵒᵖ[X]`. They kill the block cyclotomic relations, so they descend to the
partial quotient, where they are linear over the polynomial scalars. The classes of the
`ψ_û e(c)` on the extra strand span the quotient over these scalars and have coordinates the
standard basis vectors, so they form a basis. For `K₁` the shuffles are those of `Fin (1 + n)`,
and the tensor factors are swapped.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11) and the proof of Theorem 4.5.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial MulOpposite

open scoped TensorProduct

section Coordinates

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- The colour-`c` component of a one-strand element, as a polynomial in the dot with
coefficients in the opposite cyclotomic algebra. -/
private def colourMap (c : I) :
    QuiverHeckeAlgebra P 1 →ₐ[k] Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ :=
  (mapAlg k _).comp ((Pi.evalAlgHom k (fun _ : I ↦ k[X]) c).comp (oneStrandEquiv P).toAlgHom)

private theorem colourMap_y (c : I) : colourMap P Λ n c (y 0) = X := by
  simp [colourMap, mapAlg_eq_map]

private theorem colourMap_e (c d : I) :
    colourMap P Λ n c (e fun _ ↦ d) = if c = d then 1 else 0 := by
  by_cases hcd : c = d
  · subst hcd
    simp [colourMap, mapAlg_eq_map]
  · simp [colourMap, mapAlg_eq_map, hcd]

/-- The colour-`c` coordinate of `Rₙ ⊗ R₁`: `z ⊗ w ↦ [z]ᵒᵖ · w_c(X)`, where `[z]` is the class
of `z` in `R^Λₙ`. -/
private def coeffMap (c : I) :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1 →ₗ[k]
      Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map
    ((CAlgHom (R := k)).toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom (Λ := Λ)).toLinearMap)
    (colourMap P Λ n c).toLinearMap

private theorem coeffMap_tmul (c : I) (z : QuiverHeckeAlgebra P n)
    (w : QuiverHeckeAlgebra P 1) :
    coeffMap P Λ n c (z ⊗ₜ w) =
      C (op (CyclotomicQuiverHeckeAlgebra.mkAlgHom z)) * colourMap P Λ n c w := by
  simp [coeffMap]

/-- Right multiplication by a block element becomes left multiplication by its opposite. -/
private theorem coeffMap_mul_tmul_one (c : I)
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) (z : QuiverHeckeAlgebra P n) :
    coeffMap P Λ n c (x * z ⊗ₜ 1) =
      C (op (CyclotomicQuiverHeckeAlgebra.mkAlgHom z)) * coeffMap P Λ n c x := by
  induction x using TensorProduct.inductionOn with
  | tmul a w =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, coeffMap_tmul, coeffMap_tmul, map_mul,
      op_mul, C_mul, mul_assoc]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', mul_add]

/-- Right multiplication on the extra strand multiplies the coordinate on the right. -/
private theorem coeffMap_mul_one_tmul (c : I)
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) (w : QuiverHeckeAlgebra P 1) :
    coeffMap P Λ n c (x * 1 ⊗ₜ w) = coeffMap P Λ n c x * colourMap P Λ n c w := by
  induction x using TensorProduct.inductionOn with
  | tmul a w' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, coeffMap_tmul, coeffMap_tmul, map_mul,
      mul_assoc]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]

end Coordinates

section Generic

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {a n m b : ℕ}
  (h : a + n ≤ m) (hb : b + 1 ≤ m)
  {U : Type*}
  (ι : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1 →ₐ[k] QuiverHeckeAlgebra P m)
  (Φ : (U → QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) ≃ₗ[k] QuiverHeckeAlgebra P m)

/-- Coordinates on `Rₘ` from a right `Rₙ ⊗ R₁`-linear decomposition `Φ` indexed by `U`. -/
private def coord :
    QuiverHeckeAlgebra P m →ₗ[k] (U → I → Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :=
  LinearMap.pi (fun u ↦ LinearMap.pi fun c ↦ coeffMap P Λ n c ∘ₗ LinearMap.proj u) ∘ₗ
    Φ.symm.toLinearMap

private theorem coord_apply (r : QuiverHeckeAlgebra P m) (u : U) (c : I) :
    coord P Λ Φ r u c = coeffMap P Λ n c (Φ.symm r u) := (rfl)

variable (hΦ : ∀ x c, Φ (fun u ↦ x u * c) = Φ x * ι c)
include hΦ

private theorem symm_mul (r : QuiverHeckeAlgebra P m)
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) :
    Φ.symm (r * ι c) = fun u ↦ Φ.symm r u * c := by
  rw [LinearEquiv.symm_apply_eq, hΦ, LinearEquiv.apply_symm_apply]

variable (hι₁ : ∀ z, ι (z ⊗ₜ 1) = blockMap P a n m h z)
  (hι₂ : ∀ w, ι (1 ⊗ₜ w) = blockMap P b 1 m hb w)

include hι₁ in
private theorem coord_mul_blockMap (r : QuiverHeckeAlgebra P m) (z : QuiverHeckeAlgebra P n) :
    coord P Λ Φ (r * blockMap P a n m h z) =
      C (op (CyclotomicQuiverHeckeAlgebra.mkAlgHom (Λ := Λ) z)) • coord P Λ Φ r := by
  funext u c
  rw [← hι₁, coord_apply, symm_mul P ι Φ hΦ, coeffMap_mul_tmul_one, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, coord_apply]

include hι₂ in
private theorem coord_mul_blockMap_y (r : QuiverHeckeAlgebra P m) :
    coord P Λ Φ (r * blockMap P b 1 m hb (y 0)) =
      (X : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) • coord P Λ Φ r := by
  funext u c
  rw [← hι₂, coord_apply, symm_mul P ι Φ hΦ, coeffMap_mul_one_tmul, colourMap_y, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, coord_apply, (commute_X _).eq]

include hι₁ in
/-- The coordinates vanish on the block cyclotomic relations. -/
private theorem coord_eq_zero_of_mem {x : QuiverHeckeAlgebra P m}
    (hx : x ∈ QuiverHeckeAlgebra.blockCyclotomicRelations P Λ a n m h) :
    coord P Λ Φ x = 0 := by
  let N : Submodule (QuiverHeckeAlgebra P m) (QuiverHeckeAlgebra P m) :=
    { carrier := {x | ∀ r, coord P Λ Φ (r * x) = 0}
      zero_mem' := fun r ↦ by rw [mul_zero, map_zero]
      add_mem' := fun hx hy r ↦ by rw [mul_add, map_add, hx r, hy r, add_zero]
      smul_mem' := fun s x hx r ↦ by rw [smul_eq_mul, ← mul_assoc, hx] }
  have hle : QuiverHeckeAlgebra.blockCyclotomicRelations P Λ a n m h ≤ N := by
    refine (QuiverHeckeAlgebra.blockCyclotomicRelations_le_iff P Λ a n m h N).mpr
      fun z hz r ↦ ?_
    rw [coord_mul_blockMap P Λ h ι Φ hΦ hι₁,
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff z).mpr hz, op_zero, C_0, zero_smul]
  simpa using hle hx 1

/-- The coordinates on the partial cyclotomic quotient. -/
private def coordQ :
    BlockCyclotomicModule P Λ a n m h →ₗ[k]
      (U → I → Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :=
  ((QuiverHeckeAlgebra.blockCyclotomicRelations P Λ a n m h).restrictScalars k).liftQ
      (coord P Λ Φ) (fun _ hx ↦ coord_eq_zero_of_mem P Λ h ι Φ hΦ hι₁ hx) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap

private theorem coordQ_mk (r : QuiverHeckeAlgebra P m) :
    coordQ P Λ h ι Φ hΦ hι₁ (mk P Λ a n m h r) = coord P Λ Φ r := by
  simp only [coordQ, mk_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.mkQ_apply, Submodule.Quotient.restrictScalarsEquiv_symm_mk]
  exact Submodule.liftQ_apply _ _ _

variable (hab : a + n ≤ b ∨ b + 1 ≤ a)

include hι₂ in
/-- The coordinates are linear over the polynomial scalars. -/
private theorem coordQ_smul :
    letI := polynomialModule P Λ a n m h hb hab
    ∀ (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (v : BlockCyclotomicModule P Λ a n m h),
      coordQ P Λ h ι Φ hΦ hι₁ (p • v) = p • coordQ P Λ h ι Φ hΦ hι₁ v := by
  let _ := polynomialModule P Λ a n m h hb hab
  have hC : ∀ (c : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (v : BlockCyclotomicModule P Λ a n m h),
      coordQ P Λ h ι Φ hΦ hι₁ (C c • v) = C c • coordQ P Λ h ι Φ hΦ hι₁ v := by
    intro c v
    obtain ⟨z, hz⟩ := CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective c.unop
    obtain ⟨r, rfl⟩ := mk_surjective P Λ a n m h v
    rw [← op_unop c, ← hz, polynomialModule_smul, polynomialRightAction_C,
      rightAction_mkAlgHom_mk, coordQ_mk, coordQ_mk, coord_mul_blockMap P Λ h ι Φ hΦ hι₁]
  have hX : ∀ v : BlockCyclotomicModule P Λ a n m h,
      coordQ P Λ h ι Φ hΦ hι₁ ((X : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) • v) =
        (X : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) •
          coordQ P Λ h ι Φ hΦ hι₁ v := by
    intro v
    obtain ⟨r, rfl⟩ := mk_surjective P Λ a n m h v
    rw [polynomialModule_smul, polynomialRightAction_X, disjointBlockRight_mk, coordQ_mk,
      coordQ_mk, coord_mul_blockMap_y P Λ hb ι Φ hΦ hι₂]
  intro p
  induction p using Polynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => intro v; rw [add_smul, map_add, hp, hq, add_smul]
  | monomial d c hp =>
    intro v
    rw [pow_succ, ← mul_assoc, ← (commute_X _).eq, mul_smul, hX, hp]
    exact (mul_smul _ _ _).symm

variable [DecidableEq U]

/-- The candidate basis vectors: the classes of `Φ` of `1 ⊗ e(c)` at a single index. -/
private def basisVec (uc : Σ _ : U, I) : BlockCyclotomicModule P Λ a n m h :=
  mk P Λ a n m h (Φ (Pi.single uc.1 (1 ⊗ₜ e fun _ ↦ uc.2)))

private theorem coordQ_basisVec [Fintype U] (uc : Σ _ : U, I) :
    coordQ P Λ h ι Φ hΦ hι₁ (basisVec P Λ h Φ uc) =
      Pi.basis (fun _ : U ↦ Pi.basisFun (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) I)
        uc := by
  obtain ⟨u, c⟩ := uc
  rw [basisVec, coordQ_mk, Pi.basis_apply, Pi.basisFun_apply]
  funext u' c'
  rw [coord_apply, LinearEquiv.symm_apply_apply]
  by_cases hu : u' = u
  · subst hu
    by_cases hc : c' = c
    · subst hc
      simp [coeffMap_tmul, colourMap_e]
    · simp [coeffMap_tmul, colourMap_e, hc]
  · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu, map_zero, Pi.zero_apply]

include hι₁ hι₂ in
/-- The image of `z ⊗ q(y) e(c)` at a single index `u` is the image of `1 ⊗ e(c)` there,
multiplied on the right by the block element `z` and by `q` of the extra dot. -/
private theorem map_single_tmul_aeval_mul_e (u : U) (z : QuiverHeckeAlgebra P n) (q : k[X])
    (c : I) :
    Φ (Pi.single u (z ⊗ₜ[k] (aeval (y 0) q * e fun _ ↦ c))) =
      Φ (Pi.single u (1 ⊗ₜ e fun _ ↦ c)) * blockMap P a n m h z *
        aeval (y ⟨b, by omega⟩) q := by
  -- Factor `z ⊗ q(y) e(c)` as `(1 ⊗ e(c)) ((z ⊗ 1) (1 ⊗ q(y)))`.
  have hsm : Pi.single u (z ⊗ₜ[k] (aeval (y 0) q * e fun _ ↦ c)) =
      fun u' ↦ Pi.single u ((1 : QuiverHeckeAlgebra P n) ⊗ₜ[k] e fun _ ↦ c) u' *
        (z ⊗ₜ[k] (1 : QuiverHeckeAlgebra P 1) *
          (1 : QuiverHeckeAlgebra P n) ⊗ₜ[k] aeval (y 0) q) := by
    funext u'
    by_cases hu : u' = u
    · subst hu
      rw [Pi.single_eq_same, Pi.single_eq_same, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul,
        (commute_oneStrand _ _).eq]
    · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu, zero_mul]
  rw [hsm, hΦ, map_mul, hι₁, hι₂, ← mul_assoc, ← aeval_algHom_apply, blockMap_y]
  simp only [Fin.val_zero, Nat.add_zero]

include hι₁ hι₂ in
/-- The basis vectors span the partial quotient over the polynomial scalars. -/
private theorem span_basisVec [Finite U] :
    letI := polynomialModule P Λ a n m h hb hab
    ⊤ ≤ Submodule.span (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (Set.range (basisVec P Λ h Φ)) := by
  let _ := polynomialModule P Λ a n m h hb hab
  have := Fintype.ofFinite U
  set S := Submodule.span (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (Set.range (basisVec P Λ h Φ))
  have hsingle : ∀ u x, mk P Λ a n m h (Φ (Pi.single u x)) ∈ S := by
    intro u x
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simpa only [Pi.single_add, map_add] using S.add_mem hx hx'
    | tmul z w =>
      rw [← (oneStrandEquiv P).symm_apply_apply w, oneStrandEquiv_symm_apply,
        TensorProduct.tmul_sum, ← AddMonoidHom.single_apply, map_sum, map_sum, map_sum]
      simp only [AddMonoidHom.single_apply]
      refine S.sum_mem fun c _ ↦ ?_
      set q := oneStrandEquiv P w c
      have hmem := S.smul_mem (q.map (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ))
        (S.smul_mem (C (op (CyclotomicQuiverHeckeAlgebra.mkAlgHom z)))
          (Submodule.subset_span ⟨⟨u, c⟩, rfl⟩))
      rwa [polynomialModule_smul, polynomialModule_smul, polynomialRightAction_C, basisVec,
        rightAction_mkAlgHom_mk, polynomialRightAction_map_algebraMap_mk P Λ a n m h hb hab,
        ← map_single_tmul_aeval_mul_e P h hb ι Φ hΦ hι₁ hι₂] at hmem
  rintro v -
  obtain ⟨r, rfl⟩ := mk_surjective P Λ a n m h v
  rw [← Φ.apply_symm_apply r, ← Finset.univ_sum_single (Φ.symm r), map_sum, map_sum]
  exact S.sum_mem fun u _ ↦ hsingle u _

include hι₁ hι₂ in
omit [DecidableEq U] in
/-- A right `Rₙ ⊗ R₁`-linear decomposition of `Rₘ` over a finite index set, compatible with the
placement of the block and of the extra strand, makes the partial quotient free over the
polynomial scalars. -/
private theorem free_of_decomposition [Finite U] :
    letI := polynomialModule P Λ a n m h hb hab
    Module.Free (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n m h) := by
  have := Fintype.ofFinite U
  classical
  let _ := polynomialModule P Λ a n m h hb hab
  let G : BlockCyclotomicModule P Λ a n m h →ₗ[Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
      (U → I → Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :=
    { toFun := coordQ P Λ h ι Φ hΦ hι₁
      map_add' := map_add _
      map_smul' := coordQ_smul P Λ h hb ι Φ hΦ hι₁ hι₂ hab }
  have hli : LinearIndependent (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (basisVec P Λ h Φ) := by
    refine LinearIndependent.of_comp G ?_
    have hG : G ∘ basisVec P Λ h Φ = Pi.basis fun _ : U ↦
        Pi.basisFun (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) I :=
      _root_.funext (coordQ_basisVec P Λ h ι Φ hΦ hι₁)
    rw [hG]
    exact Module.Basis.linearIndependent _
  exact Module.Free.of_basis
    (Module.Basis.mk hli (span_basisVec P Λ h hb ι Φ hΦ hι₁ hι₂ hab))

end Generic

section Free

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- `K₁`, with the cyclotomic relations on the last `n` of `1 + n` strands, is free over the
polynomial scalars. The strand count is a variable so that it can be `1 + n`, the length of a
concatenation of one strand with `n`. -/
private theorem free_polynomialModule_finalBlock (n m : ℕ) (hm : 1 + n = m) (h : 1 + n ≤ m)
    (hb : 0 + 1 ≤ m) (hab : 1 + n ≤ 0 ∨ 0 + 1 ≤ 1) :
    letI := polynomialModule P Λ 1 n m h hb hab
    Module.Free (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ 1 n m h) := by
  subst hm
  classical
  let cs := permCoxeterSystem (1 + n)
  let ι := (concat P 1 n).comp
    (Algebra.TensorProduct.comm k (QuiverHeckeAlgebra P n) (QuiverHeckeAlgebra P 1)).toAlgHom
  let Φ := (LinearEquiv.piCongrRight fun _ ↦
      (Algebra.TensorProduct.comm k (QuiverHeckeAlgebra P n)
        (QuiverHeckeAlgebra P 1)).toLinearEquiv).trans
    (shuffleConcatEquiv P cs.reducedWord (fun u _ ↦ cs.isReduced_reducedWord u)
      (fun u _ ↦ cs.wordProd_reducedWord u))
  refine free_of_decomposition P Λ h hb ι Φ (fun x c ↦ ?_) (fun z ↦ ?_) (fun w ↦ ?_) hab
  · simp only [Φ, ι, LinearEquiv.trans_apply, shuffleConcatEquiv_apply, AlgHom.comp_apply,
      ← shuffleConcatMap_mul_concat]
    congr 1
    funext u
    exact map_mul (Algebra.TensorProduct.comm k _ _) (x u) c
  · simp [ι]
  · simp [ι]

/-- **The cyclotomic resolution terms are free over polynomial scalars.** Impose the cyclotomic
relations on a block of `n` consecutive strands of `n + 1`, either the first or the last `n`.
The partial quotient is a free module over the polynomial ring over the opposite cyclotomic
algebra `R^Λₙ`, acting on the right through the block, with the variable acting by the dot on
the remaining strand. This applies to both presenting terms `K₀` and `K₁` of cyclotomic
induction (Kang–Kashiwara, §4.3). -/
theorem free_polynomialModule (a n : ℕ) (h : a + n ≤ n + 1) {b : ℕ} (hb : b + 1 ≤ n + 1)
    (hab : a + n ≤ b ∨ b + 1 ≤ a) :
    letI := polynomialModule P Λ a n (n + 1) h hb hab
    Module.Free (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n (n + 1) h) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ n = b ∨ a = 1 ∧ b = 0 := by omega
  · classical
    let cs := permCoxeterSystem (n + 1)
    let Φ := shuffleConcatEquiv P cs.reducedWord (fun u _ ↦ cs.isReduced_reducedWord u)
      (fun u _ ↦ cs.wordProd_reducedWord u)
    refine free_of_decomposition P Λ h hb (concat P n 1) Φ (fun x c ↦ ?_) (fun z ↦ ?_)
      (fun w ↦ ?_) hab
    · simp only [Φ, shuffleConcatEquiv_apply, shuffleConcatMap_mul_concat]
    · simp
    · simp
  · exact free_polynomialModule_finalBlock P Λ n (n + 1) (Nat.add_comm 1 n) h hb hab

end Free

end TauCeti.KLR.BlockCyclotomicModule
