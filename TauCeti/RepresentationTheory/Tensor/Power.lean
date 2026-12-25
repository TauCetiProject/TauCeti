/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import TauCeti.LinearAlgebra.TensorPower.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Trace
import TauCeti.LinearAlgebra.TensorSquare

/-!
# Tensor powers of representations

This file equips the tensor power of a representation with its diagonal action. The action on a
pure tensor applies the original action in every factor. Concatenation of tensor factors is an
equivalence of representations.

For an abelian group `M` on which a monoid `G` acts by additive maps, the type synonym
`TauCeti.DiagonalTensorPower G M h` of `⨂[ℤ]^h M` carries this diagonal action as a scalar action,
`g • (x₀ ⊗ ⋯ ⊗ x_{h-1}) = g • x₀ ⊗ ⋯ ⊗ g • x_{h-1}`; on `⨂[ℤ]^h M` itself a scalar action is the
action through the base ring. The synonym records `G`, so that `ℕ` and `ℤ` keep acting on it
through its additive group. For `M = μₙ`, the `n`-th roots of unity in a separable closure of a
field, this is the Galois module `μₙ^{⊗h}`. Concatenation of tensors is equivariant, and gives
the coefficient pairings along which cup products into tensor powers are taken.

## Main definitions

* `Representation.tensorPower` is the diagonal action on `⨂[R]^d M`.
* `FDRep.tensorPower` is its bundled finite-dimensional form.
* `Representation.tensorPowerAddEquiv` identifies the tensor product of the `d`-th and `e`-th
  tensor-power representations with the `(d + e)`-th one.
* `TauCeti.DiagonalTensorPower G M h`: the tensor power `M^{⊗h}` over `ℤ`, with the diagonal
  action of `G`.
* `TauCeti.DiagonalTensorPower.tprod`: the pure tensor `x₀ ⊗ ⋯ ⊗ x_{h-1}`.
* `TauCeti.DiagonalTensorPower.oneEquiv`: the equivariant identification `M ≃ M^{⊗1}`.
* `TauCeti.DiagonalTensorPower.mulPairing`: concatenation `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`.
* `TauCeti.DiagonalTensorPower.snocPairing`: appending a factor, `M^{⊗h} × M → M^{⊗(h + 1)}`.
* `TauCeti.DiagonalTensorPower.tmulPairing`: the pairing `M × M → M^{⊗2}`, `(x, y) ↦ x ⊗ y`.
* `TauCeti.DiagonalTensorPower.tmulLift`: the additive map `M^{⊗2} → N` attached to a biadditive
  map `M × M → N`.
* `TauCeti.DiagonalTensorPower.map`: the tensor power `M^{⊗h} → N^{⊗h}` of an additive map.

## Main results

* `Representation.char_tensorPower`: for a free module of any rank over a commutative ring,
  the character of the `d`-th tensor power is the `d`-th power of the character.
* `TauCeti.DiagonalTensorPower.smul_tprod`: the action on `M^{⊗h}` is diagonal on pure tensors.
* `TauCeti.DiagonalTensorPower.addMonoidHom_ext`: additive maps out of `M^{⊗h}` are determined by
  their values on pure tensors.
* `TauCeti.DiagonalTensorPower.smul_mulPairing`, `TauCeti.DiagonalTensorPower.smul_snocPairing`,
  `TauCeti.DiagonalTensorPower.smul_tmulPairing`: the pairings are equivariant.
* `TauCeti.DiagonalTensorPower.eq_tmulLift`, `TauCeti.DiagonalTensorPower.tmulLift_smul`: the lift
  of a biadditive map to `M^{⊗2}` is unique, and it is equivariant when the map is.
* `TauCeti.DiagonalTensorPower.mulPairing_oneEquiv`: concatenation with a tensor of length one is
  appending a factor.
* `TauCeti.DiagonalTensorPower.snocPairing_snocPairing`: appending `x` and then `y` is
  concatenation with `x ⊗ y`.
* `TauCeti.DiagonalTensorPower.map_id`, `TauCeti.DiagonalTensorPower.map_comp`: tensor powers of
  maps are functorial.
* `TauCeti.DiagonalTensorPower.map_smul_of_equivariant`,
  `TauCeti.DiagonalTensorPower.map_snocPairing`: the tensor power of an equivariant map is
  equivariant, and tensor powers of maps commute with appending a factor.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I, §2.2, for tensor products of
  `G`-modules with the diagonal action.
-/

public section

open scoped TensorProduct

universe u v w

variable {R : Type u} {G : Type v} {M : Type w}

namespace Representation

section CommSemiring

variable [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]

/-- The diagonal action of `G` on the `d`-fold tensor power of a representation: the tensor
product `Representation.piTensorProduct` of `d` copies of `ρ`. -/
noncomputable def tensorPower (ρ : Representation R G M) (d : ℕ) :
    Representation R G (⨂[R]^d M) :=
  piTensorProduct fun _ : Fin d => ρ

/-- The tensor-power action applies the original action in every tensor factor. -/
@[simp]
theorem tensorPower_apply (ρ : Representation R G M) (d : ℕ) (g : G) :
    ρ.tensorPower d g = PiTensorProduct.map fun _ : Fin d => ρ g :=
  piTensorProduct_apply _ g

/-- The action on the zero-fold tensor power is the identity.

This is intentionally not a simp lemma: `tensorPower_apply` followed by
`TauCeti.PiTensorProduct.map_of_isEmpty` already performs this simplification. -/
theorem tensorPower_zero_apply (ρ : Representation R G M) (g : G) :
    ρ.tensorPower 0 g = LinearMap.id := by
  simp

/-- Splitting the factors gives an equivalence from the tensor product of two tensor-power
representations to the tensor power indexed by their sum. -/
noncomputable def tensorPowerAddEquiv (ρ : Representation R G M) (d e : ℕ) :
    ((ρ.tensorPower d).tprod (ρ.tensorPower e)).Equiv (ρ.tensorPower (d + e)) :=
  .mk TensorPower.mulEquiv fun g => by
    simpa only [tprod_apply, tensorPower_apply] using
      TauCeti.TensorPower.mulEquiv_comp_map_const d e (ρ g)

end CommSemiring

section CommRing

variable [CommRing R] [Monoid G] [AddCommGroup M] [Module R M] [Module.Free R M]

/-- The character of the diagonal action on the `d`-fold tensor power is the `d`-th power of
the character. In infinite rank this is zero for `d > 0` and `1` for `d = 0`. -/
@[simp]
theorem char_tensorPower (ρ : Representation R G M) (d : ℕ) (g : G) :
    (ρ.tensorPower d).character g = (ρ.character g) ^ d := by
  simp [character, LinearMap.trace_piTensorProduct_map]

end CommRing

end Representation

namespace FDRep

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- The diagonal action on the `n`-fold tensor power of a finite-dimensional representation.
The zero-fold power is one-dimensional, including when the original representation is zero. -/
noncomputable def tensorPower (V : FDRep k G) (n : ℕ) : FDRep k G :=
  FDRep.of (Representation.tensorPower V.ρ n)

/-- The bundled tensor power is the unbundled tensor-power action, bundled.
Together with `FDRep.of_ρ'`, this recovers the action without unfolding `tensorPower`. -/
theorem tensorPower_def (V : FDRep k G) (n : ℕ) :
    V.tensorPower n = FDRep.of (Representation.tensorPower V.ρ n) :=
  (rfl)

/-- The character of the bundled tensor power is the corresponding power of the character. -/
@[simp]
theorem char_tensorPower (V : FDRep k G) (n : ℕ) (g : G) :
    (V.tensorPower n).character g = V.character g ^ n := by
  rw [tensorPower_def, character_of, Representation.char_tensorPower, character_ρ]

end FDRep

namespace TauCeti

open TensorProduct

variable (G M) [Monoid G] [AddCommGroup M] [DistribMulAction G M]

/-- **The tensor power `M^{⊗h}` with the diagonal action**: the `h`-th tensor power `⨂[ℤ]^h M`
of an abelian group `M` with an action of a monoid `G`, on which `G` acts diagonally,
`g • (x₀ ⊗ ⋯ ⊗ x_{h-1}) = g • x₀ ⊗ ⋯ ⊗ g • x_{h-1}` (`TauCeti.DiagonalTensorPower.smul_tprod`).
It is the module `Representation.asModule` of the tensor-power representation
`Representation.tensorPower`. It is a type synonym because on `⨂[ℤ]^h M` itself a scalar action is
the action through the base ring, and it records `G` so that the diagonal action is an instance
only for `G`: the scalar actions of `ℕ` and `ℤ` on `DiagonalTensorPower G M h` are those of its
additive group. -/
def DiagonalTensorPower (h : ℕ) : Type w :=
  (Representation.tensorPower (DistribMulAction.toModuleEnd ℤ (S := G) M) h).asModule

namespace DiagonalTensorPower

variable (h : ℕ)

instance : AddCommGroup (DiagonalTensorPower G M h) :=
  inferInstanceAs (AddCommGroup (⨂[ℤ]^h M))

/-- The identification of the tensor power `⨂[ℤ]^h M` with `DiagonalTensorPower G M h`. -/
def equiv : (⨂[ℤ]^h M) ≃+ DiagonalTensorPower G M h := AddEquiv.refl _

variable {G M h}

/-- The pure tensor `x₀ ⊗ ⋯ ⊗ x_{h-1}` of `M^{⊗h}`. -/
def tprod (x : Fin h → M) : DiagonalTensorPower G M h :=
  equiv G M h (PiTensorProduct.tprod ℤ x)

@[simp]
theorem equiv_tprod (x : Fin h → M) : equiv G M h (PiTensorProduct.tprod ℤ x) = tprod x := (rfl)

@[simp]
theorem equiv_symm_tprod (x : Fin h → M) :
    (equiv G M h).symm (tprod x) = PiTensorProduct.tprod ℤ x :=
  (rfl)

/-- **Additive maps out of `M^{⊗h}` are determined by their values on pure tensors.** -/
@[ext]
theorem addMonoidHom_ext {N : Type*} [AddCommGroup N] {φ ψ : DiagonalTensorPower G M h →+ N}
    (H : ∀ x, φ (tprod x) = ψ (tprod x)) : φ = ψ := by
  have hφψ : (φ.comp (equiv G M h).toAddMonoidHom).toIntLinearMap =
      (ψ.comp (equiv G M h).toAddMonoidHom).toIntLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext H)
  ext t
  obtain ⟨t, rfl⟩ := (equiv G M h).surjective t
  exact LinearMap.congr_fun hφψ t

/-! ### The diagonal action -/

section Action

/-- **The diagonal action** of `G` on the tensor power `M^{⊗h}`: the tensor-power representation
`Representation.tensorPower` of the action on `M`. -/
noncomputable instance : DistribMulAction G (DiagonalTensorPower G M h) :=
  -- the body of `DiagonalTensorPower` is not exposed, so the action is transported with
  -- `inferInstanceAs` rather than given directly by `DistribMulAction.compHom`
  letI : DistribMulAction G (⨂[ℤ]^h M) := DistribMulAction.compHom (⨂[ℤ]^h M)
    (Representation.tensorPower (DistribMulAction.toModuleEnd ℤ M) h)
  inferInstanceAs (DistribMulAction G (⨂[ℤ]^h M))

/-- The action of `g` on `M^{⊗h}` is `PiTensorProduct.map` of its action on every factor. -/
theorem smul_def (g : G) (t : DiagonalTensorPower G M h) :
    g • t = equiv G M h (PiTensorProduct.map (fun _ ↦ DistribMulAction.toModuleEnd ℤ M g)
      ((equiv G M h).symm t)) := by
  rw [← Representation.tensorPower_apply]
  -- the instance is `DistribMulAction.compHom` of the tensor-power representation
  rfl

/-- **The action on `M^{⊗h}` is diagonal**: `g • (x₀ ⊗ ⋯ ⊗ x_{h-1}) = g • x₀ ⊗ ⋯ ⊗ g • x_{h-1}`. -/
@[simp]
theorem smul_tprod (g : G) (x : Fin h → M) :
    g • (tprod x : DiagonalTensorPower G M h) = tprod (g • x) := by
  simp [smul_def, ← equiv_tprod, Pi.smul_def]

/-- **The empty tensor `1 ∈ M^{⊗0} = ℤ` is invariant.** -/
theorem smul_tprod_elim0 (g : G) :
    g • (tprod Fin.elim0 : DiagonalTensorPower G M 0) = tprod Fin.elim0 := by
  rw [smul_tprod]
  exact congrArg tprod (Subsingleton.elim _ _)

variable (G M) in
/-- **The first tensor power is the module itself**: the identification `M ≃ M^{⊗1}` sending `x`
to the pure tensor of length one with entry `x` (`TauCeti.TensorPower.oneEquiv`). -/
noncomputable def oneEquiv : M ≃+ DiagonalTensorPower G M 1 :=
  (TauCeti.TensorPower.oneEquiv ℤ M).symm.toAddEquiv.trans (equiv G M 1)

@[simp]
theorem oneEquiv_apply (x : M) : oneEquiv G M x = tprod fun _ ↦ x := by
  rw [oneEquiv, AddEquiv.trans_apply]
  exact congrArg (equiv G M 1) (TauCeti.TensorPower.oneEquiv_symm_apply ℤ M x)

@[simp]
theorem oneEquiv_symm_tprod (x : Fin 1 → M) : (oneEquiv G M).symm (tprod x) = x 0 := by
  rw [AddEquiv.symm_apply_eq, oneEquiv_apply]
  exact congrArg tprod (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])

/-- **The identification `M ≃ M^{⊗1}` is equivariant.** -/
theorem oneEquiv_smul (g : G) (x : M) : oneEquiv G M (g • x) = g • oneEquiv G M x := by
  rw [oneEquiv_apply, oneEquiv_apply, smul_tprod]
  -- `g • fun _ ↦ x` is `fun _ ↦ g • x` by definition of the pointwise action
  rfl

end Action

/-! ### Concatenation pairings -/

section Pairings

variable (G M) in
/-- **Concatenation of tensors**, `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`,
`(x₀ ⊗ ⋯ ⊗ x_{i-1}, y₀ ⊗ ⋯ ⊗ y_{j-1}) ↦ x₀ ⊗ ⋯ ⊗ x_{i-1} ⊗ y₀ ⊗ ⋯ ⊗ y_{j-1}`: the graded
multiplication of the tensor algebra. -/
noncomputable def mulPairing (i j : ℕ) :
    DiagonalTensorPower G M i →+ DiagonalTensorPower G M j →+ DiagonalTensorPower G M (i + j) :=
  LinearMap.toAddMonoidHom'.comp
    ((TensorProduct.mk ℤ (⨂[ℤ]^i M) (⨂[ℤ]^j M)).compr₂
      TensorPower.mulEquiv.toLinearMap).toAddMonoidHom

/-- Concatenation in `DiagonalTensorPower G M` is the concatenation `TensorPower.mulEquiv` of the
underlying tensor powers. -/
theorem mulPairing_equiv {i j : ℕ} (s : ⨂[ℤ]^i M) (t : ⨂[ℤ]^j M) :
    mulPairing G M i j (equiv G M i s) (equiv G M j t) =
      equiv G M (i + j) (TensorPower.mulEquiv (s ⊗ₜ t)) :=
  (rfl)

@[simp]
theorem mulPairing_tprod_tprod {i j : ℕ} (x : Fin i → M) (y : Fin j → M) :
    mulPairing G M i j (tprod x) (tprod y) = tprod (Fin.append x y) :=
  TensorPower.tprod_mul_tprod ℤ x y

/-- **Concatenation is equivariant** for the diagonal actions. -/
theorem smul_mulPairing {i j : ℕ} (g : G) (s : DiagonalTensorPower G M i)
    (t : DiagonalTensorPower G M j) :
    mulPairing G M i j (g • s) (g • t) = g • mulPairing G M i j s t := by
  -- concatenation is `TensorPower.mulEquiv`, which commutes with applying the action of `g` in
  -- every factor
  rw [smul_def, smul_def, smul_def]
  exact LinearMap.congr_fun (TauCeti.TensorPower.mulEquiv_comp_map_const i j
    (DistribMulAction.toModuleEnd ℤ M g)) (s ⊗ₜ t)

variable (G M) in
/-- **Appending a factor**, `M^{⊗h} × M → M^{⊗(h + 1)}`,
`(x₀ ⊗ ⋯ ⊗ x_{h-1}, y) ↦ x₀ ⊗ ⋯ ⊗ x_{h-1} ⊗ y`: the equivalence
`TauCeti.TensorPower.succEquiv` appending a last factor. -/
noncomputable def snocPairing (h : ℕ) :
    DiagonalTensorPower G M h →+ M →+ DiagonalTensorPower G M (h + 1) :=
  LinearMap.toAddMonoidHom'.comp ((TensorProduct.mk ℤ (⨂[ℤ]^h M) M).compr₂
    (TauCeti.TensorPower.succEquiv ℤ M h).toLinearMap).toAddMonoidHom

@[simp]
theorem snocPairing_tprod (x : Fin h → M) (y : M) :
    snocPairing G M h (tprod x) y = tprod (Fin.snoc x y) :=
  TauCeti.TensorPower.succEquiv_tprod_tmul ℤ M h x y

/-- **Concatenation with a tensor of length one is appending a factor**:
`t ⊗ y = snocPairing t y` for `y ∈ M = M^{⊗1}`. -/
theorem mulPairing_oneEquiv (t : DiagonalTensorPower G M h) (y : M) :
    mulPairing G M h 1 t (oneEquiv G M y) = snocPairing G M h t y := by
  rw [← AddMonoidHom.flip_apply, ← AddMonoidHom.flip_apply (snocPairing G M h)]
  congr 1
  ext x
  rw [AddMonoidHom.flip_apply, AddMonoidHom.flip_apply, oneEquiv_apply, mulPairing_tprod_tprod,
    snocPairing_tprod, Fin.append_right_eq_snoc]

/-- **Appending a factor is equivariant** for the diagonal actions. -/
theorem smul_snocPairing (g : G) (t : DiagonalTensorPower G M h) (y : M) :
    snocPairing G M h (g • t) (g • y) = g • snocPairing G M h t y := by
  rw [← mulPairing_oneEquiv, oneEquiv_smul, smul_mulPairing, mulPairing_oneEquiv]

variable (G M) in
/-- **The tensor product of two factors**, `M × M → M^{⊗2}`, `(x, y) ↦ x ⊗ y`. -/
noncomputable def tmulPairing : M →+ M →+ DiagonalTensorPower G M 2 :=
  (snocPairing G M 1).comp
    ((equiv G M 1).toAddMonoidHom.comp (TauCeti.TensorPower.oneEquiv ℤ M).symm.toAddMonoidHom)

@[simp]
theorem tmulPairing_apply (x y : M) : tmulPairing G M x y = tprod ![x, y] := by
  simp [tmulPairing, equiv_tprod, ← Matrix.vec_single_eq_const]

/-- **The tensor product of two factors is equivariant** for the diagonal action. -/
theorem smul_tmulPairing (g : G) (x y : M) :
    tmulPairing G M (g • x) (g • y) = g • tmulPairing G M x y := by
  rw [tmulPairing_apply, tmulPairing_apply, smul_tprod, Matrix.smul_vec2]

section Lift

variable {N : Type*} [AddCommGroup N]

/-- **The lift of a biadditive map to the tensor square**: the additive map `M^{⊗2} → N`,
`x ⊗ y ↦ f x y`, attached to a biadditive map `f : M × M → N`. -/
noncomputable def tmulLift (f : M →+ M →+ N) : DiagonalTensorPower G M 2 →+ N :=
  (TensorProduct.liftAddHom f fun r x y ↦ by simp).comp
    ((equiv G M 2).symm.trans
      (tensorProductEquivTensorSquare ℤ M).symm.toAddEquiv).toAddMonoidHom

@[simp]
theorem tmulLift_tprod (f : M →+ M →+ N) (x : Fin 2 → M) :
    tmulLift f (tprod x : DiagonalTensorPower G M 2) = f (x 0) (x 1) := by
  simp [tmulLift]

/-- **Uniqueness of the lift**: an additive map on `M^{⊗2}` sending every `x ⊗ y` to `f x y` is
`tmulLift f`. -/
theorem eq_tmulLift {f : M →+ M →+ N} {φ : DiagonalTensorPower G M 2 →+ N}
    (hφ : ∀ x y, φ (tprod ![x, y]) = f x y) : φ = tmulLift f := by
  ext x
  rw [tmulLift_tprod, ← hφ]
  exact congrArg (φ <| tprod ·) (FinVec.etaExpand_eq x).symm

/-- **The lift of an equivariant biadditive map is equivariant** for the diagonal action. -/
theorem tmulLift_smul [DistribMulAction G N] {f : M →+ M →+ N}
    (hf : ∀ (g : G) (x y : M), f (g • x) (g • y) = g • f x y) (g : G)
    (t : DiagonalTensorPower G M 2) : tmulLift f (g • t) = g • tmulLift f t := by
  have h : (tmulLift f).comp (DistribSMul.toAddMonoidHom (DiagonalTensorPower G M 2) g) =
      (DistribSMul.toAddMonoidHom N g).comp (tmulLift f) := by
    ext x
    simp [hf]
  exact DFunLike.congr_fun h t

end Lift

/-- **Appending two factors one at a time is concatenation with their tensor product**:
`(t ⊗ x) ⊗ y = t ⊗ (x ⊗ y)` in `M^{⊗(h + 2)}`. This is the coefficient identity behind the
associativity of the corresponding cup products. -/
theorem snocPairing_snocPairing (t : DiagonalTensorPower G M h) (x y : M) :
    snocPairing G M (h + 1) (snocPairing G M h t x) y =
      mulPairing G M h 2 t (tmulPairing G M x y) := by
  have hmaps : ((snocPairing G M (h + 1)).flip y).comp ((snocPairing G M h).flip x) =
      ((mulPairing G M h 2).flip (tmulPairing G M x y)) := by
    ext z
    have hz : Fin.append z ![x, y] =
        Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) z x) y := by
      rw [← Matrix.Fin.snoc_vecEmpty, ← Matrix.Fin.snoc_vecCons, Matrix.vec_single_eq_const,
        Fin.append_snoc, Fin.append_right_eq_snoc]
    simp [hz]
  exact DFunLike.congr_fun hmaps t

end Pairings

section Map

variable {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N] [DistribMulAction H N]

variable (G H) in
/-- **The tensor power of an additive map**, `M^{⊗h} → N^{⊗h}`,
`x₀ ⊗ ⋯ ⊗ x_{h-1} ↦ f x₀ ⊗ ⋯ ⊗ f x_{h-1}`: the map `PiTensorProduct.map` in every factor. It
does not involve the actions; it is equivariant when `f` is
(`TauCeti.DiagonalTensorPower.map_smul_of_equivariant`). -/
noncomputable def map (f : M →+ N) : DiagonalTensorPower G M h →+ DiagonalTensorPower H N h :=
  (equiv H N h).toAddMonoidHom.comp <|
    (PiTensorProduct.map fun _ ↦ f.toIntLinearMap).toAddMonoidHom.comp
      (equiv G M h).symm.toAddMonoidHom

@[simp]
theorem map_tprod (f : M →+ N) (x : Fin h → M) :
    map G H f (tprod x) = tprod fun i ↦ f (x i) := by
  simp [map]

/-- **The tensor power of an equivariant map is equivariant**: if `f (φ s • x) = ψ s • f x` for
monoid homomorphisms `φ : S →* G` and `ψ : S →* H`, then the same holds for the tensor power
`map G H f` of `f`. -/
theorem map_smul_of_equivariant {S : Type*} [Monoid S] {φ : S →* G} {ψ : S →* H} {f : M →+ N}
    (hf : ∀ (s : S) (x : M), f (φ s • x) = ψ s • f x) (s : S) (t : DiagonalTensorPower G M h) :
    map G H f (φ s • t) = ψ s • map G H f t := by
  have hcomp : (map G H f).comp (DistribSMul.toAddMonoidHom (DiagonalTensorPower G M h) (φ s)) =
      (DistribSMul.toAddMonoidHom (DiagonalTensorPower H N h) (ψ s)).comp (map G H f) := by
    ext x
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, smul_tprod, map_tprod]
    exact congrArg tprod (funext fun i ↦ hf s (x i))
  exact DFunLike.congr_fun hcomp t

/-- **The tensor power of a map commutes with appending a factor**:
`f^{⊗(h+1)} (t ⊗ y) = f^{⊗h} t ⊗ f y`. -/
@[simp]
theorem map_snocPairing (f : M →+ N) (t : DiagonalTensorPower G M h) (y : M) :
    map G H f (snocPairing G M h t y) = snocPairing H N h (map G H f t) (f y) := by
  have hcomp : (map G H f).comp ((snocPairing G M h).flip y) =
      ((snocPairing H N h).flip (f y)).comp (map G H f) := by
    ext x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, snocPairing_tprod, map_tprod]
    exact congrArg tprod (Fin.comp_snoc f x y)
  exact DFunLike.congr_fun hcomp t

/-- The tensor power of the identity is the identity. -/
@[simp]
theorem map_id : map G G (AddMonoidHom.id M) = AddMonoidHom.id (DiagonalTensorPower G M h) := by
  ext x
  simp

/-- **Tensor powers of maps compose**: `g^{⊗h} ∘ f^{⊗h} = (g ∘ f)^{⊗h}`. -/
@[simp]
theorem map_comp {I : Type*} [Monoid I] {P : Type*} [AddCommGroup P] [DistribMulAction I P]
    (g : N →+ P) (f : M →+ N) :
    (map H I g).comp (map G H f : DiagonalTensorPower G M h →+ DiagonalTensorPower H N h) =
      map G I (g.comp f) := by
  ext x
  simp

end Map

end DiagonalTensorPower

end TauCeti
