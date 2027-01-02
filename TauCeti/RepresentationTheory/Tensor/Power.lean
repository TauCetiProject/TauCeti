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
import TauCeti.LinearAlgebra.PiTensorProduct.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Map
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
* `Representation.Equiv.tensorPower` is the equivalence of `d`-th tensor powers induced by an
  equivalence of representations.
* `Representation.tensorPowerAddEquiv` identifies the tensor product of the `d`-th and `e`-th
  tensor-power representations with the `(d + e)`-th one.
* `TauCeti.DiagonalTensorPower G M h`: the tensor power `M^{⊗h}` over `ℤ`, with the diagonal
  action of `G`.
* `TauCeti.DiagonalTensorPower.tprod`: the pure tensor `x₀ ⊗ ⋯ ⊗ x_{h-1}`.
* `TauCeti.DiagonalTensorPower.map`: the additive map `M^{⊗h} → N^{⊗h}` applying an additive map
  `M → N` in every factor.
* `TauCeti.DiagonalTensorPower.mapDistribMulActionHom`: the equivariant map `M^{⊗h} → N^{⊗h}`
  applying an equivariant map `M → N` in every factor, with `mapDistribMulActionHom_id` and
  `mapDistribMulActionHom_comp`.
* `TauCeti.DiagonalTensorPower.oneEquiv`: the equivariant identification `M ≃ M^{⊗1}`.
* `TauCeti.DiagonalTensorPower.mulPairing`: concatenation `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`.
* `TauCeti.DiagonalTensorPower.snocPairing`: appending a factor, `M^{⊗h} × M → M^{⊗(h + 1)}`.
* `TauCeti.DiagonalTensorPower.tmulPairing`: the pairing `M × M → M^{⊗2}`, `(x, y) ↦ x ⊗ y`.
* `TauCeti.DiagonalTensorPower.tmulLift`: the additive map `M^{⊗2} → N` attached to a biadditive
  map `M × M → N`.

## Main results

* `Representation.char_tensorPower`: for a free module of any rank over a commutative ring,
  the character of the `d`-th tensor power is the `d`-th power of the character.
* `TauCeti.DiagonalTensorPower.smul_tprod`: the action on `M^{⊗h}` is diagonal on pure tensors.
* `TauCeti.DiagonalTensorPower.addMonoidHom_ext`: additive maps out of `M^{⊗h}` are determined by
  their values on pure tensors.
* `TauCeti.DiagonalTensorPower.nsmul_eq_zero`: an integer killing `M` kills `M^{⊗h}` for `h ≠ 0`.
* `M^{⊗h}` is cyclic for a cyclic group `M` (an instance of `IsAddCyclic`).
* `TauCeti.DiagonalTensorPower.tmulPairing_bijective`: if `m` generates `M`, then `x ↦ m ⊗ x` is a
  bijection `M → M^{⊗2}`.
* `TauCeti.DiagonalTensorPower.map_id`, `TauCeti.DiagonalTensorPower.map_comp`: functoriality of
  `M^{⊗h}` in `M`.
* `TauCeti.DiagonalTensorPower.map_smul_of_equivariant`, `TauCeti.DiagonalTensorPower.map_smul`:
  `f^{⊗h}` is semi-equivariant along maps into the two monoids, or along a map between them, when
  `f` is.
* `TauCeti.DiagonalTensorPower.map_mulPairing`, `TauCeti.DiagonalTensorPower.map_snocPairing`,
  `TauCeti.DiagonalTensorPower.map_tmulPairing`: the pairings are natural in `M`.
* `TauCeti.DiagonalTensorPower.smul_mulPairing`, `TauCeti.DiagonalTensorPower.smul_snocPairing`,
  `TauCeti.DiagonalTensorPower.smul_tmulPairing`: the pairings are equivariant.
* `TauCeti.DiagonalTensorPower.eq_tmulLift`, `TauCeti.DiagonalTensorPower.tmulLift_smul`: the lift
  of a biadditive map to `M^{⊗2}` is unique, and it is equivariant when the map is.
* `TauCeti.DiagonalTensorPower.tmulLift_map`: the lift is natural in the biadditive map.
* `TauCeti.DiagonalTensorPower.mulPairing_oneEquiv`: concatenation with a tensor of length one is
  appending a factor.
* `TauCeti.DiagonalTensorPower.snocPairing_snocPairing`: appending `x` and then `y` is
  concatenation with `x ⊗ y`.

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

/-- Tensor powers commute with restriction along a monoid homomorphism. -/
@[simp]
theorem tensorPower_comp {H : Type*} [Monoid H] (ρ : Representation R G M) (f : H →* G) (d : ℕ) :
    tensorPower (ρ.comp f) d = (ρ.tensorPower d).comp f :=
  MonoidHom.ext fun _ ↦ by simp

/-- An equivalence of representations induces an equivalence of every tensor power. -/
noncomputable def Equiv.tensorPower {N : Type*} [AddCommMonoid N] [Module R N]
    {ρ : Representation R G M} {σ : Representation R G N} (e : ρ.Equiv σ) (d : ℕ) :
    (ρ.tensorPower d).Equiv (σ.tensorPower d) :=
  .piTensorProduct fun _ : Fin d ↦ e

/-- The underlying linear map of the induced equivalence applies the equivalence in every tensor
factor. -/
@[simp]
theorem Equiv.tensorPower_toLinearMap {N : Type*} [AddCommMonoid N] [Module R N]
    {ρ : Representation R G M} {σ : Representation R G N} (e : ρ.Equiv σ) (d : ℕ) :
    (e.tensorPower d).toLinearMap = PiTensorProduct.map fun _ : Fin d ↦ e.toLinearMap :=
  Equiv.piTensorProduct_toLinearMap _

/-- The induced equivalence sends a pure tensor to the tensor of the images. -/
@[simp]
theorem Equiv.tensorPower_apply_tprod {N : Type*} [AddCommMonoid N] [Module R N]
    {ρ : Representation R G M} {σ : Representation R G N} (e : ρ.Equiv σ) (d : ℕ)
    (m : Fin d → M) :
    e.tensorPower d (PiTensorProduct.tprod R m) = PiTensorProduct.tprod R fun i ↦ e (m i) :=
  Equiv.piTensorProduct_apply_tprod _ m

/-- The inverse of the induced equivalence sends a pure tensor to the tensor of the inverse
images. -/
@[simp]
theorem Equiv.tensorPower_symm_apply_tprod {N : Type*} [AddCommMonoid N] [Module R N]
    {ρ : Representation R G M} {σ : Representation R G N} (e : ρ.Equiv σ) (d : ℕ)
    (n : Fin d → N) :
    (e.tensorPower d).symm (PiTensorProduct.tprod R n) =
      PiTensorProduct.tprod R fun i ↦ e.symm (n i) :=
  Equiv.piTensorProduct_symm_apply_tprod _ n

/-- Tensor powers preserve identity equivalences. -/
@[simp]
theorem Equiv.tensorPower_refl {ρ : Representation R G M} (d : ℕ) :
    (Equiv.refl ρ).tensorPower d = .refl (ρ.tensorPower d) :=
  Equiv.piTensorProduct_refl

/-- Tensor powers preserve inverses of equivalences. -/
@[simp]
theorem Equiv.tensorPower_symm {N : Type*} [AddCommMonoid N] [Module R N]
    {ρ : Representation R G M} {σ : Representation R G N} (e : ρ.Equiv σ) (d : ℕ) :
    e.symm.tensorPower d = (e.tensorPower d).symm :=
  Equiv.piTensorProduct_symm _

/-- Tensor powers preserve composition of equivalences. -/
@[simp]
theorem Equiv.tensorPower_trans {N P : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid P]
    [Module R P] {ρ : Representation R G M} {σ : Representation R G N} {τ : Representation R G P}
    (e : ρ.Equiv σ) (f : σ.Equiv τ) (d : ℕ) :
    (e.trans f).tensorPower d = (e.tensorPower d).trans (f.tensorPower d) :=
  Equiv.piTensorProduct_trans _ _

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

/-- If `n` kills `M`, then it kills every positive tensor power of `M`. -/
theorem nsmul_eq_zero {n : ℕ} (hM : ∀ x : M, n • x = 0) (hh : h ≠ 0)
    (t : DiagonalTensorPower G M h) : n • t = 0 := by
  obtain ⟨t, rfl⟩ := (equiv G M h).surjective t
  rw [← map_nsmul, ← natCast_zsmul, PiTensorProduct.smul_eq_zero_of_forall_smul_eq_zero t
    ⟨0, Nat.pos_of_ne_zero hh⟩ fun x ↦ by rw [natCast_zsmul, hM], map_zero]

/-- **Every tensor power of a cyclic group is cyclic**: if `m` generates `M`, then `m ⊗ ⋯ ⊗ m`
generates `M^{⊗h}`. -/
instance [IsAddCyclic M] : IsAddCyclic (DiagonalTensorPower G M h) := by
  obtain ⟨m, hm⟩ := exists_zsmul_surjective M
  refine ⟨tprod fun _ ↦ m, fun t ↦ ?_⟩
  -- the quotient by the multiples of `m ⊗ ⋯ ⊗ m` vanishes on pure tensors
  have H : QuotientAddGroup.mk' (AddSubgroup.zmultiples
      (tprod fun _ ↦ m : DiagonalTensorPower G M h)) = 0 := by
    ext x
    choose n hn using fun i ↦ hm (x i)
    obtain rfl : (fun i ↦ n i • m) = x := funext hn
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨∏ i, n i, ?_⟩)
    rw [← equiv_tprod, ← equiv_tprod, ← map_zsmul, MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
  exact (QuotientAddGroup.eq_zero_iff t).1 (DFunLike.congr_fun H t)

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

/-! ### Functoriality in the module -/

section Map

variable {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N] [DistribMulAction H N]

variable (G H) in
/-- **The tensor power of an additive map**: `f^{⊗h} : M^{⊗h} → N^{⊗h}`,
`x₀ ⊗ ⋯ ⊗ x_{h-1} ↦ f x₀ ⊗ ⋯ ⊗ f x_{h-1}`. The monoids `G` and `H` acting on `M` and `N` are
unrelated; when `f` is semi-equivariant along a map `H → G`, so is `f^{⊗h}`
(`TauCeti.DiagonalTensorPower.map_smul`). -/
noncomputable def map (h : ℕ) (f : M →+ N) :
    DiagonalTensorPower G M h →+ DiagonalTensorPower H N h :=
  (equiv H N h).toAddMonoidHom.comp
    ((PiTensorProduct.map fun _ ↦ f.toIntLinearMap).toAddMonoidHom.comp
      (equiv G M h).symm.toAddMonoidHom)

@[simp]
theorem map_tprod (f : M →+ N) (x : Fin h → M) : map G H h f (tprod x) = tprod (f ∘ x) := by
  simp [map, Function.comp_def]

/-- The tensor power of the identity is the identity. -/
@[simp]
protected theorem map_id : map G G h (AddMonoidHom.id M) = AddMonoidHom.id _ := by
  ext x
  simp

/-- The tensor power of a composite is the composite of the tensor powers. -/
protected theorem map_comp {J : Type*} [Monoid J] {P : Type*} [AddCommGroup P]
    [DistribMulAction J P] (g : N →+ P) (f : M →+ N) :
    map G J h (g.comp f) = (map H J h g).comp (map G H h f) := by
  ext x
  simp [Function.comp_assoc]

/-- The diagonal action of `g` on `M^{⊗h}` is the tensor power of its action on `M`. -/
theorem smul_eq_map (g : G) (t : DiagonalTensorPower G M h) :
    g • t = map G G h (DistribSMul.toAddMonoidHom M g) t := by
  have H : DistribSMul.toAddMonoidHom (DiagonalTensorPower G M h) g =
      map G G h (DistribSMul.toAddMonoidHom M g) := by
    ext x
    simp [Function.comp_def, Pi.smul_def]
  exact DFunLike.congr_fun H t

/-- **The tensor power of an equivariant map is equivariant**: if `f (φ s • x) = ψ s • f x` for
maps `φ : S → G` and `ψ : S → H`, then `f^{⊗h} (φ s • t) = ψ s • f^{⊗h} t`. -/
theorem map_smul_of_equivariant {S : Type*} {φ : S → G} {ψ : S → H} {f : M →+ N}
    (hf : ∀ (s : S) (x : M), f (φ s • x) = ψ s • f x) (s : S) (t : DiagonalTensorPower G M h) :
    map G H h f (φ s • t) = ψ s • map G H h f t := by
  have hcomp : f.comp (DistribSMul.toAddMonoidHom M (φ s)) =
      (DistribSMul.toAddMonoidHom N (ψ s)).comp f := AddMonoidHom.ext (hf s)
  rw [smul_eq_map, smul_eq_map, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← DiagonalTensorPower.map_comp, ← DiagonalTensorPower.map_comp, hcomp]

/-- **The tensor power of a semi-equivariant map is semi-equivariant**: if `f (φ y • x) = y • f x`
for a map `φ : H → G`, then `f^{⊗h} (φ y • t) = y • f^{⊗h} t`. -/
protected theorem map_smul (φ : H → G) (f : M →+ N) (hf : ∀ (y : H) (x : M), f (φ y • x) = y • f x)
    (y : H) (t : DiagonalTensorPower G M h) :
    map G H h f (φ y • t) = y • map G H h f t :=
  map_smul_of_equivariant (ψ := id) hf y t

/-- The tensor power of a surjective map is surjective. -/
protected theorem map_surjective {f : M →+ N} (hf : Function.Surjective f) :
    Function.Surjective (map G H h f) :=
  (equiv H N h).surjective.comp <| (TauCeti.PiTensorProduct.map_surjective
    (f := fun _ : Fin h ↦ f.toIntLinearMap) fun _ ↦ hf).comp (equiv G M h).symm.surjective

/-- The identification `M ≃ M^{⊗1}` is natural in `M`. -/
theorem map_oneEquiv (f : M →+ N) (x : M) :
    map G H 1 f (oneEquiv G M x) = oneEquiv H N (f x) := by
  simp [Function.comp_def]

end Map

section Equivariant

variable {N : Type*} [AddCommGroup N] [DistribMulAction G N]

variable (h) in
/-- **The tensor power of an equivariant map, as an equivariant map**: for `f : M →+[G] N`, the map
`f^{⊗h} : M^{⊗h} →+[G] N^{⊗h}` for the diagonal actions, with underlying map `map G G h f`. -/
noncomputable def mapDistribMulActionHom (f : M →+[G] N) :
    DiagonalTensorPower G M h →+[G] DiagonalTensorPower G N h where
  toAddMonoidHom := map G G h f
  map_smul' := map_smul_of_equivariant (φ := id) (ψ := id) (map_smul f)

@[simp]
theorem mapDistribMulActionHom_apply (f : M →+[G] N) (t : DiagonalTensorPower G M h) :
    mapDistribMulActionHom h f t = map G G h f t :=
  (rfl)

/-- The underlying additive map of `mapDistribMulActionHom h f` is `map G G h f`. -/
@[simp]
theorem toAddMonoidHom_mapDistribMulActionHom (f : M →+[G] N) :
    (mapDistribMulActionHom h f).toAddMonoidHom = map G G h f :=
  (rfl)

/-- The equivariant tensor power of the identity is the identity. -/
@[simp]
theorem mapDistribMulActionHom_id :
    mapDistribMulActionHom h (DistribMulActionHom.id G : M →+[G] M) = DistribMulActionHom.id G :=
  DistribMulActionHom.ext fun t ↦ DFunLike.congr_fun (DiagonalTensorPower.map_id (G := G)) t

/-- The equivariant tensor power of a composite is the composite of the equivariant tensor
powers. -/
theorem mapDistribMulActionHom_comp {P : Type*} [AddCommGroup P] [DistribMulAction G P]
    (g : N →+[G] P) (f : M →+[G] N) :
    mapDistribMulActionHom h (g.comp f) =
      (mapDistribMulActionHom h g).comp (mapDistribMulActionHom h f) :=
  DistribMulActionHom.ext fun t ↦
    DFunLike.congr_fun (DiagonalTensorPower.map_comp (G := G) (H := G) (J := G) (h := h)
      g.toAddMonoidHom f.toAddMonoidHom) t

end Equivariant

/-! ### Concatenation pairings -/

section Pairings

variable {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N] [DistribMulAction H N]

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

/-- **Concatenation is natural in the module**: `f^{⊗(i + j)} (s ⊗ t) = f^{⊗i} s ⊗ f^{⊗j} t`. -/
theorem map_mulPairing (f : M →+ N) {i j : ℕ} (s : DiagonalTensorPower G M i)
    (t : DiagonalTensorPower G M j) :
    map G H (i + j) f (mulPairing G M i j s t) =
      mulPairing H N i j (map G H i f s) (map G H j f t) :=
  -- concatenation is `TensorPower.mulEquiv`, which commutes with applying `f` in every factor
  (LinearMap.congr_fun (TauCeti.TensorPower.mulEquiv_comp_map_const i j f.toIntLinearMap)
    (s ⊗ₜ t)).symm

/-- **Concatenation is equivariant** for the diagonal actions. -/
theorem smul_mulPairing {i j : ℕ} (g : G) (s : DiagonalTensorPower G M i)
    (t : DiagonalTensorPower G M j) :
    mulPairing G M i j (g • s) (g • t) = g • mulPairing G M i j s t := by
  rw [smul_eq_map, smul_eq_map, smul_eq_map, map_mulPairing]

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

/-- Appending a factor is natural in the module: `f^{⊗(h + 1)} (t ⊗ x) = f^{⊗h} t ⊗ f x`. -/
@[simp]
theorem map_snocPairing (f : M →+ N) (t : DiagonalTensorPower G M h) (x : M) :
    map G H (h + 1) f (snocPairing G M h t x) = snocPairing H N h (map G H h f t) (f x) := by
  rw [← mulPairing_oneEquiv, map_mulPairing, map_oneEquiv, mulPairing_oneEquiv]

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

/-- The tensor product of two factors is natural in the module: `f^{⊗2} (x ⊗ y) = f x ⊗ f y`. -/
theorem map_tmulPairing (f : M →+ N) (x y : M) :
    map G H 2 f (tmulPairing G M x y) = tmulPairing H N (f x) (f y) := by
  rw [tmulPairing_apply, map_tprod, tmulPairing_apply]
  exact congrArg tprod (FinVec.map_eq f ![x, y]).symm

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

/-- **The lift of a biadditive map is natural**: if `f' : N → N'` carries a biadditive map
`b : M × M → N` to `b' : M' × M' → N'` along `f : M → M'`, then
`tmulLift b' (f^{⊗2} t) = f' (tmulLift b t)`. -/
theorem tmulLift_map {H : Type*} [Monoid H] {M' N' : Type*} [AddCommGroup M']
    [DistribMulAction H M'] [AddCommGroup N'] {b : M →+ M →+ N} {b' : M' →+ M' →+ N'}
    {f : M →+ M'} {f' : N →+ N'} (hb : ∀ x y, b' (f x) (f y) = f' (b x y))
    (t : DiagonalTensorPower G M 2) :
    tmulLift b' (map G H 2 f t) = f' (tmulLift b t) := by
  have h : (tmulLift b').comp (map G H 2 f) = f'.comp (tmulLift b) := by
    ext x
    simp [hb]
  exact DFunLike.congr_fun h t

/-- **The lift of an equivariant biadditive map is equivariant** for the diagonal action. -/
theorem tmulLift_smul [DistribMulAction G N] {f : M →+ M →+ N}
    (hf : ∀ (g : G) (x y : M), f (g • x) (g • y) = g • f x y) (g : G)
    (t : DiagonalTensorPower G M 2) : tmulLift f (g • t) = g • tmulLift f t := by
  rw [smul_eq_map]
  exact tmulLift_map (f' := DistribSMul.toAddMonoidHom N g) (hf g) t

/-- **The tensor square of a cyclic group is cyclic**: if `m` generates `M`, then `x ↦ m ⊗ x` is a
bijection from `M` onto `M^{⊗2}`. -/
theorem tmulPairing_bijective {m : M} (hm : ∀ x, x ∈ AddSubgroup.zmultiples m) :
    Function.Bijective (tmulPairing G M m) := by
  -- the inverse is the lift of the multiplication of the ring `ℤ/n ≃ M`, `1 ↦ m`
  let e := zmodAddEquivOfGenerator hm rfl
  let μ : M →+ M →+ M :=
    ((AddMonoidHom.mul.compr₂ e.toAddMonoidHom).comp e.symm.toAddMonoidHom).compl₂
      e.symm.toAddMonoidHom
  have hμ (k : ℤ) (y : M) : μ (k • m) y = k • y := by
    rw [map_zsmul, smul_apply]
    simp [μ, e]
  refine Function.bijective_iff_has_inverse.2 ⟨tmulLift μ, fun y ↦ ?_, fun t ↦ ?_⟩
  · simpa using hμ 1 y
  · refine DFunLike.congr_fun (f := (tmulPairing G M m).comp (tmulLift μ)) (g := .id _) ?_ t
    ext x
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hm (x 0))
    calc tmulPairing G M m (tmulLift μ (tprod x))
        = tmulPairing G M m (k • x 1) := by rw [tmulLift_tprod, ← hk, hμ]
      _ = tmulPairing G M (x 0) (x 1) := by simp only [← hk, map_zsmul, smul_apply]
      _ = tprod x := by
        rw [tmulPairing_apply]
        exact congrArg tprod (FinVec.etaExpand_eq x)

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

end DiagonalTensorPower

end TauCeti
