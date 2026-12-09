/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.RingTheory.SeparabilityIdempotent
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Centralizers of separable algebras and reduction modulo an ideal

Let `ι : A →ₐ[R] B` be a homomorphism of `R`-algebras. An element `t = ∑ᵢ xᵢ ⊗ yᵢ` of
`A ⊗[R] A` acts `R`-linearly on `B` by `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ`
(`AlgHom.mulLeftRightTensor`). When `e` is a separability idempotent
(`TauCeti.IsSeparabilityIdempotent`), so that `∑ᵢ xᵢ yᵢ = 1` and `(a ⊗ 1) e = e (1 ⊗ a)`, the map
`b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` is an `R`-linear projection of `B` onto the centralizer of `ι(A)`. It
commutes with every algebra homomorphism `r : B →ₐ[R] B'`, taken with `r ∘ ι` on the target.

Two consequences follow. First, a surjective algebra homomorphism `r : B →ₐ[R] B'` maps the
centralizer of `ι(A)` onto the centralizer of `r(ι(A))`: lift an element of the target centralizer
to `B` and project. Second, the centralizer `C` of `ι(A)` is the image of an `R`-linear
projection of `B`, so it meets `I • B` in `I • C` for every ideal `I` of `R`. Hence if `r` is
moreover surjective with kernel `I • B`, it induces an isomorphism from `C ⧸ I • C`, that is
`C ⊗[R] R ⧸ I`, onto the centralizer of `r(ι(A))`
(`TauCeti.IsSeparabilityIdempotent.centralizerQuotientEquiv`).

For `B = M_n(R)`, a separable algebra `A` acting on `Rⁿ`, an ideal `I` and `r` the reduction
modulo `I`, this is the *centralizer base-change identity*: `C ⧸ I • C` is the centralizer of the
image of `A` in `M_n(R ⧸ I)`. Separability is needed: for
`R = ℤ_[l]` and `A = R[ε]/(ε²)` acting on `R²` by `ε ↦ l • E₁₂`, the centralizer of the image
consists of the upper triangular matrices with equal diagonal entries, while modulo `l` the
element `ε` acts by zero and the centralizer is all of `M₂(𝔽_l)`.

This is how a statement about the commutant of a separable `𝔽_l`-algebra acting on `𝔽_lⁿ` lifts,
through Nakayama's lemma, to the commutant of a separable `ℤ_[l]`-order acting on `ℤ_[l]ⁿ`: for
instance from `End(A) ⊗ 𝔽_l` acting on the `l`-torsion of an abelian variety `A` to
`End(A) ⊗ ℤ_l` acting on its Tate module.

## Main definitions

* `AlgHom.mulLeftRightTensor`: the `R`-linear map `t ↦ (b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ)` for
  `t = ∑ᵢ xᵢ ⊗ yᵢ`.
* `TauCeti.IsSeparabilityIdempotent.centralizerQuotientEquiv`: for a surjective `r` with kernel
  `I • B`, the isomorphism `C ⧸ I • C ≃ₗ[R] C'` between the centralizer modulo `I` and the
  centralizer `C'` of `r(ι(A))`.

## Main results

* `TauCeti.IsSeparabilityIdempotent.mulLeftRightTensor_mem_centralizer`,
  `TauCeti.IsSeparabilityIdempotent.mulLeftRightTensor_of_mem_centralizer`,
  `TauCeti.IsSeparabilityIdempotent.range_mulLeftRightTensor`: for a separability idempotent,
  the map is a projection onto the centralizer of `ι(A)`.
* `AlgHom.map_mulLeftRightTensor`: the map commutes with algebra homomorphisms.
* `TauCeti.IsSeparabilityIdempotent.map_centralizer_range`: a surjective algebra homomorphism maps
  the centralizer of `ι(A)` onto the centralizer of the image.
* `TauCeti.IsSeparabilityIdempotent.smul_top_inf_centralizer`: `I • B ⊓ C = I • C`.
* `TauCeti.IsSeparabilityIdempotent.map_eq_zero_iff_mem_smul_centralizer`: if `r` has kernel
  `I • B`, then `r` kills exactly `I • C` on `C`.
* `Ideal.Quotient.ker_mapMatrix_mkₐ`: entrywise reduction modulo `I` has kernel `I • M_n(R)`.
* `TauCeti.IsSeparabilityIdempotent.map_centralizer_range_mapMatrix`,
  `TauCeti.IsSeparabilityIdempotent.map_mk_eq_zero_iff_mem_smul_centralizer`: in `M_n(R)`,
  reduction modulo `I` maps the centralizer onto the centralizer of the reduced action, with
  kernel `I • C`.

## References

* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes in
  Mathematics 181, Springer, 1971, Chapter II.
-/

public section

open TensorProduct

namespace AlgHom

variable {R A B B' : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring B'] [Algebra R A]
  [Algebra R B] [Algebra R B']

/-- For an algebra homomorphism `ι : A →ₐ[R] B`, the `R`-linear map sending `t = ∑ᵢ xᵢ ⊗ yᵢ` in
`A ⊗[R] A` to the endomorphism `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` of `B`. For a separability idempotent
`t` this endomorphism is a projection onto the centralizer of `ι(A)`
(`TauCeti.IsSeparabilityIdempotent.range_mulLeftRightTensor`). -/
noncomputable def mulLeftRightTensor (ι : A →ₐ[R] B) : A ⊗[R] A →ₗ[R] Module.End R B :=
  TensorProduct.lift ((LinearMap.mul R (Module.End R B)).compl₁₂
    ((Algebra.lmul R B).toLinearMap ∘ₗ ι.toLinearMap) ((LinearMap.mul R B).flip ∘ₗ ι.toLinearMap))

@[simp]
theorem mulLeftRightTensor_tmul (ι : A →ₐ[R] B) (x y : A) (b : B) :
    ι.mulLeftRightTensor (x ⊗ₜ y) b = ι x * b * ι y := by
  simp [mulLeftRightTensor, mul_assoc]

/-- Left multiplication by `ι a` corresponds to left multiplication by `a ⊗ 1`. -/
theorem mul_mulLeftRightTensor (ι : A →ₐ[R] B) (a : A) (t : A ⊗[R] A) (b : B) :
    ι a * ι.mulLeftRightTensor t b = ι.mulLeftRightTensor ((a ⊗ₜ 1) * t) b := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add t t' ht ht' => simp [mul_add, ht, ht']

/-- Right multiplication by `ι a` corresponds to right multiplication by `1 ⊗ a`. -/
theorem mulLeftRightTensor_mul (ι : A →ₐ[R] B) (t : A ⊗[R] A) (b : B) (a : A) :
    ι.mulLeftRightTensor t b * ι a = ι.mulLeftRightTensor (t * (1 ⊗ₜ a)) b := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add t t' ht ht' => simp [add_mul, ht, ht']

/-- On the centralizer of `ι(A)`, `t = ∑ᵢ xᵢ ⊗ yᵢ` acts by left multiplication by
`ι (∑ᵢ xᵢ yᵢ)`. -/
theorem mulLeftRightTensor_eq_mul_of_mem_centralizer (ι : A →ₐ[R] B) (t : A ⊗[R] A) {b : B}
    (hb : b ∈ Subalgebra.centralizer R (Set.range ι)) :
    ι.mulLeftRightTensor t b = ι (LinearMap.mul' R A t) * b := by
  rw [Subalgebra.mem_centralizer_iff] at hb
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc, ← hb (ι y) ⟨y, rfl⟩]
  | add t t' ht ht' => simp [add_mul, ht, ht']

/-- `AlgHom.mulLeftRightTensor` commutes with algebra homomorphisms `r : B →ₐ[R] B'`. -/
theorem map_mulLeftRightTensor (r : B →ₐ[R] B') (ι : A →ₐ[R] B) (t : A ⊗[R] A) (b : B) :
    r (ι.mulLeftRightTensor t b) = (r.comp ι).mulLeftRightTensor t (r b) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t t' ht ht' => simp [ht, ht']

end AlgHom

namespace TauCeti.IsSeparabilityIdempotent

variable {R A B B' : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring B'] [Algebra R A]
  [Algebra R B] [Algebra R B'] {e : A ⊗[R] A}

/-- For a separability idempotent `e`, the map `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` takes values in the
centralizer of `ι(A)`. -/
theorem mulLeftRightTensor_mem_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) (b : B) :
    ι.mulLeftRightTensor e b ∈ Subalgebra.centralizer R (Set.range ι) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  rw [ι.mul_mulLeftRightTensor, ι.mulLeftRightTensor_mul,
    he.tmul_one_mul_eq_mul_one_tmul]

/-- For a separability idempotent `e`, the map `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` fixes the centralizer
of `ι(A)`. -/
theorem mulLeftRightTensor_of_mem_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) {b : B} (hb : b ∈ Subalgebra.centralizer R (Set.range ι)) :
    ι.mulLeftRightTensor e b = b := by
  rw [ι.mulLeftRightTensor_eq_mul_of_mem_centralizer e hb, he.mul'_eq_one, map_one, one_mul]

/-- For a separability idempotent `e`, the range of `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` is the centralizer
of `ι(A)`. -/
theorem range_mulLeftRightTensor (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B) :
    LinearMap.range (ι.mulLeftRightTensor e) =
      Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  ext b
  refine ⟨?_, fun hb ↦ ⟨b, he.mulLeftRightTensor_of_mem_centralizer ι hb⟩⟩
  rintro ⟨b, rfl⟩
  exact he.mulLeftRightTensor_mem_centralizer ι b

/-- **Centralizers of separable algebras along surjections.** If `A` has a separability
idempotent, a surjective algebra homomorphism `r : B →ₐ[R] B'` maps the centralizer of `ι(A)`
onto the centralizer of `r(ι(A))`. -/
theorem map_centralizer_range (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    {r : B →ₐ[R] B'} (hr : Function.Surjective r) :
    (Subalgebra.centralizer R (Set.range ι)).map r =
      Subalgebra.centralizer R (r '' Set.range ι) := by
  refine le_antisymm (Subalgebra.map_centralizer_le_centralizer_image _ r) fun c hc ↦ ?_
  rw [← Set.range_comp, ← AlgHom.coe_comp] at hc
  obtain ⟨b, rfl⟩ := hr c
  refine Subalgebra.mem_map.2 ⟨_, he.mulLeftRightTensor_mem_centralizer ι b, ?_⟩
  rw [AlgHom.map_mulLeftRightTensor, he.mulLeftRightTensor_of_mem_centralizer _ hc]

/-- **The centralizer meets `I • B` in `I • C`.** For every ideal `I` of `R`, the centralizer
`C` of `ι(A)` meets `I • B` in `I • C`: an element of `I • B ⊓ C` is its own image under the
projection `ι.mulLeftRightTensor e` onto `C`, and that projection maps `I • B` into `I • C`. -/
theorem smul_top_inf_centralizer (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    (I : Ideal R) :
    I • ⊤ ⊓ Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) =
      I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  refine le_antisymm ?_ (le_inf (smul_mono_right I le_top) Submodule.smul_le_right)
  rintro b ⟨hb, hbC⟩
  rw [← he.mulLeftRightTensor_of_mem_centralizer ι hbC, ← he.range_mulLeftRightTensor ι,
    ← Submodule.map_top, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem hb

/-- **The kernel of a homomorphism on the centralizer.** If `A` has a separability idempotent and
`r : B →ₐ[R] B'` has kernel `I • B`, an element `c` of the centralizer `C` of `ι(A)` is killed
by `r` exactly when it lies in `I • C`. -/
theorem map_eq_zero_iff_mem_smul_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) (I : Ideal R) {r : B →ₐ[R] B'} (hker : LinearMap.ker r.toLinearMap = I • ⊤)
    {c : B} (hc : c ∈ Subalgebra.centralizer R (Set.range ι)) :
    r c = 0 ↔ c ∈ I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  rw [← he.smul_top_inf_centralizer ι I, Submodule.mem_inf, ← hker, LinearMap.mem_ker,
    AlgHom.toLinearMap_apply]
  exact (and_iff_left hc).symm

end TauCeti.IsSeparabilityIdempotent

namespace TauCeti.IsSeparabilityIdempotent

variable {R A B B' : Type*} [CommRing R] [Semiring A] [Ring B] [Ring B'] [Algebra R A]
  [Algebra R B] [Algebra R B'] {e : A ⊗[R] A}

/-- An algebra homomorphism `r : B →ₐ[R] B'`, restricted to the centralizers of `ι(A)` and of
`r(ι(A))`. -/
private noncomputable def centralizerMap (ι : A →ₐ[R] B) (r : B →ₐ[R] B') :
    Subalgebra.centralizer R (Set.range ι) →ₐ[R] Subalgebra.centralizer R (r '' Set.range ι) :=
  AlgHom.codRestrict (r.comp (Subalgebra.centralizer R (Set.range ι)).val) _ fun c ↦
    Subalgebra.map_centralizer_le_centralizer_image _ _ (Subalgebra.mem_map.2 ⟨c, c.property, rfl⟩)

private theorem coe_centralizerMap (ι : A →ₐ[R] B) (r : B →ₐ[R] B')
    (c : Subalgebra.centralizer R (Set.range ι)) : (centralizerMap ι r c : B') = r c := by
  rw [centralizerMap, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.coe_val]

private theorem centralizerMap_surjective (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    {r : B →ₐ[R] B'} (hr : Function.Surjective r) : Function.Surjective (centralizerMap ι r) := by
  rintro ⟨c, hc⟩
  rw [← he.map_centralizer_range ι hr] at hc
  obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hc
  exact ⟨⟨b, hb⟩, Subtype.ext (coe_centralizerMap ι r _)⟩

private theorem ker_centralizerMap (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    (I : Ideal R) {r : B →ₐ[R] B'} (hker : LinearMap.ker r.toLinearMap = I • ⊤) :
    LinearMap.ker (centralizerMap ι r).toLinearMap = I • ⊤ := by
  ext c
  refine (LinearMap.mem_ker.trans ?_).trans (Submodule.mem_smul_top_iff I
    (Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι))) c).symm
  rw [← he.map_eq_zero_iff_mem_smul_centralizer ι I hker c.property, ← Subtype.coe_inj,
    AlgHom.toLinearMap_apply, coe_centralizerMap, ZeroMemClass.coe_zero]

/-- **The centralizer base-change identity.** If `A` has a separability idempotent and
`r : B →ₐ[R] B'` is surjective with kernel `I • B`, then `r` identifies `C ⧸ I • C`, where `C` is
the centralizer of `ι(A)`, with the centralizer of `r(ι(A))`. For `r` the reduction
`M_n(R) → M_n(R ⧸ I)` the hypotheses are `Matrix.map_surjective` and
`Ideal.Quotient.ker_mapMatrix_mkₐ`. -/
noncomputable def centralizerQuotientEquiv (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) (I : Ideal R) {r : B →ₐ[R] B'} (hr : Function.Surjective r)
    (hker : LinearMap.ker r.toLinearMap = I • ⊤) :
    (Subalgebra.centralizer R (Set.range ι) ⧸
        (I • ⊤ : Submodule R (Subalgebra.centralizer R (Set.range ι)))) ≃ₗ[R]
      Subalgebra.centralizer R (r '' Set.range ι) :=
  (Submodule.quotEquivOfEq _ _ (he.ker_centralizerMap ι I hker).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (he.centralizerMap_surjective ι hr))

@[simp]
theorem coe_centralizerQuotientEquiv_mk (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    (I : Ideal R) {r : B →ₐ[R] B'} (hr : Function.Surjective r)
    (hker : LinearMap.ker r.toLinearMap = I • ⊤) (c : Subalgebra.centralizer R (Set.range ι)) :
    (he.centralizerQuotientEquiv ι I hr hker (Submodule.Quotient.mk c) : B') = r c := by
  rw [centralizerQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk (centralizerMap ι r).toLinearMap
      (he.centralizerMap_surjective ι hr) c, AlgHom.toLinearMap_apply, coe_centralizerMap]

end TauCeti.IsSeparabilityIdempotent

namespace Ideal.Quotient

/-- Entrywise reduction modulo an ideal `I` has kernel `I • M_n(R)`. -/
theorem ker_mapMatrix_mkₐ {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) :
    LinearMap.ker (mkₐ R I).mapMatrix.toLinearMap = (I • ⊤ : Submodule R (Matrix n n R)) := by
  ext c
  rw [LinearMap.mem_ker, Matrix.mem_ideal_smul_top_iff, ← Matrix.ext_iff]
  simp [eq_zero_iff_mem]

end Ideal.Quotient

namespace TauCeti.IsSeparabilityIdempotent

variable {R A n : Type*} [CommRing R] [Semiring A] [Algebra R A] [Fintype n] [DecidableEq n]
  {e : A ⊗[R] A}

private theorem image_mapMatrix_range (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    (Ideal.Quotient.mkₐ R I).mapMatrix '' Set.range ι =
      Set.range fun a ↦ (ι a).map (Ideal.Quotient.mk I) := by
  ext
  simp

/-- **Reduction of the centralizer modulo an ideal.** If `A` has a separability idempotent and
acts on `Rⁿ` through `ι : A →ₐ[R] M_n(R)`, reduction modulo an ideal `I` maps the centralizer of
`ι(A)` onto the centralizer of the image of `A` in `M_n(R ⧸ I)`. -/
theorem map_centralizer_range_mapMatrix (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    (Subalgebra.centralizer R (Set.range ι)).map (Ideal.Quotient.mkₐ R I).mapMatrix =
      Subalgebra.centralizer R (Set.range fun a ↦ (ι a).map (Ideal.Quotient.mk I)) := by
  rw [he.map_centralizer_range ι (Matrix.map_surjective Ideal.Quotient.mk_surjective),
    image_mapMatrix_range]

/-- **The kernel of the reduction of the centralizer.** If `A` has a separability idempotent and
acts on `Rⁿ` through `ι : A →ₐ[R] M_n(R)`, an element `c` of the centralizer `C` of `ι(A)` reduces
to zero modulo an ideal `I` exactly when it lies in `I • C`. -/
theorem map_mk_eq_zero_iff_mem_smul_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) {c : Matrix n n R}
    (hc : c ∈ Subalgebra.centralizer R (Set.range ι)) :
    c.map (Ideal.Quotient.mk I) = 0 ↔
      c ∈ I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) :=
  he.map_eq_zero_iff_mem_smul_centralizer ι I (Ideal.Quotient.ker_mapMatrix_mkₐ I) hc

end TauCeti.IsSeparabilityIdempotent
