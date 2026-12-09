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
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Centralizers of separable algebras and reduction modulo an ideal

Let `ι : A →ₐ[R] B` be a homomorphism of `R`-algebras. An element `t = ∑ᵢ xᵢ ⊗ yᵢ` of
`A ⊗[R] A` acts `R`-linearly on `B` by `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ`
(`AlgHom.centralizerProjection`). When `e` is a separability idempotent
(`TauCeti.IsSeparabilityIdempotent`), so that `∑ᵢ xᵢ yᵢ = 1` and `(a ⊗ 1) e = e (1 ⊗ a)`, the map
`b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` is an `R`-linear projection of `B` onto the centralizer of `ι(A)`. It
commutes with every algebra homomorphism `r : B →ₐ[R] B'`, taken with `r ∘ ι` on the target.

Two consequences follow. First, a surjective algebra homomorphism `r : B →ₐ[R] B'` maps the
centralizer of `ι(A)` onto the centralizer of `r(ι(A))`: lift an element of the target centralizer
to `B` and project. Second, the centralizer `C` of `ι(A)` is an `R`-linear direct summand of `B`,
so it meets `I • B` in `I • C` for every ideal `I` of `R`.

For `B = M_n(R)`, a separable algebra `A` acting on `Rⁿ` and an ideal `I`, this is the
*centralizer base-change identity*: reduction modulo `I` induces an isomorphism from `C ⧸ I • C`,
that is `C ⊗[R] R ⧸ I`, onto the centralizer of the image of `A` in `M_n(R ⧸ I)`
(`TauCeti.IsSeparabilityIdempotent.centralizerQuotientEquiv`). Separability is needed: for
`R = ℤ_[l]` and `A = R[ε]/(ε²)` acting on `R²` by `ε ↦ l • E₁₂`, the centralizer of the image
consists of the upper triangular matrices with equal diagonal entries, while modulo `l` the
element `ε` acts by zero and the centralizer is all of `M₂(𝔽_l)`.

This is how a statement about the commutant of a separable `𝔽_l`-algebra acting on `𝔽_lⁿ` lifts,
through Nakayama's lemma, to the commutant of a separable `ℤ_[l]`-order acting on `ℤ_[l]ⁿ`: for
instance from `End(A) ⊗ 𝔽_l` acting on the `l`-torsion of an abelian variety `A` to
`End(A) ⊗ ℤ_l` acting on its Tate module.

## Main definitions

* `AlgHom.centralizerProjection`: the `R`-linear map `t ↦ (b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ)` for
  `t = ∑ᵢ xᵢ ⊗ yᵢ`.
* `TauCeti.IsSeparabilityIdempotent.centralizerQuotientEquiv`: for a separable algebra acting on
  `Rⁿ`, the isomorphism `C ⧸ I • C ≃ₗ[R] C'` between the centralizer modulo `I` and the
  centralizer of the reduced action.

## Main results

* `TauCeti.IsSeparabilityIdempotent.centralizerProjection_mem_centralizer`,
  `TauCeti.IsSeparabilityIdempotent.centralizerProjection_of_mem_centralizer`,
  `TauCeti.IsSeparabilityIdempotent.range_centralizerProjection`: for a separability idempotent,
  the map is a projection onto the centralizer of `ι(A)`.
* `AlgHom.map_centralizerProjection`: the map commutes with algebra homomorphisms.
* `TauCeti.IsSeparabilityIdempotent.map_centralizer_range`: a surjective algebra homomorphism maps
  the centralizer of `ι(A)` onto the centralizer of the image.
* `TauCeti.IsSeparabilityIdempotent.smul_top_inf_centralizer`: `I • B ⊓ C = I • C`.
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
(`TauCeti.IsSeparabilityIdempotent.range_centralizerProjection`). -/
noncomputable def centralizerProjection (ι : A →ₐ[R] B) : A ⊗[R] A →ₗ[R] Module.End R B :=
  TensorProduct.lift ((LinearMap.mul R (Module.End R B)).compl₁₂
    ((Algebra.lmul R B).toLinearMap ∘ₗ ι.toLinearMap) ((LinearMap.mul R B).flip ∘ₗ ι.toLinearMap))

@[simp]
theorem centralizerProjection_tmul (ι : A →ₐ[R] B) (x y : A) (b : B) :
    ι.centralizerProjection (x ⊗ₜ y) b = ι x * b * ι y := by
  simp [centralizerProjection, mul_assoc]

/-- Left multiplication by `ι a` corresponds to left multiplication by `a ⊗ 1`. -/
theorem mul_centralizerProjection (ι : A →ₐ[R] B) (a : A) (t : A ⊗[R] A) (b : B) :
    ι a * ι.centralizerProjection t b = ι.centralizerProjection ((a ⊗ₜ 1) * t) b := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add t t' ht ht' => simp [mul_add, ht, ht']

/-- Right multiplication by `ι a` corresponds to right multiplication by `1 ⊗ a`. -/
theorem centralizerProjection_mul (ι : A →ₐ[R] B) (t : A ⊗[R] A) (b : B) (a : A) :
    ι.centralizerProjection t b * ι a = ι.centralizerProjection (t * (1 ⊗ₜ a)) b := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add t t' ht ht' => simp [add_mul, ht, ht']

/-- On the centralizer of `ι(A)`, `t = ∑ᵢ xᵢ ⊗ yᵢ` acts by left multiplication by
`ι (∑ᵢ xᵢ yᵢ)`. -/
theorem centralizerProjection_eq_mul_of_mem_centralizer (ι : A →ₐ[R] B) (t : A ⊗[R] A) {b : B}
    (hb : b ∈ Subalgebra.centralizer R (Set.range ι)) :
    ι.centralizerProjection t b = ι (LinearMap.mul' R A t) * b := by
  rw [Subalgebra.mem_centralizer_iff] at hb
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc, ← hb (ι y) ⟨y, rfl⟩]
  | add t t' ht ht' => simp [add_mul, ht, ht']

/-- `AlgHom.centralizerProjection` commutes with algebra homomorphisms `r : B →ₐ[R] B'`. -/
theorem map_centralizerProjection (r : B →ₐ[R] B') (ι : A →ₐ[R] B) (t : A ⊗[R] A) (b : B) :
    r (ι.centralizerProjection t b) = (r.comp ι).centralizerProjection t (r b) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t t' ht ht' => simp [ht, ht']

end AlgHom

namespace TauCeti.IsSeparabilityIdempotent

variable {R A B B' : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring B'] [Algebra R A]
  [Algebra R B] [Algebra R B'] {e : A ⊗[R] A}

/-- For a separability idempotent `e`, the map `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` takes values in the
centralizer of `ι(A)`. -/
theorem centralizerProjection_mem_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) (b : B) :
    ι.centralizerProjection e b ∈ Subalgebra.centralizer R (Set.range ι) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  rw [ι.mul_centralizerProjection, ι.centralizerProjection_mul,
    he.tmul_one_mul_eq_mul_one_tmul]

/-- For a separability idempotent `e`, the map `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` fixes the centralizer
of `ι(A)`. -/
theorem centralizerProjection_of_mem_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) {b : B} (hb : b ∈ Subalgebra.centralizer R (Set.range ι)) :
    ι.centralizerProjection e b = b := by
  rw [ι.centralizerProjection_eq_mul_of_mem_centralizer e hb, he.mul'_eq_one, map_one, one_mul]

/-- For a separability idempotent `e`, the range of `b ↦ ∑ᵢ ι xᵢ * b * ι yᵢ` is the centralizer
of `ι(A)`. -/
theorem range_centralizerProjection (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B) :
    LinearMap.range (ι.centralizerProjection e) =
      Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  ext b
  refine ⟨?_, fun hb ↦ ⟨b, he.centralizerProjection_of_mem_centralizer ι hb⟩⟩
  rintro ⟨b, rfl⟩
  exact he.centralizerProjection_mem_centralizer ι b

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
  refine Subalgebra.mem_map.2 ⟨_, he.centralizerProjection_mem_centralizer ι b, ?_⟩
  rw [AlgHom.map_centralizerProjection, he.centralizerProjection_of_mem_centralizer _ hc]

/-- **The centralizer of a separable algebra is a direct summand.** For every ideal `I` of `R`,
the centralizer `C` of `ι(A)` meets `I • B` in `I • C`. -/
theorem smul_top_inf_centralizer (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    (I : Ideal R) :
    I • ⊤ ⊓ Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) =
      I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  refine le_antisymm ?_ (le_inf (smul_mono_right I le_top) Submodule.smul_le_right)
  rintro b ⟨hb, hbC⟩
  rw [← he.centralizerProjection_of_mem_centralizer ι hbC, ← he.range_centralizerProjection ι,
    ← Submodule.map_top, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem hb

end TauCeti.IsSeparabilityIdempotent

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
  rw [he.map_centralizer_range ι fun c ↦
    ⟨c.map (Function.surjInv Ideal.Quotient.mk_surjective), by ext; simp [Function.surjInv_eq]⟩,
    image_mapMatrix_range]

/-- **The kernel of the reduction of the centralizer.** If `A` has a separability idempotent and
acts on `Rⁿ` through `ι : A →ₐ[R] M_n(R)`, an element `c` of the centralizer `C` of `ι(A)` reduces
to zero modulo an ideal `I` exactly when it lies in `I • C`. -/
theorem map_mk_eq_zero_iff_mem_smul_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) {c : Matrix n n R}
    (hc : c ∈ Subalgebra.centralizer R (Set.range ι)) :
    c.map (Ideal.Quotient.mk I) = 0 ↔
      c ∈ I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  rw [← he.smul_top_inf_centralizer ι I, Submodule.mem_inf, Matrix.mem_ideal_smul_top_iff,
    ← Matrix.ext_iff]
  simp [Ideal.Quotient.eq_zero_iff_mem, hc]

/-- Reduction modulo `I`, restricted to the centralizers of `ι(A)` and of its reduction. -/
private noncomputable def centralizerReduction (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    Subalgebra.centralizer R (Set.range ι) →ₐ[R]
      Subalgebra.centralizer R (Set.range fun a ↦ (ι a).map (Ideal.Quotient.mk I)) :=
  AlgHom.codRestrict
    ((Ideal.Quotient.mkₐ R I).mapMatrix.comp (Subalgebra.centralizer R (Set.range ι)).val) _
    fun c ↦ image_mapMatrix_range ι I ▸ Subalgebra.map_centralizer_le_centralizer_image _ _
      (Subalgebra.mem_map.2 ⟨c, c.property, rfl⟩)

private theorem coe_centralizerReduction (ι : A →ₐ[R] Matrix n n R) (I : Ideal R)
    (c : Subalgebra.centralizer R (Set.range ι)) :
    (centralizerReduction ι I c : Matrix n n (R ⧸ I)) =
      (c : Matrix n n R).map (Ideal.Quotient.mk I) :=
  (rfl)

private theorem centralizerReduction_surjective (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    Function.Surjective (centralizerReduction ι I) := by
  rintro ⟨c, hc⟩
  rw [← he.map_centralizer_range_mapMatrix ι I] at hc
  obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hc
  exact ⟨⟨b, hb⟩, rfl⟩

private theorem ker_centralizerReduction (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    LinearMap.ker (centralizerReduction ι I).toLinearMap = I • ⊤ := by
  ext c
  refine (LinearMap.mem_ker.trans ?_).trans (Submodule.mem_smul_top_iff I
    (Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι))) c).symm
  rw [← he.map_mk_eq_zero_iff_mem_smul_centralizer ι I c.property, ← Subtype.coe_inj,
    AlgHom.toLinearMap_apply, coe_centralizerReduction, ZeroMemClass.coe_zero]

/-- **The centralizer base-change identity.** If `A` has a separability idempotent and acts on
`Rⁿ` through `ι : A →ₐ[R] M_n(R)`, reduction modulo an ideal `I` identifies `C ⧸ I • C`, where
`C` is the centralizer of `ι(A)`, with the centralizer of the image of `A` in `M_n(R ⧸ I)`. -/
noncomputable def centralizerQuotientEquiv (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    (Subalgebra.centralizer R (Set.range ι) ⧸
        (I • ⊤ : Submodule R (Subalgebra.centralizer R (Set.range ι)))) ≃ₗ[R]
      Subalgebra.centralizer R (Set.range fun a ↦ (ι a).map (Ideal.Quotient.mk I)) :=
  (Submodule.quotEquivOfEq _ _ (he.ker_centralizerReduction ι I).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (he.centralizerReduction_surjective ι I))

@[simp]
theorem coe_centralizerQuotientEquiv_mk (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) (c : Subalgebra.centralizer R (Set.range ι)) :
    (he.centralizerQuotientEquiv ι I (Submodule.Quotient.mk c) : Matrix n n (R ⧸ I)) =
      (c : Matrix n n R).map (Ideal.Quotient.mk I) :=
  coe_centralizerReduction ι I c

end TauCeti.IsSeparabilityIdempotent
