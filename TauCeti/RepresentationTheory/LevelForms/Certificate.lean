/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LevelForms.Hecke

/-!
# Hecke certificates and the block matrices of Hecke operators

Let `G` be a group, `Γ` and `J` subgroups of `G`, `Δ` a submonoid containing `J`, and `M` a module
with a right action `m ∣ δ` of `Δ`. The Hecke operator `T_η f = ∑ₜ f ∣ xₜ` of a double coset
`D = J η J = ⊔ₜ J xₜ` on the level forms `S_Γ(J, M)` (`Representation.levelFormsHecke`) is, through
evaluation at representatives `c q` of `Γ \ G / J` (`Representation.levelFormsEquivPi`), an
operator on the product over `q ∈ Γ \ G / J` of the invariants in `M` of the stabilizers
`J ∩ (c q)⁻¹ Γ (c q)`. This file computes that operator as a block operator of slash operators,
from group-theoretic factorisation data; it is a finite block matrix when the class set and the
coset decomposition of `D` are finite.

A **Hecke certificate** (`HeckeCoset.Certificate`) for `D` relative to a family `c : ι → G`
consists of

* representatives `xₜ ∈ Δ` of the right cosets `J xₜ` making up `D`;
* for each `i` and `t`, an index `σ(i, t)` and a factorisation
  `c i * xₜ⁻¹ = d(i, t) * c σ(i, t) * u(i, t)` with `d(i, t) ∈ Γ` and `u(i, t) ∈ J`.

For a level form `f`, the value `f (c i * xₜ⁻¹)` is then `f (c σ(i, t)) ∣ u(i, t)`, so

`(T_η f) (c i) = ∑ₜ f (c σ(i, t)) ∣ (u(i, t) * xₜ)`
(`HeckeCoset.Certificate.levelFormsHecke_apply_eq_sum`).

The right-hand side is the `i`-th coordinate of the **block operator**
`HeckeCoset.Certificate.blockOperator` applied to the values `(f (c j))_j`; when `ι` is finite
it is the block matrix `B` with entries `B i j = ∑_{t : σ(i, t) = j} (· ∣ u(i, t) * xₜ)`
(`HeckeCoset.Certificate.blockMatrix`,
`HeckeCoset.Certificate.blockOperator_apply_eq_sum_blockMatrix`).

When the `c q` are representatives of the double cosets `q ∈ Γ \ G / J`, the index `σ(q, t)` is
forced: it is the double coset of `c q * xₜ⁻¹` (`HeckeCoset.Certificate.index_eq_mk`), and a
certificate exists for every right coset decomposition of `D`
(`HeckeCoset.Certificate.ofRightCosets`). The block operator then restricts, on the product of the
invariants of the stabilizers `J ∩ (c q)⁻¹ Γ (c q)`, to the Hecke operator transported along
evaluation (`HeckeCoset.Certificate.coe_conj_levelFormsHecke_apply`). So two certificates give the
same operator there (`HeckeCoset.Certificate.blockOperator_apply_eq_blockOperator_apply`). They
need not agree on all of `ι → M`: when the stabilizer of `c j` acts nontrivially, the level factors
`u(i, t)` are only determined up to it, and so are the entries `B i j` off the invariants.

## Main definitions

* `HeckeCoset.Certificate D Γ c τ`: a Hecke certificate for `D` relative to `c`, with coset
  representatives indexed by `τ`.
* `HeckeCoset.Certificate.levelMulRep`: the element `u(i, t) * xₜ` of `Δ`.
* `HeckeCoset.Certificate.blockOperator`: the operator `m ↦ (∑ₜ m σ(i, t) ∣ (u(i, t) * xₜ))_i` on
  `ι → M`.
* `HeckeCoset.Certificate.blockMatrix`: its matrix of entries in `Module.End R M`.
* `HeckeCoset.Certificate.ofRightCosets`: the certificate built from representatives of
  `Γ \ G / J` and a right coset decomposition of `D`.

## Main results

* `HeckeCoset.Certificate.levelFormsHecke_apply_eq_sum`,
  `HeckeCoset.Certificate.levelFormsHecke_apply_eq_blockOperator`: the values of `T_η f` at the
  `c i`.
* `HeckeCoset.Certificate.blockOperator_apply_eq_sum_blockMatrix`,
  `HeckeCoset.Certificate.endVecRingEquivMatrixEnd_symm_blockMatrix`: the block operator is given
  by the block matrix.
* `HeckeCoset.Certificate.coe_conj_levelFormsHecke_apply`: the transport identity on the product
  of stabilizer invariants.
* `HeckeCoset.Certificate.blockOperator_apply_eq_blockOperator_apply`,
  `HeckeCoset.Certificate.blockOperator_apply_mem_invariants`: independence of the certificate, and
  preservation of the stabilizer invariants.

## References

* D. Jacobs, *Slopes of compact Hecke operators*, PhD thesis, Imperial College London (2003),
  §1.6, for the matrix of `U_p` on quaternionic forms over `ℚ` computed from such factorisations.
-/

public section

open DoubleCoset MulOpposite Representation
open scoped Pointwise

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {J : Subgroup G}

/-- **A Hecke certificate** for the double coset `D = J η J` relative to a family `c : ι → G`
and a subgroup `Γ`: representatives `xₜ ∈ Δ`, `t : τ`, of the pairwise distinct right cosets
`J xₜ` making up `D`, and, for every `i` and `t`, an index `σ(i, t)` and a level factor
`u(i, t) ∈ J` with `c i * xₜ⁻¹ ∈ Γ * c σ(i, t) * u(i, t)`. In practice the `c i` are
representatives of the double cosets `Γ \ G / J`. -/
@[ext]
structure Certificate (D : HeckeCoset Δ J J) (Γ : Subgroup G) {ι : Type*} (c : ι → G)
    (τ : Type*) where
  /-- The representatives `xₜ` of the right cosets `J xₜ` making up `D`. -/
  rep : τ → Δ
  /-- The double coset `D` is the union of the right cosets `J xₜ`. -/
  doubleCoset_rep_eq_iUnion : doubleCoset (D.rep : G) J J = ⋃ t, op (rep t : G) • (J : Set G)
  /-- The right cosets `J xₜ` are pairwise distinct. -/
  rightCoset_rep_injective : Function.Injective fun t ↦ op (rep t : G) • (J : Set G)
  /-- The index `σ(i, t)` of the representative through which `c i * xₜ⁻¹` factors. -/
  index : ι → τ → ι
  /-- The level factor `u(i, t)` of the factorisation of `c i * xₜ⁻¹`. -/
  level : ι → τ → J
  /-- The factorisation `c i * xₜ⁻¹ = d * c σ(i, t) * u(i, t)` with `d ∈ Γ`. -/
  exists_mem_eq : ∀ i t, ∃ d ∈ Γ, c i * (rep t : G)⁻¹ = d * c (index i t) * level i t

namespace Certificate

variable {D : HeckeCoset Δ J J} {Γ : Subgroup G} {ι τ : Type*} {c : ι → G}

/-- The element `u(i, t) * xₜ` of `Δ` whose slash operator is the contribution of the coset
`J xₜ` to the block of `T_η` from `c σ(i, t)` to `c i`. -/
def levelMulRep (C : D.Certificate Γ c τ) (hJ : J.toSubmonoid ≤ Δ) (i : ι) (t : τ) : Δ :=
  ⟨C.level i t * C.rep t, Δ.mul_mem (hJ (C.level i t).property) (C.rep t).property⟩

@[simp]
theorem coe_levelMulRep (C : D.Certificate Γ c τ) (hJ : J.toSubmonoid ≤ Δ) (i : ι) (t : τ) :
    (C.levelMulRep hJ i t : G) = C.level i t * C.rep t :=
  (rfl)

/-- The element `u(i, t) * xₜ` is the product in `Δ` of the level factor and the
representative. -/
theorem levelMulRep_eq_mul (C : D.Certificate Γ c τ) (hJ : J.toSubmonoid ≤ Δ) (i : ι) (t : τ) :
    C.levelMulRep hJ i t = ⟨C.level i t, hJ (C.level i t).property⟩ * C.rep t :=
  Subtype.ext (by simp)

/-- **The index is forced by the representatives.** When the `c q` are representatives of the
double cosets `q ∈ Γ \ G / J`, the index `σ(q, t)` is the double coset of `c q * xₜ⁻¹`. -/
theorem index_eq_mk {c : DoubleCoset.Quotient (Γ : Set G) J → G}
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (C : D.Certificate Γ c τ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) (t : τ) :
    C.index q t = DoubleCoset.mk Γ J (c q * (C.rep t : G)⁻¹) := by
  obtain ⟨d, hd, h⟩ := C.exists_mem_eq q t
  rw [h]
  exact (hc _).symm.trans (DoubleCoset.eq.mpr ⟨d, hd, C.level q t, (C.level q t).property, rfl⟩)

/-- **Certificates exist.** For representatives `c q` of the double cosets `q ∈ Γ \ G / J` and a
decomposition of `D` into pairwise distinct right cosets `J aₜ`, the certificate whose index
`σ(q, t)` is the double coset of `c q * aₜ⁻¹`, and whose factorisations are those of
`Subgroup.exists_eq_mul_doubleCosetRep_mul`. -/
noncomputable def ofRightCosets {c : DoubleCoset.Quotient (Γ : Set G) J → G}
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (a : τ → Δ)
    (hcover : doubleCoset (D.rep : G) J J = ⋃ t, op (a t : G) • (J : Set G))
    (hinj : Function.Injective fun t ↦ op (a t : G) • (J : Set G)) : D.Certificate Γ c τ where
  rep := a
  doubleCoset_rep_eq_iUnion := hcover
  rightCoset_rep_injective := hinj
  index q t := DoubleCoset.mk Γ J (c q * (a t : G)⁻¹)
  level q t := (Γ.exists_eq_mul_doubleCosetRep_mul hc (c q * (a t : G)⁻¹)).choose.2
  exists_mem_eq _ _ := ⟨_, (Γ.exists_eq_mul_doubleCosetRep_mul hc _).choose.1.property,
    (Γ.exists_eq_mul_doubleCosetRep_mul hc _).choose_spec⟩

@[simp]
theorem ofRightCosets_rep {c : DoubleCoset.Quotient (Γ : Set G) J → G}
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (a : τ → Δ)
    (hcover : doubleCoset (D.rep : G) J J = ⋃ t, op (a t : G) • (J : Set G))
    (hinj : Function.Injective fun t ↦ op (a t : G) • (J : Set G)) :
    (ofRightCosets hc a hcover hinj).rep = a :=
  (rfl)

@[simp]
theorem ofRightCosets_index {c : DoubleCoset.Quotient (Γ : Set G) J → G}
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (a : τ → Δ)
    (hcover : doubleCoset (D.rep : G) J J = ⋃ t, op (a t : G) • (J : Set G))
    (hinj : Function.Injective fun t ↦ op (a t : G) • (J : Set G))
    (q : DoubleCoset.Quotient (Γ : Set G) J) (t : τ) :
    (ofRightCosets hc a hcover hinj).index q t = DoubleCoset.mk Γ J (c q * (a t : G)⁻¹) :=
  (rfl)

/-! ### The block operator -/

section Block

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **The block operator of a certificate.** The operator on `ι → M` whose `i`-th coordinate is
`∑ₜ m σ(i, t) ∣ (u(i, t) * xₜ)`. On the values `(f (c j))_j` of a level form `f` it computes the
values of the Hecke operator `T_η f`
(`HeckeCoset.Certificate.levelFormsHecke_apply_eq_blockOperator`). -/
noncomputable def blockOperator [Fintype τ] (C : D.Certificate Γ c τ) (ρ : Representation R Δᵐᵒᵖ M)
    (hJ : J.toSubmonoid ≤ Δ) : (ι → M) →ₗ[R] ι → M :=
  LinearMap.pi fun i ↦ ∑ t, ρ (op (C.levelMulRep hJ i t)) ∘ₗ LinearMap.proj (C.index i t)

@[simp]
theorem blockOperator_apply [Fintype τ] (C : D.Certificate Γ c τ) (ρ : Representation R Δᵐᵒᵖ M)
    (hJ : J.toSubmonoid ≤ Δ) (m : ι → M) (i : ι) :
    C.blockOperator ρ hJ m i = ∑ t, ρ (op (C.levelMulRep hJ i t)) (m (C.index i t)) := by
  simp [blockOperator]

/-- **The block matrix of a certificate.** The matrix of operators on `M` with entries
`B i j = ∑_{t : σ(i, t) = j} (· ∣ u(i, t) * xₜ)`; the block operator is multiplication by it
(`HeckeCoset.Certificate.blockOperator_apply_eq_sum_blockMatrix`). -/
noncomputable def blockMatrix [Fintype τ] [DecidableEq ι] (C : D.Certificate Γ c τ)
    (ρ : Representation R Δᵐᵒᵖ M) (hJ : J.toSubmonoid ≤ Δ) : Matrix ι ι (Module.End R M) :=
  Matrix.of fun i j ↦ ∑ t with C.index i t = j, ρ (op (C.levelMulRep hJ i t))

@[simp]
theorem blockMatrix_apply [Fintype τ] [DecidableEq ι] (C : D.Certificate Γ c τ)
    (ρ : Representation R Δᵐᵒᵖ M) (hJ : J.toSubmonoid ≤ Δ) (i j : ι) :
    C.blockMatrix ρ hJ i j = ∑ t with C.index i t = j, ρ (op (C.levelMulRep hJ i t)) :=
  (rfl)

/-- With a single representative, as for a class set with one element, the block matrix has the
single entry `∑ₜ (· ∣ u(i, t) * xₜ)`. -/
theorem blockMatrix_apply_of_subsingleton [Fintype τ] [DecidableEq ι] [Subsingleton ι]
    (C : D.Certificate Γ c τ) (ρ : Representation R Δᵐᵒᵖ M) (hJ : J.toSubmonoid ≤ Δ) (i j : ι) :
    C.blockMatrix ρ hJ i j = ∑ t, ρ (op (C.levelMulRep hJ i t)) := by
  rw [blockMatrix_apply, Finset.filter_true_of_mem fun _ _ ↦ Subsingleton.elim _ _]

/-- **The block operator is multiplication by the block matrix**:
`(B m) i = ∑ⱼ B i j (m j)`. -/
theorem blockOperator_apply_eq_sum_blockMatrix [Fintype τ] [Fintype ι] [DecidableEq ι]
    (C : D.Certificate Γ c τ) (ρ : Representation R Δᵐᵒᵖ M) (hJ : J.toSubmonoid ≤ Δ) (m : ι → M)
    (i : ι) : C.blockOperator ρ hJ m i = ∑ j, C.blockMatrix ρ hJ i j (m j) := by
  simp only [blockOperator_apply, blockMatrix_apply, LinearMap.sum_apply]
  rw [← Finset.sum_fiberwise Finset.univ (C.index i)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  rw [(Finset.mem_filter.mp ht).2]

/-- **The block matrix corresponds to the block operator** under Mathlib's ring isomorphism
`endVecRingEquivMatrixEnd` between `Module.End R (ι → M)` and `Matrix ι ι (Module.End R M)`, so
composing block operators corresponds to multiplying block matrices. -/
theorem endVecRingEquivMatrixEnd_symm_blockMatrix [Fintype τ] [Fintype ι] [DecidableEq ι]
    (C : D.Certificate Γ c τ) (ρ : Representation R Δᵐᵒᵖ M) (hJ : J.toSubmonoid ≤ Δ) :
    (endVecRingEquivMatrixEnd ι R M).symm (C.blockMatrix ρ hJ) = C.blockOperator ρ hJ :=
  LinearMap.ext fun m ↦ funext fun i ↦ (C.blockOperator_apply_eq_sum_blockMatrix ρ hJ m i).symm

end Block

/-! ### The Hecke operator through a certificate -/

section Hecke

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (ρ : Representation R Δᵐᵒᵖ M) [IsHeckeTriple Δ J J]

/-- **The values of a Hecke operator at the representatives.** For a certificate of `D`,
`(T_η f) (c i) = ∑ₜ f (c σ(i, t)) ∣ (u(i, t) * xₜ)`: the value `f (c i * xₜ⁻¹)` of the level form
`f` at `d * c σ(i, t) * u(i, t)` is `f (c σ(i, t)) ∣ u(i, t)`. -/
theorem levelFormsHecke_apply_eq_sum [Fintype τ] (C : D.Certificate Γ c τ)
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) (i : ι) :
    (levelFormsHecke ρ Γ D f : G → M) (c i) =
      ∑ t, ρ (op (C.levelMulRep (IsHeckeTriple.left_le J) i t))
        ((f : G → M) (c (C.index i t))) := by
  rw [coe_levelFormsHecke_eq_sum_of_rightCosets ρ Γ D C.rep C.doubleCoset_rep_eq_iUnion
    C.rightCoset_rep_injective f, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  obtain ⟨d, hd, h⟩ := C.exists_mem_eq i t
  rw [levelSlash_apply, unop_op, h, levelForms_apply_mul_right f, levelForms_apply_mul_left f hd,
    restrictLevel_apply, apply_op_apply_op, levelMulRep_eq_mul, unop_op]

/-- **The Hecke operator through the block operator.** The values of `T_η f` at the `c i` are the
block operator of a certificate applied to the values of `f` at the `c j`. -/
theorem levelFormsHecke_apply_eq_blockOperator [Fintype τ] (C : D.Certificate Γ c τ)
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) :
    (fun i ↦ (levelFormsHecke ρ Γ D f : G → M) (c i)) =
      C.blockOperator ρ (IsHeckeTriple.left_le J) fun j ↦ (f : G → M) (c j) := by
  funext i
  rw [C.blockOperator_apply, C.levelFormsHecke_apply_eq_sum]

/-- **The Hecke operator through the block matrix**: `(T_η f) (c i) = ∑ⱼ B i j (f (c j))`. -/
theorem levelFormsHecke_apply_eq_sum_blockMatrix [Fintype τ] [Fintype ι] [DecidableEq ι]
    (C : D.Certificate Γ c τ)
    (f : levelForms (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ) (i : ι) :
    (levelFormsHecke ρ Γ D f : G → M) (c i) =
      ∑ j, C.blockMatrix ρ (IsHeckeTriple.left_le J) i j ((f : G → M) (c j)) := by
  rw [← C.blockOperator_apply_eq_sum_blockMatrix, ← C.levelFormsHecke_apply_eq_blockOperator]

variable {c : DoubleCoset.Quotient (Γ : Set G) J → G} (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)

/-- **The transport identity.** Let the `c q` be representatives of the double cosets
`q ∈ Γ \ G / J`. On the product of the invariants of the stabilizers `J ∩ (c q)⁻¹ Γ (c q)`, the
Hecke operator transported along evaluation at the `c q` (`Representation.levelFormsEquivPi`) is
the block operator of any certificate. -/
theorem coe_conj_levelFormsHecke_apply [Fintype τ] (C : D.Certificate Γ c τ)
    (m : levelFormsPi (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ c)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ((levelFormsEquivPi _ Γ c hc).conj (levelFormsHecke ρ Γ D) m q : M) =
      C.blockOperator ρ (IsHeckeTriple.left_le J) (fun p ↦ (m p : M)) q := by
  rw [LinearEquiv.conj_apply_apply, coe_levelFormsEquivPi_apply, C.levelFormsHecke_apply_eq_sum,
    blockOperator_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← coe_levelFormsEquivPi_apply c hc, LinearEquiv.apply_symm_apply]

include hc in
/-- **Independence of the certificate.** Two certificates of `D` relative to the same
representatives `c q` of `Γ \ G / J` have the same block operator on vectors whose coordinates
are invariant under the stabilizers `J ∩ (c q)⁻¹ Γ (c q)`. -/
theorem blockOperator_apply_eq_blockOperator_apply {τ' : Type*} [Fintype τ] [Fintype τ']
    (C : D.Certificate Γ c τ) (C' : D.Certificate Γ c τ')
    (m : levelFormsPi (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ c) :
    C.blockOperator ρ (IsHeckeTriple.left_le J) (fun q ↦ (m q : M)) =
      C'.blockOperator ρ (IsHeckeTriple.left_le J) fun q ↦ (m q : M) := by
  funext q
  rw [← coe_conj_levelFormsHecke_apply ρ hc C, ← coe_conj_levelFormsHecke_apply ρ hc C']

include hc in
/-- **The block operator preserves the stabilizer invariants.** On vectors whose coordinates are
invariant under the stabilizers `J ∩ (c q)⁻¹ Γ (c q)`, the block operator of a certificate again
has invariant coordinates. -/
theorem blockOperator_apply_mem_invariants [Fintype τ] (C : D.Certificate Γ c τ)
    (m : levelFormsPi (restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)) Γ c)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    C.blockOperator ρ (IsHeckeTriple.left_le J) (fun p ↦ (m p : M)) q ∈
      invariants ((restrictLevel ρ (IsHeckeTriple.left_le (H₁ := J) J)).comp
        (MonoidHom.op ((TauCeti.mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)) := by
  rw [← coe_conj_levelFormsHecke_apply ρ hc C]
  exact ((levelFormsEquivPi _ Γ c hc).conj (levelFormsHecke ρ Γ D) m q).property

end Hecke

end Certificate

end HeckeCoset
