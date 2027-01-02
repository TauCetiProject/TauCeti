/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.RepresentationTheory.InvariantForm.Radical
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
public import TauCeti.RepresentationTheory.Symmetric.Specht.SubmoduleTheorem
public import TauCeti.RepresentationTheory.Symmetric.Specht.TabloidForm
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Rank
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# The form radical of a Specht module and the modules `D^μ`

The tabloid form of the Young permutation module `M^μ` restricts to an invariant symmetric form on
the Specht module `S^μ`. Its radical `Nat.Partition.spechtFormRadical` is the subrepresentation
`S^μ ∩ (S^μ)^⊥`. Over a field, the form identifies `S^μ` with its dual when the radical is zero
(`TauCeti.spechtModuleEquivDual`). In all cases the quotient

`D^μ = S^μ / (S^μ ∩ (S^μ)^⊥)`

is James's module `TauCeti.jamesModule`. This file proves, over an arbitrary field `k` of any
characteristic, that `D^μ` is zero or irreducible, and that in the second case the radical is the
unique maximal subrepresentation of `S^μ`. The equivariant endomorphisms of a nonzero `D^μ` are the
scalars, and a nonzero `D^μ` is absolutely irreducible. The form descends to a nondegenerate form on
`D^μ`, which identifies `D^μ` with its dual.

Whether `D^μ` is zero is a question about the Gram matrix of the form: `D^μ` is nonzero exactly when
two polytabloids pair to a nonzero element of `k`, for instance when the order of the column group
of `μ` is not zero in `k`, and the dimension of `D^μ` is the rank of the Gram matrix of the standard
polytabloids. The last statement holds over every commutative ring.

## Main definitions

* `TauCeti.jamesModule`: the quotient `D^μ` of `S^μ` by the radical of its form.
* `TauCeti.jamesModuleForm`: the form on `D^μ`.
* `TauCeti.jamesModuleEquivDual`: the equivalence between `D^μ` and its dual.

## Main results

* `Nat.Partition.map_subtype_spechtFormRadical`: inside `M^μ` the radical is `S^μ ∩ (S^μ)^⊥`.
* `Nat.Partition.le_spechtFormRadical_of_ne_top` and
  `Nat.Partition.isCoatom_iff_eq_spechtFormRadical`: every proper subrepresentation of `S^μ`
  lies in the radical, which is the unique maximal one when it is proper.
* `TauCeti.isIrreducible_jamesModule_iff`: `D^μ` is irreducible exactly when it is not zero.
* `TauCeti.algebraMap_intertwiningMap_jamesModule_bijective` and
  `TauCeti.isAbsolutelyIrreducible_jamesModule`: a nonzero `D^μ` has only scalar equivariant
  endomorphisms and is absolutely irreducible.
* `TauCeti.isIrreducible_spechtModule_iff_spechtFormRadical_eq_bot`: when `D^μ` is not zero, `S^μ`
  is irreducible exactly when the radical is zero.
* `Nat.Partition.spechtFormRadical_eq_bot_of_natCast_factorial_ne_zero`: the form radical is zero
  over every field in which `n!` is not zero.
* `TauCeti.finrank_jamesModule`: over every commutative ring, the rank of `D^μ` is the rank of the
  Gram matrix of the standard polytabloids.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4:
  Theorem 4.9, and Chapter 11 for the modules `D^μ`.
-/

public section

namespace TauCeti

open YoungTableau
open YoungDiagram (ofPartition card_ofPartition)
open _root_.Nat.Partition (spechtFormRadical spechtFormRadical_def toSubmodule_spechtFormRadical
  mem_spechtFormRadical_iff spechtFormRadical_eq_top_iff_spechtModuleForm_eq_zero)
open _root_.LinearMap (BilinForm)
open _root_.Representation (IntertwiningMap)

variable {n : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-! ### The radical of the form -/

/-- A vector of `S^μ` lies in the form radical exactly when it is orthogonal to every
polytabloid. -/
theorem _root_.Nat.Partition.mem_spechtFormRadical_iff_polytabloid {μ : n.Partition}
    {v : spechtModule (R := R) μ} :
    v ∈ spechtFormRadical μ ↔ ∀ t : YoungTableau (ofPartition μ),
      tabloidForm (R := R) (shapePartition (ofPartition μ)) v.val (polytabloid (R := R) t) = 0 := by
  rw [mem_spechtFormRadical_iff]
  refine ⟨fun h t ↦ ?_, fun h w ↦ (spechtModuleForm_apply μ v w).trans <| LinearMap.mem_ker.mp <|
    spechtSubrepresentation_le_ker_iff.mpr h w.property⟩
  exact (spechtModuleForm_apply μ v ⟨_, polytabloid_mem_spechtSubrepresentation t⟩).symm.trans (h _)

/-- **Inside the Young permutation module the form radical is `S^μ ∩ (S^μ)^⊥`.** -/
theorem _root_.Nat.Partition.map_subtype_spechtFormRadical (μ : n.Partition) :
    (spechtFormRadical (R := R) μ).toSubmodule.map
        (spechtSubrepresentation (R := R) (ofPartition μ)).toSubmodule.subtype =
      (spechtSubrepresentation (R := R) (ofPartition μ) ⊓
        orthogonalSubrepresentation (spechtSubrepresentation (ofPartition μ))).toSubmodule := by
  have hform : spechtModuleForm (R := R) μ =
      (tabloidForm (R := R) (shapePartition (ofPartition μ))).restrict
        (spechtSubrepresentation (R := R) (ofPartition μ)).toSubmodule :=
    LinearMap.ext₂ (spechtModuleForm_apply μ)
  rw [toSubmodule_spechtFormRadical, hform, Subrepresentation.toSubmodule_inf,
    toSubmodule_orthogonalSubrepresentation]
  exact LinearMap.BilinForm.map_subtype_ker_restrict_eq_inf_orthogonal permutationForm_isRefl _

/-- The form radical is all of `S^μ` exactly when any two polytabloids are orthogonal. -/
theorem _root_.Nat.Partition.spechtFormRadical_eq_top_iff {μ : n.Partition} :
    spechtFormRadical (R := R) μ = ⊤ ↔ ∀ s t : YoungTableau (ofPartition μ),
      tabloidForm (R := R) (shapePartition (ofPartition μ)) (polytabloid (R := R) s)
        (polytabloid (R := R) t) = 0 := by
  constructor
  · intro h s
    exact Nat.Partition.mem_spechtFormRadical_iff_polytabloid.mp
      (h ▸ Subrepresentation.mem_top :
        (⟨_, polytabloid_mem_spechtSubrepresentation s⟩ : spechtModule (R := R) μ) ∈
          spechtFormRadical μ)
  · intro h
    refine eq_top_iff.mpr fun v _ ↦
      Nat.Partition.mem_spechtFormRadical_iff_polytabloid.mpr fun t ↦ ?_
    exact (permutationForm_comm _ _).trans <| LinearMap.mem_ker.mp <|
      spechtSubrepresentation_le_ker_iff.mpr (h t) v.property

/-- **The form radical is proper when the order of the column group is not zero**: if the order of
the column group of a tableau `t` of shape `μ` is not zero in the coefficient ring, then the form
radical of `S^μ` is not all of `S^μ`. -/
theorem _root_.Nat.Partition.spechtFormRadical_ne_top_of_natCard_colSubgroup_ne_zero
    {μ : n.Partition} (t : YoungTableau (ofPartition μ)) (h : (Nat.card (colSubgroup t) : R) ≠ 0) :
    spechtFormRadical (R := R) μ ≠ ⊤ := fun htop ↦
  -- The order of the column group of `t` is the value of the form at `e_t` and itself.
  h <| (tabloidForm_polytabloid_self t).symm.trans
    (Nat.Partition.spechtFormRadical_eq_top_iff.mp htop t t)

/-! ### The module `D^μ` -/

/-- **James's module `D^μ`**: the quotient of the Specht module `S^μ` by the radical of its form,
bundled as a finitely generated representation of `Sₙ`. We use the kernel presentation of the
radical so that `TauCeti.Representation.IsInvariantForm.quotientForm` applies directly. -/
noncomputable abbrev jamesModule (μ : n.Partition) : FDRep R (Equiv.Perm (Fin n)) :=
  FDRep.of (isInvariantForm_spechtModuleForm (R := R) μ).kerSubrepresentation.quotient

/-- James's module is the quotient by the Specht form radical. -/
theorem _root_.Nat.Partition.jamesModule_eq_quotient (μ : n.Partition) :
    jamesModule (R := R) μ = FDRep.of (μ.spechtFormRadical (R := R)).quotient :=
  congrArg (fun U : Subrepresentation (spechtModule (R := R) μ).ρ ↦ FDRep.of U.quotient)
    (μ.spechtFormRadical_def (R := R)).symm

/-- `D^μ` is nonzero exactly when the form radical of `S^μ` is proper. -/
theorem nontrivial_jamesModule_iff {μ : n.Partition} :
    Nontrivial (jamesModule (R := R) μ) ↔ spechtFormRadical (R := R) μ ≠ ⊤ := by
  rw [μ.jamesModule_eq_quotient]
  exact Submodule.Quotient.nontrivial_iff.trans
    (Subrepresentation.toSubmodule_inj (ρ₂ := ⊤)).not

/-- **The form on `D^μ`** induced by the form on `S^μ`. -/
noncomputable def jamesModuleForm (μ : n.Partition) : BilinForm R (jamesModule (R := R) μ) :=
  (isInvariantForm_spechtModuleForm μ).quotientForm (isSymm_spechtModuleForm μ).isRefl

/-- The form on `D^μ` is computed on representatives in `S^μ`. -/
@[simp]
theorem jamesModuleForm_mk_mk (μ : n.Partition) (v w : spechtModule (R := R) μ) :
    jamesModuleForm μ (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      spechtModuleForm μ v w :=
  (isInvariantForm_spechtModuleForm μ).quotientForm_mk_mk _ v w

/-- The form on `D^μ` is symmetric. -/
theorem isSymm_jamesModuleForm (μ : n.Partition) : (jamesModuleForm (R := R) μ).IsSymm :=
  (isInvariantForm_spechtModuleForm μ).isSymm_quotientForm (isSymm_spechtModuleForm μ)

/-- The form on `D^μ` is invariant under the symmetric group. -/
theorem isInvariantForm_jamesModuleForm (μ : n.Partition) :
    Representation.IsInvariantForm (jamesModule (R := R) μ).ρ (jamesModuleForm μ) :=
  (isInvariantForm_spechtModuleForm μ).isInvariantForm_quotientForm _

/-- **The form on `D^μ` is nondegenerate**, over every commutative ring. -/
theorem nondegenerate_jamesModuleForm (μ : n.Partition) :
    (jamesModuleForm (R := R) μ).Nondegenerate :=
  (isInvariantForm_spechtModuleForm μ).nondegenerate_quotientForm _

/-- **The rank of `D^μ` is the rank of the Gram matrix** of the standard polytabloids, over every
commutative ring. -/
theorem finrank_jamesModule (μ : n.Partition) :
    Module.finrank R (jamesModule (R := R) μ) =
      (Matrix.of fun S T : StandardYoungTableau (ofPartition μ) ↦
        tabloidForm (R := R) (shapePartition (ofPartition μ))
          (polytabloid (R := R) S.toTableau) (polytabloid (R := R) T.toTableau)).rank := by
  -- The classes of the standard polytabloids span `D^μ`, and their Gram matrix for the
  -- nondegenerate form on `D^μ` is the Gram matrix of the standard polytabloids.
  let v (S : StandardYoungTableau (ofPartition μ)) : jamesModule (R := R) μ :=
    Submodule.Quotient.mk (spechtModuleStandardBasis (R := R) μ S)
  let q := (isInvariantForm_spechtModuleForm (R := R) μ).kerSubrepresentation.toSubmodule.mkQ
  have hv : Submodule.span R (Set.range v) = ⊤ :=
    (congrArg (Submodule.span R)
      (Set.range_comp (⇑q) (⇑(spechtModuleStandardBasis (R := R) μ)))).trans <|
        Submodule.span_image_eq_top_of_surjective (spechtModuleStandardBasis (R := R) μ).span_eq
          (Submodule.mkQ_surjective _)
  refine (LinearMap.BilinForm.rank_toMatrixAux_eq_finrank
    (nondegenerate_jamesModuleForm (R := R) μ).2 hv).symm.trans <|
      congrArg Matrix.rank <| Matrix.ext fun S T ↦ ?_
  rw [LinearMap.BilinForm.toMatrixAux_apply, Matrix.of_apply]
  refine (jamesModuleForm_mk_mk μ (spechtModuleStandardBasis (R := R) μ S)
    (spechtModuleStandardBasis (R := R) μ T)).trans ?_
  rw [spechtModuleForm_apply]
  exact congrArg₂ (fun v w ↦ tabloidForm (R := R) (shapePartition (ofPartition μ)) v w)
    (coe_spechtModuleStandardBasis μ S) (coe_spechtModuleStandardBasis μ T)

/-! ### The operator `v ↦ ⟨v, e_t⟩ e_t` on the Specht module -/

/-- For every tableau `t` of shape `μ`, some element of the group algebra of `Sₙ` acts on the Specht
module `S^μ` by `v ↦ ⟨v, e_t⟩ e_t`, over any commutative ring. The image of this operator is
contained in the span of `e_t`, and the operator is zero when `e_t` is orthogonal to `S^μ`. -/
theorem exists_asAlgebraHom_spechtModule_eq_smul {μ : n.Partition}
    (t : YoungTableau (ofPartition μ)) :
    ∃ a : MonoidAlgebra R (Equiv.Perm (Fin n)), ∀ v : spechtModule (R := R) μ,
      _root_.Representation.asAlgebraHom (spechtModule (R := R) μ).ρ a v =
        spechtModuleForm μ v ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ •
          (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
            spechtModule (R := R) μ) := by
  classical
  -- Take the column antisymmetrizer of `t`, with its labels renamed.
  let φ := (finCongr (card_ofPartition μ).symm).permCongrHom
  have hφ (σ) : (finCongr (card_ofPartition μ).symm).permCongr (φ.symm σ) = σ := by
    rw [← Equiv.permCongrHom_coe, MulEquiv.apply_symm_apply]
  refine ⟨MonoidAlgebra.domCongr R R φ.symm (columnAntisymmetrizer (R := R) t), fun v ↦ ?_⟩
  have hρ : (spechtModule (R := R) μ).ρ.comp φ.symm.toMonoidHom =
      (spechtSubrepresentation (R := R) (ofPartition μ)).toRepresentation :=
    MonoidHom.ext fun σ ↦ LinearMap.ext fun w ↦ by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, spechtModule_ρ_apply, hφ]
  rw [_root_.Representation.asAlgebraHom_domCongr, hρ]
  refine Subtype.ext ?_
  rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
  refine (asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul t v.val).trans ?_
  exact congrArg (· • polytabloid (R := R) t) (spechtModuleForm_apply μ v
    ⟨_, polytabloid_mem_spechtSubrepresentation t⟩).symm

end CommRing

/-! ### Simplicity over a field

`Nat.Partition.spechtFormRadical_def` and `Nat.Partition.jamesModule_eq_quotient` let us apply
the results on an invariant form `B` for which an element of the group algebra acts by
`v ↦ B(v, e) e`. -/

section Field

variable {k : Type*} [Field k]

/-- **James's submodule theorem inside the Specht module.** Over any field, every proper
subrepresentation of `S^μ` lies in the form radical. -/
theorem _root_.Nat.Partition.le_spechtFormRadical_of_ne_top {μ : n.Partition}
    {U : Subrepresentation (spechtModule (R := k) μ).ρ} (hU : U ≠ ⊤) :
    U ≤ spechtFormRadical μ := by
  rw [spechtFormRadical_def]
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).le_kerSubrepresentation_of_ne_top ha
    (cyclicSubrepresentation_spechtModule_polytabloid_eq_top t) hU

/-- **The form radical is the unique maximal subrepresentation of `S^μ`**, over any field over which
it is proper. -/
theorem _root_.Nat.Partition.isCoatom_iff_eq_spechtFormRadical {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) {U : Subrepresentation (spechtModule (R := k) μ).ρ} :
    IsCoatom U ↔ U = spechtFormRadical μ := by
  rw [spechtFormRadical_def]
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).isCoatom_iff_eq_kerSubrepresentation ha
    (cyclicSubrepresentation_spechtModule_polytabloid_eq_top t)
    (spechtFormRadical_eq_top_iff_spechtModuleForm_eq_zero.not.mp h)

/-- **`D^μ` is zero or irreducible**, over any field: it is irreducible exactly when the form
radical of `S^μ` is proper. -/
theorem isIrreducible_jamesModule_iff {μ : n.Partition} :
    _root_.Representation.IsIrreducible (jamesModule (R := k) μ).ρ ↔
      spechtFormRadical (R := k) μ ≠ ⊤ := by
  refine ⟨fun h ↦ nontrivial_jamesModule_iff.mp h.nontrivial, fun h ↦ ?_⟩
  exact Subrepresentation.isSimpleOrder_quotient_iff_isCoatom.mpr
    ((Nat.Partition.isCoatom_iff_eq_spechtFormRadical h).mpr
      (μ.spechtFormRadical_def (R := k)).symm)

/-- **The equivariant endomorphisms of a nonzero `D^μ` are the scalars**, over any field: this holds
as soon as the form radical of `S^μ` is proper. -/
theorem algebraMap_intertwiningMap_jamesModule_bijective {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) :
    Function.Bijective (algebraMap k
      (IntertwiningMap (jamesModule (R := k) μ).ρ (jamesModule (R := k) μ).ρ)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ)
    |>.algebraMap_intertwiningMap_quotient_kerSubrepresentation_bijective ha
      (cyclicSubrepresentation_spechtModule_polytabloid_eq_top t)
      (spechtFormRadical_eq_top_iff_spechtModuleForm_eq_zero.not.mp h)

/-- **A nonzero `D^μ` is absolutely irreducible**, over any field: this holds as soon as the form
radical of `S^μ` is proper. -/
theorem isAbsolutelyIrreducible_jamesModule {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) :
    _root_.Representation.IsAbsolutelyIrreducible (jamesModule (R := k) μ).ρ := by
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).isAbsolutelyIrreducible_quotient_kerSubrepresentation
    ha (cyclicSubrepresentation_spechtModule_polytabloid_eq_top t)
    (spechtFormRadical_eq_top_iff_spechtModuleForm_eq_zero.not.mp h)

/-- When the form radical of `S^μ` is proper, the Specht module `S^μ` is irreducible exactly when
its form radical is zero. -/
theorem isIrreducible_spechtModule_iff_spechtFormRadical_eq_bot {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) :
    _root_.Representation.IsIrreducible (spechtModule (R := k) μ).ρ ↔
      spechtFormRadical (R := k) μ = ⊥ := by
  refine ⟨fun hirr ↦ (hirr.eq_bot_or_eq_top _).resolve_right h, fun hbot ↦ ?_⟩
  exact isSimpleOrder_iff_isCoatom_bot.mpr
    ((Nat.Partition.isCoatom_iff_eq_spechtFormRadical h).mpr hbot.symm)

/-- **The form radical of `S^μ` is zero over every field in which `n!` is not zero.**
This supplies the hypothesis of `TauCeti.spechtModuleEquivDual` in `Specht.SelfDual`. -/
theorem _root_.Nat.Partition.spechtFormRadical_eq_bot_of_natCast_factorial_ne_zero
    (μ : n.Partition) (h : (n.factorial : k) ≠ 0) : μ.spechtFormRadical (R := k) = ⊥ := by
  have hdisj := disjoint_orthogonalSubrepresentation_spechtSubrepresentation (k := k)
    (ofPartition μ) (by rwa [card_ofPartition])
  refine Subrepresentation.toSubmodule_injective <|
    Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_
  rw [μ.map_subtype_spechtFormRadical (R := k), hdisj.eq_bot, Subrepresentation.toSubmodule_bot,
    Subrepresentation.toSubmodule_bot, Submodule.map_bot]

/-- **`D^μ` is self-dual**, over any field: the form on `D^μ` identifies it with its dual
representation. -/
noncomputable def jamesModuleEquivDual (μ : n.Partition) :
    _root_.Representation.Equiv (jamesModule (R := k) μ).ρ
      (_root_.Representation.dual (jamesModule (R := k) μ).ρ) :=
  (isInvariantForm_jamesModuleForm μ).equivDual (nondegenerate_jamesModuleForm μ)

/-- The self-duality of `D^μ` sends `x` to the functional `y ↦ B(x, y)`. -/
@[simp]
theorem jamesModuleEquivDual_apply (μ : n.Partition) (x y : jamesModule (R := k) μ) :
    jamesModuleEquivDual μ x y = jamesModuleForm μ x y :=
  Representation.IsInvariantForm.equivDual_apply _ _ x y

end Field

end TauCeti
