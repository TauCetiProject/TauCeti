/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.Radical
public import TauCeti.RepresentationTheory.Symmetric.Specht.SelfDual
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import Mathlib.RepresentationTheory.Maschke
import TauCeti.LinearAlgebra.BilinearForm.Rank
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible.Quotient
import TauCeti.RepresentationTheory.Symmetric.Specht.SubmoduleTheorem

/-!
# The form radical of a Specht module and the modules `D^μ`

The tabloid form of the Young permutation module `M^μ` restricts to an invariant symmetric form on
the Specht module `S^μ`. Its radical `S^μ ∩ (S^μ)^⊥` is a subrepresentation, which vanishes over an
ordered field but not in general over a field of positive characteristic. The quotient

`D^μ = S^μ / (S^μ ∩ (S^μ)^⊥)`

is James's module `TauCeti.jamesModule`. This file proves, over an arbitrary field `k` of any
characteristic, that `D^μ` is zero or irreducible, and that in the second case the radical is the
unique maximal subrepresentation of `S^μ`, so that `D^μ` is its only irreducible quotient. The
equivariant endomorphisms of a nonzero `D^μ` are the scalars; hence `D^μ` is absolutely irreducible.
The form descends to a nondegenerate form on `D^μ`, which identifies `D^μ` with its dual.

Whether `D^μ` is zero is a question about the Gram matrix of the form: `D^μ` is nonzero exactly when
two polytabloids pair to a nonzero element of `k`, for instance when the order of the column group
of `μ` is not zero in `k`, and the dimension of `D^μ` is the rank of the Gram matrix of the standard
polytabloids.

## Main definitions

* `TauCeti.spechtFormRadical`: the radical of the form on `S^μ`, as a subrepresentation.
* `TauCeti.jamesModule`: the quotient `D^μ` of `S^μ` by the radical of its form.
* `TauCeti.jamesModuleForm`: the form on `D^μ`.
* `TauCeti.jamesModuleEquivDual`: the equivalence between `D^μ` and its dual.

## Main results

* `TauCeti.map_subtype_spechtFormRadical`: inside `M^μ` the radical is `S^μ ∩ (S^μ)^⊥`.
* `TauCeti.le_spechtFormRadical_of_ne_top` and `TauCeti.isCoatom_iff_eq_spechtFormRadical`: every
  proper subrepresentation of `S^μ` lies in the radical, which is the unique maximal one when it is
  proper.
* `TauCeti.isIrreducible_jamesModule_iff`: `D^μ` is irreducible exactly when it is not zero.
* `TauCeti.algebraMap_intertwiningMap_jamesModule_bijective` and
  `TauCeti.isAbsolutelyIrreducible_jamesModule`: a nonzero `D^μ` has only scalar equivariant
  endomorphisms and is absolutely irreducible.
* `TauCeti.isIrreducible_spechtModule_iff_spechtFormRadical_eq_bot`: when `D^μ` is not zero, `S^μ`
  is irreducible exactly when the radical is zero.
* `TauCeti.isIrreducible_spechtModule_of_natCast_factorial_ne_zero`: `S^μ` is irreducible over every
  field in which `n!` is not zero.
* `TauCeti.finrank_jamesModule`: the dimension of `D^μ` is the rank of the Gram matrix of the
  standard polytabloids.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4:
  Theorem 4.9, and Chapter 11 for the modules `D^μ`.
-/

public section

namespace TauCeti

open YoungTableau
open YoungDiagram (ofPartition card_ofPartition)
open _root_.LinearMap (BilinForm)
open _root_.Representation (IntertwiningMap cyclicSubrepresentation)

variable {n : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-! ### The radical of the form -/

/-- **The form radical** of the Specht module `S^μ`: the subrepresentation of the vectors orthogonal
to all of `S^μ` for the tabloid form. -/
noncomputable def spechtFormRadical (μ : n.Partition) :
    Subrepresentation (spechtModule (R := R) μ).ρ :=
  (isInvariantForm_spechtModuleForm μ).kerSubrepresentation

/-- The form radical carries the kernel of the form on the Specht module. -/
@[simp]
theorem toSubmodule_spechtFormRadical (μ : n.Partition) :
    (spechtFormRadical (R := R) μ).toSubmodule = LinearMap.ker (spechtModuleForm (R := R) μ) :=
  Representation.IsInvariantForm.toSubmodule_kerSubrepresentation _

/-- A vector of `S^μ` lies in the form radical exactly when it is orthogonal to every vector of
`S^μ`. -/
theorem mem_spechtFormRadical_iff {μ : n.Partition} {v : spechtModule (R := R) μ} :
    v ∈ spechtFormRadical μ ↔ ∀ w : spechtModule (R := R) μ, spechtModuleForm μ v w = 0 :=
  (Representation.IsInvariantForm.mem_kerSubrepresentation _).trans LinearMap.ext_iff

/-- A linear form on `M^μ` vanishing on the polytabloids vanishes on `S^μ`. -/
private theorem spechtSubrepresentation_le_ker_of_forall_polytabloid {μ : YoungDiagram}
    {f : (permutationModule (R := R) (shapePartition μ)).V →ₗ[R] R}
    (h : ∀ t : YoungTableau μ, f (polytabloid (R := R) t) = 0) :
    (spechtSubrepresentation (R := R) μ).toSubmodule ≤ LinearMap.ker f := by
  rw [spechtSubrepresentation_toSubmodule, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact h t

/-- A vector of `S^μ` lies in the form radical exactly when it is orthogonal to every
polytabloid. -/
theorem mem_spechtFormRadical_iff_polytabloid {μ : n.Partition} {v : spechtModule (R := R) μ} :
    v ∈ spechtFormRadical μ ↔ ∀ t : YoungTableau (ofPartition μ),
      tabloidForm (R := R) (shapePartition (ofPartition μ)) v.val (polytabloid (R := R) t) = 0 := by
  rw [mem_spechtFormRadical_iff]
  refine ⟨fun h t ↦ ?_, fun h w ↦ (spechtModuleForm_apply μ v w).trans <| LinearMap.mem_ker.mp <|
    spechtSubrepresentation_le_ker_of_forall_polytabloid h w.property⟩
  exact (spechtModuleForm_apply μ v ⟨_, polytabloid_mem_spechtSubrepresentation t⟩).symm.trans (h _)

/-- **Inside the Young permutation module the form radical is `S^μ ∩ (S^μ)^⊥`.** -/
theorem map_subtype_spechtFormRadical (μ : n.Partition) :
    (spechtFormRadical (R := R) μ).toSubmodule.map
        (spechtSubrepresentation (R := R) (ofPartition μ)).toSubmodule.subtype =
      (spechtSubrepresentation (R := R) (ofPartition μ) ⊓
        orthogonalSubrepresentation (spechtSubrepresentation (ofPartition μ))).toSubmodule := by
  ext v
  rw [Subrepresentation.toSubmodule_inf, toSubmodule_orthogonalSubrepresentation, Submodule.mem_inf,
    LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.property, fun w hw ↦ (permutationForm_comm _ _).trans <|
      (spechtModuleForm_apply μ v ⟨w, hw⟩).symm.trans (mem_spechtFormRadical_iff.mp hv ⟨w, hw⟩)⟩
  · rintro ⟨hv, h⟩
    exact ⟨⟨v, hv⟩, mem_spechtFormRadical_iff.mpr fun w ↦
      (spechtModuleForm_apply μ ⟨v, hv⟩ w).trans <|
        (permutationForm_comm _ _).trans (h w.val w.property), rfl⟩

/-- The form radical is all of `S^μ` exactly when any two polytabloids are orthogonal. -/
theorem spechtFormRadical_eq_top_iff {μ : n.Partition} :
    spechtFormRadical (R := R) μ = ⊤ ↔ ∀ s t : YoungTableau (ofPartition μ),
      tabloidForm (R := R) (shapePartition (ofPartition μ)) (polytabloid (R := R) s)
        (polytabloid (R := R) t) = 0 := by
  constructor
  · intro h s
    exact mem_spechtFormRadical_iff_polytabloid.mp
      (h ▸ Subrepresentation.mem_top :
        (⟨_, polytabloid_mem_spechtSubrepresentation s⟩ : spechtModule (R := R) μ) ∈
          spechtFormRadical μ)
  · intro h
    refine eq_top_iff.mpr fun v _ ↦ mem_spechtFormRadical_iff_polytabloid.mpr fun t ↦ ?_
    exact (permutationForm_comm _ _).trans <| LinearMap.mem_ker.mp <|
      spechtSubrepresentation_le_ker_of_forall_polytabloid (h t) v.property

/-- **The form radical is proper when the order of the column group is not zero** in the coefficient
ring, because that order is the value of the form at a polytabloid and itself. -/
theorem spechtFormRadical_ne_top_of_natCard_colSubgroup_ne_zero {μ : n.Partition}
    (t : YoungTableau (ofPartition μ)) (h : (Nat.card (colSubgroup t) : R) ≠ 0) :
    spechtFormRadical (R := R) μ ≠ ⊤ := fun htop ↦
  h <| (tabloidForm_polytabloid_self t).symm.trans (spechtFormRadical_eq_top_iff.mp htop t t)

/-- Over an ordered commutative ring, such as `ℤ` or `ℚ`, the form radical is zero. -/
@[simp]
theorem spechtFormRadical_eq_bot [LinearOrder R] [IsStrictOrderedRing R] (μ : n.Partition) :
    spechtFormRadical (R := R) μ = ⊥ :=
  Subrepresentation.toSubmodule_injective <| (toSubmodule_spechtFormRadical μ).trans <|
    LinearMap.separatingLeft_iff_ker_eq_bot.mp (nondegenerate_spechtModuleForm μ).1

/-! ### The module `D^μ` -/

/-- **James's module `D^μ`**: the quotient of the Specht module `S^μ` by the radical of its form,
bundled as a finitely generated representation of `Sₙ`. -/
noncomputable abbrev jamesModule (μ : n.Partition) : FDRep R (Equiv.Perm (Fin n)) :=
  FDRep.of (spechtFormRadical (R := R) μ).quotient

/-- `D^μ` is nonzero exactly when the form radical of `S^μ` is proper. -/
theorem nontrivial_jamesModule_iff {μ : n.Partition} :
    Nontrivial (jamesModule (R := R) μ) ↔ spechtFormRadical (R := R) μ ≠ ⊤ :=
  Submodule.Quotient.nontrivial_iff.trans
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

/-! ### The Specht module is generated by a polytabloid -/

/-- The Specht module `S^μ` is generated by any one of its polytabloids. -/
theorem cyclicSubrepresentation_spechtModule_polytabloid {μ : n.Partition}
    (t : YoungTableau (ofPartition μ)) :
    cyclicSubrepresentation (spechtModule (R := R) μ).ρ
      ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ = ⊤ := by
  refine Subrepresentation.toSubmodule_injective ?_
  rw [_root_.Representation.toSubmodule_cyclicSubrepresentation, Subrepresentation.toSubmodule_top,
    ← spechtSubrepresentation_span_orbit_polytabloid_eq_top t]
  exact congrArg _ ((finCongr (card_ofPartition μ).symm).permCongrHom.surjective.range_comp
    fun σ ↦ (spechtSubrepresentation (R := R) (ofPartition μ)).toRepresentation σ
      ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩)

/-- On the partition-indexed Specht module some element of the group algebra acts as the rank-one
operator `v ↦ ⟨v, e_t⟩ e_t`: the column antisymmetrizer of `t`, with the labels renamed. -/
private theorem exists_asAlgebraHom_spechtModule_eq_smul {μ : n.Partition}
    (t : YoungTableau (ofPartition μ)) :
    ∃ a : MonoidAlgebra R (Equiv.Perm (Fin n)), ∀ v : spechtModule (R := R) μ,
      _root_.Representation.asAlgebraHom (spechtModule (R := R) μ).ρ a v =
        spechtModuleForm μ v ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ •
          (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
            spechtModule (R := R) μ) := by
  classical
  let φ := (finCongr (card_ofPartition μ).symm).permCongrHom
  refine ⟨MonoidAlgebra.domCongr R R φ.symm (columnAntisymmetrizer (R := R) t), fun v ↦ ?_⟩
  have hρ : (spechtModule (R := R) μ).ρ.comp φ.symm.toMonoidHom =
      (spechtSubrepresentation (R := R) (ofPartition μ)).toRepresentation :=
    MonoidHom.ext fun σ ↦ congrArg _ (φ.apply_symm_apply σ)
  rw [_root_.Representation.asAlgebraHom_domCongr, hρ]
  refine Subtype.ext ?_
  rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
  refine (asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul t v.val).trans ?_
  exact congrArg (· • polytabloid (R := R) t) (spechtModuleForm_apply μ v
    ⟨_, polytabloid_mem_spechtSubrepresentation t⟩).symm

end CommRing

/-! ### Simplicity over a field -/

section Field

variable {k : Type*} [Field k]

/-- **James's submodule theorem inside the Specht module.** Over any field, every proper
subrepresentation of `S^μ` lies in the form radical. -/
theorem le_spechtFormRadical_of_ne_top {μ : n.Partition}
    {U : Subrepresentation (spechtModule (R := k) μ).ρ} (hU : U ≠ ⊤) :
    U ≤ spechtFormRadical μ := by
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).le_kerSubrepresentation_of_ne_top ha
    (cyclicSubrepresentation_spechtModule_polytabloid t) hU

/-- The form on `S^μ` is not zero when the form radical is proper. -/
private theorem spechtModuleForm_ne_zero {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) : spechtModuleForm (R := k) μ ≠ 0 :=
  mt (isInvariantForm_spechtModuleForm μ).kerSubrepresentation_eq_top_iff.mpr h

/-- **The form radical is the unique maximal subrepresentation of `S^μ`**, over any field over which
it is proper. -/
theorem isCoatom_iff_eq_spechtFormRadical {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) {U : Subrepresentation (spechtModule (R := k) μ).ρ} :
    IsCoatom U ↔ U = spechtFormRadical μ := by
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).isCoatom_iff_eq_kerSubrepresentation ha
    (cyclicSubrepresentation_spechtModule_polytabloid t) (spechtModuleForm_ne_zero h)

/-- **`D^μ` is zero or irreducible**, over any field: it is irreducible exactly when the form
radical of `S^μ` is proper. -/
theorem isIrreducible_jamesModule_iff {μ : n.Partition} :
    _root_.Representation.IsIrreducible (jamesModule (R := k) μ).ρ ↔
      spechtFormRadical (R := k) μ ≠ ⊤ := by
  refine ⟨fun h ↦ nontrivial_jamesModule_iff.mp h.nontrivial, fun h ↦ ?_⟩
  exact Subrepresentation.isIrreducible_quotient_iff_isCoatom.mpr
    ((isCoatom_iff_eq_spechtFormRadical h).mpr rfl)

/-- **The equivariant endomorphisms of a nonzero `D^μ` are the scalars**, over any field. -/
theorem algebraMap_intertwiningMap_jamesModule_bijective {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) :
    Function.Bijective (algebraMap k
      (IntertwiningMap (jamesModule (R := k) μ).ρ (jamesModule (R := k) μ).ρ)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).algebraMap_intertwiningMap_quotient_bijective ha
    (cyclicSubrepresentation_spechtModule_polytabloid t) (spechtModuleForm_ne_zero h)

/-- **A nonzero `D^μ` is absolutely irreducible**, over any field. -/
theorem isAbsolutelyIrreducible_jamesModule {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) :
    _root_.Representation.IsAbsolutelyIrreducible (jamesModule (R := k) μ).ρ := by
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).isAbsolutelyIrreducible_quotient_kerSubrepresentation
    ha (cyclicSubrepresentation_spechtModule_polytabloid t) (spechtModuleForm_ne_zero h)

/-- When `D^μ` is not zero, the Specht module `S^μ` is irreducible exactly when its form radical is
zero. -/
theorem isIrreducible_spechtModule_iff_spechtFormRadical_eq_bot {μ : n.Partition}
    (h : spechtFormRadical (R := k) μ ≠ ⊤) :
    _root_.Representation.IsIrreducible (spechtModule (R := k) μ).ρ ↔
      spechtFormRadical (R := k) μ = ⊥ := by
  refine ⟨fun hirr ↦ (hirr.eq_bot_or_eq_top _).resolve_right h, fun hbot ↦ ?_⟩
  exact isSimpleOrder_iff_isCoatom_bot.mpr
    ((isCoatom_iff_eq_spechtFormRadical h).mpr hbot.symm)

/-- **Specht modules are irreducible over every field in which `n!` is not zero**, that is, over a
field of characteristic zero or of characteristic larger than `n`. -/
theorem isIrreducible_spechtModule_of_natCast_factorial_ne_zero (μ : n.Partition)
    (h : (n.factorial : k) ≠ 0) :
    _root_.Representation.IsIrreducible (spechtModule (R := k) μ).ρ := by
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  have hdvd : Nat.card (colSubgroup t) ∣ n.factorial := by
    refine (colSubgroup t).card_subgroup_dvd_card.trans (dvd_of_eq ?_)
    rw [Nat.card_perm, Nat.card_fin, card_ofPartition]
  have htop : spechtFormRadical (R := k) μ ≠ ⊤ :=
    spechtFormRadical_ne_top_of_natCard_colSubgroup_ne_zero t
      (ne_zero_of_dvd_ne_zero h (Nat.cast_dvd_cast hdvd))
  refine (isIrreducible_spechtModule_iff_spechtFormRadical_eq_bot htop).mpr ?_
  -- By Maschke's theorem the radical has a complement, which is not contained in the radical
  -- unless the radical is zero.
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : k) := ⟨by rwa [Nat.card_perm, Nat.card_fin]⟩
  obtain ⟨U, hU⟩ := exists_isCompl (spechtFormRadical (R := k) μ)
  by_cases hUtop : U = ⊤
  · exact eq_bot_of_isCompl_top (hUtop ▸ hU)
  · have hbot : U = ⊥ :=
      le_bot_iff.mp (hU.disjoint.symm le_rfl (le_spechtFormRadical_of_ne_top hUtop))
    exact absurd (eq_top_of_isCompl_bot (hbot ▸ hU)) htop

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

/-- **The dimension of `D^μ` is the rank of the Gram matrix** of the standard polytabloids. -/
theorem finrank_jamesModule (μ : n.Partition) :
    Module.finrank k (jamesModule (R := k) μ) =
      (Matrix.of fun S T : StandardYoungTableau (ofPartition μ) ↦
        tabloidForm (R := k) (shapePartition (ofPartition μ))
          (polytabloid (R := k) S.toTableau) (polytabloid (R := k) T.toTableau)).rank := by
  classical
  have h : (Matrix.of fun S T : StandardYoungTableau (ofPartition μ) ↦
      tabloidForm (R := k) (shapePartition (ofPartition μ))
        (polytabloid (R := k) S.toTableau) (polytabloid (R := k) T.toTableau)) =
      LinearMap.BilinForm.toMatrix (spechtModuleStandardBasis μ) (spechtModuleForm (R := k) μ) := by
    ext S T
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply, spechtModuleForm_apply]
    exact congrArg₂ (fun v w ↦ tabloidForm (R := k) (shapePartition (ofPartition μ)) v w)
      (coe_spechtModuleStandardBasis μ S).symm
      (coe_spechtModuleStandardBasis μ T).symm
  rw [h, ← LinearMap.BilinForm.finrank_quotient_ker_eq_rank_toMatrix]
  exact (Submodule.quotEquivOfEq _ _ (toSubmodule_spechtFormRadical μ)).finrank_eq

end Field

end TauCeti
