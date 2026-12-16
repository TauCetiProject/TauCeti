/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.ScalarExtension
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.GroupTheory.QuotientGroup.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Form
public import TauCeti.RepresentationTheory.Symmetric.Relabel
public import TauCeti.RepresentationTheory.Symmetric.TableauSubgroupConjugacy

/-!
# Polytabloids and the Specht module

The Young permutation module `M^μ` over a commutative ring `R` is the representation of `Sₙ` on the
  `μ`-tabloids,
which are the left cosets of the Young subgroup of the shape of `μ`.  A `μ`-tableau `t` names one
of them, its **tabloid** `{t}`, and antisymmetrizing that tabloid over the column group of `t`
produces the **polytabloid**

`e_t = b_t · {t} ∈ M^μ`.

The **Specht module** `S^μ` is the submodule of `M^μ` spanned by the polytabloids.  It is a
subrepresentation, because relabeling a tableau translates its polytabloid:
`e_{σt} = σ · e_t`.  Since the symmetric group acts transitively on tableaux, `S^μ` is in fact
the span of the orbit of a single polytabloid.

The conventions here have to be used together: `M^μ` is a **left** module on the **left** cosets
of the Young subgroup, the polytabloid is the **column** antisymmetrization `b_t · {t}` of the
tabloid, and the Young symmetrizer is `c_t = a_t b_t`.  The opposite choices produce the dual
Specht module.

The bridge between the two indexings is `rowYoungConjugator t`, the permutation carrying the
consecutive-block labeling of the shape of `μ` to the labeling of `t`: its coset is the tabloid of
`t`, and conjugation by it carries the Young subgroup onto the row group of `t`. The tabloid of `t`
is therefore fixed exactly by the row group, which is what makes the polytabloid nonzero over a
nontrivial coefficient ring: the column group meets the row group trivially, so the tabloids
appearing in `e_t` are pairwise distinct and the coefficient of `{t}` itself is `1`.

The rational specialization is identified with the left ideal `ℚ[Sₙ] c_t` in
`TauCeti/RepresentationTheory/Symmetric/Specht/Comparison.lean`. James's submodule theorem
and the rational irreducibility result live in
`TauCeti/RepresentationTheory/Symmetric/Specht/SubmoduleTheorem.lean`. In positive characteristic
Specht modules need not be irreducible; their construction and the nonzero coefficient argument
here do not require characteristic zero.

## Main definitions

* `TauCeti.YoungTableau.tabloid`: the `μ`-tabloid of a tableau.
* `TauCeti.YoungTableau.polytabloid`: the polytabloid `e_t = b_t · {t}`.
* `TauCeti.spechtSubrepresentation`: the span of the polytabloids, as a subrepresentation of `M^μ`.
* `TauCeti.spechtModule`: the Specht module `S^μ` of a partition `μ` of `n`, that subrepresentation
  of the diagram of `μ` bundled as a finitely generated representation of `Sₙ`.
* `TauCeti.spechtSubrepresentationCongr`: the transport of a Specht module along an equation of
  diagrams.

## Main results

* `TauCeti.YoungTableau.smul_tabloid_eq_self_iff`: the stabilizer of the tabloid of `t` is the row
  group of `t`.
* `TauCeti.YoungTableau.tabloid_eq_iff_rowIndex_eq`: two tableaux have the same tabloid exactly when
  they put every label in the same row.
* `TauCeti.YoungTableau.polytabloid_relabel`: relabeling translates the polytabloid.
* `TauCeti.YoungTableau.monoidAlgebraScalarMap_polytabloid`: mapping the tabloid coefficients
  preserves the polytabloid of each tableau.
* `TauCeti.YoungTableau.polytabloid_eq_single_of_colSubgroup_eq_bot`: with nothing to
  antisymmetrize over, the polytabloid is the bare tabloid.
* `TauCeti.YoungTableau.toSpanSingleton_polytabloid_injective`: distinct scalars give distinct
  multiples of any polytabloid.
* `TauCeti.YoungTableau.polytabloid_coeff_eq_zero_of_forall_ne`: only the tabloids reachable from
  `{t}` by a column permutation occur in `e_t`.
* `TauCeti.YoungTableau.polytabloid_ne_zero` and
  `TauCeti.YoungTableau.tabloidForm_polytabloid_self`: over a nontrivial coefficient ring
  polytabloids are nonzero, and the tabloid form pairs one with itself to the order of the column
  group.
* `TauCeti.spechtSubrepresentation_eq_span_orbit` and `TauCeti.spechtSubrepresentation_ne_bot`: the
  Specht module is the span of the orbit of a single polytabloid, and over a nontrivial coefficient
  ring it is nonzero.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapters 3 and 4.
-/

public section

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

open scoped BigOperators

namespace YoungTableau

variable {μ : YoungDiagram}

/-! ## The tabloid of a tableau -/

/-- The **tabloid** `{t}` of a `μ`-tableau `t`: the row-equivalence class of `t`, presented as the
coset of the Young subgroup of the shape of `μ` given by `rowYoungConjugator t`. -/
noncomputable def tabloid (t : YoungTableau μ) :
    Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ) :=
  QuotientGroup.mk (rowYoungConjugator t)

theorem tabloid_def (t : YoungTableau μ) :
    tabloid t = QuotientGroup.mk (rowYoungConjugator t) :=
  (rfl)

/-- Relabeling a tableau translates its tabloid. -/
@[simp]
theorem tabloid_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    tabloid (relabel σ t) = σ • tabloid t := by
  rw [tabloid_def, tabloid_def, rowYoungConjugator_relabel, MulAction.Quotient.smul_coe,
    smul_eq_mul]

/-- The tabloid of the row-superstandard tableau is the identity coset of
`youngSubgroup (shapePartition μ)`. -/
@[simp]
theorem tabloid_rowSuperstandard (μ : YoungDiagram) :
    tabloid (StandardYoungTableau.rowSuperstandard μ).toTableau = QuotientGroup.mk 1 := by
  rw [tabloid_def, rowYoungConjugator_rowSuperstandard]

/-- Every `μ`-tabloid is the tabloid of a tableau. -/
theorem tabloid_surjective : Function.Surjective (tabloid (μ := μ)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  intro q
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨relabel (σ * (rowYoungConjugator t)⁻¹) t, ?_⟩
  rw [tabloid_def, rowYoungConjugator_relabel, inv_mul_cancel_right]

/-- **The stabilizer of a tabloid is the row group.** A permutation fixes the tabloid of `t`
exactly when it preserves the rows of `t`. -/
@[simp]
theorem smul_tabloid_eq_self_iff {t : YoungTableau μ} {σ : Equiv.Perm (Fin μ.card)} :
    σ • tabloid t = tabloid t ↔ σ ∈ rowSubgroup t := by
  -- the stabilizer of a coset is the conjugate subgroup, and that conjugate is the row group
  have h : MulAction.stabilizer (Equiv.Perm (Fin μ.card)) (tabloid t) = rowSubgroup t := by
    rw [tabloid_def, stabilizer_quotientGroup_mk]
    exact youngSubgroup_map_conj_eq_rowSubgroup t
  rw [← h, MulAction.mem_stabilizer_iff]

/-- Two permutations send the tabloid of `t` to the same tabloid exactly when they differ by an
element of the row group of `t`. -/
@[simp]
theorem smul_tabloid_eq_iff {t : YoungTableau μ} {σ τ : Equiv.Perm (Fin μ.card)} :
    σ • tabloid t = τ • tabloid t ↔ σ⁻¹ * τ ∈ rowSubgroup t := by
  rw [← smul_tabloid_eq_self_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- **Two tableaux have the same tabloid exactly when they put every label in the same row.** -/
@[simp]
theorem tabloid_eq_iff_rowIndex_eq {t u : YoungTableau μ} :
    tabloid t = tabloid u ↔ rowIndex t = rowIndex u := by
  obtain ⟨σ, rfl⟩ := exists_relabel_eq t u
  rw [tabloid_relabel, eq_comm, smul_tabloid_eq_self_iff, mem_rowSubgroup]
  constructor
  · intro hσ
    funext k
    simpa using hσ (σ⁻¹ k)
  · intro hσ k
    have hk := congrFun hσ (σ k)
    rw [rowIndex_relabel] at hk
    simpa using hk

/-- Distinct elements of the column group of `t` move the tabloid of `t` to distinct tabloids: the
column group meets the row group, which is the stabilizer, only in the identity. -/
theorem smul_tabloid_injective (t : YoungTableau μ) :
    Function.Injective fun q : colSubgroup t => (q : Equiv.Perm (Fin μ.card)) • tabloid t := by
  intro q r h
  have hrow : (q : Equiv.Perm (Fin μ.card))⁻¹ * r ∈ rowSubgroup t := smul_tabloid_eq_iff.mp h
  have hcol : (q : Equiv.Perm (Fin μ.card))⁻¹ * r ∈ colSubgroup t :=
    mul_mem (inv_mem q.property) r.property
  have hmem : (q : Equiv.Perm (Fin μ.card))⁻¹ * r ∈ rowSubgroup t ⊓ colSubgroup t :=
    Subgroup.mem_inf.mpr ⟨hrow, hcol⟩
  rw [rowSubgroup_inf_colSubgroup_eq_bot t, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact Subtype.ext hmem

/-! ## Polytabloids -/

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

/-- The **polytabloid** `e_t = b_t · {t}`: the column antisymmetrizer of `t` acting on the tabloid
of `t` inside the Young permutation module of the shape of `μ`. -/
noncomputable def polytabloid (t : YoungTableau μ) :
    (permutationModule (R := R) (shapePartition μ)).V :=
  (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t)
    (MonoidAlgebra.single (tabloid t) 1)

/-- The polytabloid is the column antisymmetrizer applied to the tabloid. -/
theorem polytabloid_def (t : YoungTableau μ) :
    polytabloid (R := R) t =
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom (columnAntisymmetrizer (R
        := R) t)
        (MonoidAlgebra.single (tabloid t) 1) :=
  (rfl)

/-- **A polytabloid with trivial column group is the bare tabloid.**  The column antisymmetrizer of
`t` is then `1`, so there is nothing to antisymmetrize.  A shape with at most one row is the case
of interest, by `TauCeti.YoungTableau.colSubgroup_eq_bot_of_rowSubgroup_eq_top`. -/
@[simp]
theorem polytabloid_eq_single_of_colSubgroup_eq_bot (t : YoungTableau μ)
    (h : colSubgroup t = ⊥) :
    polytabloid (R := R) t = MonoidAlgebra.single (tabloid t) (1 : R) := by
  rw [polytabloid_def, columnAntisymmetrizer_eq_one t h, map_one, one_apply_eq_self]

/-- The polytabloid is the signed sum of the tabloids obtained from `{t}` by the column group. -/
theorem polytabloid_eq_sum (t : YoungTableau μ) :
    polytabloid (R := R) t =
      ∑ q : colSubgroup t,
        ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
          MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) (1 : R) := by
  rw [polytabloid, columnAntisymmetrizer_def]
  simp [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single]

/-- Mapping the coefficients of a polytabloid sends it to the polytabloid of the same tableau:
the signs in its tabloid expansion are integers. -/
@[simp]
theorem monoidAlgebraScalarMap_polytabloid {S : Type*} [CommRing S] [Algebra R S]
    (t : YoungTableau μ) :
    monoidAlgebraScalarMap R S _ (polytabloid (R := R) t) = polytabloid (R := S) t := by
  simp only [polytabloid_eq_sum, Int.cast_smul_eq_zsmul, map_sum, map_zsmul,
    monoidAlgebraScalarMap_single, map_one]

/-- Relabeling a tableau translates its polytabloid: `e_{σt} = σ · e_t`. -/
@[simp]
theorem polytabloid_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    polytabloid (R := R) (relabel σ t) =
      (permutationModule (R := R) (shapePartition μ)).ρ σ (polytabloid (R := R) t) := by
  rw [polytabloid, polytabloid, columnAntisymmetrizer_relabel, map_mul, map_mul,
    Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one,
    tabloid_relabel]
  simp only [mul_apply_eq_comp, Representation.ofMulAction_single, smul_smul,
    inv_mul_cancel, one_smul]

/-- **Relabeling by a column permutation of `t` scales the polytabloid by its sign**:
`e_{qt} = sgn(q) e_t` for `q` in the column group of `t`.  So the tableaux in one column-group
orbit all carry, up to sign, the same polytabloid.

This is not a `simp` lemma: its left-hand side is the one of
`TauCeti.YoungTableau.polytabloid_relabel`, which applies to every permutation. -/
theorem polytabloid_relabel_of_mem_colSubgroup {t : YoungTableau μ}
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ colSubgroup t) :
    polytabloid (R := R) (relabel q t) = ((Equiv.Perm.sign q : ℤ) : R) • polytabloid (R := R) t
      := by
  have hmul : MonoidAlgebra.single q (1 : R) * columnAntisymmetrizer (R := R) t =
      ((Equiv.Perm.sign q : ℤ) : R) • columnAntisymmetrizer (R := R) t :=
    mul_columnAntisymmetrizer_left t ⟨q, hq⟩
  rw [polytabloid_relabel, polytabloid_def, ← Representation.asAlgebraHom_single_one,
    ← mul_apply_eq_comp, ← map_mul, hmul, map_smul, LinearMap.smul_apply]

/-- The signed term of a column permutation is the original polytabloid: the permutation's
sign cancels its action on `e_t`. -/
theorem sign_smul_polytabloid_relabel_of_mem_colSubgroup {t : YoungTableau μ}
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ colSubgroup t) :
    ((Equiv.Perm.sign q : ℤ) : R) • polytabloid (R := R) (relabel q t) = polytabloid t := by
  rw [polytabloid_relabel_of_mem_colSubgroup hq, smul_smul, ← Int.cast_mul,
    Int.units_coe_mul_self, Int.cast_one, one_smul]

/-- The coefficient, in the polytabloid `e_t`, of the tabloid obtained from `{t}` by a column
permutation `q` of `t` is the sign of `q`. -/
@[simp]
theorem polytabloid_coeff_smul_tabloid (t : YoungTableau μ) (q : colSubgroup t) :
    (polytabloid (R := R) t).coeff ((q : Equiv.Perm (Fin μ.card)) • tabloid t) =
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) := by
  classical
  rw [polytabloid_eq_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [MonoidAlgebra.coeff_single]
  · intro r _ hr
    have hne : (r : Equiv.Perm (Fin μ.card)) • tabloid t ≠
        (q : Equiv.Perm (Fin μ.card)) • tabloid t := fun h =>
      hr (smul_tabloid_injective t h)
    simp [MonoidAlgebra.coeff_single, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coefficient of the tabloid `{t}` in the polytabloid `e_t` is `1`; in particular, over a
nontrivial coefficient ring, `e_t` is a nonzero element of `M^μ`. -/
@[simp]
theorem polytabloid_coeff_tabloid (t : YoungTableau μ) :
    (polytabloid (R := R) t).coeff (tabloid t) = 1 := by
  have h := polytabloid_coeff_smul_tabloid (R := R) t 1
  simpa using h

/-- The map `r ↦ r • e_t` is injective over any commutative ring: the coefficient of `{t}`
recovers `r`. -/
theorem toSpanSingleton_polytabloid_injective (t : YoungTableau μ) :
    Function.Injective (LinearMap.toSpanSingleton R _ (polytabloid (R := R) t)) := by
  refine Function.LeftInverse.injective (g := fun v => MonoidAlgebra.coeff v (tabloid t))
    fun r => ?_
  simp only [LinearMap.toSpanSingleton_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    polytabloid_coeff_tabloid, smul_eq_mul, mul_one]

/-- Only the tabloids reachable from `{t}` by a column permutation occur in the polytabloid
`e_t`. -/
theorem polytabloid_coeff_eq_zero_of_forall_ne (t : YoungTableau μ)
    {X : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)}
    (h : ∀ q ∈ colSubgroup t, q • tabloid t ≠ X) : (polytabloid (R := R) t).coeff X = 0 := by
  classical
  rw [polytabloid_eq_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hne := h (q : Equiv.Perm (Fin μ.card)) q.property
  simp [MonoidAlgebra.coeff_single, hne]

/-- Polytabloids are nonzero. -/
@[simp]
theorem polytabloid_ne_zero [Nontrivial R] (t : YoungTableau μ) : polytabloid (R := R) t ≠ 0 := by
  intro h
  have := polytabloid_coeff_tabloid (R := R) t
  rw [h] at this
  simp at this

/-- **The tabloid form evaluates a polytabloid against itself to the order of the column group.**
Over `ℚ` this value is nonzero and feeds the irreducibility argument. In positive characteristic
the displayed group order may vanish; the equality itself holds over every commutative ring. -/
theorem tabloidForm_polytabloid_self (t : YoungTableau μ) :
    tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t) (polytabloid (R := R) t) =
      (Nat.card (colSubgroup t) : R) := by
  classical
  nth_rewrite 1 [polytabloid_eq_sum]
  rw [map_sum, LinearMap.sum_apply]
  have hterm : ∀ q : colSubgroup t,
      tabloidForm (R := R) (shapePartition μ)
          (((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
            MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) (1 : R))
          (polytabloid (R := R) t) = 1 := by
    intro q
    rw [map_smul, LinearMap.smul_apply, tabloidForm, permutationForm_single_left,
      polytabloid_coeff_smul_tabloid]
    rw [smul_eq_mul, one_mul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]

end YoungTableau

/-! ## The Specht module -/

open YoungTableau

/-- The **Specht module** `S^μ`, in its concrete presentation: the subrepresentation of the Young
permutation module `M^μ` spanned by the polytabloids of the `μ`-tableaux.

It is stable under the symmetric group because relabeling a tableau translates its polytabloid,
and the polytabloids of the relabelings of a fixed tableau are all of them. -/
noncomputable def spechtSubrepresentation (μ : YoungDiagram) :
    Subrepresentation (permutationModule (R := R) (shapePartition μ)).ρ where
  toSubmodule := Submodule.span R (Set.range (polytabloid (R := R) (μ := μ)))
  apply_mem_toSubmodule σ _ hv := by
    -- stability of a span is checked on its generators
    have h : Submodule.span R (Set.range (polytabloid (R := R) (μ := μ))) ≤
        (Submodule.span R (Set.range (polytabloid (R := R) (μ := μ)))).comap
          ((permutationModule (R := R) (shapePartition μ)).ρ σ) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span ⟨relabel σ t, polytabloid_relabel σ t⟩
    exact h hv

/-- The underlying submodule of the Specht module is the span of the polytabloids. -/
@[simp]
theorem spechtSubrepresentation_toSubmodule (μ : YoungDiagram) :
    (spechtSubrepresentation (R := R) μ).toSubmodule =
      Submodule.span R (Set.range (polytabloid (R := R) (μ := μ))) :=
  (rfl)

/-- Every polytabloid lies in the Specht module. -/
theorem polytabloid_mem_spechtSubrepresentation (t : YoungTableau μ) :
    polytabloid (R := R) t ∈ spechtSubrepresentation (R := R) μ :=
  Submodule.subset_span ⟨t, rfl⟩

/-- **The Specht module is cyclic.** It is the span of the orbit of a single polytabloid, because
the symmetric group permutes the `μ`-tableaux transitively. -/
theorem spechtSubrepresentation_eq_span_orbit (t : YoungTableau μ) :
    (spechtSubrepresentation (R := R) μ).toSubmodule =
      Submodule.span R
        (Set.range fun σ : Equiv.Perm (Fin μ.card) =>
          (permutationModule (R := R) (shapePartition μ)).ρ σ (polytabloid (R := R) t)) := by
  rw [spechtSubrepresentation_toSubmodule]
  congr 1
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨t', rfl⟩
    obtain ⟨σ, rfl⟩ := exists_relabel_eq t t'
    exact ⟨σ, (polytabloid_relabel σ t).symm⟩
  · rintro _ ⟨σ, rfl⟩
    exact ⟨relabel σ t, polytabloid_relabel σ t⟩

/-- **The Specht module is generated by one polytabloid, internally.** The orbit of the polytabloid
`e_t` under the symmetric group, taken inside the Specht module `S^μ` itself, spans it. This is
`spechtSubrepresentation_eq_span_orbit` read in the subrepresentation rather than in the permutation
module. -/
theorem spechtSubrepresentation_span_orbit_polytabloid_eq_top (t : YoungTableau μ) :
    Submodule.span R
      (Set.range fun σ : Equiv.Perm (Fin μ.card) =>
        (spechtSubrepresentation (R := R) μ).toRepresentation σ
          ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩) = ⊤ := by
  exact (Submodule.span_range_subtype_eq_top_iff (spechtSubrepresentation (R := R) μ).toSubmodule
    (s := fun σ : Equiv.Perm (Fin μ.card) =>
      (permutationModule (R := R) (shapePartition μ)).ρ σ (polytabloid (R := R) t))
    fun σ => ((spechtSubrepresentation (R := R) μ).toRepresentation σ
      ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩).property).2
    (spechtSubrepresentation_eq_span_orbit t).symm

/-- The Specht module is nonzero. -/
@[simp]
theorem spechtSubrepresentation_ne_bot [Nontrivial R] (μ : YoungDiagram) :
  spechtSubrepresentation (R := R) μ ≠
  ⊥ := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  intro h
  have hmem : polytabloid (R := R) t ∈ (⊥ : Subrepresentation (permutationModule (R := R)
    (shapePartition μ)).ρ) :=
    h ▸ polytabloid_mem_spechtSubrepresentation t
  exact polytabloid_ne_zero t (Submodule.mem_bot R |>.mp hmem)

/-- The Specht module is finitely generated: there are only finitely many tableaux, and their
polytabloids span it. This lets it be bundled as an `FDRep` over any commutative ring. -/
instance (μ : YoungDiagram) :
    Module.Finite R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  Module.Finite.of_fg <| by
    rw [spechtSubrepresentation_toSubmodule]
    exact Submodule.fg_span (Set.finite_range _)

/-- The **Specht module** `S^μ` of a partition `μ` of `n`, bundled as a finitely generated
representation of `Sₙ`: the span of the polytabloids of the tableaux of the Young diagram
`YoungDiagram.ofPartition μ`, with the symmetric group on the `(YoungDiagram.ofPartition μ).card`
entries of such a tableau identified with `Sₙ` along `YoungDiagram.card_ofPartition`.

The tabloid combinatorics is indexed by a diagram, since a tableau is a filling of one, while the
classification the Specht modules feed is indexed by partitions; this is the partition-indexed
name.  Its representation unfolds to `spechtSubrepresentation (YoungDiagram.ofPartition μ)` by
`FDRep.of_ρ'`, and `spechtSubrepresentation_toSubmodule` identifies the underlying module with the
span of the polytabloids. -/
noncomputable abbrev spechtModule {n : ℕ} (μ : n.Partition) :
    FDRep R (Equiv.Perm (Fin n)) :=
  FDRep.of ((spechtSubrepresentation (R := R) (YoungDiagram.ofPartition μ)).toRepresentation.comp
    (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom.toMonoidHom)

/-- A permutation `σ` of `Fin n` acts on the Specht module `S^μ` as the permutation of the labels of
the diagram of `μ` that it becomes along `YoungDiagram.card_ofPartition`. -/
theorem spechtModule_ρ_apply {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n))
    (v : spechtModule (R := R) μ) :
    (spechtModule (R := R) μ).ρ σ v =
      (spechtSubrepresentation (R := R) (YoungDiagram.ofPartition μ)).toRepresentation
        ((finCongr (YoungDiagram.card_ofPartition μ).symm).permCongr σ) v :=
  (rfl)

/-- **Specht modules of equal diagrams are equivalent**, the symmetric groups on their labels both
being identified with `Sₙ`.  This transports a Specht module along an equation of diagrams such as
`YoungDiagram.ofPartition_conjugate`. -/
noncomputable def spechtSubrepresentationCongr {n : ℕ} {D E : YoungDiagram}
    (h : D = E) (hD : n = D.card) (hE : n = E.card) :
    Representation.Equiv ((spechtSubrepresentation (R := R) D).toRepresentation.comp
        (finCongr hD).permCongrHom.toMonoidHom)
      ((spechtSubrepresentation (R := R) E).toRepresentation.comp
        (finCongr hE).permCongrHom.toMonoidHom) := by
  subst h
  exact .refl _

/-- Transport along the trivial equation of diagrams is the identity. -/
@[simp]
theorem spechtSubrepresentationCongr_rfl {n : ℕ} (D : YoungDiagram) (hD hD' : n = D.card) :
    spechtSubrepresentationCongr (R := R) rfl hD hD' = .refl _ :=
  (rfl)

end CommRing

variable {R : Type*} [Field R]

/-- Over a field the Specht module is nontrivial, so it has positive dimension. -/
theorem finrank_spechtModule_pos {n : ℕ} (μ : n.Partition) :
    0 < Module.finrank R (spechtModule (R := R) μ) :=
  have : Nontrivial (spechtSubrepresentation (R := R) (YoungDiagram.ofPartition μ)).toSubmodule :=
    Submodule.nontrivial_iff_ne_bot.mpr fun h =>
      spechtSubrepresentation_ne_bot _ (Subrepresentation.toSubmodule_injective h)
  Module.finrank_pos

end TauCeti
